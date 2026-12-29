"""The machine code of rind's release builds, for the checks to compare with the
code each proof is about."""

from __future__ import annotations

import functools
import json
import os
import re
import tempfile
from pathlib import Path
from typing import NamedTuple

from prove_lib import cargo, host
from prove_lib.host import Failed, capture, run


@functools.cache
def tools():
    """rustc's own LLVM tools."""
    machine = re.search(r"^host: (.*)$", capture(["rustc", "-vV"]), re.M)[1]
    return Path(capture(["rustc", "--print", "sysroot"])) / "lib/rustlib" / machine / "bin"


def triple(arch):
    """The target triple of `arch` Linux: armv7's names its hard-float ABI. A
    whole triple, such as `armv7a-none-eabi`, is itself."""
    if arch == "armv7":
        return "armv7-unknown-linux-gnueabihf"
    return arch if "-" in arch else f"{arch}-unknown-linux-gnu"


# ----------------------------------------------------------------- one object

class Bounds(NamedTuple):
    """Where an object holds a symbol: a section, and an offset and size in it."""

    section: str
    value: int
    size: int

    @property
    def end(self):
        return self.value + self.size


class Entry(NamedTuple):
    """One line of an object's symbol table."""

    name: str
    flags: list[str]
    section: str
    value: int
    size: int


class Relocation(NamedTuple):
    offset: int
    type: str
    target: str

    @property
    def base(self):
        """What the target names, without its addend."""
        return re.split(r"[-+]0x", self.target, maxsplit=1)[0]

    @property
    def addend(self):
        return self.target[len(self.base):]


def per_object(read):
    """Read an object once for as long as its file stays the same."""
    known = {}

    @functools.wraps(read)
    def cached(obj, *args):
        state = os.stat(obj)
        key = (str(obj), *args)
        stamp = (state.st_ino, state.st_mtime_ns, state.st_size)
        if known.get(key, (None,))[0] != stamp:
            known[key] = (stamp, read(obj, *args))
        return known[key][1]

    return cached


@per_object
def symbols(obj):
    entries = []
    for line in capture([tools() / "llvm-objdump", "-t", obj]).splitlines():
        left, tab, right = line.partition("\t")
        # Not the header, which gives the file's name and format.
        if tab and re.match(r"[0-9a-f]+ ", left) and len(right.split()) > 1:
            value, *flags, section = left.split()
            size, *_, name = right.split()
            entries.append(Entry(name, flags, section, int(value, 16), int(size, 16)))
    return entries


def symbol_bounds(obj, name):
    """The bounds of the symbol `name` that `obj` defines, or None."""
    return next((Bounds(entry.section, entry.value, entry.size) for entry in symbols(obj)
                 if entry.name == name and entry.section != "*UND*"), None)


def defined(obj, name):
    if bounds := symbol_bounds(obj, name):
        return bounds
    raise Failed(f"{obj} defines no {name}")


@per_object
def section_sizes(obj):
    rows = (line.split() for line in capture([tools() / "llvm-objdump", "-h", obj]).splitlines())
    return {row[1]: int(row[2], 16) for row in rows if len(row) > 3 and row[0].isdigit()}


@per_object
def all_relocations(obj):
    found, section = {}, None
    for line in capture([tools() / "llvm-objdump", "-r", obj]).splitlines():
        if start := re.match(r"RELOCATION RECORDS FOR \[(.*)\]:$", line):
            section = found.setdefault(start[1], [])
        elif row := re.match(r"([0-9a-f]+) +(\S+) +(\S+)", line):
            section.append(Relocation(int(row[1], 16), row[2], row[3]))
    return found


def relocations(obj, section):
    return all_relocations(obj).get(section, [])


@per_object
def section_bytes(obj, section):
    with tempfile.TemporaryDirectory(dir=host.OUT) as directory:
        dumped = Path(directory) / "section"
        run([tools() / "llvm-objcopy", f"--dump-section={section}={dumped}", obj, Path(directory) / "copy.o"])
        return dumped.read_bytes()


def instructions(obj, *which):
    """The address of each instruction `llvm-objdump` prints for `which`."""
    listing = capture([tools() / "llvm-objdump", "-d", "--no-show-raw-insn", *which, obj])
    return [int(address, 16) for address in re.findall(r"^ *([0-9a-f]+):", listing, re.M)]


def symbol_aligned(obj, name, align):
    """Fail unless `obj` places the symbol at a multiple of `align`. ELF preserves
    an alignment only if both the section and symbol offset do."""
    section, value, _ = defined(obj, name)
    found = re.findall(r"^ *Name: (\S+).*?^ *AddressAlignment: (\d+)$",
                       capture([tools() / "llvm-readobj", "-S", obj]), re.M | re.S)
    alignments = [int(alignment) for of, alignment in found if of == section]
    if len(alignments) != 1 or not alignments[0] or alignments[0] % align or value % align:
        raise Failed(f"{name} is not at a multiple of {align}")


def stable_name(name):
    """A symbol's name without what a version bump, a lockfile change, or an edit
    elsewhere in rind changes, so `Build.function`'s objects, and with them the
    HOL Light cache keys, change only with the code: the crate disambiguator in
    each crate root of a v0-mangled (`_R`) name, `Cs<base62>_` before the crate
    name's length, and the `.llvm.<hash>` suffix of a local another codegen unit
    uses."""
    if name.startswith("_R"):
        name = re.sub(r"Cs[0-9A-Za-z]*_([0-9u])", r"C\1", name)
    return re.sub(r"\.llvm\.[0-9]+$", "", name)


def written(dest, data):
    if dest:
        Path(dest).write_bytes(data)
    return data


def beside(dest, suffix):
    """`dest` with `suffix` after its whole name."""
    return Path(f"{dest}{suffix}")


def write_layout(dest, addresses, relocs, start, end):
    """Write to `dest.insns` each instruction's offset from `start`, and to
    `dest.relocs` each relocation's offset, type, and target."""
    beside(dest, ".insns").write_text("".join(f"{at - start}\n" for at in addresses if start <= at < end))
    beside(dest, ".relocs").write_text("".join(
        f"{reloc.offset - start} {reloc.type} {reloc.target}\n" for reloc in relocs if start <= reloc.offset < end))


def read_layout(dest):
    """The relocations `write_layout` wrote."""
    rows = (line.split() for line in beside(dest, ".relocs").read_text().splitlines())
    return [Relocation(int(offset), kind, target) for offset, kind, target in rows]


def routine_layout(obj, section, start, end, dest):
    """Write to `dest` the bytes from `start` to `end` of `section` in `obj`, with
    their layout."""
    write_layout(dest, instructions(obj, f"--section={section}"), relocations(obj, section), start, end)
    Path(dest).write_bytes(section_bytes(obj, section)[start:end])


def object_routine(obj, name, dest):
    """Write to `dest` the bytes of the routine at the symbol `name` in `obj`,
    through its size or, where it has none, to the next global symbol, with its
    layout, and to `dest.data/<target>` the bytes of each relocation's target in
    `obj`."""
    section, value, size = defined(obj, name)
    if size:
        end = value + size
    else:
        end = min((entry.value for entry in symbols(obj)
                   if entry.flags[:1] == ["g"] and entry.section == section and entry.value > value),
                  default=section_sizes(obj)[section])
    routine_layout(obj, section, value, end, dest)
    relocation_data(obj, dest, beside(dest, ".data"))


def relocation_data(obj, dest, directory, build=None):
    """Write to `directory/<target>` the bytes of each target of the relocations
    beside `dest`, from that symbol or section on, through the size of the
    symbol or of the object starting the section, with an empty `.sized` beside
    it, or else the section's end: from `obj`, where the target is a section of
    it or a symbol it defines, or else from `build`."""
    for reloc in read_layout(dest):
        target = re.sub(r"[-+]0x.*", "", reloc.target)
        directory.mkdir(parents=True, exist_ok=True)
        source, name = obj, target
        if target.startswith("."):
            # A section holds the object that starts it, where one has a size.
            section, value = target, 0
            size = next((entry.size for entry in symbols(source)
                         if entry.section == target and not entry.value and entry.size), None)
        else:
            if not symbol_bounds(obj, target):
                if build is None:
                    raise Failed(f"{obj} defines no {target}")
                source, name = build.symbol(target)
            section, value, size = defined(source, name)
        data = section_bytes(source, section)
        if size is not None:
            data = data[value:value + size]
            (directory / f"{target}.sized").touch()
        (directory / target).write_bytes(data)


def resolve_calls(code, calls):
    """Resolve in `code` each `bl` at the offset given first in a `calls` entry to
    the label at the offset given second, as the linker does an R_ARM_CALL: its
    displacement is the label's offset plus the addend the instruction holds,
    less its own offset, in words. Fails on any other instruction, an unaligned
    label, or a displacement out of range."""
    code = bytearray(code)
    for at, label in calls:
        word = int.from_bytes(code[at:at + 4], "little")
        if word >> 24 != 0xEB or label % 4 or at % 4:
            raise Failed(f"the relocation at {at:#x} is not an A32 bl to an aligned label")
        addend = ((word & 0xFFFFFF) ^ 0x800000) - 0x800000 << 2
        displacement = label + addend - at
        if not -(1 << 25) <= displacement < 1 << 25:
            raise Failed(f"the bl at {at:#x} cannot reach {label:#x}")
        code[at:at + 4] = (0xEB000000 | (displacement >> 2) & 0xFFFFFF).to_bytes(4, "little")
    return bytes(code)


# ------------------------------------------------------------ rind's own build

# The version prefix `aws_lc_symbol!` gives a routine.
VERSION = re.compile(r"^rind_[0-9]+_[0-9]+_[0-9]+_")


class Build:
    """rind's release library for `arch` Linux with its assembly, in `out`."""

    def __init__(self, arch, out=None):
        self.arch = arch
        if out is None:
            cargo.link_target(Path.cwd())
            self.target_dir = cargo.assembly(Path.cwd())
        else:
            self.target_dir = out / "asm"
        self.units = self.target_dir / f"{arch}-units"
        self.recorded = self.target_dir / f"{arch}-rlib"
        self.deps = self.target_dir / triple(arch) / "release/deps"

    def make(self):
        """Build it, and record the rlib cargo says it produced, since `deps` also
        holds the rlibs of earlier builds."""
        self.target_dir.mkdir(parents=True, exist_ok=True)
        messages = capture(["cargo", "rustc", "-q", "-p", "rind", "--lib", "--release", "--target", triple(self.arch),
                            "--target-dir", self.target_dir, "--message-format=json-render-diagnostics",
                            "--", "--emit=asm", "-C", "codegen-units=16"])
        rlibs = [name for artifact in map(json.loads, messages.splitlines())
                 if artifact.get("reason") == "compiler-artifact" and artifact["target"]["name"] == "rind"
                 and "lib" in artifact["target"]["kind"] for name in artifact["filenames"] if name.endswith(".rlib")]
        if len(rlibs) != 1:
            raise Failed(f"cargo reported no rind rlib for {self.arch}" if not rlibs else
                         f"cargo reported {len(rlibs)} rind rlibs for {self.arch}")
        self.recorded.write_text(rlibs[0] + "\n")
        host.remove(self.units)
        return self

    @property
    def rlib(self):
        return self.recorded.read_text().strip()

    @property
    def index(self):
        """The path of an index of the symbols the build defines, each line its
        object file, symbol, and demangled symbol, which the first use writes from
        the build's codegen units.

        The demangled symbol drops the `.llvm.<hash>` suffix LLVM gives a local
        function that another codegen unit calls, which any change to how items
        fall into units can add.
        """
        index = self.units / "index"
        if not index.is_file():
            host.fresh(self.units)
            run([tools() / "llvm-ar", "x", "--output", self.units, self.rlib])
            lines = []
            for unit in sorted(self.units.glob("*.rcgu.o")):
                names, demangled = ([line.split(" ", 2)[2] for line in
                                     capture([tools() / "llvm-nm", "--defined-only", *flags, unit]).splitlines()]
                                    for flags in ([], ["-C"]))
                lines += [f"{unit}\t{name}\t" + re.sub(r" \(\.llvm\.[0-9]+\)$", "", path)
                          for name, path in zip(names, demangled, strict=True)]
            whole = self.units / "index.tmp"
            whole.write_text("".join(f"{line}\n" for line in lines))
            whole.rename(index)
        return index

    def items(self):
        """Each line of the index: an object file, symbol, and Rust path."""
        return read_index(self.index)

    def objects(self):
        self.index  # noqa: B018 - it unpacks them.
        return sorted(self.units.glob("*.rcgu.o"))

    def symbol(self, path):
        """The object file that defines the Rust item at `path`, or the symbol
        `path`, and the item's symbol, failing unless exactly one does."""
        found = [(obj, name) for obj, name, item in self.items() if path in (item, name)]
        if len(found) != 1:
            raise Failed(f"rind's {self.arch} build defines " + (f"{path} more than once" if found else f"no {path}"))
        return found[0]

    def block(self, path, dest=None, layout=False, offsets=None):
        """The bytes of the one `asm!` block in the Rust function at `path`, written
        to `dest` too if given.

        The build passes cargo's default 16 codegen units explicitly, since
        `--emit=asm` would otherwise compile one, and each unit's assembly marks
        where the block starts and ends, which its object code then gives the
        bytes of. A relocation in the block fails, unless `layout`: then this also
        writes the block's layout, its bytes left as the object holds them. Each
        AArch64 block's offset within its Rust symbol goes on a line of the file
        `offsets`, for the release link.
        """
        obj, name = self.symbol(path)
        listing = (self.deps / Path(obj).with_suffix(".s").name).read_text()
        blocks, before, after = marked_block(listing, name)
        addresses = instructions(obj, f"--disassemble-symbols={name}")
        count = len(addresses) - before - after
        if blocks != 1 or count <= 0:
            raise Failed(f"{path} has {blocks} asm! blocks, the first of {count} instructions")
        bounds = defined(obj, name)
        first = addresses[before]
        end = addresses[before + count] if after else bounds.end
        if offsets and path.startswith("rind::low::aarch64::"):
            with open(offsets, "a") as file:
                print(path, first - bounds.value, file=file)
        relocs = relocations(obj, bounds.section)
        if layout:
            write_layout(dest, addresses, relocs, first, end)
        elif any(first <= reloc.offset < end for reloc in relocs):
            raise Failed(f"{path}'s asm! block has a relocation")
        return written(dest, section_bytes(obj, bounds.section)[first:end])

    def static(self, path, dest=None, last=None, before=0):
        """The bytes of the static at `path`, or, given `last`, from `path` through
        the end of the symbol `last` after it in the same section, written to
        `dest` too if given.

        It fails if a relocation falls in them, which would leave bytes for the
        linker to fill, unless it is an A32 `bl` to a label in them, which it
        resolves as the linker would. Given `last`, it writes `last`'s offset in
        them, in decimal, to `dest` with `.offset` for its extension, and every
        symbol in them with rind's version prefix, which `aws_lc_symbol!` gives
        routines, and its offset, a line each, with `.symbols`, which the proof
        checks are the entries its theorems take, since moving a symbol within
        unchanged bytes would leave them about other code. Given `before`, the
        bytes start that many before `path`, in the same section, so `path` sits
        at offset `before` by construction.
        """
        obj, name = self.symbol(path)
        section, value, size = defined(obj, name)
        end = value + size
        if before > value:
            raise Failed(f"{path} has fewer than {before} bytes before it in its section")
        value -= before
        if last:
            last_obj, last_name = self.symbol(last)
            ending = defined(last_obj, last_name)
            if last_obj != obj or ending.section != section or ending.value < value:
                raise Failed(f"{last} does not follow {path} in its section")
            end = ending.end
            dest = Path(dest)
            dest.with_suffix(".offset").write_text(f"{ending.value - value}\n")
            routines = sorted(f"{VERSION.sub('', entry.name)} {entry.value - value}\n" for entry in symbols(obj)
                              if entry.section == section and VERSION.match(entry.name) and value <= entry.value < end)
            dest.with_suffix(".symbols").write_text("".join(routines))
        calls = []
        for reloc in relocations(obj, section):
            if value <= reloc.offset < end:
                # An A32 call to a label in the bytes, such as vpaes's to its
                # local subroutines, which the linker resolves to the same
                # displacement wherever it places them.
                target = symbol_bounds(obj, reloc.target)
                if reloc.type != "R_ARM_CALL" or not target or target.section != section or not value <= target.value < end:
                    raise Failed(f"{path}{f' through {last}' if last else ''} has a relocation")
                calls.append((reloc.offset - value, target.value - value))
        return written(dest, resolve_calls(section_bytes(obj, section)[value:end], calls))

    def routine_symbol(self, name):
        """The symbol of the `global_asm!` routine `name`, which `aws_lc_symbol!`
        qualifies by rind's version, or else of the label `name`, failing unless
        the build defines exactly one."""
        found = {symbol for _, symbol, _ in self.items()
                 if symbol == name or VERSION.match(symbol) and VERSION.sub("", symbol) == name}
        if len(found) != 1:
            raise Failed(f"rind's {self.arch} build defines no one routine {name}")
        return found.pop()

    def routine(self, name, dest):
        """Write to `dest` the bytes of the `global_asm!` routine `name` through the
        size its `.size` gives, failing if a relocation falls in them.

        A `name` of `first..last` is the bytes from the label or routine `first`
        through the end of the routine `last`, for routines that read a table or
        literal outside their own `.size`, as `sha256-armv4`'s read K256 from
        before the first of them, with `last`'s offset and each routine's in them
        beside them, which `static` writes. A `first` of `label-n` starts `n`
        bytes before `label`, for a table that only an assembler-local label
        names, such as `chacha-armv4`'s constants.
        """
        label, ranged, last = name.partition("..")
        before = 0
        if early := re.fullmatch(r"(.*)-([0-9]+)", label):
            label, before = early[1], int(early[2])
        first = self.routine_symbol(label)
        self.static(first, dest, self.routine_symbol(last) if ranged else None, before)
        if self.arch == "armv7":
            self.source_aligned(label, first)

    def source_aligned(self, label, name):
        """Fail unless the build places the symbol `name` at a multiple of the
        `.align` directly before the label `label` in rind's ARM assembly, if any,
        written `label:` or, for a `global_asm!` symbol operand, `{label}:`: the
        section's alignment, which the linker keeps, and `name`'s offset in it.

        `admin/hol-axioms-armv7` reads that directive to establish a theorem's
        code alignment, such as vpaes's `.align 7` before `_vpaes_consts`.
        """
        for source in sorted(Path("rind/src/low/arm").rglob("*.s"), key=os.fsencode):
            previous = ""
            for line in source.read_text().splitlines():
                line = re.sub(r"@.*", "", line).strip(" \t")
                if not line:
                    continue
                if line in (f"{label}:", f"{{{label}}}:") and (align := re.fullmatch(r"\.align[ \t]+([0-9]+)", previous)):
                    symbol_aligned(self.symbol(name)[0], name, 2 ** int(align[1]))
                    return
                previous = line

    def function(self, path, dest):
        """Write to `dest` an object holding the naked Rust function at `path`: the
        function's own section, renamed `.text`, and, if it has relocations, those
        and the one read-only data section they all refer to, renamed `.rodata`.

        s2n-bignum's `define_assert_relocs_from_elf` reads one with relocations,
        failing unless its instructions and relocations are the ones the proof
        lists, and gives the proof that section's bytes; `define_assert_from_elf`
        reads one without. Anything else fails: a function that is not its whole
        section, or relocations to other sections.
        """
        obj, name = self.symbol(path)
        section, _ = own_section(obj, name, path)
        targets = sorted({re.sub(r"[-+].*", "", reloc.target) for reloc in relocations(obj, section)})
        copy = [tools() / "llvm-objcopy", f"--only-section={section}", f"--rename-section={section}=.text"]
        if targets:
            if len(targets) != 1 or not targets[0].startswith(".rodata."):
                raise Failed(f"{path}'s relocations refer to other than one .rodata section: {' '.join(targets)}")
            copy += [f"--only-section=.rela{section}", f"--only-section={targets[0]}",
                     f"--rename-section={targets[0]}=.rodata"]
        run([*copy, obj, dest])
        # The codegen unit's file symbol names nothing a proof reads.
        names = capture([tools() / "llvm-nm", "--just-symbol-name", dest]).splitlines()
        renames = beside(dest, ".renames")
        renames.write_text("".join(f"{name} {stable_name(name)}\n" for name in names))
        run([tools() / "llvm-objcopy", "--regex", r"--strip-symbol=^rind\.[0-9a-f]+-cgu\.[0-9]+$",
             f"--redefine-syms={renames}", dest])
        renames.unlink()


@per_object
def read_index(index):
    return [tuple(line.split("\t")) for line in Path(index).read_text().splitlines()]


def own_section(obj, name, path):
    """The section and size of a function that is the whole of its own section."""
    section, _, size = defined(obj, name)
    if section != f".text.{name}" or size != section_sizes(obj).get(section, 0):
        raise Failed(f"{path} is not the whole of its own section")
    return section, size


def marked_block(listing, name):
    """How many `asm!` blocks the function `name` has in a codegen unit's
    assembly, and how many of rustc's instructions come before the last and after
    it, which the block's own count would miss where it spells an instruction as
    `.byte`s."""
    blocks = total = before = after = 0
    inside = False
    body = listing.partition(f"\n{name}:\n")[2]
    for line in body.splitlines():
        if line.startswith(".Lfunc_end"):
            break
        if re.fullmatch(r"\t(//|#|@)APP", line):
            blocks, before, inside = blocks + 1, total, True
        elif re.fullmatch(r"\t(//|#|@)NO_APP", line):
            inside, after = False, 0
        elif re.match(r"\t[a-z]", line) and not inside:
            total, after = total + 1, after + 1
    return blocks, before, after
