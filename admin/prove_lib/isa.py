"""The release ELF check: that rind's build holds the machine code that rind's
own Lean models are about, `proofs/verified-garbage/RindIsa/`'s and
`proofs/Rind/Drop/`'s."""

from __future__ import annotations

import platform
import re
import sys

from prove_lib import asm, host, lake
from prove_lib.asm import Build
from prove_lib.host import OUT, Failed, capture, python, run
from prove_lib.lake import VG

BIN = VG / ".lake/build/bin"
SHA1 = "rind::low::aarch64::sha1::sha1_block_data_order"

# What the release ELF check reads beyond the modules this one imports, for the
# keys of the checks that run it.
INPUTS = (
    "admin/upstream", "admin/hol-axioms*", "admin/s2n_fork.py", "admin/prove-bytes", "admin/apple-bytes", "admin/verified.py",
    "admin/import-mlkem-native", "admin/lean_registry.py", "admin/lean_source.py",
    # Not all of the directory, since a build fills its `target`.
    "admin/wrapper-abi/Cargo.toml", "admin/wrapper-abi/Cargo.lock", "admin/wrapper-abi/src",
    "admin/wrapper-abi/manifest.py", "admin/wrapper-abi/families", "admin/import-fiat", "admin/import-proof-quotes",
    "admin/drop-glue", "admin/drop-glue.rs", "admin/drop-glue-test", "admin/drop-cosim", "admin/drop-manifest",
    "rind/src/zeroize_on_drop.rs", "rind/src/high/signature/any.rs", "rind-tests/tests/zeroing.rs",
    "admin/linked-words", "admin/kraken-objects", "admin/aarch64-words", "admin/test-rust-mask",
    "admin/olean-audit.lean", "admin/tcb-allowlist", "admin/lean_cache.py",
)


def build_aarch64_asm():
    """Build aarch64's library and extract its SHA-1 routines.

    The SHA-1 contracts execute the release symbols directly in ArmPilot. The
    crypto-extension routine reads its table through ADRP and ADD, so its check
    also reads their relocations and the bytes of their target. Like `rind_isa`,
    the scoped check takes the scratch lock around the rlib.
    """
    build = Build("aarch64").make()
    build.static(f"{SHA1}_nohw", OUT / "sha1-nohw.bin")
    obj, name = build.symbol(f"{SHA1}_hw")
    bounds = asm.defined(obj, name)
    dest = OUT / "sha1-hw.bin"
    data = asm.beside(dest, ".data")
    host.remove(data)
    asm.routine_layout(obj, bounds.section, bounds.value, bounds.end, dest)
    asm.relocation_data(obj, dest, data, build)
    return build


def arch_of(path):
    return path.removeprefix("rind::low::").partition("::")[0]


def rows(text):
    for line in text.splitlines():
        kind, a, b, c = [*line.split(None, 3), "", "", ""][:4]
        yield kind, a, b, c


def text_rows(code):
    """The same 16-byte rows as rind-asm's for a function or inline block."""
    return [f"text {at:04x} {code[at:at + 16].hex()}" for at in range(0, len(code), 16)]


def rind_listing(program, builds, offsets):
    """rind's build of each function, block and static that the text `program`
    lists, as `rind-asm` prints its programs. It fails if LLVM may inline one,
    since the copies would go unchecked. Each AArch64 block's offset in its
    function goes to the file `offsets`."""
    statics, targets, direct = {}, {}, {}
    # x86_64 ELF relocations can name a section shared by multiple statics. Look
    # up the symbol each instruction expects in that section.
    for kind, a, b, c in rows(program):
        if kind == "function":
            function, arch = a, arch_of(a)
        elif kind == "reloc":
            targets[function, int(a)] = re.split(r"[-+]0x", c, maxsplit=1)[0]
        elif kind == "static":
            obj, name = builds[arch].symbol(b)
            if arch == "x86_64":
                statics[function, a] = name
            else:
                statics[function, asm.stable_name(name)] = a
            # A table shared across codegen units can be named directly.
            if asm.defined(obj, name).section.startswith(".rodata."):
                direct[function, name] = a

    lines = []
    for kind, a, b, c in rows(program):
        if kind in ("function", "block", "part"):
            asm.standalone(a)
            arch = arch_of(a)
            build = builds[arch]
            lines.append(f"part {a} {b} {c}" if kind == "part" else f"{kind} {a}")
            if kind == "block":
                lines += text_rows(build.block(a, offsets=offsets))
                continue
            obj, name = build.symbol(a)
            section, size = asm.own_section(obj, name, a)
            code = asm.section_bytes(obj, section)
            relocs = asm.relocations(obj, section)
            if kind == "part":
                # Only relocation-free functions can be sliced without
                # accounting for fixups that overlap either endpoint.
                if (arch != "x86_64" or not re.fullmatch(r"[0-9]+", b) or not re.fullmatch(r"[1-9][0-9]*", c)
                        or int(b) + int(c) > size or relocs):
                    raise Failed(f"invalid or relocatable part of {a} at {b}, length {c}")
                lines += text_rows(code[int(b):int(b) + int(c)])
                continue
            if arch == "x86_64":
                lines += text_rows(code)
            else:
                lines += [f"insn {int.from_bytes(code[at:at + 4], 'little'):08x}" for at in range(0, len(code), 4)]
            for reloc in relocs:
                named = named_target(a, arch, obj, reloc, build, statics, targets, direct)
                lines.append(f"reloc {reloc.offset} {reloc.type} {named}")
        elif kind == "align":
            obj, name = builds[arch].symbol(a)
            asm.symbol_aligned(obj, name, int(b))
            lines.append(f"align {a} {b}")
        elif kind == "inline":
            arch = arch_of(a)
            lines.append(f"inline {a} {builds[arch].static(a)[:len(b) // 2].hex()}")
        elif kind == "static":
            lines.append(f"static {a} {b} {builds[arch].static(b).hex()[:len(c)]}")
    return "".join(f"{line}\n" for line in lines)


def named_target(function, arch, obj, reloc, build, statics, targets, direct):
    """What a relocation of `function` names, in its program's terms."""
    base, addend = reloc.base, reloc.addend
    if reloc.type in ("R_X86_64_PLT32", "R_AARCH64_CALL26"):
        # A call of a local function may name its section, which holds it alone.
        callees = [item for _, name, item in build.items() if name == base.removeprefix(".text.")]
        if len(callees) != 1:
            raise Failed(f"{function} calls {reloc.target}, which is not one function rind defines")
        return callees[0] + addend
    if (function, base) in direct:
        return direct[function, base] + addend
    objects = [entry for entry in asm.symbols(obj) if entry.flags[1:2] == ["O"] and entry.section == base]
    if arch == "x86_64":
        table = targets.get((function, reloc.offset), "")
        holding = [entry.value for entry in objects if entry.name == statics.get((function, table))]
        if not base.startswith(".rodata.") or len(holding) != 1:
            raise Failed(f"{function} relocates against {reloc.target}, which does not contain {table}")
        if not re.fullmatch(r"([+-]0x[0-9a-f]+)?", addend):
            raise Failed(f"{function} relocates against {reloc.target} with an unexpected addend")
        past = int(addend or "0", 16) - holding[0]
        return table + (f"{'-' if past < 0 else '+'}{abs(past):#x}" if past else "")
    if not base.startswith(".rodata."):
        # Code may load a function's address to call it through a register.
        symbol = base.removeprefix(".text.")
        if asm.defined(build.symbol(symbol)[0], symbol).section == f".text.{symbol}":
            return next(item for _, name, item in build.items() if name == symbol) + addend
    starting = [entry.name for entry in objects if not entry.value] if base.startswith(".rodata.") else []
    static = statics.get((function, asm.stable_name(starting[0]))) if len(starting) == 1 else None
    if not static:
        raise Failed(f"{function} relocates against {reloc.target}, which starts no static its program names")
    return static + addend


def rind_isa(listings=True):
    """Check that each function rind proves in its own extension of VG's AArch64
    and x86_64 models, `proofs/verified-garbage/RindIsa/`, is in rind's build the
    machine code its theorem is about.

    `rind-asm` prints each function's words and relocations on aarch64, and its
    bytes on x86_64, from the program the theorem names, and the words each static
    it reads begins with; this prints the same of rind's release build, from the
    function's own section, inline assembly blocks from `Build.block` (including
    every byte, rejecting relocations), and the statics `Build.static` gives, and
    fails unless the two are the same. Every data relocation must reach a
    read-only section containing a static the program names, with the specified
    addend. A call, or an AArch64 load of a function's address, names a function
    rind defines by its Rust path, which `rind-asm` checks against the program in
    the call. `admin/linked-words` then checks the AArch64 functions, inline blocks and VG registration closure in an
    lld link of those objects. `admin/aarch64-words` compares the words that the
    aarch64 calling rule names. With `listings`, `admin/kraken-objects` compares
    the x86_64 code that Kraken runs, which no AArch64 file reaches.
    """
    host.hold("scratch")
    directory = host.fresh(OUT / "rind-isa")
    # All of `RindIsa`, so a contract no proven program imports yet builds too.
    lake.build(["-q", "rind-asm", "vg-words", "RindIsa"], cwd=VG)
    # A later cold dependency build can clean the standalone VG outputs.
    lake.olean_audit(["RindIsa.Main", "Cosim.WordsMain"], cwd=VG)
    write(directory / "vg", capture([BIN / "vg-words"], text=False))
    want = b"".join(capture([BIN / "rind-asm", arch], text=False) for arch in ("aarch64", "x86_64"))
    write(directory / "want", want)
    run(["admin/prove-bytes", "registry", directory / "want"])
    builds = {"aarch64": build_aarch64_asm(), "x86_64": Build("x86_64").make()}
    offsets = directory / "offsets"
    got = rind_listing(want.decode(), builds, offsets)
    (directory / "got").write_text(got)
    host.compare(directory / "want", directory / "got", ("rind-asm", "rind's build"))
    # The calling rule names the release's words, with no instruction model.
    others = capture([sys.executable, "admin/aarch64-words", "--others"])
    (directory / "others").write_text(f"{others}\n")
    (directory / "release-words").write_text(got + rind_listing(others, builds, offsets))
    python("admin/aarch64-words", directory / "release-words")
    # The word-by-word theorems exclude veneers: each BL must encode its
    # callee's address in a link of these same objects.
    python("admin/linked-words", asm.tools(), builds["aarch64"].index, builds["aarch64"].rlib,
           directory / "release-words", directory / "vg", offsets, directory / "linked")

    # What `Rind.X86_64.Kraken.Call` runs. It needs GNU objdump's native target.
    if listings and (platform.system(), platform.machine()) == ("Linux", "x86_64"):
        python("admin/kraken-objects", "check", directory / "got")
    elif listings:
        host.say("skipped the Kraken listings of the release build (require Linux x86_64)")

    # admin/drop-manifest checks that it names every type zeroing.rs checks.
    python("admin/drop-manifest")
    python("admin/drop-glue-test")
    # Read both architectures before failing, so one run reports every mismatch.
    # `drop_code` compares the code with what `Rind.Drop` proves.
    failed = False
    for arch, build in builds.items():
        glue = directory / f"{arch}-glue.o"
        drop_glue_object(build, glue)
        for kind in ("rust", "code"):
            failed |= bool(drop_glue(build, glue, kind, directory / f"{arch}.{kind}"))
    if failed:
        raise Failed()
    python("admin/test-rust-mask", asm.tools(), builds["x86_64"].index)
    write(directory / "rust", capture([BIN / "rind-asm", "rust"], text=False))
    write(directory / "release", b"".join((directory / f"{arch}.rust").read_bytes() for arch in builds))
    host.compare(directory / "rust", directory / "release")
    host.release("scratch")


def write(path, data):
    path.write_bytes(data)


def drop_glue_object(build, dest):
    """Compile admin/drop-glue.rs against rind's release build into `dest`: the
    object admin/drop-glue reads and admin/drop-cosim.rs runs. The proof is about
    this instantiation, with no unwinding or LTO."""
    run(["rustc", "--edition", "2024", "--crate-type", "lib", "-O", "-C", "panic=abort", "--emit=obj",
         "--target", asm.triple(build.arch), "--extern", f"rind={build.rlib}", "-L", f"dependency={build.deps}",
         "admin/drop-glue.rs", "-o", dest])


def drop_glue(build, glue, kind, dest):
    """Write to `dest` what `admin/drop-glue` prints of that object, returning its
    exit status."""
    with open(dest, "wb") as file:
        return host.status_of([sys.executable, "admin/drop-glue", build.arch, asm.tools(), build.index, glue, kind],
                              stdout=file)


def drop_code():
    """Check, from `proofs/`, that the release build `rind_isa` printed holds the
    code and jump tables `Rind.Drop` proves, for every entry of the certificates."""
    codes = [host.ROOT / OUT / f"rind-isa/{arch}.code" for arch in ("aarch64", "x86_64")]
    lake.build(["+Rind.Drop.Aarch64Tagged", "+Rind.Drop.X86_64Tagged", "+Kraken.X64.Parser"])
    lake.lean(["--run", "DropCheck.lean", asm.tools(), *codes])
    # `just prove drop-listings` must find these certificates again, or its next
    # user would commit others.
    paths = lake.lean(["--run", "DropPaths.lean", *codes], capture=True)
    if paths:
        raise Failed(f"proofs/DropPaths.lean finds other drop certificates than the proven ones:\n{paths}")
