"""HOL Light programs, and the object code of rind's and s2n-bignum's that their
proofs read."""

from __future__ import annotations

import os
import re
from pathlib import Path
from typing import NamedTuple

from prove_lib import host
from prove_lib.asm import Build
from prove_lib.host import ROOT, Failed, capture, run

FORK = Path("thirdparty/s2n-bignum")
CATALOG = Path("proofs/hol-light/objects.txt")
ARCHES = ("aarch64", "armv7", "x86_64")
# The file each target's proofs load first, which its session images hold loaded.
BASE = {"x86_64": "x86/proofs/base.ml", "aarch64": "arm/proofs/base.ml", "armv7": "aarch32/proofs/base.ml"}


def home():
    """Where HOL Light is, which the `hol-light` shell sets."""
    if directory := os.environ.get("HOLLIGHT_DIR"):
        return Path(directory)
    raise Failed("HOLLIGHT_DIR is unset; run in the flake's hol-light shell")


class Proof(NamedTuple):
    """A proof file, and the item whose code goes in the `.bin` or `.o` it reads,
    or a `.ml` that reads none of its own."""

    file: str
    path: str = ""

    @property
    def stem(self):
        return self.file.rpartition(".")[0]


class Catalog:
    """What `proofs/hol-light/objects.txt` lists for one target: rind's own HOL
    Light proofs, on the model, tactics, and specs of rind's fork of s2n-bignum in
    `thirdparty/s2n-bignum`, which `RIND.md` there describes, and the statics and
    other files they read."""

    LINE = re.compile(
        r"(?:proof (?P<proof_arch>ARCH) (?P<proof>NAME\.(?:(?:bin|o) ITEM|ml))"
        r"|data (?P<data_arch>ARCH) (?P<data>NAME\.bin ITEM(?: [1-9][0-9]*)?)"
        r"|reads (?P<reads_arch>ARCH) (?P<reads>NAME\.ml(?: NAME\.(?:bin|o|offset|symbols))+))"
        .replace("ARCH", "aarch64|x86_64|armv7").replace("NAME", "[A-Za-z0-9_]+").replace("ITEM", "[A-Za-z0-9_:.-]+"))

    def __init__(self, arch):
        self.arch = arch
        self.lines = []
        self.proofs, self.data, self.reads = [], [], {}
        for line in CATALOG.read_text().splitlines():
            if not line or line.startswith("#"):
                continue
            if not (entry := self.LINE.fullmatch(line)):
                raise Failed(f"{CATALOG}: cannot parse: {line}")
            kind = entry.lastgroup
            if entry[f"{kind}_arch"] != arch:
                continue
            self.lines.append(line)
            name, *rest = entry[kind].split()
            if kind == "proof":
                self.proofs.append(Proof(name, *rest))
            elif kind == "data":
                self.data.append((name, rest[0], int(rest[1]) if len(rest) > 1 else None))
            else:
                self.reads.setdefault(name.removesuffix(".ml"), []).extend(rest)

    def write_objects(self, directory):
        """Write to `directory` the object code each of the proofs reads, the bytes
        of an `asm!` block or routine or the object of a function, and the statics
        they read. The caller holds `scratch`, since this rebuilds the asm."""
        build = Build(self.arch).make()
        host.fresh(directory)
        for proof in self.proofs:
            dest = directory / proof.file
            if proof.file.endswith(".o"):
                build.function(proof.path, dest)
            elif proof.file.endswith(".bin"):
                (build.block if "::" in proof.path else build.routine)(proof.path, dest)
        for name, path, count in self.data:
            code = build.static(path, directory / name)
            if count is not None:
                if len(code) < count:
                    raise Failed(f"{path} has fewer than {count} bytes")
                (directory / name).write_bytes(code[:count])


def load_path(directory, upstream=None):
    """rind's HOL Light files, what the run generates in `directory/generated`, and
    rind's fork of s2n-bignum, in that order. Given another s2n-bignum tree, such as
    the pinned upstream checkout, that tree comes first, so no file of rind's of
    the same name can shadow upstream's."""
    own = [ROOT / "proofs/hol-light", ROOT / directory / "generated"]
    return ":".join(map(str, [upstream, *own] if upstream else [*own, ROOT / FORK]))


def inline(directory, name, upstream=None, path=None, dest=None):
    """Write to `directory/name-inlined.ml` the program `directory/name.ml` with
    each file it loads, directly or through another, in place of the `needs`,
    `loadt`, or `loads` that loads it, as s2n-bignum's `tools/build-proof.sh`
    does. A compiled program can load nothing as it runs, so this holds all of
    its OCaml."""
    run(["ocaml", home() / "inline_load.ml", f"{name}.ml", dest or f"{name}-inlined.ml"], cwd=directory,
        env=dict(os.environ, HOLLIGHT_LOAD_PATH=path or load_path(directory, upstream)), stdout=2)


def compile(directory, name):
    """Compile `directory/name-inlined.ml` into `directory/name.native`, as
    s2n-bignum's `tools/proof_batch/compiler.py` compiles each of its proofs: the
    native compiler with linear-scan allocation takes a seventh of
    `tools/build-proof.sh`'s `ocamlopt.byte`'s time on a file's one huge
    initialization function, within the default stack."""
    program = directory / name
    run(["ocamlopt.opt", "-linscan", "-pp", capture([home() / "hol.sh", "-pp"]), "-I", home(), "-I", "+unix",
         "-c", "hol_lib.cmxa", f"{program}-inlined.ml", "-o", f"{program}.cmx", "-w", "-a"])
    run(["ocamlfind", "ocamlopt", "-package", "zarith,unix", "-linkpkg", "hol_lib.cmxa", "-I", home(),
         f"{program}.cmx", "-o", f"{program}.native"])


def objects_named(program, directories, kinds):
    """The object files under `directories` that a HOL Light program names in a
    string, each argument a regular expression's alternatives."""
    named = re.compile(rf'"((?:{directories})/[A-Za-z0-9_/]+\.(?:{kinds}))"')
    return sorted(set(named.findall(Path(program).read_text(errors="replace"))))


def s2n_objects(program):
    """The s2n-bignum objects a HOL Light program names."""
    return objects_named(program, "x86|arm", "o|obj")


def s2n_object(directory, name):
    """Assemble s2n-bignum's object `name` into `directory` from the fork's source,
    as its Makefile does, `.obj` with Windows's ABI, so `define_assert_from_elf`
    checks the bytes its proof lists."""
    source, _, kind = name.rpartition(".")
    arch, flags, options = ("aarch64", [], ["-march=armv8.2-a+sha3"]) if name.startswith("arm/") else (
        "x86_64", [f"-DWINDOWS_ABI={int(kind == 'obj')}"], [])
    assemble(arch, FORK / f"{source}.S", directory / name, [f"-I{FORK}/include", *flags], options)


def assemble(arch, source, dest, flags=(), options=()):
    """Preprocess and assemble `source` with the GNU tools for `arch` Linux."""
    dest.parent.mkdir(parents=True, exist_ok=True)
    text = capture([f"{arch}-linux-gnu-cpp", *flags, source], text=False)
    capture([f"{arch}-linux-gnu-as", *options, "-o", dest], input=text, text=False)


def ocaml_string(text):
    """`text` as an OCaml string literal."""
    return '"' + str(text).replace("\\", "\\\\").replace('"', '\\"') + '"'


def changed_in_fork(fork=FORK):
    """The files that the fork's RIND.md lists as changed from upstream."""
    section = re.search(r"^## Changed files$(.*?)(?=^## |\Z)", (Path(fork) / "RIND.md").read_text(), re.M | re.S)
    return re.findall(r"^- `([^`]*)`", section[1], re.M) if section else []


# The program, which the session and each check's key also read, that loads
# rind's generated axioms' names.
GENERATED = ("admin/hol-axioms.ml", "admin/hol-axioms-x86.ml")


def generated(directory):
    """`directory/generated`, holding what the programs of a run load beside
    rind's own files."""
    dest = directory / "generated"
    dest.mkdir(parents=True)
    for path in GENERATED:
        (dest / Path(path).name).write_bytes(Path(path).read_bytes())
    return dest


