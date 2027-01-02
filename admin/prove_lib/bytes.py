"""`admin/prove bytes`: that rind's build holds the machine code its imported
proofs are about, and that its HOL Light axioms are their theorems' statements."""

from __future__ import annotations

import json
import tomllib
from pathlib import Path

from prove_lib import asm, hol, hol_axioms, host, isa
from prove_lib.asm import Build
from prove_lib.cache import Cache
from prove_lib.host import OUT, Failed, capture, run, say
from prove_lib.keys import Job

DIR = OUT / "bytes"
UPSTREAM = Path(".tmp/upstream")

INPUTS = (
    *isa.INPUTS,
    "admin/assembly-wrapper-bindings", "admin/lean_axioms.py", "proofs/allowed-axioms.jsonl",
    "admin/prove-bytes-test", "admin/apple-bytes-test", "admin/test-hol-axioms", "admin/red_team_axioms.py", "admin/import-hacl", "admin/import-vg",
    "admin/import-vg-models", "admin/vg-unused.toml",
    "Cargo.toml", "rind/Cargo.toml", "rind/build.rs", "rind/src",
    "proofs/hol-light/objects.txt", "proofs/hol-light/x86_64",
    "proofs/upstream-statements", "proofs/lean-toolchain",
    *(f"proofs/verified-garbage/{name}" for name in (
        "lakefile.toml", "lake-manifest.json", "RindIsa", "VerifiedGarbage", "VgOwned", "Cosim")),
    "proofs/Rind/*/Generated", "proofs/Rind/Aarch64/Release", "proofs/Rind/X86_64/Release",
    *(f"proofs/Rind/{target}/*/*External.lean" for target in ("Aarch64", "X86_64")),
    *(f"proofs/Rind/{target}/{name}" for target in ("Aarch64", "X86_64") for name in ("Abi", "Boundary")),
)


def job():
    """What the key of the whole check's result covers."""
    # Only the parts of these files the check reads.
    parts = "\n".join([capture(["admin/apple-bytes", "rows"]), capture(["admin/prove-bytes", "committed-inventory"]), rind_lock(), ""])
    settings = [".cargo/config.toml"] if Path(".cargo/config.toml").is_file() else []
    return Job("bytes", "bytes", [*INPUTS, *settings], parts)


def rind_lock():
    """The `Cargo.lock` entries of what rind's library builds with: its manifest's
    dependencies for any target and feature, and all of theirs. The release builds
    this checks compile no other package."""
    manifest, lock = (tomllib.loads(Path(name).read_text()) for name in ("rind/Cargo.toml", "Cargo.lock"))
    left = [spec.get("package", name) if isinstance(spec, dict) else name
            for table in (manifest, *manifest.get("target", {}).values())
            for kind in ("dependencies", "build-dependencies") for name, spec in table.get(kind, {}).items()]
    seen = []
    while left:
        # `name`, `name version` or `name version (source)`, as ambiguity needs.
        want = left.pop().split()
        found = [package for package in lock["package"] if [package["name"], package["version"]][:len(want)] == want[:2]]
        if not found:
            raise Failed(f"Cargo.lock has no {want}")
        for package in found:
            if package not in seen:
                seen.append(package)
                left += package.get("dependencies", [])
    return "\n".join(sorted(json.dumps(package, sort_keys=True) for package in seen))


def main(options, cache=None):
    """Check each routine rind imports with a published proof against the object
    code that proof checked, which `admin/prove-bytes` describes.

    Vale's and aws-lc's are assembled here from their upstream's text, at the
    revision of their proofs, with the GNU assembler; mlkem-native's proofs list
    their bytes. With `--routine`, only that routine's code, on each target that
    has it, and the axioms generated from its theorems, from cached statements.
    With `--cached`, a full run needs those too.
    """
    # The VG listing imports these generated P-256 tables, and the key hashes them.
    run(["admin/import-vg-models", "--tables"])
    if options.key_only:
        job().save([], options)
        return
    if not cache:
        # Before the first check, so an invalid URL fails the run at once.
        cache = Cache()
        cache.connect()
    scope = ["--routine", options.routine] if options.routine else []
    selected = [line.split() for line in capture(["admin/prove-bytes", "list", *scope]).splitlines()]
    # A full run checks the ELF listing later in the Lean phase.
    if options.only == "bytes" and not options.routine:
        run(["admin/assembly-wrapper-bindings"])
        host.hold("lean")
        host.hold("lake")
        isa.rind_isa()
        host.release("lake")
        host.release("lean")
    host.hold("scratch")
    host.fresh(DIR)
    builds = {}
    for arch in ("x86_64", "aarch64"):
        if any(row[0] == arch for row in selected):
            builds[arch] = Build(arch).make()
            (DIR / arch).mkdir()
    # s2n-bignum's proofs list their bytes in rind's fork, so its routines alone
    # need no other upstream.
    if not options.routine or any(row[1] != "block" for row in selected):
        assemble_upstreams()
    (DIR / "routines").write_text("".join(f"{' '.join(row)}\n" for row in selected))
    for arch, *row in selected:
        extract(builds[arch], *row)
    run(["admin/prove-bytes", "check", DIR, *scope])
    if options.routine:
        host.release("scratch")
        host.hold("hol-axioms")
        hol_axioms.check(cache, options.routine, cached=True)
        host.release("hol-axioms")
        say(f"checked only {options.routine}; `admin/prove bytes` checks every routine and axiom, and the Apple build")
        return
    run(["cargo", "test", "--locked", "--manifest-path", "admin/wrapper-abi/Cargo.toml"])
    run(["admin/prove-bytes-test", "--smoke", DIR])
    run(["admin/apple-bytes", "check"])
    run(["admin/apple-bytes-test", "--smoke"])
    host.release("scratch")
    host.hold("hol-axioms")
    hol_axioms.check(cache, cached=options.cached)
    host.release("hol-axioms")


def assemble_upstreams():
    hacl = UPSTREAM / "hacl-star"
    revision = capture(["admin/prove-bytes", "aws-lc-revision"])
    aws_lc = UPSTREAM / f"aws-lc@{revision}"
    run(["admin/upstream", "hacl-star"])
    run(["admin/upstream", "fiat-crypto"])
    run(["admin/import-fiat", "--check", UPSTREAM / "fiat-crypto"])
    run(["admin/upstream", "aws-lc-verification"])
    run(["admin/import-proof-quotes", "--check", "hacl-star", hacl])
    run(["admin/import-proof-quotes", "--check", "aws-lc-verification", UPSTREAM / "aws-lc-verification"])
    run(["admin/upstream", "aws-lc", revision])
    run(["admin/upstream", "mlkem-native"])
    run(["x86_64-linux-gnu-as", "-o", DIR / "vale.o", hacl / "dist/vale/aesgcm-x86_64-linux.S"])
    # `-L` keeps the local symbols that size aws-lc's tables.
    for arch, name in (("x86_64", "sha512-x86_64"), ("aarch64", "sha512-armv8")):
        hol.assemble(arch, aws_lc / f"generated-src/linux-{arch}/crypto/fipsmodule/{name}.S", DIR / f"{name}.o",
                     [f"-I{aws_lc}/include"], ["-L"])


def extract(build, kind, path, name, obj="-", symbol=""):
    """Write the code of one row of `admin/prove-bytes list`, for its `check`."""
    dest = DIR / build.arch / name
    # A routine with no symbol is either inlined, which `admin/prove-bytes`
    # knows from its source, or called by nothing in the library.
    if not any(item == path for _, _, item in build.items()):
        asm.beside(dest, ".absent").touch()
        return
    code = asm.beside(dest, ".bin")
    holding, defined = build.symbol(path)
    if kind == "block":
        build.block(path, code, layout=True)
    else:
        bounds = asm.defined(holding, defined)
        asm.routine_layout(holding, bounds.section, bounds.value, bounds.end, code)
    if kind == "naked":
        asm.object_routine(DIR / obj, symbol, asm.beside(dest, ".proof"))
    elif kind == "listed" and obj != "-":
        # A naked function whose proof lists its bytes, and here the static it
        # reads its table from.
        build.static(obj, asm.beside(dest, ".table"))
    asm.relocation_data(holding, code, asm.beside(code, ".data"), build)
