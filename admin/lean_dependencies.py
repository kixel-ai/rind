"""Propagate foundation provenance through kernel replay dependency groups."""

from collections import defaultdict, deque
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from lean_axioms import STANDARD, load_allowed
from lean_foundations import SPECS_AWAITING_GROUNDING, unaudited_reason, ungrounded_spec
from lean_source import strip


ROOT = Path(__file__).resolve().parents[1]
SUMMARY = ROOT / "benchmarks/lean-proofs.json"
# Toolchain libraries and upstream mathematics and Rust semantics pinned by Lake.
UPSTREAM = {"Init", "Std", "Lean", "Mathlib", "Batteries", "Aeneas", "AeneasMeta", "Aesop"}

# Declaration keywords that can make a reviewed source contribute to the
# kernel replay. Comments and literals are masked before this runs.
REVIEWED_DECLARATION = re.compile(
    r"(?<![A-Za-z0-9_'.!?])"
    r"(?:def|theorem|lemma|abbrev|opaque|instance|structure|inductive|class|axiom)"
    r"(?![A-Za-z0-9_'.!?])"
)


def validate_reviewed_sources(root=ROOT):
    """Reject reviewed proof sources that contain no Lean declarations."""
    reviewed = root / "admin/lean-reviewed"
    for line_number, line in enumerate(reviewed.read_text().splitlines(), 1):
        fields = line.partition("#")[0].split()
        if not fields:
            continue
        directory = root / "proofs" / Path(*fields[0].split("."))
        for leaf in fields[1:]:
            source = directory / f"{leaf}.lean"
            # Most reviewed names are generated translation modules and have
            # no hand-written source file under proofs/. Validate those that
            # do have a source here.
            if not source.is_file():
                continue
            if not REVIEWED_DECLARATION.search(strip(source.read_text(), elab=True)):
                raise ValueError(
                    f"admin/lean-reviewed line {line_number} names {source.relative_to(root)}, "
                    "which declares zero Lean declarations"
                )


# Lean generates the same equation theorem in unrelated modules using a
# definition. These are equations of the named upstream or standard functions,
# not BAIF field arithmetic or VG contracts. Still walk every proof's edges.
EQUATIONS = {
    (tuple(owner.split(".")), tuple(name.split(".")))
    for owner, names in {
        "Proofs.Backend.Serial.U32.Field.Square2": ["Aeneas.Std.Slice.length.eq_1"],
        "Proofs.Scalar.ReadLeU64Into": ["BitVec.fromLEBytes.eq_2"],
        "Rind.Aarch64.SlhDsaShake": ["Aeneas.Std.Slice.length.eq_1"],
        "Rind.Armv7.MlDsaApi": ["Aeneas.Std.Slice.length.eq_1"],
        "Rind.Armv7.MlKemTail": ["Aeneas.Std.Slice.length.eq_1"],
        "Rind.Armv7.SlhDsaShake": ["Aeneas.Std.Slice.length.eq_1"],
        "Rind.Exec.Sha2Test": ["rind.spec.sha256.hash.eq_1"],
        "Rind.SpecTest.Ed25519": ["rind.spec.ed25519Scalar.eq_1"],
        "Rind.X86_64.SlhDsaShake": ["Aeneas.Std.Slice.length.eq_1"],
        "Rind.VgPbkdf2": [
            "BitVec.fromBEBytes.eq_1", "BitVec.toBEBytes.eq_1", "rind.spec.beBytes.eq_1",
            "rind.spec.blocks.eq_1", "rind.spec.compress.eq_1", "rind.spec.pad.eq_1",
            "rind.spec.processBlock.eq_1", "rind.spec.sha1.hash.eq_1", "rind.spec.sha256.hash.eq_1",
            "rind.spec.sha384.eq_1", "rind.spec.sha512Words.eq_1", "rind.spec.words.eq_1",
        ],
    }.items()
    for name in names
}


def format_name(parts):
    """Render Lean name components without losing numeric or escaped parts."""
    rendered = []
    for part in parts:
        if isinstance(part, int):
            rendered.append(str(part))
        elif isinstance(part, str):
            rendered.append(f"«{part}»" if "." in part else part)
        else:
            raise ValueError(f"invalid Lean name component {part!r}")
    return ".".join(rendered)


def audited_axioms():
    """Resolve upstream contracts by module and exact allowed name, even in mixed files."""
    admin = Path(__file__).resolve().parent
    allowed = load_allowed(admin.parent / "proofs/allowed-axioms.jsonl")
    audited = set()
    for suffix in ("", "-x86_64", "-aarch64"):
        with (admin / f"hol-axioms{suffix}.toml").open("rb") as manifest:
            for entry in tomllib.load(manifest)["axiom"]:
                # Rind-authored HOL Light statements and bindings are unaudited.
                if entry.get("rind"):
                    continue
                arch = entry["wrapper"].split("::")[2]
                module = ("Rind", arch.capitalize(), "Generated", entry.get("module", "S2nBignum"))
                name = ("rind", arch, entry["name"])
                if name not in allowed:
                    raise ValueError(f"unlisted HOL Light axiom {name}")
                audited.add((module, name))
    quotes = subprocess.check_output([sys.executable, admin / "proof-quotes", "list"], text=True)
    for line in quotes.splitlines():
        source, file, leaf = line.split()
        if source not in {"fiat-crypto", "vale", "saw", "nsym"}:
            raise ValueError(f"unknown quote source {source}")
        module = ("Rind", *file.removesuffix(".lean").split("/"))
        # The ledger requires a unique declaration in that file. Refuse
        # ambiguous short names even across files in the same translation.
        name, = (n for n in allowed if n[:2] == ("rind", module[1].lower()) and n[-1] == leaf)
        audited.add((module, name))
    return audited


def excluded(module):
    """Apply the ledger exclusions even if a module also has reviewed declarations."""
    root = {
        "ArmPilot": "verified-garbage/",
        "AvxIfma": "verified-garbage/",
        "Cosim": "verified-garbage/",
        "VerifiedGarbage": "verified-garbage/",
        "VgOwned": "verified-garbage/",
        "RindIsa": "verified-garbage/",
        "Curve25519Dalek": "curve25519-dalek/",
        "ForHumans": "curve25519-dalek/",
        "Proofs": "curve25519-dalek/",
    }.get(module[0], "")
    return unaudited_reason(f"proofs/{root}{'/'.join(module)}.lean")


def classify_dependencies(rows, reviewed_modules, reviewed_axioms, ungrounded=None):
    """Return one blocking module per theorem, or None for audited closures.

    Run separately for each replay group. Propagate backwards to a fixed
    point so cycles (including mutual inductives) and alternative proofs
    of the same name cannot hide a dependency.
    """
    reviewed_modules = {m for m in reviewed_modules if not excluded(m)}
    users = defaultdict(set)
    declared = set()
    blocked = {}
    theorems = set()
    for owner, parts, kind, deps in rows:
        module, name = tuple(owner), tuple(parts)
        declared.add(name)
        for dep in deps:
            users[tuple(dep)].add(name)
        if kind == "theorem":
            theorems.add(name)
        spec = ungrounded_spec(module, name) if kind == "definition" else None
        if spec and ungrounded is not None:
            ungrounded.add(spec)
        trusted = trusted_declaration(module, name, kind, reviewed_modules, reviewed_axioms)
        if spec:
            trusted = False
        if not trusted:
            reason = spec or format_name(owner)
            blocked[name] = min(reason, blocked.get(name, reason))
    if missing := users.keys() - declared:
        raise ValueError(f"missing dependency {next(iter(missing))}")
    # Process each distance in stable order, even if replay groups or hash
    # tables enumerate declarations differently.
    todo = deque(sorted(blocked, key=blocked.get))
    while todo:
        dep = todo.popleft()
        for user in users.get(dep, ()):
            if user not in blocked:
                blocked[user] = blocked[dep]
                todo.append(user)
    return {name: blocked.get(name) for name in theorems}


def trusted_declaration(module, name, kind, reviewed_modules, reviewed_axioms):
    """Apply the same trust rules used when classifying replay declarations."""
    if kind == "axiom":
        return name in STANDARD or ((module, name) in reviewed_axioms and not excluded(module))
    if kind == "bv_decide":
        # Replay checks both the certificate marker and the axiom type.
        return True
    if kind in ("definition", "theorem"):
        return module[0] in UPSTREAM or module in reviewed_modules or (
            kind == "theorem" and (module, name) in EQUATIONS
        )
    raise ValueError(f"unknown declaration kind {kind}")


def reach_dependencies(directory, roots, reviewed_modules, reviewed_axioms):
    """Report every unaudited module reachable from each theorem root.

    Each module keeps the shortest, deterministically selected path and one
    declaration demonstrating why that module is unaudited.
    """
    result = {root: {} for root in sorted(roots)}
    found = set()
    reviewed_modules = {m for m in reviewed_modules if not excluded(m)}
    for path in sorted(Path(directory).glob("*.jsonl")):
        with path.open() as stream:
            rows = [json.loads(line) for line in stream]
        # This also validates missing edges and keeps reachability aligned with
        # the verdicts written by classify_dependencies.
        classify_dependencies(rows, reviewed_modules, reviewed_axioms)
        declarations = {}
        for owner, parts, kind, deps in rows:
            name = tuple(parts)
            declarations.setdefault(name, []).append(
                (tuple(owner), kind, [tuple(dep) for dep in deps])
            )
        for root in sorted(roots):
            start = tuple(root.split("."))
            if start not in declarations:
                continue
            found.add(root)
            queue = deque()
            seen = set()
            for index, (owner, _, _) in enumerate(declarations[start]):
                queue.append((start, index, [format_name(owner + start)]))
                seen.add((start, index))
            while queue:
                name, index, path_names = queue.popleft()
                owner, kind, deps = declarations[name][index]
                spec = ungrounded_spec(owner, name) if kind == "definition" else None
                if spec or not trusted_declaration(owner, name, kind, reviewed_modules, reviewed_axioms):
                    module = format_name(owner)
                    candidate = {
                        "declaration": format_name(owner + name),
                        "path": path_names,
                    }
                    current = result[root].get(module)
                    candidate_key = (len(candidate["path"]), candidate["path"], candidate["declaration"])
                    current_key = (len(current["path"]), current["path"], current["declaration"]) if current else None
                    if current is None or candidate_key < current_key:
                        result[root][module] = candidate
                for dep in deps:
                    if dep not in declarations:
                        raise ValueError(f"missing dependency {dep}")
                    for dep_index, (dep_owner, _, _) in enumerate(declarations[dep]):
                        dep_node = (dep, dep_index)
                        if dep_node not in seen:
                            seen.add(dep_node)
                            dep_path = path_names + [format_name(dep_owner + dep)]
                            queue.append((dep, dep_index, dep_path))
    if missing := roots - found:
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    return result


def theorem_roots(entries):
    """Require unescaped, qualified constants, preserving Lean name boundaries."""
    roots = set()
    for i, entry in enumerate(entries, 1):
        if entry["library"] != "rind":
            if "theorems" in entry:
                raise ValueError(f"entry {i}: only rind proofs take theorems")
            continue
        names = entry.get("theorems")
        if not isinstance(names, list) or not names or not all(
            isinstance(n, str) and re.fullmatch(r"(?:rind|Rind)(?:\.[A-Za-z_][A-Za-z_0-9']*)+", n)
            for n in names
        ) or len(set(names)) != len(names):
            raise ValueError(f"entry {i}: expected distinct, fully qualified Lean theorems")
        roots.update(names)
    return roots


def locked(packages, edge):
    """Resolve a Cargo.lock edge, `name [version [(source)]]`, to exactly one package."""
    match = re.fullmatch(r"(\S+)(?: (\S+)(?: \((.+)\))?)?", edge)
    if not match:
        raise ValueError(f"Cargo.lock: malformed dependency {edge!r}")
    name, version, source = match.groups()
    found = [p for p in packages if p["name"] == name and version in (None, p["version"])
             and source in (None, p.get("source"))]
    if len(found) != 1:
        raise ValueError(f"Cargo.lock: dependency {edge!r} matches {len(found)} packages")
    return found[0]


def translated_crates():
    """Name the crates whose items admin/prove's Charon `--include` arguments translate."""
    names = set()
    for arg in re.findall(r"--include\s+('[^']*'|\S+)", (ROOT / "admin/prove").read_text()):
        names.update(re.findall(r"(?<![:\w])([a-z_][a-z_0-9]*)::", arg))
    return names - {"crate", "core", "alloc", "std"}


def cargo_inputs(manifest=None, lock=None):
    """Pin the library's manifest and the locked crates its translations read.

    These are rind's direct dependencies, whose items it names, and the
    dependencies of theirs whose items admin/prove translates, such as subtle's
    behind curve25519-dalek. The rest of the closure holds crates no translated
    target builds, such as wasm-bindgen behind getrandom; the kernel replay
    key, over the generated translations, covers whatever of it reaches them.
    Release versions and dev-only crates stay out. The texts default to this
    checkout's, and admin/lean-modules passes its base's.
    """
    manifest = tomllib.loads((ROOT / "rind/Cargo.toml").read_text() if manifest is None else manifest)
    tables = [manifest, *manifest.get("target", {}).values()]
    deps = {spec.get("package", name) if isinstance(spec, dict) else name
            for table in tables for kind in ("dependencies", "build-dependencies")
            for name, spec in table.get(kind, {}).items()}
    for table in tables:
        table.pop("dev-dependencies", None)
    manifest["package"].pop("version")
    packages = tomllib.loads((ROOT / "Cargo.lock").read_text() if lock is None else lock)["package"]
    rind = locked([p for p in packages if "source" not in p], "rind")
    # Cargo.lock lists dev-dependencies alongside the rest.
    direct = [p for p in (locked(packages, e) for e in rind.get("dependencies", [])) if p["name"] in deps]
    if {p["name"] for p in direct} != deps:
        raise ValueError("Cargo.lock does not cover rind's dependencies")
    crates = {p["name"].replace("-", "_") for p in direct}
    for ident in sorted(translated_crates() - crates):
        found = {(p["name"], p["version"]): p for d in direct for e in d.get("dependencies", [])
                 if (p := locked(packages, e))["name"].replace("-", "_") == ident}
        if len(found) != 1:
            raise ValueError(f"admin/prove translates {ident}, which {len(found)} locked "
                             "dependencies of rind's dependencies provide")
        direct.extend(found.values())
    fields = ("name", "version", "source", "checksum")
    pinned = {(p["name"], p["version"]): {k: p.get(k) for k in fields} for p in direct}
    return manifest, [pinned[k] for k in sorted(pinned)]


def checksum(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


# Prose that nothing the Lean job runs reads. `lean_proof_files` in admin/prove
# and prove.yml's push paths leave out the same files, which
# admin/proof-docs-test checks. Name each path: admin/prove reads other Markdown,
# such as proofs/elliptic-curve/RIND.md.
PROOF_DOCS = ("proofs/README.md", "proofs/docs/*.md", "proofs/ledger/*.md")


# The files the evidence fingerprint covers, which admin/lean-modules also holds
# a scoped run to.
INPUT_PATHSPECS = (
    "proofs", "admin/lean_*.py", "admin/lean-reviewed", "admin/lean-modules", "admin/lean-translations",
    "admin/olean-audit.lean", "admin/tcb-allowlist", "admin/prove", "admin/lean-copies", "admin/limb32-proof", "admin/prove-bytes", "admin/kernel-replay*",
    "admin/check-bv-lrat*", "admin/ledger", "admin/hol-axioms*", "admin/proof-quotes",
    "admin/import-*", "admin/*vectors.rs", "admin/check-quote.sh", "admin/check-hand-model-quotes", "admin/assembly-wrapper-bindings",
    "admin/wrapper-abi", "admin/drop-glue*", "admin/linked-words", "admin/dalek-closure", "admin/vg-*",
    "admin/translation-cache.sh", "rind/src", "rind/build.rs", "thirdparty/s2n-bignum",
    *(f":(exclude){doc}" for doc in PROOF_DOCS),
)


def input_paths():
    """List the files the evidence fingerprint covers."""
    paths = subprocess.check_output([
        "git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", *INPUT_PATHSPECS,
    ], cwd=ROOT)
    return sorted(paths.decode().split("\0")[:-1])


def input_digest(roots, *, pass_key=False):
    """Fingerprint the translations' sources and the proofs, apart from the replay verdicts.

    The proof shell (flake.nix and flake.lock) stays out, since the replay key
    hashes its derivation alongside the generated translations.
    """
    workspace = tomllib.loads((ROOT / "Cargo.toml").read_text())
    inputs = [sorted(roots), cargo_inputs(), workspace["workspace"]["package"]]
    for name in input_paths():
        # The CI pass hashes the scoped driver separately. Keep strict evidence
        # and the replay's before/after check bound to the entire checkout.
        if pass_key and name in ("admin/prove", "proofs/hol-light/objects.txt"):
            continue
        with (ROOT / name).open("rb") as f:
            inputs.append((name, hashlib.file_digest(f, "sha256").hexdigest()))
    return checksum(inputs)


def read_summary(roots, *, check_inputs=True, path=None):
    """Fail closed on a missing, malformed, or tampered summary in offline reports.

    When `check_inputs` is True, also require the whole-tree `input_digest(roots)`
    to match (used for report refreshes and `--strict-lean`). PR-tier `just ci`
    checks pass `check_inputs=False` so ordinary Rust/proof/script PRs validate
    structure, checksum, root set, and marks without running a full Lean replay.
    """
    path = SUMMARY if path is None else path
    summary = json.loads(path.read_text())
    reasons = summary.get("theorems") if isinstance(summary, dict) else None
    inputs = summary.get("inputs") if isinstance(summary, dict) else None
    if (
        not isinstance(reasons, dict)
        or not isinstance(inputs, str)
        or not re.fullmatch(r"[0-9a-f]{64}", inputs)
        or summary.get("checksum") != checksum([inputs, reasons])
        or reasons.keys() != roots
        or any(r is not None and (not isinstance(r, str) or not r.strip()) for r in reasons.values())
    ):
        raise ValueError(f"{path}: invalid Lean evidence, run admin/prove lean")
    if check_inputs and inputs != input_digest(roots):
        raise ValueError(f"{path}: stale Lean evidence, proof inputs differ from this checkout. Run admin/prove lean")
    return reasons


def summarize(directory, roots):
    """Combine all occurrences of each root without mixing translation environments."""
    modules = set()
    for line in (ROOT / "admin/lean-reviewed").read_text().splitlines():
        if fields := line.partition("#")[0].split():
            modules.update(tuple(fields[0].split(".")) + (leaf,) for leaf in fields[1:])
    axioms = audited_axioms()
    wanted = {tuple(n.split(".")): n for n in roots}
    reasons = {}
    owners = set()
    ungrounded = set()

    def rows(stream):
        for line in stream:
            row = json.loads(line)
            owners.add(tuple(row[0]))
            yield row

    for path in sorted(directory.glob("*.jsonl")):
        with path.open() as stream:
            group = classify_dependencies(rows(stream), modules, axioms, ungrounded)
        for name in wanted.keys() & group.keys():
            root = wanted[name]
            reason = group[name]
            if root not in reasons or (reason and (not reasons[root] or reason < reasons[root])):
                reasons[root] = reason
    if missing := roots - reasons.keys():
        raise ValueError(f"theorems absent from kernel replay: {sorted(missing)}")
    # A stale entry would pre-approve whatever module later takes its name.
    if stale := sorted(".".join(m) for m in modules - owners):
        raise ValueError(f"admin/lean-reviewed names modules no replayed proof reaches: {stale}")
    if unreviewed := sorted(SPECS_AWAITING_GROUNDING.keys() - {".".join(m) for m in modules}):
        raise ValueError(f"admin/lean_foundations.py names unreviewed specs: {unreviewed}")
    declared = {
        module if names is None else f"{module}:{name}"
        for module, (_, names) in SPECS_AWAITING_GROUNDING.items()
        for name in (names or [None])
    }
    if stale := sorted(declared - ungrounded):
        raise ValueError(f"admin/lean_foundations.py names specs the kernel replay never declares: {stale}")
    return reasons


def write_summary(directory, roots, expected, reasons, *, strict_inputs):
    """Leave the verified artifact even when the checked-in copy is current."""
    summary = {"inputs": expected, "theorems": reasons, "checksum": checksum([expected, reasons])}
    body = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    output = Path(directory).parent / SUMMARY.name
    output.write_text(body)
    existing_reasons = None
    if SUMMARY.exists():
        try:
            existing_reasons = read_summary(roots, check_inputs=strict_inputs)
        except (ValueError, OSError):
            existing_reasons = None
    if existing_reasons != reasons or (strict_inputs and SUMMARY.read_text() != body):
        sys.exit(f"{SUMMARY} differs from replay, review and copy {output} into benchmarks/")
    if SUMMARY.read_text() != body:
        print(
            f"lean_dependencies: all {len(reasons)} theorem verdicts match {SUMMARY} "
            f"(inputs digest moved; updated copy written to {output})",
            file=sys.stderr,
        )


if __name__ == "__main__":
    with (ROOT / "benchmarks/verified.toml").open("rb") as inventory:
        roots = theorem_roots(tomllib.load(inventory)["verified"])
    if sys.argv[1:] in (["--inputs"], ["--pass-inputs"]):
        print(input_digest(roots, pass_key=sys.argv[1] == "--pass-inputs"))
        sys.exit()
    if sys.argv[1:] == ["--roots"]:
        print(*sorted(roots), sep="\n")
        sys.exit()
    argv = sys.argv[1:]
    if argv and argv[0] == "--reach":
        if len(argv) < 2:
            sys.exit("--reach requires a dependencies directory")
        directory = Path(argv[1])
        json_output = "--json" in argv[2:]
        all_roots = "--all" in argv[2:]
        invalid = [arg for arg in argv[2:] if arg.startswith("--") and arg not in ("--json", "--all")]
        if invalid:
            sys.exit(f"unknown --reach option(s): {', '.join(invalid)}")
        requested = [arg for arg in argv[2:] if not arg.startswith("--")]
        selected = roots if all_roots or not requested else set(requested)
        unknown = selected - roots
        if unknown:
            sys.exit(f"unknown theorem root(s): {', '.join(sorted(unknown))}")
        reviewed_modules = set()
        for line in (ROOT / "admin/lean-reviewed").read_text().splitlines():
            if fields := line.partition("#")[0].split():
                reviewed_modules.update(tuple(fields[0].split(".")) + (leaf,) for leaf in fields[1:])
        report = reach_dependencies(directory, selected, reviewed_modules, audited_axioms())
        if json_output:
            print(json.dumps(report, indent=2, sort_keys=True))
        else:
            for root in sorted(report):
                print(root)
                for module, finding in sorted(report[root].items()):
                    print(f"  {module}: {finding['declaration']}")
                    print(f"    path: {' -> '.join(finding['path'])}")
        sys.exit()
    strict_inputs = False
    if argv and argv[0] == "--strict-inputs":
        strict_inputs = True
        argv = argv[1:]
    directory, expected = argv
    reasons = summarize(Path(directory), roots)
    if input_digest(roots) != expected:
        sys.exit("Lean proof inputs changed during replay, rerun admin/prove lean")
    # Only a complete run writes this receipt, and only stable inputs can seal it.
    receipt = Path(directory).parent / "receipt"
    if receipt.exists():
        receipt.replace(receipt.with_name("checked"))
    write_summary(directory, roots, expected, reasons, strict_inputs=strict_inputs)
