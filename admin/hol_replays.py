"""The upstream HOL Light proofs the benchmark report's ✓ marks rest on, and the
committed evidence that `admin/prove hol-light` ran them.

Usage: admin/hol_replays.py program <dir> <arch>
       admin/hol_replays.py check <dir> <arch> <unit>...
       admin/hol_replays.py record <dir> <evidence.json>...

`admin/hol-axioms` restates upstream's theorems as Lean axioms after loading
their proof files with `prove` admitting every goal, so it reads statements
and proves none. For each of those axioms a ✓ in `benchmarks/verified/`
reaches, `admin/prove hol-light` runs upstream's proof itself. `program` writes
one HOL Light program per proof file, `<dir>/<arch>/upstream_<proof>.ml`, with
the evidence its pass gives beside it, and prints their names. `check`, given
the run's directory and the ones that passed, translates the theorems they
proved to Lean and fails unless each is the committed axiom. `record`, given
the evidence of every one that has passed on this checkout, this run or
before, fails unless `benchmarks/hol-replays.json` holds it, and writes a copy
that does to `<dir>`.

That file holds, for each axiom, its proof file and theorems and two digests:
- `inputs`: the commit rind's s2n-bignum fork is based on, each of rind's changes
  to it, and flake.nix's HOL Light. The first two fix every file the proof loads
  and the source of every object it asserts the bytes of, since the proofs run on
  the tree `admin/upstream s2n-bignum-fork` makes of them.
  The rest of the dev shell is in `admin/prove`'s key for the run alone, so a
  new compiler reruns the proofs on main without making every record stale.
- `statement`: the committed Lean axiom, without its comment.

`admin/bench-report` calls `refusals`, which needs neither HOL Light nor Lean:
it refuses a ✓ reaching an axiom whose record is missing or no longer matches
the checkout. Kernel replay records the generated HOL axioms each pinned
theorem reaches in the checked Lean summary.
"""

import functools
import hashlib
import importlib.machinery
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verified import load as load_verified_inventory

from lean_dependencies import read_summary, theorem_roots
from s2n_fork import changed_files

ROOT = Path(__file__).resolve().parents[1]
# rind's changes to s2n-bignum, and the tree they make of it, which only
# `program` and `check` read.
FORK = ROOT / "thirdparty/s2n-bignum"
TREE = ROOT / ".tmp/upstream/s2n-bignum-fork"
RECORDS = ROOT / "benchmarks/hol-replays.json"


class Mismatch(Exception):
    pass


@functools.cache
def generator():
    """`admin/hol-axioms`, which has no .py name to import it by."""
    loader = importlib.machinery.SourceFileLoader("hol_axioms", str(ROOT / "admin/hol-axioms"))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader("hol_axioms", loader))
    sys.modules["hol_axioms"] = module
    loader.exec_module(module)
    return module


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def full_theorems(entries):
    """Each Lean theorem a rind ✓ rests on, with the first entry naming it."""
    found = {}
    for i, entry in enumerate(entries, 1):
        if entry["library"] == "rind" and entry.get("status", "full") == "full":
            for theorem in entry["theorems"]:
                found.setdefault(theorem, i)
    return found


def reached(theorem, evidence):
    """Only a replayed theorem can say it depends on no HOL axiom."""
    if theorem not in evidence:
        raise Mismatch(f"{theorem} has no kernel replay verdict")
    names = set(evidence[theorem].get("hol_axioms", []))
    if unknown := names - generated_axioms().keys():
        raise Mismatch(f"{theorem} reaches unknown HOL Light axioms: {sorted(unknown)}")
    return names


@functools.cache
def generated_axioms():
    """Each axiom `admin/hol-axioms` generates, by its full Lean name."""
    hol = generator()
    return {f"rind.{hol.entry_arch(e)}.{e['name']}": e for e in hol.manifest()["axiom"]}


def fork_files():
    """The base of rind's s2n-bignum fork, and each of rind's changes to it with
    its digest. `RIND.md`'s prose is no input, but the base and list in it are."""
    changed, base = changed_files((FORK / "RIND.md").read_text(encoding="utf-8"))
    files = []
    for file in sorted(changed):
        path = FORK / file
        if not path.is_file():
            path = FORK / f"{file}.patch"
        files.append((path.relative_to(FORK).as_posix(), sha256(path.read_bytes())))
    there = {path.relative_to(FORK).as_posix() for path in FORK.rglob("*") if not path.is_dir()} - {"RIND.md"}
    if unlisted := there - {file for file, _ in files}:
        raise Mismatch(f"{FORK.relative_to(ROOT)}/RIND.md does not list {sorted(unlisted)}")
    return [base, *files]


@functools.cache
def hol_light():
    """flake.nix's definition of the HOL Light the proofs run in."""
    found = re.findall(r"^ +hol-light-pkg = .*?^ +\}\);$", (ROOT / "flake.nix").read_text(encoding="utf-8"), re.M | re.S)
    if len(found) != 1:
        raise Mismatch("flake.nix has no single hol-light-pkg")
    return found[0]


def axiom_text(text, name):
    """The axiom `name` in a generated file's text, without its comment."""
    blocks = [re.sub(r"/--.*?-/\n", "", block, flags=re.S) for block in text.split("\n\n")]
    found = [block.strip() for block in blocks if re.search(rf"^axiom {re.escape(name)} ", block, re.M)]
    if len(found) != 1:
        raise Mismatch(f"the generated file declares axiom {name} {len(found)} times")
    return found[0]


def generated_file(entry):
    hol = generator()
    return f"{hol.ARCH[hol.entry_arch(entry)][0]}/Generated/{entry.get('module', 'S2nBignum')}.lean"


def record(entry):
    """What the committed evidence must say of a generated axiom."""
    inputs = [hol_light(), *fork_files()]
    committed = (ROOT / "proofs/Rind" / generated_file(entry)).read_text(encoding="utf-8")
    return {
        "proof": entry["file"],
        "theorems": [entry[k] for k in ("theorem", "core") if k in entry],
        "inputs": sha256(json.dumps(inputs).encode()),
        "statement": sha256(axiom_text(committed, entry["name"]).encode()),
    }


def refusals(entries, evidence, records=None):
    """Why each ✓ among `benchmarks/verified/`'s entries that rests on an unreplayed
    HOL Light axiom is refused. Rind's own HOL Light theorems never have a
    record: their specs are unaudited, so none can carry a ✓."""
    if records is None:
        records = json.loads(RECORDS.read_text(encoding="utf-8"))
    out, needed = [], set()
    for theorem, i in full_theorems(entries).items():
        try:
            names = reached(theorem, evidence)
        except Mismatch as e:
            out.append(f"entry {i}: {e}")
            continue
        for name in sorted(names - needed):
            needed.add(name)
            entry = generated_axioms()[name]
            why = None
            if name not in records:
                why = "has no record of its HOL Light proof running here"
            else:
                try:
                    expected = record(entry)
                except (Mismatch, OSError) as e:
                    why = f"cannot be checked: {e}"
                else:
                    wrong = [k for k in expected.keys() | records[name].keys() if records[name].get(k) != expected.get(k)]
                    if wrong:
                        why = f"has a stale replay record (its {', '.join(sorted(wrong))} changed)"
            if why:
                arch, unit = name.split(".")[1], unit_name(entry["file"])
                out.append(f"entry {i}: {theorem} reaches {name}, which {why}. Run `sh/subshell.sh hol-light -- "
                           f"admin/prove hol-light {arch} {unit}`, or mark the entry assumed with a note")
    # A leftover would vouch for a proof nothing reruns.
    out += [f"{RECORDS.relative_to(ROOT)}: no ✓ reaches {name}, so delete its record" for name in sorted(records.keys() - needed)]
    return out


def unit_name(proof):
    return f"upstream_{Path(proof).stem}"


def units(arch):
    """The upstream proofs under a ✓ on `arch`, each with its axioms' names and
    manifest entries."""
    entries = load_verified_inventory(ROOT / "benchmarks/verified")
    evidence = read_summary(theorem_roots(entries), check_inputs=False)
    found = {}
    for name in sorted({n for t in full_theorems(entries) for n in reached(t, evidence)}):
        entry = generated_axioms()[name]
        if name.split(".")[1] == arch and not entry.get("rind"):
            found.setdefault(unit_name(entry["file"]), {})[name] = entry
    return found


def program(dir, arch):
    """Write each replay: the target's base, which its proofs share, the
    statement printer, before the proof can shadow what it calls, then upstream's
    proof with nothing stubbed, and the prints `admin/hol-axioms` translates."""
    hol = generator()
    for unit, axioms in units(arch).items():
        proof, = {e["file"] for e in axioms.values()}
        if not (TREE / proof).is_file():
            raise Mismatch(f"{proof} is not in rind's s2n-bignum fork, the only proofs admin/prove hol-light replays")
        lines = [f'needs "{proof.split("/")[0]}/proofs/base.ml";;', 'needs "hol-axioms.ml";;']
        if arch == "x86_64":
            lines.append('needs "hol-axioms-x86.ml";;')
        lines += [f'rind_axiom_arch := "{arch}";;', f'loadt "{proof}";;']
        lines += hol.statement_lines(arch, proof, axioms.values()) + hol.definition_lines(hol.manifest(), arch)
        path = Path(dir, arch, f"{unit}.ml")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(lines) + "\n")
        path.with_suffix(".json").write_text(dump({name: record(entry) for name, entry in axioms.items()}))
        print(unit)


def dump(records):
    return json.dumps(records, indent=2, sort_keys=True) + "\n"


def check(dir, arch, passed):
    """Compare what each proof that passed proved with the committed axioms."""
    hol = generator()
    for unit in passed:
        axioms = units(arch)[unit]
        proof, = {e["file"] for e in axioms.values()}
        # `inline_load.ml` heads each file it loads with a comment of its path.
        # Every s2n-bignum file it loaded must be the fork's, whatever form the
        # load took, since the digest covers no other tree.
        inlined = Path(dir, f"{arch}-units", f"{unit}.ml").read_text(encoding="utf-8", errors="surrogateescape")
        trees = [tree.resolve() for tree in (TREE, ROOT, Path(os.environ.get("HOLLIGHT_DIR", ROOT)))]
        # Resolved, as the trees are, since the load path names a symlink.
        loaded = [Path(mark).resolve() for mark in re.findall(r"^\(\* (/\S+) \*\)$", inlined, re.M)]
        if trees[0] / proof not in loaded:
            raise Mismatch(f"{unit} did not load {proof}")
        if missed := [str(path) for path in loaded if not any(path.is_relative_to(tree) for tree in trees)]:
            raise Mismatch(f"{unit} loaded {', '.join(sorted(missed))}, which its input digest misses")
        statements = hol.statements(Path(dir, f"{arch}-run", unit, "statements.json"))
        translated = hol.generate(statements, hol.manifest() | {"axiom": list(axioms.values())})
        for name, entry in axioms.items():
            file = generated_file(entry)
            if axiom_text(translated[file], entry["name"]) != axiom_text((ROOT / "proofs/Rind" / file).read_text(encoding="utf-8"), entry["name"]):
                raise Mismatch(f"{proof} proves another statement than proofs/Rind/{file}'s axiom {entry['name']}")


def record_all(dir, evidence):
    """Require the committed records to hold `evidence`, whether each proof
    passed in this run or its cached verdict says it did."""
    text = RECORDS.read_text(encoding="utf-8")
    records = json.loads(text)
    for path in evidence:
        records |= json.loads(Path(path).read_text(encoding="utf-8"))
    if (new := dump(records)) != text:
        output = Path(dir, RECORDS.name)
        output.write_text(new, encoding="utf-8")
        raise Mismatch(f"the proofs passed, but {RECORDS.relative_to(ROOT)} does not say so; copy {output} over it")


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    try:
        match sys.argv[1:]:
            case ["program", dir, arch]:
                program(dir, arch)
            case ["check", dir, arch, *passed]:
                check(dir, arch, passed)
            case ["record", dir, *evidence]:
                record_all(dir, evidence)
            case _:
                sys.exit(__doc__.split("\n\n")[1])
    except (Mismatch, generator().Untranslatable) as e:
        sys.exit(f"admin/hol_replays.py: {e}")
