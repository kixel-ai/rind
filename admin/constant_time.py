"""What checks each operation's constant time on each benchmark host, for
`admin/bench-report`, which shows it beside Rind's proof marks.

benchmarks/constant-time.toml holds the statuses. `load` refuses one whose
evidence TESTING.md or ALGORITHMS.md does not already list, so a status can't
claim a check nobody recorded.
"""

import fnmatch
import pathlib
import re
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
TABLE = "benchmarks/constant-time.toml"

# Each status, by the text its column shows and what that means. The statuses
# describe the assembly, since compiled Rust is tested whatever the assembly has.
STATUSES = {
    "proven": ("proven", "every assembly routine that takes a secret has a constant-time proof on audited, human-written models"),
    "unaudited": ("proven, unaudited", "every assembly routine that takes a secret has a constant-time proof, but some of those proofs rest on unaudited models"),
    "tested": ("tested", "tests or binary analysis check it, and some assembly that takes a secret has no constant-time proof"),
    "exception": ("exception", "the algorithm’s standard requires memory addresses that depend on a secret. On Linux, tests check the rest"),
    "public": ("no secret", "the operation takes no secret"),
    "unchecked": ("unchecked", "no constant-time check covers this code on this operating system and CPU"),
}

RULE = (
    "Constant time means that no branch or memory address depends on a secret. A ✓ says nothing about it. "
    "A proven status covers the assembly. The compiled Rust around it is tested. "
    "Those tests run only on Linux, so macOS shows as unchecked."
)

FIELDS = {"operations", "status", "primitives", "arch", "cpu", "routines", "proofs", "note"}


class Refused(ValueError):
    """An entry the evidence does not support."""


def primitives(text):
    """Each of TESTING.md's primitives' `Constant time` field, by name."""
    section = text.split("\n## Primitives\n", 1)[1].split("\n## ", 1)[0]
    fields = {}
    for entry in section.split("\n### ")[1:]:
        name, _, body = entry.partition("\n")
        found = re.search(r"^- \*\*Constant time\*\*(.*?)(?=^- \*\*|\Z)", body, re.M | re.S)
        if not found:
            raise Refused(f"TESTING.md: {name} has no Constant time field")
        fields[name] = " ".join(found[1].split())
    return fields


def audited(text):
    """The routines ALGORITHMS.md's table names an s2n-bignum constant-time
    theorem for, by architecture. The variable-time samplers' `_SAFE` theorems
    bound only their memory accesses."""
    head, *rows = re.search(r"<!-- admin/prove-bytes inventory -->\n(\|.*?)\n\n", text + "\n\n", re.S)[1].splitlines()
    arches = [cell.strip() for cell in head.strip("|").split("|")][1:]
    found = {arch: set() for arch in arches}
    for row in rows[1:]:
        name, *cells = (cell.strip() for cell in row.strip("|").split("|"))
        for arch, cell in zip(arches, cells):
            if re.search(r"_SAFE`$", cell) and "VARIABLE_TIME" not in cell:
                found[arch].add(name.strip("`"))
    return found


def load(rows, features, root=ROOT, path=None):
    """The table's entries, refusing one that names nothing in `rows` or in
    `features`, each architecture's CPU features, or that its evidence does
    not support."""
    path = path or root / TABLE
    with open(path, "rb") as f:
        entries = tomllib.load(f).get("constant_time", [])
    checks = primitives((root / "TESTING.md").read_text(encoding="utf-8"))
    algorithms = (root / "ALGORITHMS.md").read_text(encoding="utf-8")
    theorems = audited(algorithms)
    for i, e in enumerate(entries, 1):
        def need(ok, why):
            if not ok:
                raise Refused(f"{TABLE}: entry {i}: {why}")

        need(not set(e) - FIELDS, f"unknown keys {sorted(set(e) - FIELDS)}")
        status, arch = e.get("status"), e.get("arch")
        need(status in STATUSES and status != "unchecked", f"unknown status {status}: what no entry covers is unchecked")
        need(e.get("operations") and e.get("primitives"), "needs operations and primitives")
        for pattern in e["operations"]:
            need(any(fnmatch.fnmatchcase(row, pattern) for row in rows), f"{pattern} names no operation")
        need(arch is None or arch in features, f"unknown arch {arch}")
        need(arch or not e.get("cpu"), "CPU features need an arch")
        for feature in e.get("cpu", []):
            need(feature.removeprefix("!") in features[arch], f"unknown {arch} CPU feature {feature}")
        for name in e["primitives"]:
            need(name in checks, f"TESTING.md has no primitive {name}")
            checked = checks[name] and not checks[name].startswith("none")
            if status == "public":
                need(not checks[name], f"TESTING.md lists a constant-time check of {name}, so it takes a secret")
            else:
                need(checked, f"TESTING.md lists no constant-time check of {name}")
        need(status == "unaudited" or not e.get("proofs"), "only an unaudited status cites Lean proofs")
        need(status in ("proven", "unaudited") or not e.get("routines"), "only a proven or unaudited status cites routines")
        need(status != "proven" or e.get("routines"), "a proven status names the routines its audited theorems cover")
        need(status != "unaudited" or e.get("proofs"), "an unaudited status cites its Lean proofs")
        need(arch or status not in ("proven", "unaudited"), "a proof covers one architecture's assembly")
        need((status == "exception") == bool(e.get("note", "").strip()), "an exception, and nothing else, has a note saying why")
        for routine in e.get("routines", []):
            need(routine in theorems[arch], f"ALGORITHMS.md names no {arch} constant-time theorem for {routine}")
        for proof in e.get("proofs", []):
            need((root / proof).is_file(), f"{proof} does not exist")
            need(any(f"]({proof})" in text for text in [*(checks[name] for name in e["primitives"]), algorithms]),
                 f"neither TESTING.md's {', '.join(e['primitives'])} nor ALGORITHMS.md links {proof}")
    return entries


def entry_for(entries, row, arch, os_name, cpuid):
    """The entry covering `row` on a host, or None where nothing checks it.
    Two entries never cover one row, since neither would be the truth."""
    found = [
        e for e in entries
        if e.get("arch", arch) == arch
        and all(cpuid.get(f.removeprefix("!")) == (0 if f.startswith("!") else 1) for f in e.get("cpu", []))
        and any(fnmatch.fnmatchcase(row, pattern) for pattern in e["operations"])
        # The checks run on Linux. What takes no secret, or cannot be constant
        # time, is so everywhere.
        and (os_name == "linux" or e["status"] in ("public", "exception"))
    ]
    if len(found) > 1:
        raise Refused(f"{TABLE}: {len(found)} entries cover {row} on one host")
    return found[0] if found else None


def text(entry):
    """What the column shows for an entry, or for None, which nothing checks."""
    return STATUSES[entry["status"] if entry else "unchecked"][0]


def anchor(name):
    """GitHub's anchor for a TESTING.md heading."""
    return re.sub(r"[^\w\- ]", "", name.lower()).replace(" ", "-")


def site(entries):
    """The statuses, their rule, and each entry's evidence, for the site."""
    return {
        "rule": RULE,
        "statuses": {status: {"text": shown, "meaning": meaning} for status, (shown, meaning) in STATUSES.items()},
        "entries": [
            {
                "status": e["status"],
                "evidence": f"TESTING.md#{anchor(e['primitives'][0])}",
                "primitive": e["primitives"][0],
                **({"note": e["note"]} if "note" in e else {}),
            }
            for e in entries
        ],
    }
