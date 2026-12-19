"""Read the reviewed Lean names shared by the ledger and nanoda."""

import json
import re

from lean_source import ID_REST

STANDARD = {("propext",), ("Classical", "choice"), ("Quot", "sound")}
BV_SUFFIX = re.compile(rf"ax_[{ID_REST}]*")


def bv_markers(name):
    """Count certificate markers without splitting dotted string components."""
    return sum(
        name[i - 2 : i] == ("_native", "bv_decide") and BV_SUFFIX.fullmatch(str(name[i])) is not None
        for i in range(3, len(name))
    )


def load_allowed(path):
    """Require sorted, compact JSON component arrays, preserving numeric components."""
    allowed = STANDARD.copy()
    previous = ""
    with path.open(encoding="utf-8") as lines:
        for number, line in enumerate(lines, 1):
            where = f"{path}:{number}"
            try:
                parts = json.loads(line)
            except ValueError as e:
                raise SystemExit(f"{where}: invalid JSON: {e}")
            if not isinstance(parts, list) or not parts or not all(
                (isinstance(p, str) and p) or (type(p) is int and p >= 0) for p in parts
            ):
                raise SystemExit(f"{where}: expected a nonempty array of Lean name components")
            name = tuple(parts)
            if name in STANDARD or name == ("sorryAx",) or bv_markers(name):
                raise SystemExit(f"{where}: reserved axiom {parts}")
            key = json.dumps(parts, ensure_ascii=False, separators=(",", ":"))
            if line.rstrip("\n") != key:
                raise SystemExit(f"{where}: expected compact JSON {key}")
            if key <= previous:
                raise SystemExit(f"{where}: duplicate or out-of-order axiom {key}")
            previous = key
            allowed.add(name)
    return allowed
