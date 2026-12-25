"""Write `Armv9/` with its marks placed again, from Lean's own type errors.

Usage: mark.py <text dir> <Sail.lean> <Armv9 dir> <work dir>

Lean says which term has type `Int` where a `Nat` is due, or a vector of another written width.
Each gets a mark, until nothing is left to mark. Read what it prints: a mark on a value that may
be negative means that Sail's output is wrong there, as `asl_Int` was. It is safe all the same,
since nothing can then be proven about the result.
"""
import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import prep

text, sail, ours, work = map(Path, sys.argv[1:])
src, out = work / "src", work / "olean"
for d in (src / "Armv9", out / "Armv9"):
    d.mkdir(parents=True, exist_ok=True)
shutil.copy(sail, src / "Sail.lean")
(src / "Armv9/Hooks.lean").write_text(prep.hooks(text, (ours / "Hooks.lean").read_text()))
(src / "Armv9/Defs.lean").write_text(prep.defs(text))
env = dict(os.environ, LEAN_PATH=str(out))


def lean(module):
    path = module.replace(".", "/")
    r = subprocess.run(["lean", "--json", "--tstack=400000", "--root", src, "-o", out / f"{path}.olean", src / f"{path}.lean"],
                       env=env, capture_output=True, text=True)
    messages = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
    return [m for m in messages if m["severity"] == "error"] or ([] if r.returncode == 0 else [r.stderr])


for m in ("Sail", "Armv9.Defs", "Armv9.Hooks"):
    if e := lean(m):
        raise SystemExit((m, e[:3]))

blocks, opens = prep.parse(text)
plain = prep.edited(blocks)
marks = {n: {} for n in plain}


def apply():
    """The marked definitions, and for each a map from marked offsets back to plain ones."""
    texts, back = {}, {}
    for n, text in plain.items():
        res, pos = [], []
        for i, ch in enumerate(text + "\0"):
            for c in marks[n].get(i, ""):
                res.append(c)
                pos.append(i)
            res.append(ch)
            pos.append(i)
        texts[n], back[n] = "".join(res)[:-1], pos
    return texts, back


ATOM = re.compile(r"[\w.!']+|\(.*\)|\[.*\]", re.S)


def kind(message):
    if m := re.match(r"failed to synthesize instance of type class\s+H(?:Add|Sub|And|Or|Xor) \(?BitVec\b", message):
        return ".width!"  # on the right operand, where the message ends
    if re.match(r"failed to synthesize instance of type class\s+GetElem\? .* Int ", message):
        return ".nat!"  # on the index, where the message ends
    m = re.search(r"has type\s+(.*?)\nbut is expected to have type\s+(.*?)(?:\nin the application|\Z)", message, re.S)
    has, due = m.groups() if m else ("", "")
    if (has, due) in (("Int", "Nat"), ("SailM Int", "SailM Nat")):
        return ".nat!"
    if re.match(r"BitVec\b|SailM\s+\(BitVec\b", has) and re.match(r"BitVec\b|SailM\s+\(BitVec\b", due):
        return ".width!"
    return None


def step(module, text_of, back):
    text = (src / f"Armv9/{module}.lean").read_text()
    lines = [0]
    for l in text.splitlines(keepends=True):
        lines.append(lines[-1] + len(l))
    starts = sorted((text.index(t), n) for n, t in text_of.items() if t in text)
    added, left = 0, []
    for e in lean(f"Armv9.{module}"):
        try:
            mark = kind(e["data"])
        except (AttributeError, TypeError, KeyError):
            mark = None
        if mark is None:
            left.append(e)
            continue
        at = lambda p: lines[p["line"] - 1] + p["column"]
        a, b = at(e["pos"]), at(e["endPos"])
        start, n = max(s for s in starts if s[0] <= a)
        if "GetElem?" in e["data"]:
            a = next(i for i in range(b - 1, a, -1) if text[i] == " " and text.count("(", i, b) == text.count(")", i, b)) + 1
        elif e["data"].startswith("failed"):
            a = max(text.rfind(op, a, b) + len(op) for op in (" + ", " - ", " &&& ", " ||| ", " ^^^ "))
        if m := re.fullmatch(r"\(\( (.*) \) : SailM .*\)", text[a:b], re.S):
            a, b = a + m.start(1), a + m.end(1)
        term = text[a:b]
        depth, closed = 0, True
        for i, ch in enumerate(term):
            depth += (ch in "([") - (ch in ")]")
            closed &= depth > 0 or i == len(term) - 1 or not term.startswith(("(", "["))
        if not (ATOM.fullmatch(term) and closed):
            mark = " |>" + mark
        i = back[n][b - start]
        if i in marks[n]:
            left.append(e)
        else:
            marks[n][i] = mark
            added += 1
    return added, left


groups = [["Base"], [f"Exec{i}" for i in range(8)], ["Decode"]]
for group in groups:
    for turn in range(12):
        texts, back = apply()
        for m, text in prep.modules(texts, opens).items():
            (src / f"Armv9/{m}.lean").write_text(text)
        with ThreadPoolExecutor(4) as pool:
            done = list(pool.map(lambda m: step(m, texts, back), group))
        added = sum(a for a, _ in done)
        print(group[0], turn, "marked", added, "other errors", sum(len(l) for _, l in done), file=sys.stderr)
        if added == 0:
            break
    left = [e for _, l in done for e in l]
    if left:
        for e in left[:8]:
            print(json.dumps(e)[:900] if isinstance(e, dict) else e, file=sys.stderr)
        raise SystemExit("some errors are not about marks")
for p in (src / "Armv9").iterdir():
    shutil.copy(p, ours)
