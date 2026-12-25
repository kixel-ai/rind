"""Check that `Armv9/` is Sail's own text, apart from the edits below, or write it from that text.

Usage: prep.py --check <text dir> <Armv9 dir>
       prep.py <text dir> <Armv9 dir>     with the marks the modules have now

1. `EDITS` and `DEFS` below.
2. The marks `Sail.lean` asks for where Sail's text converts an `Int` to a `Nat` or changes how a
   width is written, placed by `mark.py`. Deleting them gives the text back.
3. The functions are split over modules, in their own order, so they build in parallel.
4. The headings of the external functions are the fields of the two classes in `Hooks.lean`, the
   rest of which is ours.
"""
import re
import sys
from pathlib import Path

MARK = re.compile(r"(?: \|>)?\.(?:nat|width)!")
# (function, its text, ours, why)
EDITS = [
    ("asl_Int", "let result ← do", "let result : Int ← do", "Sail's printer leaves out the type (its issue 1803)"),
    ("Reduce__1", "\n(Sail.BitVec.length input)).toNat", """
(Sail.BitVec.length input))
decreasing_by all_goals
  have same (i : Int) (h : 0 ≤ i) : (i.nat! : Int) = i := by cases i with | ofNat => rfl | negSucc => omega
  simp only [Sail.BitVec.length] at *; simp_all
  simp only [show ∀ x y : Int, Int.ediv x y = x / y from fun _ _ => rfl] at *
  have := same (k_N - 1); have := same (k_N / 2); have := same (k_N / 2 - 1); omega""",
     "a length is a `Nat` already; and the proof that Sail's measure goes down"),
    ("CreateAccDescGPR", "Bool)\n        then (pure EL0)\n        else", "Bool) then (pure EL0) else", "Lean reads this `if` only on one line"),
]
DEFS = ("""abbrev SailM := PreSailM RegisterType trivialChoiceSource exception
abbrev SailME := PreSailME RegisterType trivialChoiceSource exception""", """abbrev SailM [Outside] := PreSailM RegisterType anyChoices exception
abbrev SailME [Outside] := PreSailME RegisterType anyChoices exception""", "undefined values are any values")
NOTICE = """-- SPDX-License-Identifier: BSD-3-Clause-Clear
-- Copyright (c) 2023 Arm Limited (or its affiliates), Thomas Bauereiss,
-- Brian Campbell, Alasdair Armstrong, Alastair Reid, Peter Sewell
-- See admin/sail/LICENSE. Written by proofs/sail-trial/trial: do not edit.
"""
OPTIONS = """
set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
"""
START, END = "variable [Hooks]\n\n", "\n\nend Armv9.Functions\n"


def head(*imports):
    return NOTICE + "module\n" + "".join(f"public import {i}\n" for i in imports) + "@[expose] public section\n" + OPTIONS


def name(block):
    return re.search(r"(?m)^(?:def|abbrev) (\w+)", block)[1]


def split(text):
    return {name(b): b for b in re.split(r"\n\n(?=/--|def |abbrev )", text)}


def read(text, part):
    """One of `extract.py`'s files, without its notice."""
    return (text / f"{part}.lean.txt").read_text().split("do not edit.\n\n", 1)[1].rstrip("\n")


def parse(text):
    """Sail's functions in order, and the names its modules open."""
    opens, body = read(text, "Armv9").split("\n\n", 1)
    return split(body), opens


def replaced(text, old, new):
    if text.count(old) != 1:
        raise SystemExit(f"{old!r}: {text.count(old)} places")
    return text.replace(old, new)


def written(ours):
    """The functions of `Armv9/`, with the edits undone and the marks deleted, and the marks of each."""
    files = [p.read_text() for p in sorted(ours.glob("*.lean"))]
    blocks = split("\n\n".join(t.split(START)[1].removesuffix(END) for t in files if START in t))
    for n, old, new, _ in EDITS:
        blocks[n] = replaced(blocks[n], new, old)
    marks = {n: [(m.start(), m[0]) for m in MARK.finditer(b)] for n, b in blocks.items()}
    return {n: MARK.sub("", b) for n, b in blocks.items()}, marks


def edited(blocks, marks={}):
    """Sail's functions with marks, each a place in the marked text and the mark, and the edits."""
    blocks = dict(blocks)
    for n, places in marks.items():
        for at, mark in places if n in blocks else []:
            blocks[n] = blocks[n][:at] + mark + blocks[n][at:]
    for n, old, new, _ in EDITS:
        blocks[n] = replaced(blocks[n], old, new)
    return blocks


def defs(text):
    return head("Sail") + "\nnamespace Armv9\n\n" + replaced(read(text, "Defs"), DEFS[0], DEFS[1]) + "\n\nend Armv9\n"


def hooks(text, ours):
    """`Hooks.lean`, with Sail's headings as the fields of its two classes."""
    for part in ("Uncalled", "Hooks"):
        fields = [l.removeprefix("def ") for l in read(text, part).split("\n")]
        now = "".join(f"  {f}\n" for f in fields) + f"\nexport {part} ({' '.join(f.split()[0] for f in fields)})\n"
        ours, n = re.subn(rf"(?s)(\nclass {part} extends \w+ where\n).*?\nexport {part} \([^)]*\)\n", lambda m: m[1] + now, ours)
        if n != 1:
            raise SystemExit(f"Hooks.lean has {n} classes {part}")
    return ours


def modules(blocks, opens, parts=8):
    """Helpers in Base, each executor with its decoders in Exec0.., the dispatch in Decode."""
    names = list(blocks)
    instr = [n for n in names if n.startswith(("execute_", "decode_"))]
    tail = [n for n in names if n.startswith("__Decode")]
    owner = {n: re.findall(r"\((execute_\w+) ", blocks[n])[0] if n.startswith("decode_") else n for n in instr}
    size, load, place = {}, [0] * parts, {}
    for n in instr:
        size[owner[n]] = size.get(owner[n], 0) + len(blocks[n])
    for o in sorted(size, key=lambda o: (-size[o], o)):
        p = load.index(min(load))
        place[o], load[p] = p, load[p] + size[o]
    module = lambda imports, ns: (head(*imports) + f"\nnamespace Armv9.Functions\n\n{opens}\n\n" + START
                                  + "\n\n".join(blocks[n] for n in ns) + END)
    out = {"Base": module(["Armv9.Hooks"], [n for n in names if n not in instr and n not in tail])}
    for p in range(parts):
        out[f"Exec{p}"] = module(["Armv9.Base"], [n for n in instr if place[owner[n]] == p])
    out["Decode"] = module([f"Armv9.Exec{p}" for p in range(parts)], tail)
    return out


def texts(text, ours, marks):
    """Every module of `Armv9/`, by name."""
    blocks, opens = parse(text)
    return {"Defs": defs(text), "Hooks": hooks(text, (ours / "Hooks.lean").read_text()), **modules(edited(blocks, marks), opens)}


def main():
    text, ours = map(Path, sys.argv[-2:])
    (plain, marks), blocks = written(ours), parse(text)[0]
    if sys.argv[1] != "--check":
        for m, t in texts(text, ours, marks).items():
            (ours / f"{m}.lean").write_text(t)
        return
    if odd := sorted(n for n in {*plain, *blocks} if plain.get(n) != blocks.get(n)):
        raise SystemExit(f"not Sail's text: {', '.join(odd)}")
    want = texts(text, ours, marks)
    if odd := sorted({p.stem for p in ours.iterdir()} ^ set(want) | {m for m, t in want.items() if (ours / f"{m}.lean").read_text() != t}):
        raise SystemExit(f"not as prep.py writes it: {', '.join(odd)}")
    print(f"{len(blocks)} functions are Sail's own text, apart from {sum(map(len, marks.values()))} marks in "
          f"{sum(map(bool, marks.values()))} of them and these edits:")
    for n, old, new, why in [*EDITS, ("SailM, SailME", *DEFS)]:
        print(f"{n}: {old.strip()!r} -> {new.strip().splitlines()[0]!r}: {why}")


if __name__ == "__main__":
    main()
