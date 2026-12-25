#!/usr/bin/env -S python3 -I
"""Take what our forms reach out of the Lean text Sail prints for Arm's whole, unedited model.

    extract.py <Sail's output dir> <ArmPilot Decode.lean> <out dir>

Every line it writes is Sail's own. It only drops whole things:

1. Functions that `__DecodeA64` and `ASKED` do not reach. The search stops at the functions in `HOOKS` and
   `UNCALLED`, of which only the headings are kept.
2. Clauses of the decode tables, which hold 2,812. A table takes the first clause that fits, so
   this keeps, for each form of the slice, every clause that shares a word with it, up to the
   first that holds all its words. See `cut`.
3. Types that nothing left mentions, and registers that nothing left reads or writes.
"""
import re
import sys
from pathlib import Path

ROOT = "__DecodeA64"
# Also kept: what `Trial/Relation.lean` asks Arm's text itself.
ASKED = ["AArch64_IsFPEnabled"]
# What `Trial/Relation.lean` says about each: its assumptions, `El0`.
HOOKS = """Mem_read Mem_set Mem_read__1 Mem_set__1 NewAccDesc BRBEBranch SPEBranch""".split()
# No word the slice accepts calls these: `Trial/EndToEnd.lean` proves its theorems whatever they do.
UNCALLED = """Prefetch ConstrainUnpredictable LoadCheckGCSRecord SetCurrentGCSPointer GetCurrentGCSPointer
AddGCSRecord AuthIA AuthIB FPMinNum FPCR_read FPMaxNum FPMin__1 FPMax__1 FPAdd Hint_Yield Hint_DGH Hint_WFE Hint_WFI
SendEvent SendEventLocal FailTransaction SynchronizeErrors AArch64_ESBOperation AArch64_vESBOperation
TakeUnmaskedSErrorInterrupts ProfilingSynchronizationBarrier TraceSynchronizationBarrier GCSSynchronizationBarrier
AArch64_ChkFeat ConsumptionOfSpeculativeDataBarrier Hint_CLRBHB SetBTypeNext HaveDGHExt HaveRASExt HaveSelfHostedTrace
HaveFeatCLRBHB SetBTypeCompatible BTypeCompatible_BTI AArch64_AdvSIMDFPAccessTrap SVEAccessTrap SMEAccessTrap
AArch64_SPAlignmentFault CheckSMEEnabled CheckStreamingSVEEnabled IsSMEEnabled""".split()
NOTICE = """-- SPDX-License-Identifier: BSD-3-Clause-Clear
-- Copyright (c) 2023 Arm Limited (or its affiliates), Thomas Bauereiss,
-- Brian Campbell, Alasdair Armstrong, Alastair Reid, Peter Sewell
-- See admin/sail/LICENSE. Written by proofs/sail-trial/scripts/extract.py: do not edit.

"""


def fail(*why):
    raise SystemExit(f"extract.py: {' '.join(map(str, why))}")


def words(text):
    return re.findall(r"\w+", re.sub(r'"[^"\n]*"', "", text))


# --- The decode tables: `if guard then clause else if ...`, each level four columns further in. ---

def table(text):
    """A table's heading, its clauses as (guard, lines), and its last `else`."""
    head, body = re.fullmatch(r"((?:/--.*?-/\n)?def [^\n]*)\n(.*)", text, re.S).groups()
    lines, clauses, i, at = body.split("\n"), [], 0, 2
    while lines[i].startswith(" " * at + "if "):
        end = next(j for j in range(i + 1, len(lines)) if lines[j].startswith(" " * at + "else"))
        clauses.append((lines[i][at + 3:], [l[at:] for l in lines[i + 1:end]]))
        i = end
        if lines[end] == " " * at + "else":
            i, at = end + 2, at + 4
    last = lines[i].strip().removeprefix("else ")
    return head, clauses, last[:len(last) - max(len(clauses) - 1, 0)]


def build(head, clauses, last):
    out, at = [head], 2
    for i, (guard, body) in enumerate(clauses):
        if i:
            out += [" " * at + "else", " " * at + "  (do"]
            at += 4
        out += [" " * at + "if " + guard] + [" " * at + l for l in body]
    end = "else " + last + ")" * (len(clauses) - 1) if clauses else last
    return "\n".join(out + [" " * at + end])


EQUAL = re.compile(r"(?:\(Sail\.BitVec\.extractLsb \w+ (\d+) (\d+)\)|__opcode) == \((\w+)#(\d+) : \(BitVec \d+\)\)")


def conditions(text):
    """What `&&` joins in a guard, each condition without its outer brackets and `: Bool`."""
    text = text.strip().removesuffix(" : Bool")
    parts, depth, last, pair = [], 0, 0, text.startswith("(")
    for i, c in enumerate(text):
        depth += (c == "(") - (c == ")")
        if depth == 0:
            pair = pair and i == len(text) - 1  # the first bracket closes at the end
            if text.startswith("&&", i):
                parts.append(text[last:i])
                last = i + 2
    if pair:
        return conditions(text[1:-1])
    return [c for p in [*parts, text[last:]] for c in conditions(p)] if parts else [text]


def bits(guard):
    """The bits a guard asks for, as a mask and a value. Its other conditions only narrow it. Without
    them `share` keeps more clauses, and where `holds` is too kind the proofs fail: `Decodes.clause`."""
    mask = value = 0
    for c in conditions(guard):
        if m := EQUAL.fullmatch(c):
            hi, lo, literal, width = int(m[1] or 31), int(m[2] or 0), int(m[3], 0), int(m[4])
            if hi - lo + 1 != width:
                fail("unexpected guard:", guard)
            mask, value = mask | (1 << width) - 1 << lo, value | literal << lo
        elif EQUAL.search(c):
            fail("a guard that does not plainly ask for its bits:", c)
    if not mask:
        fail("a guard that fixes no bits:", guard)
    return mask, value


def share(a, b):
    return (a[1] ^ b[1]) & a[0] & b[0] == 0


def holds(a, b):
    """Every word of `b` is one of `a`."""
    return share(a, b) and a[0] & ~b[0] == 0


def accepted(decode):
    """The words of each form the slice accepts, from its own `dispatch`."""
    found = re.findall(r"if w &&& (0x\w+) = (0x\w+)( ∧ w &&& 0x780000 ≠ 0)? then\s+some \(\.(\w+)", decode)
    if len(found) != decode.count("some (."):
        fail("a clause of `dispatch` was not understood")
    return [(form, (int(mask, 0) | (0x780000 if shift else 0), int(value, 0) | h << 19))
            for mask, value, shift, form in found for h in (range(1, 16) if shift else [0])]


def cut(blocks, forms):
    """Drop the clauses no accepted word gets to.

    Take a word a kept table gives to one of its clauses. The whole table gives it to the same
    clause: a dropped clause before that one shares no word with the form, or it would be kept.
    `holds` marks where a form's search ends, so no kept clause may come later and share a word.
    """
    top = re.findall(r"if (.*)\n +then \((\w+) ", blocks[ROOT]) + re.findall(r"()else \((\w+) pc opcode\)", blocks[ROOT])
    own, total, kept = {}, 0, 0
    for form, w in forms:
        guard, name = next((g, n) for g, n in top if not g or share(bits(g), w))
        if guard and not holds(bits(guard), w):
            fail(form, "is split between tables")
        own.setdefault(name, []).append((form, w))
    for name in {n for _, n in top}:
        head, clauses, last = table(blocks[name])
        if build(head, clauses, last) != blocks[name]:
            fail(name, "is not put together again as Sail prints it")
        fixed, keep, ends = [bits(g) for g, _ in clauses], set(), []
        for form, w in own.get(name, []):
            end = next((i for i, b in enumerate(fixed) if holds(b, w)), None)
            if end is None:
                fail("no clause holds", form)
            keep |= {i for i in range(end + 1) if share(fixed[i], w)}
            ends.append((form, w, end))
        for form, w, end in ends:
            if any(i > end and share(fixed[i], w) for i in keep):
                fail("a kept clause after the one that holds", form)
        blocks[name] = build(head, [c for i, c in enumerate(clauses) if i in keep], last)
        total, kept = total + len(clauses), kept + len(keep)
    return f"{kept} of {total} decode clauses"


# --- Functions and types. ---

def functions(text):
    """The modules Sail opens, and its functions by name."""
    opens, body = re.match(r".*?\nnamespace Functions\n((?:\nopen \w+)+)\n+(.*?)\n+end Armv9\.Functions", text, re.S).groups()
    blocks = re.split(r"\n\n+(?=/--|def |abbrev |noncomputable |partial )", body)
    named = {re.search(r"(?m)^(?:noncomputable |partial )?(?:def|abbrev) (\S+)", b)[1]: b for b in blocks}
    if len(named) != len(blocks):
        fail("two functions of one name")
    return opens.split()[1::2], named


def types(text):
    """The types before `Register` by name, the type of each constructor, and the registers."""
    body = re.search(r"\nnamespace Armv9\n+(.*?)\n+inductive Register : Type where\n(.*?)\n  deriving", text, re.S)
    named = {re.search(r"(?m)^(?:inductive|structure|abbrev) (\w+)", b)[1]: b for b in re.split(r"\n\n+", body[1])}
    member = {c: n for n, b in named.items() if re.search(r"(?m)^inductive ", b) for c in re.findall(r"\| (\w+)", b)}
    kinds = re.search(r"\nabbrev RegisterType : Register → Type\n(.*?)\n\n", text, re.S)[1].split("\n")
    registers = {l.split()[1]: (l, k) for l, k in zip(body[2].split("\n"), kinds, strict=True)}
    return named, member, registers


def main():
    source, decode, out = map(Path, sys.argv[1:])
    whole, defs = (source / "Armv9.lean").read_text(), (source / "Armv9/Defs.lean").read_text()
    opens, blocks = functions(whole)
    count = cut(blocks, accepted(decode.read_text()))

    reached, todo = set(), [ROOT, *ASKED]
    while todo:
        n = todo.pop()
        if n in blocks and n not in reached:
            reached.add(n)
            todo += words(blocks[n]) if n not in HOOKS + UNCALLED else []
    if idle := {*HOOKS, *UNCALLED} - reached:
        fail("nothing calls", *sorted(idle))
    heading = {n: re.search(r"(?m)^def .*(?= :=)", blocks[n])[0] for n in HOOKS + UNCALLED}
    kept = {n: b for n, b in blocks.items() if n in reached - heading.keys()}

    named, member, registers = types(defs)
    text = "\n".join([*kept.values(), *heading.values()])
    used = set(re.findall(r"\b(?:read|write)Reg (\w+)", text))
    want, todo = set(), words(text) + words("\n".join(registers[r][1] for r in used)) + ["exception"]
    while todo:
        n = todo.pop()
        n = member.get(n, n)
        if n in named and n not in want:
            want.add(n)
            todo += words(named[n])

    lines = [r for n, r in registers.items() if n in used]
    parts = {
        "Armv9": ["\n".join(f"open {o}" for o in opens if o in want | {"Register"}), *kept.values()],
        "Defs": [b for n, b in named.items() if n in want]
                + ["inductive Register : Type where\n" + "\n".join(l for l, _ in lines)
                   + "\n  deriving DecidableEq, Hashable, Repr\nopen Register",
                   "abbrev RegisterType : Register → Type\n" + "\n".join(k for _, k in lines),
                   "\n".join(re.findall(r"(?m)^abbrev SailME? := .*", defs))],
        "Hooks": ["\n".join(heading[n] for n in HOOKS)], "Uncalled": ["\n".join(heading[n] for n in UNCALLED)]}
    for n, b in kept.items():
        # a second look at the first claim above; `cut` has checked the tables
        if not n.startswith("__DecodeA64_") and f"\n\n{b}\n\n" not in whole:
            fail(n, "is not Sail's text")
    if strange := {l for p in parts["Defs"] for l in p.split("\n")} - set(defs.split("\n")):
        fail("lines that are not Sail's:", *strange)
    out.mkdir(parents=True, exist_ok=True)
    for name, blocks in parts.items():
        (out / f"{name}.lean.txt").write_text(NOTICE + "\n\n".join(blocks) + "\n")
    print(f"{len(kept)} functions, {count}, {len(want)} of {len(named)} types, {len(used)} of {len(registers)} registers, "
          f"{len(HOOKS)} external functions the assumptions name and {len(UNCALLED)} never called")


if __name__ == "__main__":
    main()
