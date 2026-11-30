# [M] No pinned theorem rests on a hypothesis that cannot hold

## Goal

Each hypothesis of a theorem that a `Rind/<Arch>/Axioms.lean` pins with `#print axioms` is either discharged or witnessed. Discharged means a named lemma proves it, as `mont_products` does for `MontProducts`. Witnessed means a lemma proves it holds for one concrete input, such as a key or CPU state from a published vector. `admin/ledger` fails when a pinned theorem takes a hypothesis that has neither. A theorem whose hypotheses contradict each other is vacuously true, and this rules that out. Out of scope: deciding whether a hypothesis is the right one, which review of the theorem's statement still owns.

## Plan

Why (maintainer, 2026-11-29, from ["Lies, damned lies, and proofs"](https://lesswrong.com/posts/rhAPh3YzhPoBNpgHg/lies-damned-lies-and-proofs-formal-methods-are-not-slopless) and [the Vibecheck hackathon reflections](https://lesswrong.com/posts/nckWncJFtxyWddEeq/reflections-from-vibecheck-the-formal-methods-hackathon)): ✅ keep it as a standing ledger rule (rejected: a one-time audit, since the next pinned theorem could reopen the gap; drop it). Agents write most of `proofs/`, and a vacuous statement is the failure the posts found most often in agent-written proofs. Hypotheses on the pinned theorems today include `Runs`, `PrivKeyInv`, `IfmaCheckReturns`, `NoRsazPair`, `Held`, `Cached`, `Drbg`, `RunsSeal`, `RunsOpen`, `Seals`, `Opens`, and `LinuxBuild`. Nothing checks them systematically.

- A witness proves the conjunction of a theorem's hypotheses for one instance, not each hypothesis alone, since only the conjunction can be contradictory. One lemma per theorem, or one shared by the theorems that take the same hypotheses, named by a convention `admin/ledger` can find, such as `<theorem>_hyps_sat`.
- `admin/ledger` decides which hypotheses a pinned theorem takes, and whether each is discharged or witnessed, from Lean rather than from parsing source. A small `lake exe` that walks each pinned theorem's type is one way to do it. A hypothesis bounding an input's size, such as `hk29 : n.used.val < 2 ^ 29`, counts as discharged by any witness, since the witness picks the input.
- Where a witness is too slow to evaluate in the kernel, such as an RSA key meeting `PrivKeyInv`, follow `Rind/SpecTest/`'s pattern: an executable twin proven equal to the spec, rather than `native_decide`, which `admin/ledger` already refuses.
- A hypothesis about hardware or the build that no Lean value can produce, such as `IfmaCheckReturns` or `LinuxBuild`, is still witnessed over the instruction model's state where it is a Prop about that state. Where it is opaque, the ledger lists it by name with a one-line reason, and that list shows in `proofs/README.md`'s generated ledger section.
- Report any hypothesis found unsatisfiable as a bug in the PR, with its own fix quest if it takes more than this PR.

## Related

- [Every hand model of untranslated Rust is retired](/quest/m4/verified/aeneas-fn-pointers.md) - deletes `Held`, `Cached`, `Drbg`, and part of `Runs`. Their witnesses go with them.
- [Kernel replay](/quest/m4/verified/kernel-replay.md) - the other proof-trust check from the same review
