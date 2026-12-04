# [L] No pinned theorem rests on hypotheses that cannot hold together

## Goal

`admin/prove lean` fails when a theorem that a `Rind/<Arch>/Axioms.lean` pins with `#print axioms` has hypotheses that are not shown satisfiable together. A witness for a theorem proves `outside facts → ∃ instance, the other hypotheses`, where outside facts are the hypotheses that only state that an `opaque` constant returns, such as a CPU check or the entry guard. The outside facts each theorem assumes are listed beside its axioms in `Axioms.lean`, so adding one fails the build as adding an axiom does. A theorem whose hypotheses contradict each other is vacuously true, and this rules that out. Out of scope: whether the outside facts are consistent with each other, which, like the axioms, the list leaves to review; and whether a hypothesis is the right one, which review of the theorem's statement still owns.

## Plan

Why (maintainer, 2026-11-29, from ["Lies, damned lies, and proofs"](https://lesswrong.com/posts/rhAPh3YzhPoBNpgHg/lies-damned-lies-and-proofs-formal-methods-are-not-slopless) and [the Vibecheck hackathon reflections](https://lesswrong.com/posts/nckWncJFtxyWddEeq/reflections-from-vibecheck-the-formal-methods-hackathon)): ✅ keep it as a standing check (rejected: a one-time audit, since the next pinned theorem could reopen the gap; drop it). Agents write most of `proofs/`, and the posts found vacuous statements to be the most common failure of agent-written proofs. Nothing checks for them today across the 341 pinned theorems.

- **Outside facts.** These are hypotheses that unfold to a claim that an `opaque` constant in a `Rind/<Arch>/FunsExternal.lean` returns. For example, `IfmaCheckReturns` (`Rind/X86_64/RsaIfma.lean:375`) unfolds to `∃ t, HaveAvx512ForRsa.check = ok t`. `Runs`, `Held`, `RunsSeal`, `RunsOpen`, `Seals`, `Opens`, and `NoRsazPair` reduce the same way. No Lean term can prove these, so the witness takes them as premises. The check decides what counts as an outside fact by unfolding each hypothesis, not by its name.
- **Discharged hypotheses.** A hypothesis that a lemma concludes, as `mont_products` concludes `MontProducts`, needs no separate witness only if that lemma's own hypotheses are themselves outside facts or witnessed in turn. Otherwise a contradiction could hide one level down: `mont_products` takes `HaveBmi2Adx.check = ok o`.
- **Where it runs.** The check runs in `admin/prove lean`, as a Lean command beside each `#print axioms` pin, under `#guard_msgs`, printing the theorem's outside facts and its witness's name. It does not run in `admin/ledger`. That script is the fast Python check `sh/dispatch.sh` runs on each PR touching `proofs/`, and walking a theorem's type needs the Lean build. So the check runs nightly in `prove.yml`, which gates releases, not merges, as every other proof does.
- **Shared witnesses.** One witness may cover all the theorems that share its hypotheses. Where an instance is too slow to evaluate in the kernel, such as an RSA key meeting `PrivKeyInv`, follow `Rind/SpecTest/`'s pattern of an executable twin proven equal to the spec, rather than `native_decide`, which `admin/ledger` already refuses.
- **Unsatisfiable hypotheses.** Report any hypothesis found unsatisfiable as a bug in the PR, with its own fix quest if fixing it takes more than this PR.
- **Random draws** (maintainer, 2026-12-03): ✅ model the borrowed output with its input length. Its contents and the error result remain arbitrary (rejected: pin length preservation as an outside contract per theorem).

## Waiting

- Maintainer: Six XMD pins on x86_64 and aarch64 require `System.Platform.numBits = 64`. Lean's kernel exposes only 32 or 64. How should those pins establish the target's width?
  - Bound XMD input by the modeled usize maximum (Recommended) - prove the contract at either width while retaining the full input domain on 64-bit targets.
  - Pin the 64-bit platform as an outside fact - add an explicit exception for Lean's platform query to the witness checker on these targets.
- Maintainer: A witness for randomized-nonce sealing can discharge `Seals` with the pinned dispatch theorem, whose proof uses a VG assembly contract. The API theorem takes `Seals` as a premise and its own axiom list contains only logical axioms. Which trust boundary should the witness have?
  - Pin the witness's extra dependencies explicitly (Recommended) - allow a previously pinned assembly contract only where the witness records it alongside its outside return facts.
  - Keep the target theorem's axiom limit - require an independent proof of the selected assembly path before this API pin can use that witness.

## Related

- [Every hand model of untranslated Rust is retired](/quest/m4/verified/aeneas-fn-pointers.md) - deletes `Held`, `Cached`, `Drbg`, and part of `Runs`, and their entries in the outside-facts lists go with them
