# [L] HOL Light theorems generate their Lean axioms

## Goal

`admin/prove` has HOL Light read the statement of each HOL Light theorem a Lean axiom cites, translates it into a generated Lean axiom about the Rust wrapper, and fails if the committed generated files differ from its output or if it meets a construct it cannot translate. x86_64's four X25519 axioms and `bignum_montmul_p256_spec` move onto it as the pilot: each generated axiom replaces the hand-written one, and the hand-written statement becomes a theorem proven from it that keeps its name and `@[step]`, so no proof using it changes.

## Plan

- **Reading the statement.** Load the cited proof file from `thirdparty/s2n-bignum` (or `proofs/hol-light/` for rind's own proofs), with `prove` and `time prove` replaced by a stub that admits each goal. HOL Light then parses and type-checks every statement exactly as the real proof does, in seconds rather than the proof's run time, and the generator prints the cited theorem's conclusion fully parenthesized and with types. The stub is safe because the output is only a statement: whether it is proven is still upstream's published proof, or `admin/prove hol-light` for rind's own. The fork's base is the revision the axioms cite, and `admin/regenerate` already checks every unlisted file matches upstream there. The generator fails if a cited file is one of the fork's changed files and the citation doesn't name the fork.
- **Translating.** An `ensures <arch> pre post frame` theorem becomes one axiom over the wrapper's arguments and result:
  - A fixed, reviewed list of machine conjuncts drops from `pre`, each with the reason safe Rust or `admin/prove bytes` discharges it. Examples: `bytes_loaded`, the PC, stack pointer and return address, `C_ARGUMENTS`, `nonoverlapping`, and the ABI's alignment. These are the composition rule's preconditions that "hold for every call safe Rust can make".
  - Value conjuncts such as `bignum_from_memory (x,4) s = n` bind the theorem's variables to the wrapper's arguments. Any other `pre` conjunct becomes a hypothesis.
  - `post`'s value conjuncts become the result. The frame (`MAYCHANGE`) drops, since Rust's ownership gives it.
  - A vocabulary table maps each HOL Light constant to its Lean counterpart: `bignum_from_memory (x,k)` to `wordsNat x.val`, `rfcx25519` to the opaque `rfcx25519`, and so on. An unlisted constant or term shape fails the run.
- **Binding arguments.** Which wrapper argument each `C_ARGUMENTS` position names comes from the wrapper's own `asm!` operands (`in("rdi") res.as_mut_ptr()`), parsed from the Rust, not from a hand table.
- **Output.** Generated axioms go in `proofs/Rind/<Arch>/Generated/`, one file per source, committed so `admin/prove lean` checks them on any host. The HOL Light step runs in the `hol-light` dev shell beside `admin/prove hol-light` and fails on any diff from the committed files, as `admin/neon-vectors.rs`'s output does.
- **Tests.** Negative tests show the check fails on each of: a hand-edited generated file, a theorem citing the wrong routine, a constant missing from the table, and a hand-written theorem that no longer follows from its generated axiom.
- Document the generator, the table, and the dropped-precondition list in [`proofs/README.md`](/proofs/README.md#trust-base)'s trust base, as each is trusted from here on.
