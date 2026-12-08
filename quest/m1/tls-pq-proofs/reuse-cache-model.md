# [M] ReuseCache has a quote-checked hand model

## Goal

`ReuseCache` (`rind/src/low/generic/reuse_cache.rs`), whose `AtomicU8` and `UnsafeCell` Aeneas cannot translate, has a quote-checked hand model in `proofs/`. ML-DSA verification's `Kept` hypothesis (`Rind/X86_64/MlDsaVerify.lean`) and P-256's and P-384's `Cached` hypothesis (`Rind/X86_64/P256Ecdsa.lean`) become lemmas proven from that model, and no theorem takes either as a hypothesis. ML-DSA's verify entries in `benchmarks/verified.toml` then lose the cache half of their note.

Non-goals: Aeneas translating atomics ([aeneas-fn-pointers](/quest/m4/verified/aeneas-fn-pointers.md) retires this model once it can); the entry guard's `Held` hypothesis.

## Plan

Decided with the maintainer on 2026-12-07 (`/quest-plan`): ✅ one hand model of `ReuseCache` retires both `Kept` and `Cached`, and P-256 and P-384 keep their ✓ meanwhile (rejected: re-marking P-256 and P-384 verification `?` until this lands; modelling the cache for ML-DSA only). Why: a hand model of Rust that Aeneas cannot translate is trust base, not an assumption, under `benchmarks/verified.toml`'s rule. A hypothesis about the same Rust is an assumption, so P-256's ✓ beside ML-DSA's `?` was inconsistent.

- Model `new`, `get_or_build`, and `get_or_build_now` as Lean definitions over the cache's state (unused, used once, building, ready, with the value). Follow the settled choice in [the m4 epic](/quest/m4/verified/README.md)'s Rules: quote the Rust each definition models, and make `admin/prove`'s `check_quote` fail when the quote no longer matches the source. List the model in `proofs/README.md`'s trust base, beside the other hand models. The model need not decide which thread wins a race. It states what any interleaving allows: `get_or_build` returns nothing, or a value an earlier `build` returned, and only `build`'s result is ever stored.
- Prove, from the model and each owner's builder, which reads only the owner's immutable key: ML-DSA's `Kept` (`get_or_build` returns nothing or `expand_public` of the key's encoding), and P-256's and P-384's `Cached` (a verifying key's tables of P to 15P and 17P to 31P are built from its point, and a signing key's cached encoding returns whenever its build does). Check `mid/p521.rs`'s and `high/ecdsa.rs`'s uses too, and cover any proof that carries such a hypothesis.
- Drop `Kept` and `Cached` from every theorem that takes them, re-pin both targets' `Axioms.lean`, and update the ML-DSA verify notes in `verified.toml` (fully ✓ once [the loop quest](/quest/m1/tls-pq-proofs/mldsa-loops.md) has also landed), `proofs/README.md`, and [aeneas-fn-pointers](/quest/m4/verified/aeneas-fn-pointers.md)'s list, which then names this model rather than the hypothesis. Then run `admin/bench-report render`.

## Related

- [ML-DSA's proofs hold without loop bounds](/quest/m1/tls-pq-proofs/mldsa-loops.md) - the other half of ML-DSA verification's `?`
