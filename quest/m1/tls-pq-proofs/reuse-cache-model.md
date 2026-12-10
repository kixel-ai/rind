# [M] ReuseCache has a quote-checked hand model

## Goal

`ReuseCache` (`rind/src/low/generic/reuse_cache.rs`), whose `AtomicU8` and `UnsafeCell` Aeneas cannot translate, has a quote-checked hand model in `proofs/`. Hypotheses about it become lemmas proven from that model, and no theorem takes them as hypotheses any more:

- ML-DSA's `Kept` (`Rind/X86_64/MlDsaVerify.lean`), in both its current form and the `⦃ ⦄div` form [mldsa-loops](/quest/m1/tls-pq-proofs/mldsa-loops.md) needs;
- the `ReuseCache.new` hypotheses on ML-DSA key generation (`hrc`, `Rind/X86_64/MlDsaKeyPair.lean`);
- P-256's, P-384's, and P-521's `Cached` structures (`Rind/X86_64/P256Ecdsa.lean`, `Rind/X86_64/P384Ecdsa.lean`, `Rind/X86_64/P521Ecdsa.lean`, and their aarch64 users, `Rind/Aarch64/P256KeyCheck.lean`, `P384KeyCheck.lean`, and `P521KeyCheck.lean`).

ML-DSA's verify entries in `benchmarks/verified.toml` then lose the cache half of their note.

Non-goals: Aeneas translating atomics ([aeneas-fn-pointers](/quest/m4/verified/aeneas-fn-pointers.md) retires this model once it can); the entry guard's `Held` hypothesis.

## Plan

Decided with the maintainer on 2026-12-07 (`/quest-plan`): ✅ one hand model of `ReuseCache` retires `Kept` and `Cached` together, and P-256 and P-384 keep their ✓ meanwhile, as P-521's ECDSA entries do once [their `since`](/quest/m4/verified/p521.md) lets them return (maintainer, 2026-12-08, on [kixel-ai/rind#1551](https://github.com/kixel-ai/rind/pull/1551#issuecomment-7543235458)) (rejected: re-marking P-256 and P-384 verification `?` until this lands; modelling the cache for ML-DSA only). Why: a hand model of Rust that Aeneas cannot translate is trust base under `benchmarks/verified.toml`'s rule, but a hypothesis about the same Rust is an assumption. So P-256's ✓ beside ML-DSA's `?` was inconsistent. [The m4 epic](/quest/m4/verified/README.md)'s Settled choices record the exception.

- Model `new`, `get_or_build`, `get_or_build_now`, and `clone` as Lean definitions over the cache's state (unused, used once, building, ready, with the value). Follow the settled choice in [the m4 epic](/quest/m4/verified/README.md)'s Rules: quote the Rust each definition models, and make `admin/prove`'s `check_quote` fail when the quote no longer matches the source. List the model in `proofs/README.md`'s trust base, beside the other hand models.
- The model need not decide which thread wins a race, but it must say what any interleaving allows. `get_or_build` returns nothing, or a value the cache holds. A cache holds only what a build over its owner's key returned, or, through `clone`, what the cloned cache held for an equal key.
- `Kept` and `Cached` relate a cache to a key without saying the key owns it. So state an invariant tying each cache to its owning key, establish it where the key is built, and preserve it through `clone`. On x86_64, ECDSA's signing key also stores a caller-supplied encoding after checking it, so prove the invariant holds at that checked insertion too. Then prove `Kept`, its `⦃ ⦄div` form, and every field of each `Cached` (including `peek` and `clone`) for reachable keys. Check `mid/p521.rs`'s and `high/ecdsa.rs`'s uses, and cover any proof that carries a similar hypothesis.
- Drop the hypotheses from every theorem that takes them, and re-pin both targets' `Axioms.lean`. Update the ML-DSA verify notes in `verified.toml` (fully ✓ once [mldsa-loops](/quest/m1/tls-pq-proofs/mldsa-loops.md) has also landed), `proofs/README.md`, and [aeneas-fn-pointers](/quest/m4/verified/aeneas-fn-pointers.md)'s list, which then names this model rather than the hypothesis. Delete the m4 epic's Settled-choices exception. Then run `admin/bench-report render`.

## Hosts

- linux - `admin/prove lean` translates the Rust with Charon and Aeneas from the `prove` nix dev shell, which Windows lacks, so the proofs cannot be built there
- macos - aarch64 macOS translates and builds the Lean proofs (`proofs/README.md`), but its full `admin/prove lean` exits nonzero for the x86_64 intrinsic vectors it cannot run, so build the touched modules there and leave the full run to Linux

## Related

- [A native Windows host runs the Lean proof chain](/quest/m0/windows-prove-lean.md) - when it lands, delete this quest's `## Hosts`, a stopgap
- [ML-DSA's proofs hold without loop bounds](/quest/m1/tls-pq-proofs/mldsa-loops.md) - the other half of ML-DSA verification's `?`
