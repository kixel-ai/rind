# [L] No pinned theorem rests on hypotheses that cannot hold together

## Goal

`admin/prove lean` fails when a theorem that a `Rind/<Arch>/Axioms.lean` pins with `#print axioms` has hypotheses that are not shown satisfiable together. A witness for a theorem proves `outside facts → ∃ instance, the other hypotheses`, where outside facts are the hypotheses that only state that an `opaque` constant returns, such as a CPU check or the entry guard. The outside facts each theorem assumes are listed beside its axioms in `Axioms.lean`, so adding one fails the build as adding an axiom does. A theorem whose hypotheses contradict each other is vacuously true, and this rules that out. Out of scope: whether the outside facts are consistent with each other, which, like the axioms, the list leaves to review; and whether a hypothesis is the right one, which review of the theorem's statement still owns.

## Plan

Why (maintainer, 2026-11-29, from ["Lies, damned lies, and proofs"](https://lesswrong.com/posts/rhAPh3YzhPoBNpgHg/lies-damned-lies-and-proofs-formal-methods-are-not-slopless) and [the Vibecheck hackathon reflections](https://lesswrong.com/posts/nckWncJFtxyWddEeq/reflections-from-vibecheck-the-formal-methods-hackathon)): ✅ keep it as a standing check (rejected: a one-time audit, since the next pinned theorem could reopen the gap; drop it). Agents write most of `proofs/`, and the posts found vacuous statements to be the most common failure of agent-written proofs. Nothing checks for them today across the 341 pinned theorems.

- **Outside facts.** These are hypotheses that unfold to a claim that an `opaque` constant in a `Rind/<Arch>/FunsExternal.lean` returns. For example, `IfmaCheckReturns` (`Rind/X86_64/RsaIfma.lean:375`) unfolds to `∃ t, HaveAvx512ForRsa.check = ok t`. `Runs`, `Held`, `RunsSeal`, `RunsOpen`, `Seals`, `Opens`, and `NoRsazPair` reduce the same way. No Lean term can prove these, so the witness takes them as premises. The check decides what counts as an outside fact by unfolding each hypothesis, not by its name.
- **Discharged hypotheses.** A hypothesis that a lemma concludes, as `mont_products` concludes `MontProducts`, needs no separate witness only if that lemma's own hypotheses are themselves outside facts or witnessed in turn. Otherwise a contradiction could hide one level down: `mont_products` takes `HaveBmi2Adx.check = ok o` and `o.isSome → LinuxBuild`, the premise identifying the byte-checked build when BMI2 and ADX are present.
- **Where it runs.** The check runs in `admin/prove lean`, as a Lean command beside each `#print axioms` pin, under `#guard_msgs`, printing the theorem's outside facts and its witness's name. It does not run in `admin/ledger`. That script is the fast Python check `sh/dispatch.sh` runs on each PR touching `proofs/`, and walking a theorem's type needs the Lean build. So the check runs nightly in `prove.yml`, which gates releases, not merges, as every other proof does.
- **Shared witnesses.** One witness may cover all the theorems that share its hypotheses. Where an instance is too slow to evaluate in the kernel, such as an RSA key meeting `PrivKeyInv`, follow `Rind/SpecTest/`'s pattern of an executable twin proven equal to the spec, rather than `native_decide`, which `admin/ledger` already refuses.
- **Unsatisfiable hypotheses.** Report any hypothesis found unsatisfiable as a bug in the PR, with its own fix quest if fixing it takes more than this PR.
- **Random draws** (maintainer, 2026-12-03): ✅ model the borrowed output with its input length. Its contents and the error result remain arbitrary (rejected: pin length preservation as an outside contract per theorem).

- **XMD lengths** (maintainer, 2026-12-04) ✅ Cap each hash's length limit at the modeled `Usize.max`. The 64-bit input limit is preserved (rejected: pin the platform width as an outside fact).
- **Witness axioms** (maintainer, 2026-12-04) ✅ Pin extra dependencies beside the witness. Randomized-nonce sealing uses the existing IFMA contract on x86_64 and the NEON and SVE2 contracts on aarch64 (rejected: require an independent proof of the assembly).
- **armv7 SHA-256** (maintainer, 2026-12-04) ✅ Bound each slice's length in armv7's model instead of `Sha256Blocks.wordSize`. This is the assembly's length limit, and the cumulative FIPS 180-4 length across updates is kept (rejected: a global message cap).
- **Dependent opaque calls** (maintainer, 2026-12-04) ✅ Keep the checker's rule against an existential result used as a later call input, and prove the concrete return paths, specializing hardware selector premises to the token dispatch selects (rejected: relaxing the rule).
- **ECDSA caches** (maintainer, 2026-12-04) ✅ Prove a source-checked cache model whose invariant ties each cached value to its owning key and builder, covering both a ready cache and a missing value on aarch64 P-384 (rejected: pinning cache contracts as witness axioms).
- **System RNG** (maintainer, 2026-12-04) ✅ Assume only the draws the code makes: the zeroed 16-byte signing hedge and the indexed 32- and 48-byte key-generation draws, with returned bytes and the inner error arbitrary (rejected: keeping `Fills` by extending the checker).
- **HMAC-DRBG** (maintainer, 2026-12-04) ✅ Model initialization and the counter transition, scope successful draws to reachable states below the `2^48` reseed limit, and require a retry bound before claiming panic-free signing (rejected: keeping the four signing pins excepted).
- **RSA constructors** (maintainer, 2026-12-09) ✅ Model `to_pkcs1_der` and prove it returns `Ok` within 1,088 bytes for every key meeting `PubKeyInv`, only if [#1557](https://github.com/kixel-ai/rind/pull/1557) left it on `PublicKey::from_key`'s path (rejected: proving one concrete key; keeping the six exceptions). It did not: under `rind_lazy_der`, which x86_64 Linux and the portable translation build with, `from_key` leaves the encoding's cell empty, so the six pins need only witnesses.
- **aarch64 AES-GCM** (maintainer, 2026-12-09) ✅ Model `LazyVgKey::new` as a quote-checked one-field structure holding its opaque `HaveCryptoExt` token, `LazyVgKey.new tok := ok ⟨tok⟩`, and drop `RunsAesGcm`'s `∀ tok, ∃ c, LazyVgKey.new tok = ok c` (rejected: a unit-structure token, which anything could fabricate; letting the checker accept token inputs; keeping the 22 exceptions).

Decided 2026-12-13 (afk, /quest-afk): main now distinguishes an empty VG cell from one holding a key's context. Keep the opaque token and model the nullable pointer as an optional context so `VgCellEmpty` is provable for a new cell without making every cell empty. The December 9 token-only representation predates that invariant.

Decided 2026-12-13 (afk, /quest-afk): [the production RFC 6979 wrapper](https://github.com/kixel-ai/rind/pull/1629) now defers the closing update until the next draw. Only the test harness has a reseed counter. Supersede the December 4 counter plan by proving that initialization and every draw preserve the digest length, including the deferred update. Signing keeps its partial-correctness statement with unbounded retries.

Decided 2026-12-13 (afk, /quest-afk): wire SLH-DSA's quote-checked SHAKE256 and SHA-256 glue models into the translation. This proves the two model equalities by definition and keeps the checker restricted to external returns. Leaving the calls opaque would require assuming the equalities.

Decided 2026-12-13 (afk, /quest-afk): state the ML-DSA generation and internal signing pins as equivalences between a translated return and a FIPS 204 outcome within some bounds. These prove both the bounded forward result and its converse. A failed draw needs no assumption on its unused bytes. This keeps arbitrary random draws and avoids assuming termination of rejection sampling. The seed and expanded-key witnesses use the zero seed with kernel-checked acceptance counts for all three parameter sets.

## Hosts

- linux - `admin/prove lean` needs Nix's Charon, Aeneas, and Lean, which Windows lacks; x86_64 Linux also runs the SIMD vectors
- macos - aarch64 macOS runs `admin/prove lean` without the x86_64 SIMD vectors

## Related

- [Every hand model of untranslated Rust is retired](/quest/m2/verified/aeneas-fn-pointers.md) - deletes `Held`, `Drbg`, and part of `Runs`, and their entries in the outside-facts lists go with them
