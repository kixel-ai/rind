rind is a fast, formally verified cryptography library for [MoQ](https://github.com/moq-dev/moq), derived from [graviola](https://github.com/ctz/graviola), which it no longer tracks.
This one Rust workspace holds the `rind` library, its `rind-<consumer>` adapter crates, and unpublished support crates such as `rind-bench`.
[docs/architecture.md](docs/architecture.md) covers the `low`/`mid`/`high` layering, [docs/platforms.md](docs/platforms.md) the CPU requirements, and [CONTRIBUTING.md](CONTRIBUTING.md) how to run the tests.

# Required

- Exactly one backend compiles per target, the portable one where rind has no assembly, and it requires only the CPU features its target enables at compile time.
- Keys, signatures, ciphertexts, and encodings are hostile input: a malformed one is an error, never a panic, and its cost is bounded by design.
  Clippy's panic lints enforce this in `rind` and its adapters except `rind-ring` (tests may panic): rewrite the code so it cannot panic, or state the bound in a targeted `#[expect(lint, reason = "...")]`.
- Secret-dependent code runs in constant time: no branch, memory index, or variable-time instruction depends on a secret, and new secret-handling paths get a ctgrind test (`admin/ctgrind`).
  The one exception is Argon2id's data-dependent addressing (after its first pass's first half), which RFC 9106 specifies; it declassifies each such index so ctgrind checks the rest.
- Pick the fastest permissively licensed source for each primitive on each backend. Prefer a formally verified source within 3% of the fastest at every dispatched size. Otherwise run the fastest and plan its proof.
  Preserve existing proofs when simplifying. Drop bespoke MCU, exact-stepping or length-bracket paths and other micro-wins for material audit, proof, constant-time or package savings only if the regression is under 3% at every affected size. Keep larger wins, protecting gaps above 10% until a simpler replacement matches, unless the maintainer explicitly approves a target-specific exception.
  New arithmetic states where its correctness argument comes from.
- Minimize the proof foundation (TCB): treat every line of trusted specifications, Rust hand-models, ISA models, and axioms as a liability to shrink.
  Prefer audited, human-written external foundations (Lean and `nanoda`, Charon and Aeneas, HOL Light, `Kraken`, Arm ASL via Sail, `s2n-bignum`, `mlkem-native`, `HACL*` and Vale, `fiat-crypto`, `aws-lc-verification`, `SymCrypt`) over custom ones—do not roll a custom Rust-to-Lean translator or custom ISA semantics when an audited foundation exists.
  When Aeneas cannot translate a Rust function, restructure the Rust (within the 3% speed budget) or isolate the untranslatable lines into a tiny helper rather than hand-modeling the whole function.
- Never treat `verified-garbage` (VG) as a foundation or source of truth. It is LLM-generated. Check its claims independently against the specification or hardware.
  VG's proofs are checked by Lean's kernel, so they can rest on foundations only once their instruction models are refined against an audited ISA (such as Arm ASL via Sail, `AeneasVerif/kraken`, or `s2n-bignum`'s `x86.ml`) and their specs are proven equivalent to Rind's or audited upstream specs.
  Rind vendors VG's code and owns it as its own. Public copy may credit VG as inspiration and as a proof base, never as an outside check Rind relies on.
- HOL Light over unmodified upstream audited models and specs (such as `s2n-bignum` and `mlkem-native`) is a foundation; Rind-authored HOL Light ISA extensions (such as AArch32) and specs are unaudited.
- A proof earns a ✓ only when its transitive foundation rests solely on audited, human-written sources. Unaudited foundations—ungrounded VG or RindIsa models and specs, Rind-authored HOL Light ISA extensions or specs, non-trivial LLM-written Rust hand-models (such as `AesGcmModel`, `Simd`, or `Neon`), and externally unaudited projects such as BAIF's `curve25519-dalek` proofs—make it a ? at best. Quarantine unaudited foundations cleanly for human audit and stack layered validation (hardware, SDE, and QEMU cosimulation, edge-case vectors, and differential fuzzing). Trivial quote-checked Aeneas dispatch shims and vector-tested standard specs stay documented on `/foundations`. `benchmarks/verified.toml` states the rule, `admin/ledger` tracks axiom provenance, and `admin/bench-report` enforces the unaudited-foundation check.
- With `feature = "proof"`, export an operation on a target only when full entries in `benchmarks/verified.toml` prove it on every reachable CPU tier there; `PROOF_OPERATIONS` in `admin/audit` names their theorems. The proof build compiles the proven code as `admin/prove` translates it and hides the rest from the public API, even when another feature requests it.
  Within the speed budget above, put faster paths awaiting proof behind `#[cfg(not(feature = "proof"))]` with a same-line `// Proof: /quest/…md` naming the active proof quest. Once the fast path earns its ✓, remove the split and the slower path it replaces.
- The long-term goal is every path proven in Lean (functional correctness and the assembly's constant time, grounded in audited foundations). Within the simplicity-versus-speed budget above, speed still wins: until then a path keeps whatever proofs it has.
- Test every primitive against Wycheproof where vectors exist, differentially against aws-lc-rs (dev-dependency only), and against a Rust implementation sharing no code with rind's path. Where aws-lc-rs lacks the algorithm, use the latter alone and follow the standard and its LAMPS or IETF profile.
- Give the API one way to do each job. Borrow an aws-lc-rs or ring name only when it is as clear; the migration guide maps theirs to rind's.
- When in doubt about behavior (what to accept, refuse, or wipe), follow aws-lc-rs.
- A key type wipes its whole value on drop, public parts included (FIPS 140-3 zeroises public parameters too; `rind-tests/tests/zeroing.rs` checks every byte). An enum of only such key types, such as `rind::KeyPair`, has no `Drop` of its own, so callers can move keys out.
  Wipe keyed state and private-key-derived heap scratch before freeing, through `low::zeroise` or `low::zeroise_value`. Wipe nothing else (digest contexts, plaintexts, stack temporaries, other scratch, copies inside a call): safe Rust cannot read them, so it costs speed for nothing. Keep a wipe an imported proven routine builds in, since editing it would void the proof.
- Benchmark performance-sensitive changes against aws-lc-rs. A dispatched `bench`, `ctgrind`, or `prove` run names only the targets, jobs, and matrix rows the change reaches in its `benches` or `jobs` input (see `sh/select-jobs.sh`); without one it runs everything.
- When designing or reviewing a third-party adapter, follow the [adapter rules](.claude/rules/adapters.md).

# Development

PRs target `main`.

- **Org tooling**: `kixel-ai/swole` (benchmarks) and `kixel-ai/quest` (third-party upstreams are tracked in [UPSTREAM.md](UPSTREAM.md)).
- **Downstreams**: `moq-dev/moq`, `moq-dev/web-transport`, `moq-dev/kodecs`, and `kixel-ai/kixel.ai` (private) — and transitively `moq-dev/moq.pro` (private) and `moq-dev/studio`.

Agents may post in the kixel-ai, kixelated, and moq-dev orgs; anywhere else, ask the maintainer first, with no standing approval.

Fork or patch upstreams instead of waiting on them ([CONTRIBUTING.md](CONTRIBUTING.md#upstream)); only adapters wait. Report generic bugs upstream, but never file feature requests or pull requests to unblock rind.

Quests: before any work, run `quest context` and follow it, unless this session already holds its rules.
