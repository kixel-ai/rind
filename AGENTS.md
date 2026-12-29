rind is a fast, formally verified cryptography library for [MoQ](https://github.com/moq-dev/moq), derived from [graviola](https://github.com/ctz/graviola), which it no longer tracks.
This one Rust workspace holds the `rind` library, its `rind-<consumer>` adapter crates, and unpublished support crates such as `rind-bench`.
[docs/architecture.md](docs/architecture.md) covers the `low`/`mid`/`high` layering, [docs/platforms.md](docs/platforms.md) the CPU requirements, and [CONTRIBUTING.md](CONTRIBUTING.md) how to run the tests.

# Required

## Security & API

- Exactly one backend compiles per target, the portable one where rind has no assembly, and it requires only the CPU features its target enables at compile time.
- Keys, signatures, ciphertexts, and encodings are hostile input: a malformed one is an error, never a panic, and its cost is bounded by design.
  Clippy's panic lints enforce this in `rind` and its adapters except `rind-ring` (tests may panic): rewrite the code so it cannot panic, or state the bound in a targeted `#[expect(lint, reason = "...")]`. `rind-aws-lc-rs` panics wherever aws-lc-rs does.
- Secret-dependent code runs in constant time: no branch, memory index, or variable-time instruction depends on a secret. A new secret-handling path needs coverage by `admin/ctgrind`, `admin/ct-sde`, `admin/ct-qemu`, `admin/ct-binsec`, or a constant-time proof on an audited ISA model.
- Test every primitive against Wycheproof where vectors exist, differentially against aws-lc-rs (dev-dependency only), and against a Rust implementation sharing no code with rind's path. Where aws-lc-rs lacks the algorithm, use the latter alone and follow the standard and its LAMPS or IETF profile.
- Give the API one way to do each job. Borrow an aws-lc-rs or ring name only when it is as clear; the migration guide maps theirs to rind's.
- When in doubt about behavior (what to accept, refuse, or wipe), follow aws-lc-rs.
- A key type wipes its whole value on drop, public parts included (`rind-tests/tests/zeroing.rs` checks every byte). An enum of only such key types, such as `rind::KeyPair`, has no `Drop` of its own, so callers can move keys out.
  Wipe keyed state, private-key-derived heap scratch, and RSA-OAEP key-transport plaintexts (`rsa::Plaintext`) before freeing, through `low::zeroise` or `low::zeroise_value`. Bulk AEAD plaintexts and other ordinary plaintexts remain unwiped, along with digest contexts and stack temporaries, because safe Rust cannot read them. Keep a wipe an imported proven routine builds in, since editing it would void the proof.
- Benchmark performance-sensitive changes against aws-lc-rs. A dispatched `bench`, `ctgrind`, `prove`, or `fuzz` run names only what the change reaches in its `benches`, `jobs`, or `targets` input.
- When designing or reviewing a third-party adapter, follow the [adapter rules](.claude/rules/adapters.md).

## Formal Verification & TCB

- Prove every path in Lean, regardless of performance: functional correctness and the assembly's constant time, grounded in audited foundations. Only the maintainer approves an exception, for a gap of at least 20% on a row `docs/benchmarks.md` publishes.
  - Where a verified, permissively licensed source exists, use the fastest one. Where none does, prove the path in the same PR or ask the maintainer before shipping it unproven.
  - In shipped code, keep existing proofs when simplifying. Drop an unproven fast path once a proven one covers the published rows within 20%; past that, keep it until it is proven, replaced, or dropped by the maintainer. New arithmetic states where its correctness argument comes from.
- Minimize what the proofs trust: every trusted spec, hand model, ABI binding, ISA model, axiom, and signed declaration is a liability to delete or collapse. Never write a custom Rust-to-Lean translator or ISA semantics where an audited one exists.
  When Aeneas cannot translate a function, restructure the Rust, or isolate the untranslatable lines in a tiny helper, rather than hand-model the whole.
- Treat LLM-generated projects, such as `verified-garbage` (VG) and BAIF's `curve25519-dalek` proofs, as Rind's own unaudited source, never as a foundation or source of truth. Check their claims against the specification or hardware. VG's proofs count only once its instruction models are refined against an audited ISA and its specs are proven equal to audited ones.
  Never name one in marketing copy (the website, the README's prose, launch posts); technical references such as `ALGORITHMS.md` and `proofs/` may.
- A ✓ rests only on [audited upstream foundations](proofs/docs/trust-base.md#upstream-foundations) and on Lean of Rind's own that the maintainer signed, but for the older ones in `AWAITING_HUMAN_REVIEW`. Anything else is a ? at best: quarantine it for human audit, and check it by cosimulation, edge-case vectors, and differential fuzzing meanwhile. `admin/lean_foundations.py` holds the rules and lists.
  Do not reject a signed entry as Rind-authored. Never add, edit, or re-hash a `HUMAN_REVIEWED_FOUNDATIONS` entry or extend `AWAITING_HUMAN_REVIEW` on your own judgment. Only a bot-opened PR with `@kixelated`'s recorded GitHub approval may make those changes. That approval is the [maintainer's signature](CONTRIBUTING.md#signed-foundations).
- Pause and reconsider before editing verification, proof checking, or the rules for proof marks in `admin/`. Prefer fixing the underlying code or deleting unnecessary machinery. Never loosen a check to make a change pass. Trace what the check protects and verify with a negative test that it still rejects bad evidence.

# Development

PRs target `main`.
Check a PR's Lean proofs with `just prove lean --changed`: main's nightly run checks the rest. Run the full `admin/prove lean` only when `--changed` asks for it. Fix a failed night before other proof work.

- **Org tooling**: `kixel-ai/swole` (benchmarks) and `kixel-ai/quest` (third-party upstreams are tracked in [UPSTREAM.md](UPSTREAM.md)).
- **Downstreams**: `moq-dev/moq`, `moq-dev/web-transport`, `moq-dev/kodecs`, and `kixel-ai/kixel.ai` (private) — and transitively `moq-dev/moq.pro` (private) and `moq-dev/studio`.

Agents may post in the kixel-ai, kixelated, and moq-dev orgs; anywhere else, ask the maintainer first, with no standing approval.

Fork or patch upstreams instead of waiting on them ([CONTRIBUTING.md](CONTRIBUTING.md#upstream)); only adapters wait. Report generic bugs upstream, but never file feature requests or pull requests to unblock rind.

Quests: before any work, run `quest context` and follow it, unless this session already holds its rules.
