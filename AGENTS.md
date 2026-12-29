`rind` is a fast, formally verified cryptography library replacing `ring` and `aws-lc-rs` in Rust—and `OpenSSL`/`BoringSSL` long term ([VISION.md](VISION.md)).
This workspace holds `rind`, its `rind-<consumer>` adapters, and unpublished support/benchmark crates.
See [docs/architecture.md](docs/architecture.md) (`low`/`mid`/`high` layers), [docs/platforms.md](docs/platforms.md) (CPU tiers), and [CONTRIBUTING.md](CONTRIBUTING.md) (tests, proofs, releases).

# Required

## Security & API

- Exactly one backend compiles per target (the pure-Rust `portable` backend where `rind` has no assembly), requiring only the CPU features the target enables at compile time.
- Hostile inputs (keys, signatures, ciphertexts, encodings) return errors, never panic, and have bounded cost. Clippy's panic lints enforce this in `rind` and its adapters except `rind-ring` (tests may panic): rewrite the code so it cannot panic, or state the bound in a targeted `#[expect(lint, reason = "...")]`. `rind-aws-lc-rs` panics only where `aws-lc-rs` does.
- Secret-dependent code runs in constant time: no secret-dependent branch, memory index, or variable-time instruction. Every new secret-handling path needs coverage by `admin/ct-binsec` or an audited-ISA CT proof (plus `admin/ctgrind`, `admin/ct-sde`, or `admin/ct-qemu` where BINSEC cannot decode).
- Test every primitive against Wycheproof (where vectors exist), differentially against `aws-lc-rs` (dev-dependency only), against an independent Rust oracle sharing no code with `rind`, and with property/fuzz tests for new parsers or constructions. Where `aws-lc-rs` lacks the algorithm, follow the RFC/FIPS/LAMPS/IETF standard.
- Give the API one way to do each job: prefer monomorphic, compile-time-checked types where misuse fails to compile. In `rind` core, choose the strictest standard-compliant, misuse-resistant behavior; isolate legacy or compatibility quirks in `::legacy` or adapters (`aws-lc-rs` is a tiebreaker only when security is equal, or for `rind-aws-lc-rs` parity).
- Key types wipe their whole value on drop (enums of only such key types omit `Drop` so callers can move keys out), along with keyed state, private-key-derived heap scratch, and RSA-OAEP key-transport plaintexts (`low::zeroise`/`low::zeroise_value`), checked by `rind-tests/tests/zeroing.rs`, `rind-tests/tests/heap_scratch.rs`, `admin/drop-manifest`, and release-ELF drop proofs. Leave ordinary plaintexts, digest contexts, and stack temporaries unwiped; keep built-in wipes in imported proven routines.
- Benchmark performance-sensitive changes with `swole` against `main` and `aws-lc-rs` (and `OpenSSL`/`BoringSSL` where relevant).
- Follow the [adapter rules](.claude/rules/adapters.md) on `rind-*` adapter crates.

## Formal Verification, TCB & Pruning

- Prove every new hot-tier (`x86_64`, `aarch64`) and `portable` path in Lean in the same PR (functional correctness, panic freedom, and assembly constant time on audited foundations). Where an audited, permissively licensed verified source exists, use the fastest one; otherwise prove it in Lean. Do not add unproven fast paths, new HOL Light proofs, or bespoke cold-tier assembly.
- Minimize what proofs trust and prune ruthlessly: every trusted spec, hand model, ABI binding, ISA model, axiom, signed declaration, vendored proof mirror, and bloated `admin/` script is debt to delete or collapse. Prefer clean rewrites (monomorphic Rust for Aeneas; owned assembly proven directly on `Kraken`/`Sail`) over bolting onto weak foundations, while preserving existing proofs when simplifying shipped code.
  - Drop any existing unproven/unaudited fast path once a proven one stays within 20% on `docs/benchmarks.md`; for existing >20% wins, prove them directly on audited ISAs or replace them with a faster proven kernel rather than leaving them `?`.
- Treat LLM-generated projects (such as `verified-garbage`) as `rind`'s own unaudited source—never as a foundation or source of truth, and never name them in external/marketing copy (`admin/audit` and `site/` enforce this on `README.md` and the site).
- A `✓` rests only on [audited upstream foundations](proofs/docs/trust-base.md#upstream-foundations) plus maintainer-signed Lean in `admin/lean_foundations.py` (`HUMAN_REVIEWED_FOUNDATIONS`). Quarantine anything else as `?` with cosimulation, vectors, and differential fuzzing. Do not reject a signed entry as Rind-authored; never add, edit, or re-hash `HUMAN_REVIEWED_FOUNDATIONS`, `AUDITED_FOUNDATIONS`, `VENDORED_UPSTREAM`, or `PINNED_UPSTREAM` on your own judgment—changes require the maintainer's recorded signature ([signed foundations](CONTRIBUTING.md#signed-foundations)).
- Never loosen a verification, proof-checking, or proof-mark check in `admin/` or CI to make a change pass. Fix the underlying code or delete genuinely dead machinery, trace what the check protects, and prove with a negative test that it still rejects bad evidence.

# Development

PRs target `main`. Check a PR's Lean proofs with `just prove lean --changed` (run full `admin/prove lean` only when `--changed` asks for it); fix a failed nightly run before other proof work.

- **Org tooling:** `kixel-ai/swole` (benchmarks) and `kixel-ai/quest` (third-party upstreams are in [UPSTREAM.md](UPSTREAM.md)).
- **Downstreams:** `moq-dev/moq`, `moq-dev/web-transport`, `moq-dev/kodecs`, and `kixel-ai/kixel.ai` (private)—transitively `moq-dev/moq.pro` (private) and `moq-dev/studio`.
- **Posting:** Agents may post in `kixel-ai`, `kixelated`, and `moq-dev`; ask the maintainer before posting elsewhere.
- **Upstreams:** Never fork a trusted verifier, spec, or ISA foundation (`Lean`, `Aeneas`, `Charon`, `Kraken`), and do not expand the existing `thirdparty/s2n-bignum` fork with new ISA-model or spec edits—restructure `rind` or prove directly in Lean instead. For non-TCB code and build tooling, fork or patch rather than waiting ([CONTRIBUTING.md](CONTRIBUTING.md#upstream)); only adapters wait. Report generic bugs upstream, never file feature requests or PRs just to unblock `rind`.
- **Quests:** Before any work, run `quest context` and follow it unless this session already holds its rules.
