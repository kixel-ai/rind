# [XS] Maintainer reviews and hash-pins the foundations of today's live ✓ entries

**For the maintainer.** Run `just foundations` on `azure-arm` or `azure-x64` and open `.tmp/foundations.md`.

1. Read its blocks in order. Each shows one declaration, what to compare it with, and what it helps finish. Ask only whether its own text says what its source does, since what it rests on comes earlier.
2. Tell an agent which blocks you accept, by name and targets (block numbers change), with the commit at the top of the list. Say what is wrong with any other. Stop anywhere: signatures can land before the ✓ entry they help finish.
3. The agent writes your entries and digests in a pull request a bot account opens. **Your approval of it is the signature.** Run `just foundations` again for what is left.

Reading can start now.

## Goal

Without waiting on ABI axioms, the maintainer reviews and signs off in `HUMAN_REVIEWED_FOUNDATIONS` (via a bot-opened PR approved by `@kixelated` with no merge-queue App bypass) every non-upstream Lean item reached by today's five live `✓` entries (`aarch64 x25519-ecdh`, `aarch64 sha3`, `x86_64 sha3` added by [kixel-ai/rind#2542](https://github.com/kixel-ai/rind/pull/2542), `portable sha3`, and `md5` on every architecture, which [kixel-ai/rind#2494](https://github.com/kixel-ai/rind/pull/2494) cleared and which reaches no HOL Light axiom): the six generated HOL Light axioms (`aarch64` `curve25519_x25519`, `curve25519_x25519base`, `bignum_eq`, `sha3_keccak_f1600`, `sha3_keccak_f1600_alt`, and `x86_64` `sha3_keccak_f1600`), their reached transliterated specs (`HolX25519`, `Keccak`, and MD5's), and their reached slice of `Rind/Core.lean` and `Dispatch.lean`.

Non-goals: signing off the remaining wave of tiny specs, `ReuseCache`, or collapsed ABI call axioms (tracked in [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)), or reviewing ISA models or any of `Rind.Der` beyond the stand-ins and shims in `Rind.Der.FunsExternal`.

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ split immediate human sign-off for today's live `✓` entries away from `quarantine-layout` and ABI axioms so our live `✓` marks carry real maintainer signatures over their generated HOL axioms and reached specs/shims right away (rejected: holding all sign-off behind `quarantine-layout`).

Decided 2026-12-23 (maintainer): ✅ allow this one file. X25519 reads its keys through `Rind.Der`, whose theorems name 44 declarations in `Rind.Der.FunsExternal`: 42 `opaque` stand-ins for encoders and `Debug` impls, which say nothing about what they return, and the shims `low::ct::into_public` and `low::ct::is_zero`. They may be signed as `core-or-shim`, since they state no DER rule, and `unsignable` in `admin/lean_foundations.py` still refuses every other `Rind.Der` module and any other kind of declaration in that file (rejected: restructuring X25519's theorems so they never reach it; dropping X25519's `✓` until `Rind.Der` is grounded).

Decided 2026-12-24 ([maintainer](https://github.com/kixel-ai/rind/issues/2684#issuecomment-8031550446)): ✅ an `opaque` stand-in needs no signature where the replay finds its type to be exactly the one Aeneas generates, which spares 156 of 342. One that makes a claim, as `rind.reuseCache.contract` does, still needs one (rejected: signing each).

Decided 2026-12-29 ([maintainer](https://github.com/kixel-ai/rind/pull/3194)): ✅ exempt non-template, kernel-verified same-Rust-path type-isomorphism bridges between Aeneas copies of identical Rust types (`DerLink` enum/struct/container conversions such as `asn1ErrOfDer`, `oidOfDer`, `resultOfDer`) and compiler-generated theorem-inline matchers (`random_spec.match_1`) from manual signing, while keeping Aeneas external function forwarders (`sec1.decode`, `pkcs8.decode_curve`, `id_X25519`), direct aliases, type models, and enum selectors signed (rejected: signing boilerplate variant-to-variant type bridges; rejected: exempting direct aliases or external forwarders that could diverge by target `cfg`).

Decided 2026-12-29 ([maintainer](https://github.com/kixel-ai/rind/pull/3194)): ✅ after reviewing the rendered `/rigor/reviews` page, `@kixelated` authorized opening and landing [PR #3194](https://github.com/kixel-ai/rind/pull/3194) directly as `@kixelated` via `quest pr land --pick`, waiving the bot-author GitHub approval record for this PR because the host only holds `@kixelated`'s GitHub token (rejected: waiting to provision a separate bot token).

**State** ([PR #2593](https://github.com/kixel-ai/rind/pull/2593)). [Signed foundations](/CONTRIBUTING.md#signed-foundations) holds the rules. The 27 theorems behind the five entries are in `AWAITING_HUMAN_REVIEW` (`admin/lean_foundations.py`), so they keep their `✓` unsigned; any other `✓` is refused until its foundations are signed. One signature covers every target's identical copy.

- A signature may precede its ✓ (maintainer, 2026-12-24; rejected: waiting until a whole entry is signed). Once an entry has all of its signatures, the PR that adds the last removes its theorems from `AWAITING_HUMAN_REVIEW`, which then need them. The last such PR deletes the list with the code that reads it.
- Write an entry only for a declaration the maintainer accepted by name and targets, and only while its text is what the commit they gave shows. Hand back any whose text changed since.
- `python3 admin/lean_dependencies.py --foundations .tmp/prove/foundations/dependencies` prints the digests, after `just foundations`.
- Open a bot-authored PR populating `HUMAN_REVIEWED_FOUNDATIONS` with the verified reviewer (`@kixelated`), review date, upstream links/pins, and transitive-closure SHA-256 digests for every non-upstream Lean item in those five closures.
- Have `@kixelated` inspect each declaration against its upstream theorem/spec/Rust source, record approval on the bot-opened PR in GitHub, and refresh `benchmarks/lean-proofs.json`, `benchmarks/verified.toml`, and `docs/benchmarks.md` (keeping compatible with [replayed upstream proofs](/proofs/docs/hol-light.md#replayed-upstream-proofs)).

## Role

- advice - human review of the exact axiom, spec, and shim closures behind live `✓` entries

## Waiting

- Maintainer (action): inspect the six generated HOL Light axioms, transliterated specs (`HolX25519`, `Keccak` and MD5's), and `Core.lean` and dispatch shims behind today's five live `✓` entries. Approve their transitive hashes in `HUMAN_REVIEWED_FOUNDATIONS` on a bot-opened PR. Verify that GitHub records `@kixelated`'s approval and `admin/ledger check` passes with the signed hashes.

## Related

- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - covers tiny specs, `ReuseCache`, and collapsed ABI rules
