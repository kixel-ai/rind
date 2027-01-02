# [S] Restore clickable alloc intra-doc links without breaking no-alloc rustdoc

## Goal

Restore clickable `alloc` intra-doc links in `rind/src/` (item 5 of [#3337](https://github.com/kixel-ai/rind/issues/3337), regressed by [PR #3312](https://github.com/kixel-ai/rind/pull/3312) `22e9c5b6f9`) without breaking `cargo doc -p rind --no-default-features` (`RUSTDOCFLAGS='--deny warnings'`, `sh/tasks/rs-extended.sh:69-73`) or relying on versioned `https://docs.rs/rind/latest/...` fallback URLs:

- Replace `rind/src/lib.rs:79-90`'s hardcoded `https://docs.rs/rind/latest/rind/...` reference-link block (`[`hpke`]`, `[`kem`]`, `[`rsa`]`, `[`KeyPair`]`, `[`KeyPair::from_pkcs8`]`, `[`encoding::Pkcs8`]`, `[`encoding::Spki`]`) so default/`--features alloc` builds resolve native intra-doc links and `--no-default-features` builds render clean plain code spans offline and version-independently.
- Restore clickable ``[`Self::to_pkcs8`]`` intra-doc links when `feature = "alloc"` is enabled at `rind/src/high/signature/ecdsa.rs:722-745` (`to_scalar` and `to_sec1`) and `rind/src/high/signature/ed25519.rs:184-190` (`to_seed`), and check whether `rind/src/high/digest.rs:88-93` (whose `pub static SHA1` and line 92 are deleted by open [PR #3152](https://github.com/kixel-ai/rind/pull/3152)) has any surviving `rsa::verify::legacy` doc link after `#3152` lands.

Non-goals: implementing items 1–4 of [#3337](https://github.com/kixel-ai/rind/issues/3337) (already handled in open [PR #3359](https://github.com/kixel-ai/rind/pull/3359)), weakening `sh/tasks/rs-extended.sh:69-73`'s `--no-default-features` rustdoc warning gate, or changing any Rust public API or Lean proof behavior.

## Plan

Decided 2027-01-02 (Orchestrator, `/quest-import` [#3337](https://github.com/kixel-ai/rind/issues/3337)): ✅ track item 5 as a standalone `[S]` `m4` quest waiting on [PR #3359](https://github.com/kixel-ai/rind/pull/3359) (which covers items 1–4) and [PR #3152](https://github.com/kixel-ai/rind/pull/3152) (which edits `rind/src/lib.rs`, `rind/src/high/digest.rs`, and `rind/src/high/signature/ecdsa.rs` and deletes `pub static SHA1` / `digest.rs:92`), because editing `ecdsa.rs` and `ed25519.rs` triggers `just prove lean --changed` across 10–11 extraction groups (`admin/lean-modules:358` `extraction_owners()`) and should not drag Lean proof gates onto `#3359`'s site PR (rejected: bundling all 5 items into one fix PR; editing `lib.rs`/`digest.rs`/`ecdsa.rs` immediately ahead of `#3152`).

Settled doc-rendering approach: do **not** leave bare ``[`item`]`` references in doc comments when a `#[cfg_attr(feature = "alloc", doc = "[`item`]: ...")]` reference definition is omitted under `not(feature = "alloc")`, because rustdoc renders unresolved reference links as literal brackets (`[hpke]`, `[Self::to_pkcs8]`) in HTML. Instead, split each affected `//!` or `///` line cleanly with paired `#[cfg_attr(feature = "alloc", doc = "...")]` and `#[cfg_attr(not(feature = "alloc"), doc = "...")]` attributes—clickable intra-doc links when `feature = "alloc"` is enabled, and plain code spans without `docs.rs/latest` URLs when `not(feature = "alloc")`—so both builds render clean, offline, version-independent HTML under `RUSTDOCFLAGS='--deny warnings'`.

Implementation steps:

1. **Re-verify the four sites after `#3359` and `#3152` land:**
   - Confirm `rind/src/high/digest.rs:88-93` (`pub static SHA1` was removed by [PR #3152](https://github.com/kixel-ai/rind/pull/3152); check whether its replacement doc comment on `legacy::Sha1` still mentions `rsa::verify::legacy`).
   - Re-check `rind/src/lib.rs:30-90`, `rind/src/high/signature/ecdsa.rs:722-745` (accounting for any line shifts from `#3152` or [monomorphic-ecdsa](/quest/m0/monomorphic-ecdsa.md)), and `rind/src/high/signature/ed25519.rs:184-190`.
2. **Switch to paired `cfg_attr` doc lines:**
   - Remove the `not(feature = "alloc")` `https://docs.rs/rind/latest/...` reference block at `rind/src/lib.rs:79-90` and replace the affected front-page lines referencing `hpke`, `kem`, `rsa`, `KeyPair`, `KeyPair::from_pkcs8`, `encoding::Pkcs8`, and `encoding::Spki` with paired `#[cfg_attr(feature = "alloc", doc = "...")]` / `#[cfg_attr(not(feature = "alloc"), doc = "...")]` lines.
   - Apply the same paired `#[cfg_attr(..., doc = "...")]` pattern for ``[`Self::to_pkcs8`]`` vs `` `to_pkcs8` `` in `rind/src/high/signature/ecdsa.rs` (`to_scalar`, `to_sec1`) and `rind/src/high/signature/ed25519.rs` (`to_seed`), plus `rind/src/high/digest.rs` if a surviving `rsa::verify::legacy` reference remains.
3. **Verify rendered HTML, Lean proofs, and CI:**
   - Run both `sh/tasks/rs-extended.sh:69-73` rustdoc commands:
     - `RUSTC_WORKSPACE_WRAPPER='' RUSTDOC="$PWD/sh/rustdoc-docsrs.sh" RUSTDOCFLAGS='--deny warnings' cargo doc -p rind --no-deps --locked --profile test-fast`
     - `RUSTC_WORKSPACE_WRAPPER='' RUSTDOC="$PWD/sh/rustdoc-docsrs.sh" RUSTDOCFLAGS='--deny warnings' cargo doc -p rind --no-default-features --no-deps --locked --profile test-fast`
   - Inspect rendered HTML under `target/doc/rind/` for both builds to confirm clickable `<a href=...>` intra-doc links with default features, zero `docs.rs/rind/latest` URLs, and zero literal unresolved `[...]` brackets under `--no-default-features`.
   - Run `just prove lean --changed` on an Azure Linux host (`azure-x64` or `azure-arm`, per fleet rules) covering any edited `rind/src/high/*.rs` file (10–11 extraction groups in `admin/lean-modules`), plus `just ci`. Record `quest pr caused-by` against [PR #3312](https://github.com/kixel-ai/rind/pull/3312).

## Hosts

- linux - runs `cargo doc` HTML checks, `just prove lean --changed` (on `azure-x64` or `azure-arm` for `rind/src/high/*.rs` edits), and `just ci`

## Waiting

- kixel-ai/rind: [PR #3359](https://github.com/kixel-ai/rind/pull/3359) lands on `main`, completing items 1–4 of [#3337](https://github.com/kixel-ai/rind/issues/3337) so this quest closes the remaining item cleanly. Check with `gh pr view 3359 --repo kixel-ai/rind --json state`.
- kixel-ai/rind: [PR #3152](https://github.com/kixel-ai/rind/pull/3152) ([monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md)) lands on `main`, updating `rind/src/lib.rs`, `rind/src/high/signature/ecdsa.rs`, and deleting `pub static SHA1` / `rind/src/high/digest.rs:92`. Check with `gh pr view 3152 --repo kixel-ai/rind --json state`.

## Closes

- [#3337](https://github.com/kixel-ai/rind/issues/3337)

## Related

- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - open PR `#3152` modifying `rind/src/lib.rs`, `rind/src/high/digest.rs`, and `rind/src/high/signature/ecdsa.rs`
- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m0/monomorphic-ecdsa.md) - also edits `rind/src/high/signature/ecdsa.rs`
