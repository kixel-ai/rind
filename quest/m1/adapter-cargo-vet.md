# [S] Enable cargo-vet supply-chain auditing for all eight published adapters

## Goal

Every published `rind-*` adapter crate (`rind-aws-lc-rs`, `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, `rind-ring`, `rind-rustls`, `rind-str0m`) enforces `criteria = "safe-to-deploy"` in `supply-chain/config.toml` (replacing their current `criteria = []` opt-outs), keeping the existing four `cargo-vet` trust imports and covering remaining transitive dependencies via trusted publishers, reviewed certifications in `supply-chain/audits.toml`, or maintainer-approved exemptions, enforced by `cargo vet --locked` in `just ci`.

Non-goals: retiring any of the eight published adapters, adding new external `cargo-vet` trust roots (such as `embark-studios`), or enforcing `cargo vet` on unpublished benchmark/fuzz crates (`rind-bench`, `fuzz`).

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ keep all 8 published adapters, enable `cargo-vet` (`criteria = "safe-to-deploy"`) across all of them, and keep the existing four `cargo-vet` audit imports (certifying remaining uncovered adapter dependencies directly in `rind`'s own audits rather than adding `embark-studios`) (rejected: leaving adapter dependencies unvetted; adding `embark-studios` as a trust root; retiring `rind-object-store`, `rind-rcgen`, or `rind-aws-lc-rs`).

- Change `[policy.rind-*]` in `supply-chain/config.toml:24-75` from `criteria = []` to `criteria = "safe-to-deploy"` for all 8 published adapters.
- Run `cargo vet` against the existing four imported audit sources into `supply-chain/imports.lock` to identify remaining unaudited transitive adapter dependencies.
- For each uncovered crate: certify via `cargo vet inspect` / `cargo vet diff` in `supply-chain/audits.toml` or add a bounded publisher trust where appropriate; ask maintainer approval before adding any new standing `[[exemptions.*]]` entry (and prune any existing exemptions among the 36 in `supply-chain/config.toml:122-264` that existing imported audits now cover).
- Update `SECURITY.md:58-60` and `docs/audit/overview.md` to state that `cargo vet` covers `rind` and all published adapters.
- **Validation:** `cargo vet --locked` and `just ci` pass cleanly.

## Related

- [Take what rind's upstreams changed since their pins](/quest/m1/upstream-updates.md) - recurring dependency & vet maintenance
