# Eliminate stale and duplicated agent prose and encode checkable rules mechanically

## Goal

Remove stale, contradictory, and duplicated prose across `kixel-ai/rind` (`AGENTS.md`, `CONTRIBUTING.md`, `REVIEW.md`, `docs/`, `UPSTREAM.md`, `proofs/docs/`, and `rind-aws-lc-rs/README.md`) and replace prose reminders with mechanical checks in `admin/` lints, `site/scripts/check.ts`, and GitHub workflows—improving agent accuracy, onboarding speed, and PR diff hygiene.

Non-goals: duplicating in-flight `ci-diet` (`TESTING.md`, coverage/Kani/spec-fuzz/timing), `repo-layout`, `expect-guard`, `adapter-zeroing-and-ct-doc-sync`, Sail/ArmPilot wording, or `dev-shell-exec` work; changing `rind`'s public Rust API; or modifying `kixel-ai/quest`'s own shipped prose.
