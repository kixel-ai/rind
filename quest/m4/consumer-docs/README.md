# Cold-start consumer docs, migration DX, and verified examples

## Goal

Make `rind` and its compatibility adapters (`rind-ring`, `rind-aws-lc-rs`, `rind-rustls`, and ecosystem adapters) reliably integrable on the first attempt by fresh coding agents and Rust consumers switching from `ring`, `aws-lc-rs`, or `rustls`, using single-sourced, doctested documentation and `/llms.txt`.

Non-goals: duplicating adapter zeroing fixes already owned by [complete-adapter-zeroing](/quest/m0/complete-adapter-zeroing.md); duplicating pre-1.0 API/feature overhauls under [api-cleanup](/quest/m4/api-cleanup/README.md); altering upstream adapter APIs; touching `.github/CODEOWNERS`-protected proof files; or maintaining a non-deterministic live LLM eval harness in-repo (dropped by maintainer decision 2026-12-25 in favor of deterministic CI-checked examples, doctests, and site checks).
