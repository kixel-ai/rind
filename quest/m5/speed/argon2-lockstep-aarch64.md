# [XS] Argon2id's lockstep prefetching holds up on Apple silicon

## Goal

The paired Argon2id bench on `mini` (aarch64, Apple silicon) shows whether [kixel-ai/rind#1859](https://github.com/kixel-ai/rind/pull/1859)'s lockstep lane stepping and `prfm pldl1keep` prefetching speed up or at least don't regress `argon2id_64MiB_t3_p4::rind` and `argon2id_16MiB_t1_p1::rind`, recorded on #1859. #1859 landed on its x86_64 measurements (-9% to -22% at 64 MiB t=3 p=4) because `mini` refused the agent's SSH key.

## Plan

- Bench #1859's merge commit against its parent (`<merge>^1`), RustCrypto's rows as the control.
- If either rind row regresses beyond swole's noise interval, measure the aarch64 prefetch as `pldl1strm` (the existing `cpu::prefetch_ro`) and as a no-op on `mini`, and ship the fastest in this quest's PR.

## Waiting

- Maintainer (PC): run the paired Argon2 bench on `mini`, which refuses agents' SSH keys; it runs rind's own main-branch code. From a rind checkout on `mini`, in its dev shell, with `<merge>` the merge commit of kixel-ai/rind#1859: `git fetch origin main && git worktree add --detach .tmp/argon2-lockstep <merge> && cd .tmp/argon2-lockstep && nix run .#swole -- bench <merge>^1 -- -p rind-bench --bench argon2`. Verify that `argon2id_64MiB_t3_p4::rind` does not regress, then paste the table on kixel-ai/rind#1859.
