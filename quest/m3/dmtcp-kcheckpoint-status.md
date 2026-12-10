# [XS] admin/prove trusts dmtcp_command --kcheckpoint's exit status

## Goal

`admin/prove`'s `session_image` fails when `dmtcp_command --kcheckpoint` exits nonzero, rather than ignoring the status and requiring the checkpoint file. The `UPSTREAM.md` entry "dmtcp_command fails a checkpoint that succeeds" goes.

## Plan

DMTCP 4.2.0 still exits 2 after a checkpoint that succeeded; DMTCP's `main` fixes it (checked at 8678983d67 on 2026-12-09). Once a release with the fix is in the flake's nixpkgs, rerun the entry's reproduction to confirm it exits 0, then drop the `|| true` and its comment, keeping the check that the checkpoint file exists.

## Waiting

- dmtcp/dmtcp: a release after 4.2.0 whose `dmtcp_command --kcheckpoint` exits 0 once it has checkpointed and killed the computation, in the flake's nixpkgs (check: `nix eval --raw --inputs-from . nixpkgs#dmtcp.version`, 4.1.1 on 2026-12-09, then the entry's reproduction).
