# [S] Fix mbx cargo shim outside rind's Nix dev shell

## Goal

On hosts with `mbx` installed, invoking `cargo` outside rind's Nix dev shell through `~/.local/share/mbx/bin` no longer fails with "could not find the real Cargo", while `nix develop` continues building through `mbx`'s compile cache via `flake.nix`'s `mbx-shim` hook. Hosts without `mbx` behave as today.

## Plan

Found on 2026-11-12 while measuring agent build times on fedora, nixos, and desktop:

- `flake.nix`'s `mkDevShell` already runs an `mbx-shim` hook that puts the shim first in every dev shell, nested ones included, on any host with a shim.
- What remains here: outside the dev shell the shim fails with "could not find the real Cargo" (seen 18 times in desktop's transcripts). Reproduce it, report the bug upstream (asking the maintainer before posting outside the orgs `AGENTS.md` lists), and work around or patch it locally or in `kixel-ai/dotfiles` so `cargo` works both inside and outside `nix develop` with `mbx stats` showing hits.
