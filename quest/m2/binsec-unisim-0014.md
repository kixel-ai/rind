# [S] BINSEC decodes vinsertf128 without a stub

## Goal

The flake builds BINSEC against unisim_archisec 0.0.14, and `admin/ct-binsec`'s `STUBS` no longer stubs `vinsertf128`, nor any other instruction 0.0.14 decodes, with every `ct_binsec_*` harness still passing on x86_64 and aarch64. The `UPSTREAM.md` entry "BINSEC cannot decode instructions `admin/ct-binsec` stubs" lists only what still needs a stub.

## Plan

The upstream triage of 2026-12-09 found unisim_archisec 0.0.14 decodes `vinsertf128`; the flake's nixpkgs has 0.0.13. Override `ocaml.unisim_archisec` in the flake's `binsec` to 0.0.14, then empty `STUBS` one instruction at a time, as the entry's reproduction does, to find which stubs 0.0.14 makes unneeded. `cnt` still needs its stub until [binsec/binsec#72](https://github.com/binsec/binsec/issues/72) is fixed, as it lifts wrongly on 0.0.14 too.
