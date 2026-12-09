# [S] `just check`'s ledger module passes on Windows

## Goal

On native Windows, `just check`'s `ledger` module passes on a correct tree, as it does on Linux, so Windows agents can run it before a push.

## Plan

Found by [kixel-ai/rind#1664](https://github.com/kixel-ai/rind/pull/1664) on main at `c93b1b015`, with `python3` on `PATH` and `PYTHONUTF8=1`:

- `admin/lean-translations-test` runs `admin/lean-translations` directly, which Windows' `CreateProcess` cannot start (`FileNotFoundError`).
- `admin/ledger` runs `admin/proof-quotes` and `admin/prove` directly (`OSError: [WinError 193]`), and reads and writes `proofs/README.md` in the host code page, writing CRLF.

Run the Python scripts through `sys.executable`, and name UTF-8 and LF, as [kixel-ai/rind#1707](https://github.com/kixel-ai/rind/pull/1707) does for `admin/audit`. `admin/ledger check`'s `admin/prove quotes` needs a POSIX shell: on Windows, `bash` may resolve to WSL's, which lacks `python3`, so invoke the one `sh/dispatch.sh` runs under.
