# [XS] Run the ledger check's lean-translations test on Windows

## Goal

`just ci`'s `ledger` module passes on a Windows host. Today `admin/lean-translations-test` runs `admin/lean-translations` with `subprocess.run(["admin/lean-translations", ...])`, which Windows cannot execute (it has no shebang support), so the module fails with `FileNotFoundError` on every Windows run, as found while checking [kixel-ai/rind#1716](https://github.com/kixel-ai/rind/pull/1716).

## Plan

Run the script through the current interpreter (`[sys.executable, "admin/lean-translations", ...]`), and fix any other direct script execution the module reaches on Windows the same way.
