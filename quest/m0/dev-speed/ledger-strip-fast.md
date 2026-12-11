# [S] Mask Lean sources in admin/ledger without a per-character loop

## Goal

`admin/ledger check` and `admin/proof-quotes-test`, which `just check`'s `ledger` module runs on proof, ledger, and x86_64 kernel edits (`admin/ledger check` on aarch64 kernel edits too), spend almost all of their 5s and 10.7s in `strip()` in `admin/ledger`. That function masks comments, strings, and escaped names in all 1,315 `proofs/*.lean` files one character at a time. Make each run in about a second, producing the same masked text byte for byte.

## Plan

Measured on 2026-12-10 (found by [kixel-ai/rind#1768](https://github.com/kixel-ai/rind/pull/1768)): under `cProfile`, `proof-quotes-test` spends 13.9s of `tottime` in `strip` itself, plus 7.2s in 45M `str.startswith` calls and 3.1s in 18M `list.append` calls. `lean_files()` takes 26.4s cumulative.

- Have `strip` jump with one compiled regex to the next token that can open a masked span (`--`, `/-`, `«`, `r#*"`, `'`, `"`), copy the text before it in one slice, and scan nested `/- -/` comments with `find` instead of stepping one character at a time.
- Keep the old function as a test oracle in `admin/ledger`'s self-test, and compare the two over every tracked `proofs/*.lean` plus edge-case fixtures: nested and unterminated comments, raw strings with `#`, char literals beside identifiers ending in `'`, and `«»` names.
- Record before and after wall times for `python3 admin/ledger check` and `python3 admin/proof-quotes-test` in the PR.
