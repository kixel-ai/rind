#!/usr/bin/env bash
# With --test-runtool, rustdoc leaves this unset. Restore the merged Rust
# 2024 harness's usual isolation: it re-execs itself once per example.
export RUSTDOC_DOCTEST_BIN_PATH="${1:?}"
exec timeout --verbose --kill-after=5s 5m "$@"
