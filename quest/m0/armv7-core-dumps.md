# [XS] just armv7 leaves no qemu core dumps in the checkout

## Goal

A passing `just armv7` run leaves no `rind/qemu_rind-*.core` files: on 2026-12-12 one left six 21 MB untracked cores in `rind/` (two per CPU tier), from tests whose child process aborts as expected under qemu-user. Find the tests that dump them and stop the dumps where they start (such as `ulimit -c 0` in `sh/armv7.sh`, or qemu's own core-dump switch), so they neither fill the disk nor risk a `git add -A` committing them.
