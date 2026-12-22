#!/usr/bin/env bash
# After the replay: install its evidence, render, then report marks, blockers and assumptions in parallel.
set -euo pipefail; cd "$(dirname "$0")/../.."
E=.tmp/prove/kernel-replay/lean-proofs.json
install -m 644 "$E" benchmarks/lean-proofs.json
admin/bench-report render | tail -2
o=.tmp/dev/post; mkdir -p $o
python3 .tmp/dev/opens.py "$E" > $o/opens.txt 2>&1 &
python3 .tmp/dev/cand.py > $o/cand.txt 2>&1 &
bash .tmp/dev/t.sh > $o/fixtures.txt 2>&1 && echo "fixtures ok" >> $o/fixtures.txt &
python3 admin/bench-report-test > $o/bench.txt 2>&1 || echo "bench-report-test FAILED" >> $o/bench.txt &
git diff origin/main -- docs/benchmarks.md > $o/bench.diff &
wait
for f in opens cand fixtures bench; do echo "== $f"; tail -8 $o/$f.txt | cut -c1-400; done
grep -n "^✓ [0-9]" docs/benchmarks.md
wc -c benchmarks/lean-proofs.json; git status --short | head
