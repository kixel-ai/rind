#!/usr/bin/env bash
# Run Kani's bounded panic-freedom harnesses, the `#[kani::proof]` functions
# under rind/src, in the dev shell's `kani` shell, as quest.toml's nightly
# `kani` task does. Each proves that a hostile-input parser neither panics,
# overflows, nor indexes out of bounds on every input up to its stated bound,
# and the planted ones (`#[kani::should_panic]`) that Kani catches a bug of
# each kind. Bounded runs supplement the Lean `PanicFree` theorems and never
# replace them (quest/m2/tcb/panic-freedom/README.md).
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Every harness Kani should report, so one it silently drops, such as one a
# cfg left out, fails the run.
declared=$(grep -rhE '^\s*#\[kani::proof\]' rind/src | wc -l)
if ((declared == 0)); then
    echo "kani: no #[kani::proof] harness under rind/src" >&2
    exit 1
fi

log=$(mktemp)
trap 'rm -f "$log"' EXIT
start=$SECONDS
# Kani's `--cfg kani` forces the portable backend (rind/build.rs), since it
# checks no assembly.
status=0
cargo kani -p rind --output-format terse 2>&1 | tee "$log" || status=$?
seconds=$((SECONDS - start))

summary=$(grep -E '^Complete - [0-9]+ successfully verified harnesses, [0-9]+ failures, [0-9]+ total\.$' "$log" | tail -n 1 || true)
if [[ -z "$summary" ]]; then
    echo "kani: no summary line after ${seconds}s (exit $status)" >&2
    exit 1
fi
read -r verified failures total < <(sed -E 's/^Complete - ([0-9]+) [^,]*, ([0-9]+) [^,]*, ([0-9]+) .*/\1 \2 \3/' <<<"$summary")
if ((status != 0 || failures != 0 || verified != total || total != declared)); then
    echo "kani: $summary, of $declared declared, exit $status, after ${seconds}s" >&2
    exit 1
fi
echo "kani: $total harnesses verified in ${seconds}s"
