#!/usr/bin/env bash
set -euo pipefail

root=$PWD
source sh/doctest-env.sh

count_runtools() {
    local encoded=$1 count=0 flag
    while [[ -n "$encoded" ]]; do
        if [[ "$encoded" == *$'\x1f'* ]]; then
            flag=${encoded%%$'\x1f'*}
            encoded=${encoded#*$'\x1f'}
        else
            flag=$encoded
            encoded=
        fi
        [[ "$flag" == --test-runtool ]] && ((count += 1))
    done
    printf '%s' "$count"
}

for case_name in scheduler-on scheduler-off rs-extended direct-rustdoc; do
    case "$case_name" in
        scheduler-on) MBX_SCHEDULER_TESTS=1 ;;
        *) MBX_SCHEDULER_TESTS=0 ;;
    esac
    CARGO_ENCODED_RUSTDOCFLAGS=$'--deny\x1fwarnings\x1f--test-runtool\x1fold\x1f--test-runtool-arg\x1fold-arg'
    doctest_env "$root/sh/doctest.sh"
    [[ "$MBX_SCHEDULER_TESTS" == 0 ]]
    [[ $(count_runtools "$CARGO_ENCODED_RUSTDOCFLAGS") == 1 ]]
    [[ "$CARGO_ENCODED_RUSTDOCFLAGS" == *"$root/sh/doctest.sh"* ]]
done

fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
cat >"$fixture/doctest" <<'EOF'
#!/usr/bin/env bash
printf '%s\n' ran >"${DOCTEST_MARK:?}"
EOF
chmod +x "$fixture/doctest"
DOCTEST_MARK="$fixture/ran" bash sh/doctest.sh "$fixture/doctest"
[[ -s "$fixture/ran" ]]
