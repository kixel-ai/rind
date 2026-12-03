#!/usr/bin/env bash
# Exercise release receipts without a registry, credentials, or GitHub.
set -euo pipefail

scripts=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
cd "$fixture"
export FIXTURE="$fixture"
mkdir sh bin registry
cp "$scripts"/release.sh sh/
while IFS= read -r variable; do unset "$variable"; done < <(git rev-parse --local-env-vars)
git init -q --template=
git -c user.name=Test -c user.email=test@example.com commit -qm 'Release base' --allow-empty --no-gpg-sign
before=$(git rev-parse HEAD)
git -c user.name=Test -c user.email=test@example.com commit -qm 'Release' --allow-empty --no-gpg-sign
release=$(git rev-parse HEAD)
export RELEASE_COMMIT="$release"
cp "$scripts"/cargo-publish.sh sh/
git add sh
git -c user.name=Test -c user.email=test@example.com commit -qm 'Workflow fix' --no-gpg-sign
start=$(git rev-parse HEAD)

archive() {
    local name=$1 dirty=$2
    mkdir -p "contents/$name-1.0.0"
    jq -nc --arg sha1 "$release" --argjson dirty "$dirty" \
        '{git: ({$sha1} + if $dirty then {$dirty} else {} end)}' \
        >"contents/$name-1.0.0/.cargo_vcs_info.json"
    tar -czf "registry/$name-1.0.0.crate" -C contents "$name-1.0.0"
}
archive clean false
archive manual false
archive dirty true
archive next false
archive indexed-late false

cat >bin/cargo <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
[[ "$1" == publish ]] || exit 0
name=$3
if [[ "${4:-}" == --dry-run ]]; then exit 0; fi
stage="$CARGO_BUILD_BUILD_DIR/package/tmp-crate"
mkdir -p "$stage"
cp "$FIXTURE/registry/$name-1.0.0.crate" "$stage/"
if [[ "$name" == manual ]]; then
    # Simulate a version that appeared in the registry during publishing.
    echo 'error: crate version `1.0.0` is already uploaded' >&2
    exit 101
fi
printf '    \033[1m\033[32mUploaded\033[0m %s v1.0.0 to registry `crates-io`\n' "$name" >&2
if [[ "$name" == indexed-late ]]; then
    echo 'error: crates.io index check failed after upload' >&2
    exit 101
fi
EOF
cat >bin/release-plz <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
if [[ "$1" == release-pr ]]; then exit 0; fi
[[ "$(git rev-parse HEAD)" == "$RELEASE_COMMIT" ]] || exit 0
"$CARGO" metadata
case "$ATTEMPT" in
    first)
        "$CARGO" publish --package manual --dry-run
        "$CARGO" publish --package clean
        "$CARGO" publish --package manual
        ;;
    retry) "$CARGO" publish --package next ;;
    index-error) "$CARGO" publish --package indexed-late ;;
esac
EOF
cat >bin/curl <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
[[ $# == 6 && "$6" != *'/manual-'* && "$6" == https://static.crates.io/crates/* ]]
cp "$FIXTURE/registry/${6##*/}" "$5"
EOF
chmod +x bin/*
unset CARGO
export PATH="$fixture/bin:$PATH" GITHUB_TOKEN=fixture

# A failed step leaves its earlier successful upload available to a retry.
status=0
CRATE_PUBLICATIONS="$fixture/first.jsonl" ATTEMPT=first bash sh/release.sh "$before" || status=$?
[[ "$status" == 101 && "$(git rev-parse HEAD)" == "$start" ]]
CRATE_PUBLICATIONS="$fixture/retry.jsonl" ATTEMPT=retry bash sh/release.sh "$before"
status=0
CRATE_PUBLICATIONS="$fixture/index.jsonl" ATTEMPT=index-error bash sh/release.sh "$before" || status=$?
[[ "$status" == 101 && "$(git rev-parse HEAD)" == "$start" ]]
jq -es 'length == 1 and .[0].name == "indexed-late"' index.jsonl >/dev/null
[[ "$("$scripts/released-crates.sh" </dev/null)" == '[]' ]]
jq -c '. + {run:"50", attempt:"1", event:"push"}' first.jsonl >first-attempt.jsonl
jq -c '. + {run:"50", attempt:"2", event:"push"}' retry.jsonl >retry-attempt.jsonl
first=$("$scripts/released-crates.sh" <first-attempt.jsonl)
retry=$("$scripts/released-crates.sh" <retry-attempt.jsonl)
both=$(cat first-attempt.jsonl retry-attempt.jsonl | "$scripts/released-crates.sh")
jq -e --arg commit "$release" 'length == 1 and .[0].commit == $commit and .[0].crates[0].name == "clean" and
    (.[0].crates | length == 1)' <<<"$first" >/dev/null
jq -e '[.[].crates[].name] == ["next"]' <<<"$retry" >/dev/null
jq -e '[.[].crates[].name] | sort == ["clean", "next"]' <<<"$both" >/dev/null
jq -e 'map(.attempt) == ["1", "2"]' <<<"$both" >/dev/null

crates=$(jq -c '[.[].crates[]]' <<<"$both")
"$scripts/download-released-crates.sh" "$release" verified <<<"$crates"
cmp registry/clean-1.0.0.crate verified/clean-1.0.0.crate
cmp registry/next-1.0.0.crate verified/next-1.0.0.crate
[[ ! -e verified/manual-1.0.0.crate ]]

# Same crate identity and source SHA, different registry bytes.
printf 'different bytes\n' >contents/clean-1.0.0/changed
tar -czf registry/clean-1.0.0.crate -C contents clean-1.0.0
if "$scripts/download-released-crates.sh" "$release" wrong <<<"$crates" 2>wrong.log; then exit 1; fi
grep -q 'does not match the publication receipt' wrong.log
[[ ! -e wrong/clean-1.0.0.crate ]]

# Even a receipt for the exact bytes cannot authorize a dirty archive.
digest=$(sha256sum <registry/dirty-1.0.0.crate)
dirty=$(jq -nc --arg sha256 "${digest%% *}" '[{name: "dirty", version: "1.0.0", $sha256}]')
if "$scripts/download-released-crates.sh" "$release" rejected <<<"$dirty" 2>dirty.log; then exit 1; fi
grep -q 'missing, dirty, or mismatched VCS metadata' dirty.log
[[ ! -e rejected/dirty-1.0.0.crate ]]
