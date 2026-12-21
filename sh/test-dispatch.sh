#!/usr/bin/env bash
# Exercise `just ci`'s task selection and quest.toml's agreement with the
# dispatcher and the site, without touching the caller's checkout.
set -euo pipefail

root=$PWD

# Every quest.toml task runs a step sh/dispatch.sh has.
while IFS= read -r task; do
    grep -qE "^        ([a-z]+:[a-z-]+ \| )?(check|task):${task}[ )|]" sh/dispatch.sh || {
        echo "quest.toml's $task task has no step in sh/dispatch.sh" >&2
        exit 1
    }
done < <(python3 -c 'import tomllib; print("\n".join(tomllib.load(open("quest.toml", "rb"))["tests"]))')

# A Cargo task's paths select it, so they must cover every member crate.
cargo metadata --format-version 1 --no-deps --locked |
    jq -r --arg root "$PWD/" '.packages[].manifest_path | ltrimstr($root)' |
    python3 -c '
import fnmatch, sys, tomllib
manifests = sys.stdin.read().split()
for name, task in tomllib.load(open("quest.toml", "rb"))["tests"].items():
    if task.get("workspace") != "cargo" and name != "msrv":
        continue
    for manifest in manifests:
        if not any(manifest.startswith(p) if p.endswith("/") else fnmatch.fnmatch(manifest, p) for p in task["paths"]):
            sys.exit(f"quest.toml task {name}: no path selects {manifest}")
'

# Only the CI shell inputs and the deploy workflow differ between the two filters.
python3 - <<'EOF'
import pathlib, subprocess, sys, tomllib
workflow = ".github/workflows/site-deploy.yml"
deploy = set(subprocess.check_output(["yq", ".on.push.paths[]", workflow], text=True).splitlines())
paths = set(tomllib.load(open("quest.toml", "rb"))["tests"]["site"]["paths"])
listed = {line for line in pathlib.Path("site/inputs.txt").read_text().splitlines() if line and not line.startswith("#")}
for source, actual, extra in [
    ("quest.toml site", paths, {"site/", "sh/site.sh", "flake.nix", "flake.lock", ".github/actions/nix/"}),
    (workflow, deploy, {"site/**", workflow}),
]:
    if diff := actual ^ (listed | extra):
        sys.exit(f"{source} paths disagree with site/inputs.txt: {sorted(diff)}")
EOF

# The merge queue runs this under its own CHECK_QUEUE and CHECK_MODULES, which
# each case below sets for itself.
unset CHECK_QUEUE CHECK_MODULES

# Ledger selection must include every hand-model quote input, while ordinary
# documentation edits remain outside the quote-check scope.
python3 - <<'EOF'
import re
line = next(line for line in open("sh/dispatch.sh") if line.startswith("module ledger "))
pattern = line.split("'", 2)[1]
guard = next(line for line in open("sh/dispatch.sh") if "grep -qE" in line and "admin/check-hand-model-quotes" in line)
quote_pattern = guard.split("'", 2)[1]
for path in ("rind/src/high/digest.rs", "rind-low/src/low/generic/zeroise.rs", "proofs/Rind/X86_64/Digest.lean",
             "admin/check-hand-model-quotes", "admin/check-quote.sh"):
    assert re.search(pattern, path), path
    assert re.search(quote_pattern, path), path
for path in ("docs/architecture.md", "rind-tests/tests/api.rs"):
    assert not re.search(pattern, path), path
EOF

fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
mkdir "$fixture/sh" "$fixture/bin"
# Cargo accepts a compatible range on a path dependency. A published rind
# must still require exactly its own version of rind-low.
mkdir -p "$fixture"/{rind,rind-low}/src
cp sh/build-rs-copies.sh "$fixture/sh/"
touch "$fixture"/{rind,rind-low}/{build.rs,src/lib.rs}
echo 'workspace.members = ["rind", "rind-low"]' >"$fixture/Cargo.toml"
printf 'package.name = "rind-low"\npackage.version = "1.0.0"\n' >"$fixture/rind-low/Cargo.toml"
for req in '=1.0.0' '^1.0.0' '=1.0.1'; do
    cat >"$fixture/rind/Cargo.toml" <<EOF
package.name = "rind"
package.version = "1.0.0"
dependencies.rind-low = { path = "../rind-low", version = "$req" }
dev-dependencies.rind-low = { path = "../rind-low" }
EOF
    if [[ $req == '=1.0.0' ]]; then
        "$fixture/sh/build-rs-copies.sh"
    elif "$fixture/sh/build-rs-copies.sh" 2>"$fixture/error" || ! grep -q 'exactly' "$fixture/error"; then
        echo "expected rind-low $req to fail the version check" >&2
        exit 1
    fi
done
rm -r "$fixture"/{rind,rind-low,Cargo.toml}

# The browser fixture builds exactly the adapters the version check knows.
# Use real Cargo metadata, but record the clippy selection instead of building.
cat >"$fixture/bin/cargo" <<'EOF'
#!/usr/bin/env bash
if [[ $1 == metadata ]]; then exec "$REAL_CARGO" "$@"; fi
[[ $1 == clippy ]] || exit 1
printf '%s\n' "$@" | awk 'take { print; take=0 } $0 == "-p" { take=1 }'
EOF
chmod +x "$fixture/bin/cargo"
real_cargo=$(command -v cargo)
REAL_CARGO="$real_cargo" PATH="$fixture/bin:$PATH" ALLOW_HOST_TOOLCHAIN=1 \
    bash sh/dispatch.sh task wasm-fixture | sort >"$fixture/selected"
{ echo wasm-fixture; sh/adapter-versions.sh --list; } | sort | diff -u - "$fixture/selected"
rm "$fixture/bin/cargo"
cp sh/{ci,changed,dispatch,doctest-env}.sh "$fixture/sh/"
cd "$fixture"
while IFS= read -r variable; do
    unset "$variable"
done < <(git rev-parse --local-env-vars)
commit() {
    git -c user.name=Test -c user.email=test@example.com -c core.hooksPath=.git/hooks \
        commit -qm "$1" --allow-empty --no-gpg-sign
}
git init -q --template=
touch doomed
git add sh doomed
commit 'Selector fixture'

# The drop manifest scans every Rust source, including newly added modules.
# Both the queue and the local dispatcher must notice an isolated addition.
mkdir -p admin rind/src/mid
cp "$root/quest.toml" .
touch admin/drop-glue-test
echo 'from pathlib import Path; Path("manifest-ran").touch()' >admin/drop-manifest
git add quest.toml admin
commit 'Drop manifest fixture'
mkdir -p rind-low/src/low/x86_64
for source in rind/src/mid/new.rs rind-low/src/low/x86_64/cpuid.rs; do
    touch "$source"
    quest test --tier pr --base HEAD --query | jq -e 'any(.include[]; .task == "drops")' >/dev/null
    CHECK_MODULES=drops ALLOW_HOST_TOOLCHAIN=1 bash sh/dispatch.sh check HEAD
    test -f manifest-ran
    rm "$source" manifest-ran
done
rm -r rind rind-low

# A stacked PR's parent, which gh names, is the base.
git update-ref refs/remotes/origin/main HEAD
commit 'Parent change'
git update-ref refs/remotes/origin/parent HEAD
parent=$(git rev-parse HEAD)
commit 'Child change'
cat >bin/gh <<'EOF'
#!/usr/bin/env bash
printf 'parent\n'
EOF
cat >bin/timeout <<'EOF'
#!/usr/bin/env bash
shift
exec "$@"
EOF
# A quest that records each call and answers a query with $PICKED.
cat >bin/quest <<'EOF'
#!/usr/bin/env bash
printf '%s\n' "$*" >>quest.calls
[[ " $* " != *" --query "* ]] || printf '%s\n' "$PICKED"
EOF
chmod +x bin/*
export PATH="$PWD/bin:$PATH"

expect() {
    local want=$1 got
    got=$(cat quest.calls)
    rm quest.calls
    if [[ "$got" != "$want" ]]; then
        printf 'expected quest calls:\n%s\ngot:\n%s\n' "$want" "$got" >&2
        exit 1
    fi
}

# Over a diff: the pr tier and the nightly tasks a PR owes, over the parent's
# merge base, and nothing else the query picks.
# shellcheck disable=SC2089,SC2090 # JSON, which the stub prints verbatim
export PICKED='{"include":[{"task":"rs","tier":"pr"},{"task":"cross","tier":"nightly"},{"task":"semver","tier":"nightly"},{"task":"setup","tier":null}]}'
bash sh/ci.sh >/dev/null 2>&1
expect "test --tier nightly --base $parent --query
test --tier nightly --base $parent --only rs --only semver"

# A branch deleting a file owes the site's link check.
git rm -q doomed
commit 'Delete'
bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test --tier nightly --base $parent --query
test --tier nightly --base $parent --only rs --only semver --only site"

# The merge queue runs the pr tier's tasks alone, failing fast and reusing no
# pass from the runner's disk, and owes no site check for a deletion.
q="--tier pr --base $parent --fail-fast --no-local-cache"
CHECK_QUEUE=1 bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --query
test $q --only rs"
PICKED='{"include":[{"task":"wasm-fixture","tier":"pr"},{"task":"rs-extended","tier":"nightly"}]}' CHECK_QUEUE=1 bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --query
test $q --only wasm-fixture"
# The queue's CHECK_MODULES keeps only the affected tasks it names, and runs
# nothing when it names none of them.
PICKED='{"include":[{"task":"wasm-fixture","tier":"pr"},{"task":"format","tier":"pr"},{"task":"rs","tier":"pr"}]}' CHECK_QUEUE=1 CHECK_MODULES='rs wasm-fixture' bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --query
test $q --only wasm-fixture --only rs"
PICKED='{"include":[{"task":"format","tier":"pr"}]}' CHECK_QUEUE=1 CHECK_MODULES='rs wasm-fixture' bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --query"

# Adding a file under rind-low/src/low/ or rind/src/{mid,high}/ owes
# admin/test-scope's check, in the queue too.
for layer in rind-low/src/low rind/src/mid rind/src/high; do
    mkdir -p "$layer"
    touch "$layer/new.rs"
    CHECK_QUEUE=1 bash sh/ci.sh "$parent" >/dev/null 2>&1
    expect "test $q --query
test $q --only rs --only scope"
    rm -r "${layer%%/*}"
done

# Local --all takes every task and reuses no pass.
bash sh/ci.sh --all >/dev/null 2>&1
expect "test --tier nightly --all --no-cache"

# Nothing affected runs nothing.
PICKED='{"include":[{"task":"cross","tier":"nightly"}]}' bash sh/ci.sh "$(git rev-parse HEAD)" >/dev/null 2>&1
expect "test --tier nightly --base $(git rev-parse HEAD) --query"

# A task ignores the CHECK_MODULES that picked it, as the merge queue's
# aarch64 job sets.
out=$(CHECK_MODULES=rs ALLOW_HOST_TOOLCHAIN=1 bash sh/dispatch.sh task nostep 2>&1) && exit 1
[[ "$out" == *"has no step for nostep"* ]] || {
    printf 'expected a missing step, got:\n%s\n' "$out" >&2
    exit 1
}

cd "$root"
