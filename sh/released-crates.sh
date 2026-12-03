#!/usr/bin/env bash
# Group the publishing job's JSON-line receipts by source and attempt for the
# attestation matrix. An attempt with no receipts contributes no crates.
set -euo pipefail

jq -sc '
    def valid:
        (.commit | test("\\A[0-9a-f]{40}\\z")) and
        (.run | test("\\A[1-9][0-9]*\\z")) and
        (.attempt | test("\\A[1-9][0-9]*\\z")) and
        (.event == "push" or .event == "workflow_dispatch") and
        (.name | test("\\A[a-zA-Z0-9_-]+\\z")) and
        (.version | test("\\A[0-9]+[.][0-9]+[.][0-9]+[a-zA-Z0-9.+-]*\\z")) and
        (.sha256 | test("\\A[0-9a-f]{64}\\z"));
    if all(.[]; valid) then unique else error("invalid crate publication receipt") end
    | if all(group_by(.name, .version)[]; length == 1) then .
      else error("conflicting crate publication receipts") end
    | group_by(.commit, .run, .attempt)
    | map((.[0] | {commit, run, attempt, event}) + {crates: map({name, version, sha256})})
'
