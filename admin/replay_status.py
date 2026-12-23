#!/usr/bin/env python3
"""Whether Rind's proofs still pass their scheduled rechecks on main, for the site.

Usage: python3 admin/replay_status.py > FILE

`admin/bench-report render --site --replay FILE` shows the result beside Rind's
proof marks and applies it to them. Only prove.yml's scheduled runs on main
count, since they run whether or not anyone is watching:
- Sunday's runs every proof with no cached verdict. It passes if all of it does.
- A night's runs Lean alone: every Lean proof, unless one of those runs already
  passed on the same inputs, which is a pass too.
Any conclusion but success, a cancellation or a time limit included, is a run
that did not pass: it leaves the proofs unchecked, whatever the cause. One such
run marks Rind's ✓s stale until later runs pass each job it failed. Two such
runs, or any two in a row, turn them to ?. A night can pass only Lean, and one
that reuses a verdict cannot answer for a Sunday whose own Lean replay failed.
Rerunning a run's failed jobs changes its result.

Pushes and dispatches count neither way. It also reads nanoda.yml's runs, which
recheck Lean's proofs with other kernels.
"""

import json
import subprocess
import sys

REPO = "kixel-ai/rind"
# The name prove.yml gives a night's one job, which no other run has.
NIGHT = "lean (nightly)"
# About a month of nights and Sundays, each of which takes a request.
RUNS = 30
# GitHub's largest page.
PAGE = 100
NOTE = "at least two scheduled rechecks of Rind’s proofs didn’t pass, and the proofs haven’t all passed since"
# What a ? means while some mark a proof no recheck has cleared.
ASSUMED = "proven, but on unaudited foundations or without a recent passing recheck"


def gh(path):
    return json.loads(subprocess.run(["gh", "api", path], check=True, stdout=subprocess.PIPE, encoding="utf-8").stdout)


def summary(run):
    return {"commit": run["head_sha"], "date": run["created_at"][:10], "url": run["html_url"]}


def history(get):
    """prove.yml's scheduled runs on main, oldest first, from the newest
    Sunday run that passed. Each names the jobs it failed and passed, a night's
    as `lean`, and `replay` where it checked Lean without a cached verdict."""
    path = f"repos/{REPO}/actions"
    runs = get(f"{path}/workflows/prove.yml/runs?event=schedule&branch=main&status=completed&per_page={RUNS}")["workflow_runs"]
    # Only a run that replayed Lean uploads its verdicts.
    artifacts = get(f"{path}/artifacts?name=lean-proofs&per_page={PAGE}")["artifacts"]
    replayed = {(artifact["workflow_run"] or {}).get("id") for artifact in artifacts}
    found = []
    for run in sorted(runs, key=lambda run: run["created_at"], reverse=True):
        jobs = {job["name"]: job["conclusion"] for job in get(f"{path}/runs/{run['id']}/jobs?per_page={PAGE}")["jobs"]}
        night, success = NIGHT in jobs, run["conclusion"] == "success"
        if night:
            failed = set() if success else {"lean"}
            passed = {"lean", *(["replay"] if run["id"] in replayed else [])} if success else set()
        else:
            # A skipped job neither failed nor passed.
            failed = {name for name, end in jobs.items() if end not in ("success", "skipped")}
            passed = {name for name, end in jobs.items() if end == "success"}
            if "lean" in passed:
                passed.add("replay")
            else:
                failed |= {"lean", "replay"}
            # A run that failed though no job did says nothing of what broke,
            # so no job's pass clears it.
            failed = set() if success else failed or {"run"}
        found.append({"run": summary(run), "night": night, "failed": failed, "passed": passed})
        if not night and success:
            break
    return found[::-1]


def judge(runs):
    """The marks' state after `runs`, oldest first."""
    # The runs that failed, each with the jobs no later one has passed, and how
    # many failed in a row.
    uncleared, streak = [], 0
    passed = full = None
    for entry in runs:
        uncleared = [(run, left) for run, failed in uncleared if (left := failed - entry["passed"])]
        if entry["failed"]:
            uncleared.append((entry["run"], entry["failed"]))
            streak += 1
            continue
        streak = 0
        # A night that reused a verdict leaves a Sunday's failed replay
        # standing, so the proofs last passed before that Sunday.
        if not any("replay" in left for _, left in uncleared):
            passed = entry["run"]
            full = full if entry["night"] else passed
    failures = max(len(uncleared), streak)
    return {
        "state": "fresh" if failures == 0 else "stale" if failures == 1 else "demoted",
        "failures": failures,
        # The newest run that passed, the newest Sunday one, and the newest
        # that did not and that no later pass clears.
        "passed": passed,
        "full": full,
        "failed": uncleared[-1][0] if uncleared else None,
    }


def kernels(get):
    """nanoda.yml's newest completed run on main, and its newest pass."""
    path = f"repos/{REPO}/actions/workflows/nanoda.yml/runs?branch=main&per_page=1&status="
    latest, passed = (get(path + status)["workflow_runs"] for status in ("completed", "success"))
    return {
        "latest": summary(latest[0]) | {"passed": latest[0]["conclusion"] == "success"} if latest else None,
        "passed": summary(passed[0]) if passed else None,
    }


def fetch(get=gh):
    runs = history(get)
    if not runs:
        raise SystemExit("replay_status: prove.yml has no completed scheduled run on main")
    return judge(runs) | {"kernels": kernels(get)}


def apply(verified, replay):
    """`verified` with Rind's ✓s turned to ? where its rechecks demote them.
    Other libraries' proofs are checked elsewhere, so theirs stay."""
    if not replay or replay["state"] != "demoted":
        return verified
    return [
        e | {"status": "assumed", "note": NOTE} if e["library"] == "rind" and e.get("status", "full") == "full" else e
        for e in verified
    ]


if __name__ == "__main__":
    json.dump(fetch(), sys.stdout, indent=1)
    print()
