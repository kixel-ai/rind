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
run marks Rind's ✓s stale, and two in a row turn them to ?. A Sunday run that
passes clears both. A night does too, unless a Sunday run failed outside Lean,
which no night checks again. Rerunning a run's failed jobs changes its result.

Pushes and dispatches count neither way. It also reads nanoda.yml's runs, which
recheck Lean's proofs with other kernels.
"""

import json
import subprocess
import sys

REPO = "kixel-ai/rind"
# The name prove.yml gives a night's one job, which no other run has.
NIGHT = "lean (nightly)"
# One page of runs: over three months of nights and Sundays.
PAGE = 100
NOTE = "at least two scheduled rechecks of Rind’s proofs didn’t pass, and no later one has cleared them"
# What a ? means while some mark a proof no recheck has cleared.
ASSUMED = "proven, but on unaudited foundations or without a recent passing recheck"


def gh(path):
    return json.loads(subprocess.run(["gh", "api", path], check=True, stdout=subprocess.PIPE, encoding="utf-8").stdout)


def summary(run):
    return {"commit": run["head_sha"], "date": run["created_at"][:10], "url": run["html_url"]}


def history(get):
    """prove.yml's scheduled runs on main, oldest first, from the newest
    Sunday run that passed, each with whether it is a night's, whether it
    passed, and whether it failed outside Lean."""
    path = f"repos/{REPO}/actions"
    runs = get(f"{path}/workflows/prove.yml/runs?event=schedule&branch=main&status=completed&per_page={PAGE}")["workflow_runs"]
    found = []
    for run in sorted(runs, key=lambda run: run["created_at"], reverse=True):
        jobs = get(f"{path}/runs/{run['id']}/jobs?per_page={PAGE}")["jobs"]
        failed = [job["name"] for job in jobs if job["conclusion"] not in ("success", "skipped")]
        entry = {
            "run": summary(run),
            "night": any(job["name"] == NIGHT for job in jobs),
            "passed": run["conclusion"] == "success",
            # A run that failed before any job did says nothing of what broke.
            "outside": not failed or any(name not in ("lean", NIGHT) for name in failed),
        }
        found.append(entry)
        if entry["passed"] and not entry["night"]:
            break
    return found[::-1]


def judge(runs):
    """The marks' state after `runs`, oldest first."""
    failures, outside = 0, False
    passed = full = failed = None
    for entry in runs:
        if entry["passed"]:
            passed = entry["run"]
            if not entry["night"]:
                full, outside = entry["run"], False
            if not outside:
                failures, failed = 0, None
        else:
            failures += 1
            failed = entry["run"]
            outside |= entry["outside"]
    return {
        "state": "fresh" if failures == 0 else "stale" if failures == 1 else "demoted",
        "failures": failures,
        # The newest run that passed, the newest Sunday one, and the newest
        # that did not and that no later pass clears.
        "passed": passed,
        "full": full,
        "failed": failed,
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
