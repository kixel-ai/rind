#!/usr/bin/env python3
"""Read scheduled proof jobs on main for admin/bench-report render --site.

weekly.yml calls prove.yml in full mode on Sunday. nightly.yml checks the
cached suites, including Lean, bytes and HOL Light. Judge the proof jobs
alone. A run that tested nothing does not count. A failure stands until a later
scheduled check passes the failed job. A cached night clears only a nightly
failure. A Sunday failure clears after a Sunday replay, or after a nightly
`keys`, Lean upload, or Bytes check actually runs.

One outstanding failure marks Rind's ✓s stale. Two outstanding failures, or
two in a row, demote them. The independent kernels never affect those marks.
"""

import json
import subprocess
import sys

REPO = "kixel-ai/rind"
API = f"repos/{REPO}/actions"
# One GitHub page per schedule, about a month at the current seven runs
# per week of each. Stop fetching jobs at the newest passing full replay.
RUNS = 30


def gh(path):
    return json.loads(subprocess.check_output(["gh", "api", path]))


def summary(run):
    return {"commit": run["head_sha"], "date": run["created_at"][:10], "url": run["html_url"]}


def proof_jobs(get, run):
    """All attempts, since a rerun lists only the jobs it reran."""
    number = run["id"]
    path = f"{API}/runs/{number}/jobs?filter=all&per_page=100"
    jobs = []
    page = 1
    while True:
        response = get(f"{path}&page={page}")
        jobs.extend(response["jobs"])
        if len(jobs) >= response["total_count"]:
            break
        if not response["jobs"]:
            raise ValueError(f"incomplete job list for run {number}")
        page += 1
    # A queued or running rerun must not erase the preceding verdict. Use
    # the last completed attempt until all of the new attempt has finished.
    if run["status"] != "completed":
        jobs = [job for job in jobs if job["run_attempt"] < run["run_attempt"]]
    return {job["name"]: job for job in sorted(jobs, key=lambda job: job["run_attempt"])
            if job["name"].startswith("prove / ")}


def history(get):
    scheduled = []
    for workflow, night in (("weekly.yml", False), ("nightly.yml", True)):
        runs = get(f"{API}/workflows/{workflow}/runs?event=schedule&branch=main&per_page={RUNS}")
        scheduled.extend((run, night) for run in runs["workflow_runs"])

    found = []
    for run, night in sorted(scheduled, key=lambda pair: pair[0]["created_at"], reverse=True):
        if run["status"] != "completed" and run["run_attempt"] == 1:
            continue
        jobs = proof_jobs(get, run)
        # Queued jobs can be cancelled without a runner executing any step.
        if not any(j["conclusion"] != "skipped" and
                   (j["conclusion"] != "cancelled" or any(s["started_at"] for s in j["steps"]))
                   for j in jobs.values()):
            continue
        failed = {name for name, j in jobs.items() if j["conclusion"] not in ("success", "skipped")}
        passed = {name for name, j in jobs.items() if j["conclusion"] == "success"}
        # Only an actual recheck can clear a failed uncached Sunday job.
        # Lean clears its previous summary and skips upload on cache hits.
        # Bytes exposes its check directly. Cosim and HOL Light wrap theirs
        # in a composite action, so only Sunday can attest to a fresh check.
        if night:
            uncached = set()
            for name in passed:
                steps = {s["name"] for s in jobs[name]["steps"] if s["conclusion"] == "success"}
                if name == "prove / keys":
                    uncached.add(name)
                if name == "prove / lean" and any(s.startswith("Run actions/upload-artifact@") for s in steps):
                    uncached.add(name)
                if name == "prove / bytes" and "Bytes" in steps:
                    uncached.add(name)
            # Nightly failures and ordinary passes describe only that nightly
            # check. An uncached Lean or Bytes pass also answers the matching
            # full replay failure.
            passed.update(f"full {name}" for name in uncached)
        else:
            # Sunday's jobs are the full replay. Keep that identity on both
            # sides so a later Sunday pass clears a prior Sunday failure while
            # an ordinary nightly cache hit cannot do so.
            failed = {f"full {name}" for name in failed}
            passed = {name for name in passed} | {f"full {name}" for name in passed}
        found.append({"run": summary(run), "night": night, "failed": failed, "passed": passed})
        if not night and not failed:
            break
    return reversed(found)


def judge(runs):
    """The marks' state after the scheduled checks, oldest first."""
    uncleared, streak = [], 0
    passed = full = None
    for entry in runs:
        uncleared = [(run, left) for run, failed in uncleared if (left := failed - entry["passed"])]
        if entry["failed"]:
            uncleared.append((entry["run"], entry["failed"]))
            streak += 1
            continue
        streak = 0
        if not any("full prove / lean" in left for _, left in uncleared):
            passed = entry["run"]
            if not entry["night"]:
                full = passed
    if not passed and not uncleared:
        raise SystemExit("replay_status: no scheduled proof jobs ran on main in weekly.yml or nightly.yml")
    failures = max(len(uncleared), streak)
    return {
        "state": "fresh" if failures == 0 else "stale" if failures == 1 else "demoted",
        "failures": failures,
        "passed": passed,
        "full": full,
        "failed": uncleared[-1][0] if uncleared else None,
    }


def kernels(get):
    """nanoda.yml's newest completed scheduled run on main, and its newest pass."""
    path = f"{API}/workflows/nanoda.yml/runs?event=schedule&branch=main&per_page=1&status="
    latest, passed = (get(path + status)["workflow_runs"] for status in ("completed", "success"))
    return {
        "latest": summary(latest[0]) | {"passed": latest[0]["conclusion"] == "success"} if latest else None,
        "passed": summary(passed[0]) if passed else None,
    }


def fetch(get=gh):
    return judge(history(get)) | {"kernels": kernels(get)}


if __name__ == "__main__":
    json.dump(fetch(), sys.stdout, indent=1)
    print()
