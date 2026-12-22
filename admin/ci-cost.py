#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
"""What CI cost over a window: merge-queue minutes per landed PR, machine-hours
per workflow, and how long jobs waited for a runner.

    git fetch origin main
    python3 -I admin/ci-cost.py 2026-12-05T20:29:26Z 2026-12-19T20:29:26Z .tmp/ci-cost

Reads job timestamps from the Actions REST API, never logs, and caches each
response in the given directory, so a rerun or an overlapping window fetches
only what is missing. A 14-day window takes about 1,600 requests of the hourly
quota that every session shares, so it stops if fewer than that would remain.

- Landed PRs are first-parent commits on origin/main, one per PR. GitHub
  doesn't mark the PRs that Kixel Quest's queue lands as merged.
- A job's wait is `started_at` minus `created_at`, its duration `completed_at`
  minus `started_at`. A job that never got a runner costs nothing.
- The workflows in SAMPLED run on most pushes with short, alike jobs. Their
  hours and waits are weighted up from evenly spaced runs; every other run is
  counted.
"""

import collections
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from pathlib import Path

SAMPLED = {"Alert", "Site deploy", "Release", "nix-cache"}
SAMPLE = 50
RUNS = "repos/{owner}/{repo}/actions/runs"
TIME = "%Y-%m-%dT%H:%M:%SZ"


def api(path: str) -> dict:
    out = subprocess.run(["gh", "api", path], capture_output=True, text=True)
    if out.returncode:
        sys.exit(f"ci-cost: {path}: {out.stderr.strip()}")
    return json.loads(out.stdout)


def seconds(text: str) -> float:
    return datetime.fromisoformat(text).timestamp()


def list_runs(start: datetime, end: datetime) -> list[dict]:
    """Every run created in [start, end). The API returns at most 1,000 results
    for a filtered listing, so a fuller window splits in half."""
    last = end - timedelta(seconds=1)
    query = f"{RUNS}?per_page=100&created={start.strftime(TIME)}..{last.strftime(TIME)}"
    first = api(query)
    if first["total_count"] >= 1000:
        middle = (start + (end - start) / 2).replace(microsecond=0)
        return list_runs(start, middle) + list_runs(middle, end)
    runs = first["workflow_runs"]
    for page in range(2, (first["total_count"] + 99) // 100 + 1):
        runs += api(f"{query}&page={page}")["workflow_runs"]
    return runs


def jobs(cache: Path, run: dict) -> list[dict]:
    """The jobs every attempt of `run` ran. "Re-run failed jobs" lists each job it
    did not rerun again under the new attempt, with its first times and runner."""
    path = cache / "jobs" / f"{run['id']}.json"
    if path.exists():
        return distinct(json.loads(path.read_text()))
    found, page = [], 1
    while True:
        got = api(f"{RUNS}/{run['id']}/jobs?filter=all&per_page=100&page={page}")
        found += got["jobs"]
        if len(found) >= got["total_count"] or not got["jobs"]:
            break
        page += 1
    if run["status"] == "completed":
        part = path.with_suffix(".part")
        part.write_text(json.dumps(found))
        part.rename(path)
    return distinct(found)


def distinct(found: list[dict]) -> list[dict]:
    ran = {}
    for job in sorted(found, key=lambda job: job["run_attempt"]):
        ran.setdefault((job["name"], job["runner_name"], job["started_at"], job["completed_at"]), job)
    return list(ran.values())


def at(values: list[tuple[float, float]], p: float) -> float:
    """The `p` quantile of (value, weight) pairs."""
    left = p * sum(weight for _, weight in values)
    for value, weight in sorted(values):
        left -= weight
        if left < 0:
            break
    return value


def main(start: str, end: str, directory: str) -> None:
    begin, finish = (datetime.strptime(t, TIME).replace(tzinfo=timezone.utc) for t in (start, end))
    cache = Path(directory)
    (cache / "jobs").mkdir(parents=True, exist_ok=True)

    listing = cache / f"runs-{start}-{end}.json".replace(":", "")
    if listing.exists():
        runs = json.loads(listing.read_text())
    else:
        runs = list({run["id"]: run for run in list_runs(begin, finish)}.values())
        # A window still running would leave a stale listing behind.
        if all(run["status"] == "completed" for run in runs):
            listing.write_text(json.dumps(runs))

    by_name = collections.defaultdict(list)
    for run in sorted(runs, key=lambda run: run["created_at"]):
        if run["conclusion"] != "skipped":
            by_name[run["name"]].append(run)
    scale, picked = {}, []
    for name, group in by_name.items():
        count = min(SAMPLE, len(group)) if name in SAMPLED else len(group)
        scale[name] = len(group) / count
        picked += [group[i * len(group) // count] for i in range(count)]

    missing = sum(not (cache / "jobs" / f"{run['id']}.json").exists() for run in picked)
    if missing:
        remaining = api("rate_limit")["resources"]["core"]["remaining"]
        if remaining < 2 * missing:
            sys.exit(f"ci-cost: {missing} runs to fetch, but only {remaining} requests remain this hour")
        print(f"fetching the jobs of {missing} runs", file=sys.stderr)
    # GitHub limits a user to 900 requests a minute; five at a time stays below it.
    with ThreadPoolExecutor(5) as pool:
        found = list(pool.map(lambda run: jobs(cache, run), picked))

    hours, waits = collections.Counter(), collections.defaultdict(list)
    label_hours, gate = collections.Counter(), collections.defaultdict(list)
    for run, run_jobs in zip(picked, found):
        for job in run_jobs:
            if not job["runner_name"] or not job["completed_at"]:
                continue
            took = max(0.0, seconds(job["completed_at"]) - seconds(job["started_at"]))
            wait = max(0.0, seconds(job["started_at"]) - seconds(job["created_at"]))
            label = ",".join(sorted(job["labels"]))
            hours[run["name"], run["event"], job["conclusion"]] += took / 3600 * scale[run["name"]]
            label_hours[label] += took / 3600 * scale[run["name"]]
            waits[label].append((wait / 60, scale[run["name"]]))
            if run["name"] == "Queue":
                gate[job["name"]].append(((took / 60, 1), (wait / 60, 1)))

    log = subprocess.run(
        ["git", "log", "--first-parent", "--format=%ct", "origin/main"], capture_output=True, text=True, check=True
    ).stdout.split()
    landed = sum(begin.timestamp() <= int(when) < finish.timestamp() for when in log)

    print(f"{start} to {end}: {len(runs)} runs, {landed} PRs landed\n")
    print("| queue job | jobs | min per landed PR | p50 min | p90 min | wait p50 min | wait p90 min |")
    print("| --- | ---: | ---: | ---: | ---: | ---: | ---: |")
    for name, pairs in sorted(gate.items()):
        took, wait = map(list, zip(*pairs))
        per = f"{sum(value for value, _ in took) / landed:.2f}" if landed else "-"
        print(f"| {name} | {len(took)} | {per} | {at(took, 0.5):.2f} | {at(took, 0.9):.2f} "
              f"| {at(wait, 0.5):.2f} | {at(wait, 0.9):.2f} |")
    workflows, results = collections.Counter(), collections.defaultdict(collections.Counter)
    for (name, event, result), value in hours.items():
        workflows[name] += value
        results[name][f"{event} {result}"] += value
    print(f"\n| workflow | hours of {sum(hours.values()):,.1f} | by event and result |\n| --- | ---: | --- |")
    for name, value in workflows.most_common():
        parts = ", ".join(f"{key} {part:.1f}" for key, part in results[name].most_common())
        print(f"| {name} | {value:.1f} | {parts} |")
    print("\n| runner | hours | wait p50 min | wait p90 min | wait p99 min |\n| --- | ---: | ---: | ---: | ---: |")
    for label, value in label_hours.most_common():
        wait = waits[label]
        print(f"| {label} | {value:.1f} | {at(wait, 0.5):.1f} | {at(wait, 0.9):.1f} | {at(wait, 0.99):.1f} |")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    main(*sys.argv[1:])
