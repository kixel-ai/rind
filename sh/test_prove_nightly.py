#!/usr/bin/env python3
"""Test which of prove.yml's jobs each mode and event runs, where they may trust
a cached verdict, that only a run with Lean opens sh/release-proved.sh's gate,
and that release.yml publishes only a release."""

import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "admin"))

import git_env

# Also for sh/test_nightly.py, which imports this.
git_env.clear()
WORKFLOW = ".github/workflows/prove.yml"
INPUTS = "sh/prove-inputs.txt"


def parsed(path):
    return json.loads(subprocess.check_output(["yq", "-o=json", ".", str(ROOT / path)], text=True))


PROVE = parsed(WORKFLOW)
JOBS = PROVE["jobs"]
ACTION = parsed(".github/actions/prove/action.yml")["runs"]["steps"]
TOKEN = re.compile(r"\s*('(?:[^']|'')*'|\['[^']*'\]|&&|\|\||[!=]=|[!(),]|[\w.-]+)")


def evaluate(expression, context):
    """A workflow expression's value, for the operators and functions these use."""
    expression = expression.strip().removeprefix("${{").removesuffix("}}").strip()
    tokens, end = [], 0
    while end < len(expression):
        match = TOKEN.match(expression, end)
        assert match, f"cannot read {expression[end:]!r}"
        tokens.append(match[1])
        end = match.end()
    python = {"&&": " and ", "||": " or ", "!": " not ", "==": "==", "!=": "!=", "(": "(", ")": ")", ",": ","}
    functions = {
        "cancelled": lambda: False,
        "fromJSON": json.loads,
        "contains": lambda items, item: item in items,
        "startsWith": str.startswith,
        "format": str.format,
        "hashFiles": lambda path: context.get(f"hashFiles {path}", ""),
    }
    # A property of what a function returned, `.name` or `['name']`.
    member = lambda t: f".get({t[1:] if t[0] == '.' else t[2:-2]!r}, '')" if t[0] in ".[" else None
    text = "".join(
        python.get(t) or member(t) or (repr(t[1:-1]) if t[0] == "'" else t if t in functions else f"get({t!r})") for t in tokens
    )
    # `not` binds looser than `==` in Python, so only a negation of an operand is safe.
    assert not re.search(r"not get\('[^']*'\)[!=]=", text), text
    return eval(text, {"get": lambda name: context.get(name, ""), **functions})


def context(event, ref="refs/heads/main", jobs="", release=False, mode="", runner=""):
    selected = jobs.split()
    return {
        "github.workflow": "caller" if mode else "prove", "github.event_name": event, "github.ref": ref, "github.ref_type": "branch",
        "github.repository": "kixel-ai/rind", "github.run_id": 1,
        "inputs.jobs": jobs, "inputs.mode": mode, "inputs.runner": runner,
        "needs.select.outputs.jobs": json.dumps(selected) if selected else "",
        "needs.select.outputs.release": str(release).lower() if event == "push" and not mode else "",
        "needs.spec-server-build.result": "success",
    }


def ran(ctx):
    """The jobs that run, if none fails but what `ctx` says of `select`."""
    selects = bool(evaluate(JOBS["select"]["if"], ctx))
    ctx = {"needs.select.result": "success" if selects else "skipped", **ctx}
    return {job for job, spec in JOBS.items() if "if" not in spec or evaluate(spec["if"], ctx)}


def step(steps, name):
    return next(s for s in steps if s.get("name") == name)


class Jobs(unittest.TestCase):
    # nightly.yml's and weekly.yml's calls, whose event is their own.
    night = context("schedule", mode="push")
    week = context("schedule", mode="full")
    # A call for a release candidate, on a branch.
    strict = context("push", "refs/heads/candidate", mode="strict")
    dispatch = context("workflow_dispatch")
    branch_all = {**context("workflow_dispatch", "refs/heads/x"), "inputs.all": True}
    push = context("push")
    release = context("push", release=True)
    every = (night, week, strict, dispatch, push, release)

    def test_triggers(self):
        self.assertEqual(PROVE["on"].keys(), {"workflow_call", "workflow_dispatch", "push"})
        self.assertTrue(PROVE["on"]["workflow_call"]["inputs"]["mode"]["required"])

    def test_jobs(self):
        everything = JOBS.keys() - {"select"}
        cached = {j for j in JOBS if j.startswith("hol-light-")} | {"bytes", "keys", "cosim"}
        self.assertEqual(ran(self.night), cached | {"lean"})
        for ctx in (self.week, self.strict, self.dispatch):
            self.assertEqual(ran(ctx), everything)
        self.assertEqual(ran(self.push), {"select"})
        # `select` failed.
        self.assertEqual(ran({**self.release, "needs.select.outputs.release": "", "needs.select.result": "failure"}), {"select"})
        self.assertEqual(ran(self.release), cached | {"select", "lean"})
        self.assertEqual(ran(context("workflow_dispatch", "refs/heads/x", "lean cosim")), {"select", "lean", "cosim"})

    def test_every_job_checks_out_the_callers_commit(self):
        for job, spec in JOBS.items():
            for s in spec["steps"]:
                if job != "select" and s.get("uses", "").startswith("actions/checkout@"):
                    self.assertEqual(s["with"]["ref"], "${{ inputs.ref }}", job)

    def test_no_run_replaces_another(self):
        self.assertEqual(set(PROVE["concurrency"]), {"group", "cancel-in-progress"})
        self.assertFalse([name for name, spec in JOBS.items() if "concurrency" in spec])

    def test_branch_dispatch_concurrency_is_canonical_and_read_only(self):
        group = PROVE["concurrency"]["group"]
        self.assertIn("github.workflow", group)
        self.assertIn("github.ref", group)
        self.assertIn("github.run_id", group)
        self.assertIn("inputs.jobs", group)
        self.assertIn("cancel-in-progress", PROVE["concurrency"])

    def test_cancelled_keys_check_nothing(self):
        hol = {j for j in JOBS if j.startswith("hol-light-")}
        self.assertEqual(ran({**self.release, "needs.keys.result": "failure"}) & hol, hol)
        self.assertEqual(ran({**self.release, "needs.keys.result": "cancelled"}) & hol, set())

    def test_keys_match_their_jobs_runners(self):
        # `admin/prove key` hashes the dev shell, which differs by architecture.
        hol = {j for j in JOBS if j.startswith("hol-light-")}
        fork = {**self.push, "github.repository": "o/r"}
        branch = context("workflow_dispatch", "refs/heads/x")
        for ctx, runner in [
            (self.push, ["self-hosted", "public-async-arm64"]), (self.week, ["self-hosted", "public-async-arm64"]),
            (branch, "ubuntu-24.04"), (fork, "ubuntu-24.04"), (self.strict, "ubuntu-24.04"),
            ({**self.strict, "inputs.runner": "async"}, ["self-hosted", "public-async-arm64"]),
            ({**self.week, "inputs.runner": "hosted"}, "ubuntu-24.04"),
        ]:
            for job in {"keys", "bytes", "spec-server-build", "spec-tests"} | hol:
                self.assertEqual(evaluate(JOBS[job]["runs-on"], ctx), runner, job)

    def test_release_output(self):
        run = next(s for s in JOBS["select"]["steps"] if s.get("id") == "release")["run"]
        for commits, expected in [
            (["a"], "release=false\n"), (["a", "plz", "b"], "release=true\n"), (["a", "missing"], None), ([], None),
        ]:
            with tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                (root / "gh").write_text(PULLS)
                (root / "gh").chmod(0o755)
                (root / "event").write_text(json.dumps({"commits": [{"id": c} for c in commits]}))
                env = {**os.environ, "PATH": f"{root}{os.pathsep}{os.environ['PATH']}", "GITHUB_REPOSITORY": "o/r",
                       "GITHUB_EVENT_PATH": str(root / "event"), "GITHUB_OUTPUT": str(root / "output")}
                # The shell GitHub runs a step's `run:` with.
                result = subprocess.run(["bash", "-e", "-c", run], env=env, capture_output=True, text=True)
                output = (root / "output").read_text() if (root / "output").exists() else ""
                self.assertEqual((result.returncode == 0, output), (expected is not None, expected or ""), result.stderr)

    def test_cached_verdicts(self):
        lookups = {
            "lean": step(JOBS["lean"]["steps"], "Key"), "cosim": step(JOBS["cosim"]["steps"], "Key"),
            "hol-light": step(JOBS["keys"]["steps"], "Keys"), "bytes": step(JOBS["bytes"]["steps"], "Restore bytes result"),
        }
        restore = {
            check: next(s for s in JOBS[job]["steps"] if s.get("uses") == "./.github/actions/prove")["with"]["restore"]
            for check, job in {"lean": "lean", "hol-light x86_64": "hol-light-x86_64"}.items()
        }
        statements = step(JOBS["bytes"]["steps"], "Restore the HOL Light statements")
        branch = context("workflow_dispatch", "refs/heads/x")
        for ctx, looks_up, restores in [
            (self.night, True, True), (self.push, True, True), (self.release, True, True), (self.strict, True, False),
            (self.week, False, False), (self.dispatch, False, False), (branch, False, True),
        ]:
            for check, lookup in lookups.items():
                expected_lookup = looks_up or (check == "lean" and ctx is branch)
                self.assertEqual(bool(evaluate(lookup["if"], {**ctx, "steps.key.outputs.key": "k"})), expected_lookup, (check, ctx))
            # A branch's dispatch may reuse main's statements, whose keys pin their inputs.
            self.assertEqual(bool(evaluate(statements["if"], ctx)), restores or ctx is branch, ctx)
            for check, expression in restore.items():
                expected_lookup = looks_up or (check == "lean" and ctx is branch)
                expected_restore = restores and not (ctx is branch and check != "lean")
                inputs = {**ctx, "inputs.check": check, "inputs.key": "key" if expected_lookup else "",
                          "inputs.restore": str(bool(evaluate(expression, ctx))).lower()}
                self.assertEqual(bool(evaluate(step(ACTION, "Look up")["if"], inputs)), expected_lookup, ctx)
                inputs |= {"steps.cache.outcome": "success" if expected_lookup else "skipped"}
                self.assertEqual(bool(evaluate(step(ACTION, "Prefix")["if"], inputs)), expected_restore, (check, ctx))
                # A verdict for exactly this key is the only thing that skips the check.
                self.assertTrue(evaluate(step(ACTION, "Check")["if"], inputs))
                self.assertFalse(evaluate(step(ACTION, "Check")["if"], {**inputs, "steps.cache.outputs.cache-hit": "true"}))
        lean_key = step(JOBS["lean"]["steps"], "Key")
        self.assertTrue(evaluate(lean_key["if"], self.branch_all))
        self.assertTrue(evaluate(restore["lean"], self.branch_all))
        lookup = step(ACTION, "Look up")["with"]
        self.assertEqual((lookup["key"], lookup.get("restore-keys")), ("${{ inputs.key }}", None))

    def test_branch_lake_restore_is_bounded_before_key(self):
        steps = JOBS["lean"]["steps"]
        prepare = next(s for s in steps if s.get("name") == "Prepare the Lake cache tooling")
        lake = next(s for s in steps if s.get("name") == "Restore the Lake artifact cache")
        key = next(s for s in steps if s.get("name") == "Key")
        self.assertLess(steps.index(prepare), steps.index(lake))
        self.assertIn("timeout --foreground 10m", prepare["run"])
        self.assertIn("ELAN_TOOLCHAIN=$(<proofs/lean-toolchain)", prepare["run"])
        self.assertLess(steps.index(lake), steps.index(key))
        self.assertEqual(lake["timeout-minutes"], 90)
        self.assertIn("--mappings-only", lake["run"])
        self.assertIn("timeout --foreground 60m", lake["run"])
        self.assertIn("exit 1", lake["run"])

    def test_main_uploads_every_lean_summary(self):
        steps = JOBS["lean"]["steps"]
        names = [s.get("name") or s.get("uses", "").split("@")[0] for s in steps]
        clear, check, upload = map(names.index, (
            "Clear the previous Lean summary", "./.github/actions/prove", "actions/upload-artifact"))
        self.assertTrue(clear < check < upload)
        condition, inputs = steps[upload]["if"], steps[upload]["with"]
        # Without a status function, a replay that found a different verdict would skip it.
        self.assertIn("!cancelled()", condition)
        self.assertEqual(inputs["name"], "lean-proofs")
        written = f"hashFiles {inputs['path']}"
        for ctx in self.every:
            main = ctx["github.ref"] == "refs/heads/main"
            self.assertEqual(bool(evaluate(condition, {**ctx, written: "a"})), main)
            self.assertFalse(evaluate(condition, ctx))

    def test_only_main_saves(self):
        save = step(JOBS["bytes"]["steps"], "Save bytes result")["if"]
        for ctx in self.every:
            main = ctx["github.ref"] == "refs/heads/main"
            self.assertEqual(bool(evaluate(save, {**ctx, "steps.key.outputs.key": "k"})), main)
            self.assertEqual(bool(evaluate(step(ACTION, "Passed")["if"], ctx)), main)


# A commit's pull requests, for `select`'s step: `plz` landed a release PR, and
# `missing` answers with an error.
PULLS = r"""#!/usr/bin/env bash
case $2 in
*/missing/*) exit 1 ;;
*/plz/*) echo release-plz-1 ;;
*) echo quest/other ;;
esac
"""

GH = r"""#!/usr/bin/env bash
filter=${*: -1}
case $2 in
*/"$FAKE_RELEASE"/pulls) jq -nc '[{head: {ref: env.FAKE_BRANCH}}]' ;;
*/pulls) echo '[{"head":{"ref":"quest/other"}}]' ;;
*/runs/*) echo "$FAKE_JOBS" ;;
*/workflows/prove.yml/runs?head_sha="$FAKE_RUN_AT"*) echo '{"workflow_runs":[{"id":1,"event":"push","status":"completed","conclusion":"success","html_url":"run"}]}' ;;
*/workflows/prove.yml/runs?*) echo '{"workflow_runs":[]}' ;;
esac | jq -r "$filter"
"""


class Gate(unittest.TestCase):
    def gate(self, *names, branch="release-plz-1", later=(), run_at=0, files=(INPUTS,)):
        """The gate's exit status, standard error and `has_release` output, for a
        commit from `branch` whose prove run passed the jobs `names`. The commit
        holds `files`. A commit that changes each of `later` follows it, and the
        run is at the one numbered `run_at`."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "bin").mkdir()
            # The wait for a run to appear takes no time.
            for name, text in {"gh": GH, "sleep": "#!/bin/sh\n"}.items():
                (root / "bin" / name).write_text(text)
                (root / "bin" / name).chmod(0o755)
            for name in files:
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text((ROOT / name).read_text())
            (root / "Cargo.lock").write_text("release")
            env = {**os.environ, "PATH": f"{root / 'bin'}{os.pathsep}{os.environ['PATH']}", "GH_TOKEN": "x", "GH_REPO": "o/r",
                   "FAKE_BRANCH": branch, "GITHUB_OUTPUT": str(root / "output"),
                   "FAKE_JOBS": json.dumps({"jobs": [{"name": n, "conclusion": "success"} for n in names]})}
            git = lambda *args: subprocess.run(
                ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgSign=false", *args],
                cwd=root, check=True, capture_output=True, text=True).stdout.strip()
            git("init", "-q")
            git("commit", "-qm", "before", "--allow-empty")
            commits = []
            for name in (None, *later):
                if name:
                    (root / name).parent.mkdir(parents=True, exist_ok=True)
                    (root / name).write_text("later")
                git("add", ".")
                git("commit", "-qm", name or "release")
                commits.append(git("rev-parse", "HEAD"))
            # Only the first commit landed a release PR.
            env |= {"FAKE_RELEASE": commits[0], "FAKE_RUN_AT": commits[run_at]}
            result = subprocess.run(["bash", ROOT / "sh/release-proved.sh", git("rev-parse", f"{commits[0]}^")], cwd=root, env=env, capture_output=True, text=True)
            output = (root / "output").read_text() if (root / "output").exists() else ""
            return result.returncode, result.stderr, output

    def test_only_a_run_with_lean_counts(self):
        status, stderr, output = self.gate("bytes", "cosim")
        self.assertEqual((status, output), (1, ""))
        self.assertIn("did not pass with lean", stderr)
        status, stderr, output = self.gate("bytes", "lean")
        self.assertEqual((status, output), (0, "has_release=true\n"), stderr)
        self.assertIn("passed", stderr)

    def test_an_ordinary_commit_waits_for_nothing(self):
        self.assertEqual(self.gate(branch="quest/other"), (0, "", "has_release=false\n"))

    def test_a_run_counts_only_on_the_releases_inputs(self):
        # A push that lands later commits too starts the run at its head.
        passed = (0, "has_release=true\n")
        status, stderr, output = self.gate("lean", later=["README.md"], run_at=1)
        self.assertEqual((status, output), passed, stderr)
        status, stderr, output = self.gate("lean", later=["rind/src/lib.rs"])
        self.assertEqual((status, output), passed, stderr)
        for name in ("rind/src/lib.rs", "proofs/Rind.lean", INPUTS):
            status, stderr, output = self.gate("lean", later=[name], run_at=1)
            self.assertEqual((status, output), (1, ""), name)
            self.assertIn("no run on main", stderr)

    def test_a_release_without_the_list_fails(self):
        status, stderr, output = self.gate("lean", files=())
        self.assertEqual((status, output), (1, ""))
        self.assertIn(INPUTS, stderr)

    def test_only_a_release_or_a_dispatch_publishes(self):
        jobs = parsed(".github/workflows/release.yml")["jobs"]
        self.assertEqual(jobs["proofs"]["outputs"], {"has_release": "${{ steps.proved.outputs.has_release }}"})
        self.assertEqual(step(jobs["proofs"]["steps"], "Wait for the proofs")["id"], "proved")
        self.assertEqual(jobs["release"]["needs"], "proofs")
        for event, output, publishes in [
            ("push", "true", True), ("push", "false", False), ("push", "", False), ("workflow_dispatch", "false", True),
        ]:
            ctx = {**context(event), "github.repository_owner": "kixel-ai", "needs.proofs.outputs.has_release": output}
            self.assertEqual(bool(evaluate(jobs["release"]["if"], ctx)), publishes, (event, output))
            self.assertFalse(evaluate(jobs["release"]["if"], {**ctx, "github.ref": "refs/heads/x"}))


if __name__ == "__main__":
    unittest.main()
