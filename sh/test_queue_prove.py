#!/usr/bin/env python3
"""Test the merge queue's Lean gate: which check sh/queue-prove.sh picks, what it
takes as evidence of a full replay, and how queue-build.yml runs the two."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

try:
    from test_prove_nightly import ROOT, evaluate, parsed, step
except ModuleNotFoundError:
    from sh.test_prove_nightly import ROOT, evaluate, parsed, step

sys.path.insert(0, str(ROOT / "admin"))
import git_env

git_env.clear()

SCRIPT = ROOT / "sh/queue-prove.sh"
QUEUE = parsed(".github/workflows/queue.yml")["jobs"]["build"]
JOBS = parsed(".github/workflows/queue-build.yml")["jobs"]
JOB = JOBS["prove-changed"]
TOOLCHAIN, MANIFEST = "proofs/lean-toolchain", "proofs/lake-manifest.json"
IDENTITY = ["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgSign=false"]
# GitHub's API: FAKE_RUNS holds each run with its jobs. It applies the filters
# the query names, as GitHub does.
GH = r"""#!/usr/bin/env python3
import json, os, re, subprocess, sys
from urllib.parse import parse_qs, urlsplit
_, api, url, flag, query = sys.argv
assert api == "api" and flag == "--jq" and os.environ["GH_TOKEN"], sys.argv
runs, url = json.loads(os.environ["FAKE_RUNS"]), urlsplit(url)
asked = parse_qs(url.query)
if url.path == "repos/o/r/actions/workflows/prove.yml/runs":
    body = {"workflow_runs": [r for r in runs if r["head_sha"] in asked["head_sha"] and r["event"] in asked["event"]
                              and r["conclusion"] in asked["status"]]}
else:
    id = int(re.fullmatch(r"repos/o/r/actions/runs/(\d+)/jobs", url.path)[1])
    body = {"jobs": next(r["jobs"] for r in runs if r["id"] == id)}
sys.exit(subprocess.run(["jq", "-r", query], input=json.dumps(body), text=True).returncode)
"""


class Repo:
    """A candidate, checked out as the queue does, and the origin it came from."""

    def __init__(self, directory):
        self.directory = Path(directory)
        self.origin, self.root = self.directory / "origin", self.directory / "root"
        self.origin.mkdir()
        self.git("init", "-q", "-b", "main", cwd=self.origin)
        self.base = self.commit("base", {TOOLCHAIN: "lean:v1", MANIFEST: "{}", "admin/lean-modules": ""}, cwd=self.origin)
        self.git("clone", "-q", str(self.origin), str(self.root), cwd=self.directory)

    def git(self, *args, cwd=None):
        return subprocess.run(["git", *IDENTITY, *args], cwd=cwd or self.root, check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, title, files, cwd=None):
        cwd = cwd or self.root
        for path, text in files.items():
            (cwd / path).parent.mkdir(parents=True, exist_ok=True)
            (cwd / path).write_text(text)
        self.git("add", "-A", cwd=cwd)
        self.git("commit", "-q", "--allow-empty", "-m", title, cwd=cwd)
        return self.git("rev-parse", "HEAD", cwd=cwd)

    def pull(self, number, files):
        """Push `files` as PR `number`'s head, on its own branch of the base."""
        self.git("checkout", "-q", "--detach", self.base, cwd=self.origin)
        head = self.commit(f"PR {number}", files, cwd=self.origin)
        self.git("update-ref", f"refs/pull/{number}/head", head, cwd=self.origin)
        return head

    def run(self, mode, runs=()):
        bin, output = self.directory / "bin", self.directory / "output"
        bin.mkdir(exist_ok=True)
        (bin / "gh").write_text(GH)
        (bin / "gh").chmod(0o755)
        output.write_text("")
        env = {**os.environ, "PATH": f"{bin}{os.pathsep}{os.environ['PATH']}", "GITHUB_OUTPUT": str(output),
               "GH_REPO": "o/r", "GH_TOKEN": "x", "FAKE_RUNS": json.dumps(list(runs))}
        result = subprocess.run(["bash", str(SCRIPT), mode, self.base], cwd=self.root, env=env, capture_output=True, text=True)
        return result.returncode, result.stderr, output.read_text()


def replayed(head, id=1, event="workflow_dispatch", conclusion="success", **jobs):
    jobs = jobs or {"lean": "success"}
    return {"id": id, "head_sha": head, "event": event, "conclusion": conclusion,
            "jobs": [{"name": name, "conclusion": result} for name, result in jobs.items()]}


class Fixture(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.repo = Repo(directory.name)


class Select(Fixture):
    def select(self, status, *lines):
        """What it picks once admin/lean-modules prints `lines` and exits `status`."""
        (self.repo.root / "admin/lean-modules").write_text(
            f"import sys\nassert sys.argv[1:] == ['--changed', {self.repo.base!r}], sys.argv\n"
            f"print({chr(10).join(lines)!r})\nsys.exit({status})\n")
        return self.repo.run("select")

    def test_none(self):
        # It names what the nightly run checks even where nothing is affected.
        status, stderr, output = self.select(0, "left every proof outside the modules above and their imports")
        self.assertEqual((status, output), (0, "check=none\n"), stderr)

    def test_scoped(self):
        for line in ("module Rind.X86_64.AesGcm", "check verdicts-full"):
            status, stderr, output = self.select(0, line, "left the verdicts in benchmarks/lean-proofs")
            self.assertEqual((status, output), (0, "check=scoped\n"), stderr)

    def test_refused(self):
        status, stderr, output = self.select(2)
        self.assertEqual((status, output), (0, "check=replay\n"), stderr)

    def test_a_failed_selection_picks_nothing(self):
        for code in (1, 3, 127):
            status, stderr, output = self.select(code, "left something")
            self.assertEqual((status, output), (1, ""))
            self.assertIn(f"exit {code}", stderr)


class Evidence(Fixture):
    def bump(self, files=None, title="Bump Lean (#7)"):
        """A candidate whose PR 7 changes the pins, and that PR's head."""
        files = files or {TOOLCHAIN: "lean:v2"}
        head = self.repo.pull(7, files)
        self.repo.commit(title, files)
        # What the queue picked before or after it says nothing of the pins.
        self.repo.commit("Something else (#8)", {"other": ""})
        return head

    def refused(self, runs, *said):
        status, stderr, _ = self.repo.run("evidence", runs)
        self.assertEqual(status, 1, stderr)
        for text in said:
            self.assertIn(text, stderr)

    def test_matching_replay(self):
        for files in ({TOOLCHAIN: "lean:v2"}, {MANIFEST: '{"mathlib": 2}'}):
            with self.subTest(files=files), tempfile.TemporaryDirectory() as directory:
                self.repo = Repo(directory)
                head = self.bump(files)
                status, stderr, _ = self.repo.run("evidence", [replayed(head, 1, bytes="success", lean="skipped"), replayed(head, 2)])
                self.assertEqual(status, 0, stderr)
                self.assertIn("actions/runs/2 passed a full Lean replay of PR #7", stderr)

    def test_no_replay(self):
        head = self.bump()
        self.refused([], "gh workflow run prove.yml --repo o/r", "-f all=true", f"PR #7's head {head}")

    def test_what_is_no_replay(self):
        head = self.bump()
        for run in (
            replayed("0" * 40),
            replayed(head, conclusion="failure"),
            replayed(head, conclusion="failure", lean="success", bytes="failure"),
            # A workflow a fork's PR adds can report anything under this head.
            replayed(head, event="pull_request"),
            replayed(head, event="push"),
            replayed(head, lean="skipped", cosim="success"),
            replayed(head, cosim="success"),
        ):
            with self.subTest(run=run):
                self.refused([run], "needs a full replay")

    def test_other_pins(self):
        # Another PR in the candidate, or main since, changed the other pin.
        head = self.bump()
        self.repo.commit("Bump Mathlib (#7)", {MANIFEST: '{"mathlib": 2}'})
        self.refused([replayed(head)], f"another {MANIFEST}", "Merge main")
        self.repo.commit("Bump Lean again (#7)", {TOOLCHAIN: "lean:v3", MANIFEST: "{}"})
        self.refused([replayed(head)], f"another {TOOLCHAIN}")

    def test_the_last_pr_to_change_the_pins_answers_for_them(self):
        first = self.bump()
        self.repo.pull(9, {TOOLCHAIN: "lean:v3"})
        self.repo.commit("Bump Lean further (#9)", {TOOLCHAIN: "lean:v3"})
        self.refused([replayed(first)], "PR #9's head")

    def test_no_pr(self):
        self.bump(title="Bump Lean")
        self.refused([], "names none")

    def test_no_pin_changed(self):
        self.repo.commit("Something else (#8)", {"other": ""})
        self.refused([], "changes neither")


class Workflow(unittest.TestCase):
    context = {"github.repository": "kixel-ai/rind", "github.event_name": "push", "github.event.deleted": False,
               "github.ref": "refs/heads/quest-queue/main/candidate"}

    def test_guarded_as_the_build_is(self):
        for key in ("if", "runs-on", "timeout-minutes"):
            self.assertEqual(JOB[key], JOBS["build"][key])
        self.assertTrue(evaluate(JOB["if"], self.context))
        for key, value in [("github.repository", "o/r"), ("github.event_name", "pull_request"), ("github.ref", "refs/heads/main")]:
            self.assertFalse(evaluate(JOB["if"], {**self.context, key: value}))
        self.assertEqual(JOB["steps"][:3], JOBS["linux-aarch64"]["steps"][:3])

    def test_caller_grants_every_permission(self):
        # GitHub refuses to start a run whose called workflow asks for more.
        for name, job in JOBS.items():
            self.assertLessEqual(job["permissions"].items(), QUEUE["permissions"].items(), name)

    def test_each_choice_runs_its_check(self):
        after = JOB["steps"][JOB["steps"].index(step(JOB["steps"], "Select affected proofs")) + 1:]
        run = {check: [s["name"] for s in after if evaluate(s["if"], {"steps.select.outputs.check": check})]
               for check in ("none", "scoped", "replay", "")}
        self.assertEqual(run, {
            "none": [], "": [], "replay": ["Require a full replay's evidence"],
            "scoped": ["Sync the Lake artifact cache", "Restore main's replay verdicts", "Check the affected proofs"]})
        # Nothing hides a failure of any step.
        self.assertFalse([s for s in [JOB, *JOB["steps"]] if "continue-on-error" in s])

    def test_only_main_saves_verdicts(self):
        self.assertFalse([s for s in JOB["steps"] if s.get("uses", "").startswith(("actions/cache@", "actions/cache/save@"))])
        restore = step(JOB["steps"], "Restore main's replay verdicts")["with"]
        saved = step(parsed(".github/actions/prove/action.yml")["runs"]["steps"], "Save")["with"]
        # A cache entry is found only under the path it was saved from.
        self.assertEqual(restore["path"], saved["path"])
        self.assertIn(f"--verdict-dir {saved['path']}/lean.d lean --changed", step(JOB["steps"], "Check the affected proofs")["run"])


if __name__ == "__main__":
    unittest.main()
