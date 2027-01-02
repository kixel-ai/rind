#!/usr/bin/env python3
"""Test that a workflow a dispatch can narrow refuses one off main that names
nothing and does not pass `all`, before any other job starts, and refuses no
other run: calls, schedules, pushes, main's dispatches and release-check's."""

import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

try:
    from test_prove_nightly import ROOT, evaluate, parsed
except ModuleNotFoundError:
    from sh.test_prove_nightly import ROOT, evaluate, parsed

FILES = sorted((ROOT / ".github/workflows").glob("*.yml"))
FILTERS = {"jobs": "binsec", "benches": "sha2", "targets": "keys"}
GUARDED = {}
for file in FILES:
    workflow = parsed(file.relative_to(ROOT))
    inputs = (workflow["on"].get("workflow_dispatch") or {}).get("inputs") or {}
    for name in FILTERS.keys() & inputs.keys():
        GUARDED[file.stem] = (workflow, name)
MAIN, BRANCH = "refs/heads/main", "refs/heads/x"
STATUS = re.compile(r"\b(cancelled|always|failure|success)\(\)")


def context(name, event="workflow_dispatch", ref=BRANCH, run=1, **inputs):
    return {
        "github.workflow": name, "github.event_name": event, "github.ref": ref, "github.run_id": run,
        "github.repository": "kixel-ai/rind", **{f"inputs.{k}": v for k, v in inputs.items()},
    }


def simulate(workflow, ctx, release=False):
    """Each job's result, if a job fails only at the step that refuses the run."""
    jobs, results = workflow["jobs"], {}
    ancestors = {}

    def visit(id):
        if id in results:
            return
        job = jobs[id]
        needs = job.get("needs", [])
        needs = [needs] if isinstance(needs, str) else needs
        ancestors[id] = set(needs)
        known = dict(ctx)
        for need in needs:
            visit(need)
            ancestors[id] |= ancestors[need]
            known[f"needs.{need}.result"] = results[need]
        if results.get("select") == "success":
            known["needs.select.outputs.jobs"] = json.dumps(ctx.get("inputs.jobs", "").split())
            known["needs.select.outputs.release"] = str(release).lower() if ctx["github.event_name"] == "push" else ""
        condition = str(job.get("if", "true"))
        runs = condition == "true" or bool(evaluate(condition, known))
        # Without a status function, a job skips if any job before it did not
        # succeed, however far up.
        if not STATUS.search(condition):
            runs = runs and all(results[a] == "success" for a in ancestors[id])
        refused = False
        for step in job["steps"]:
            if runs and step.get("name", "").startswith("Refuse") and evaluate(step["if"], known):
                env = {key: evaluate(value, known) for key, value in step.get("env", {}).items()}
                if subprocess.run(["bash", "-e", "-c", step["run"]], env={**os.environ, **env}, capture_output=True).returncode:
                    refused = True
                    break
        results[id] = "skipped" if not runs else "failure" if refused else "success"

    for id in jobs:
        visit(id)
    return results


def group(workflow, ctx):
    return re.sub(r"\$\{\{.*?\}\}", lambda m: str(evaluate(m[0], ctx)), workflow["concurrency"]["group"], flags=re.S)


class Guard(unittest.TestCase):
    def ran(self, workflow, ctx, **kwargs):
        """The jobs that run beside `select` and `guard`, neither of which fails."""
        results = simulate(workflow, ctx, **kwargs)
        self.assertNotIn("failure", results.values(), ctx)
        return {id for id, result in results.items() if result == "success"} - {"select", "guard"}

    def test_guarded(self):
        self.assertEqual(GUARDED.keys(), {"bench", "ctgrind", "fuzz", "prove"})

    def test_refuses_a_bare_dispatch_off_main(self):
        for name, (workflow, _) in GUARDED.items():
            # A tag named main is not the branch.
            for ref in (BRANCH, "refs/tags/v1", "refs/tags/main"):
                results = simulate(workflow, context(name, ref=ref, all=False))
                entry = "select" if "select" in results else "guard"
                self.assertEqual({k: v for k, v in results.items() if v != "skipped"}, {entry: "failure"}, (name, ref))

    def test_later_step_cannot_undo_a_refusal(self):
        step = {"name": "Refuse", "if": "!inputs.all", "run": "exit 1"}
        workflow = {"jobs": {"guard": {"steps": [step, {**step, "run": "exit 0"}]}}}
        self.assertEqual(simulate(workflow, context("bench", all=False)), {"guard": "failure"})

    def test_blank_filters(self):
        for name in ("bench", "fuzz"):
            workflow, filter = GUARDED[name]
            for blank in (" ", "  \t ", "\n", "  \nsha2"):
                with self.subTest(name=name, blank=blank):
                    ctx = context(name, all=False, **{filter: blank})
                    results = simulate(workflow, ctx)
                    self.assertEqual({k: v for k, v in results.items() if v != "skipped"}, {"guard": "failure"})
                    self.assertNotEqual(group(workflow, ctx), group(workflow, context(name, all=True)))

    def test_main_bench_runs_still_replace_each_other(self):
        workflow, _ = GUARDED["bench"]
        self.assertEqual(group(workflow, context("bench", ref=MAIN)),
                         group(workflow, context("bench", ref=MAIN, benches="sha2")))

    def test_same_name_caller(self):
        for name, (workflow, _) in GUARDED.items():
            with self.subTest(name=name):
                inputs = {"mode": "full"} if name == "prove" else {"called": True}
                self.assertTrue(self.ran(workflow, context(name, **inputs)))

    def test_runs_everything_else(self):
        for name, (workflow, filter) in GUARDED.items():
            whole = workflow["jobs"].keys() - {"select", "guard"}
            if name == "bench":
                whole -= {"gate"}  # Only the schedule's.
            # `all` off main, and every dispatch on main, a fork's included.
            for ctx in (context(name, all=True), context(name, ref="refs/tags/v1", all=True),
                        context(name, ref=MAIN, all=False), context(name, ref=MAIN, all=True),
                        {**context(name, ref=MAIN, all=False), "github.repository": "o/r"}):
                self.assertEqual(self.ran(workflow, ctx), whole, (name, ctx))
            selected = "lean" if name == "prove" else FILTERS[filter]
            if name == "prove":
                # Targeted Lean dispatches are deliberately refused off main.
                results = simulate(workflow, context(name, all=False, jobs="lean"))
                self.assertEqual(results["select"], "failure")
                named = set()
            else:
                named = self.ran(workflow, context(name, all=False, **{filter: selected}))
            self.assertEqual(named, {"prove": set(), "ctgrind": {"binsec"}}.get(name, whole))
            # A call sees its caller's name and event, and no dispatch input.
            call = parsed(".github/workflows/weekly.yml")["jobs"][name]["with"]
            for event, ref in (("schedule", MAIN), ("workflow_dispatch", BRANCH), ("push", BRANCH)):
                expected = whole if name != "bench" or event != "schedule" else whole - {"legacy"} | {"gate"}
                if name == "ctgrind":
                    expected = whole - {"build"}  # nightly.yml's.
                self.assertEqual(self.ran(workflow, context("weekly", event, ref, **call)), expected, (name, event))

    def test_prove_on_push(self):
        workflow, _ = GUARDED["prove"]
        push = context("prove", "push", MAIN)
        self.assertEqual(self.ran(workflow, push), set())
        cached = {"bytes", "keys", "cosim", "lean"} | {j for j in workflow["jobs"] if j.startswith("hol-light-")}
        self.assertEqual(self.ran(workflow, push, release=True), cached)
        self.assertEqual(self.ran(workflow, context("nightly", "schedule", MAIN, mode="push")), cached)

    def test_a_refused_run_cancels_nothing(self):
        for name, (workflow, filter) in GUARDED.items():
            if "concurrency" not in workflow:
                continue
            refused = group(workflow, context(name, all=False))
            others = [context(name, run=2, all=False), context(name, run=2, all=True),
                      context(name, run=2, all=False, **{filter: FILTERS[filter]}), context("weekly", run=2, called=True)]
            self.assertNotIn(refused, [group(workflow, ctx) for ctx in others], name)
            # Branch runs of one selection replace each other. Main and called
            # runs have per-run keys so they never queue behind or cancel one
            # another, even when their selected jobs are identical.
            self.assertEqual(*(group(workflow, context(name, ref=BRANCH, run=r, all=True)) for r in (1, 2)))
            if name == "prove":
                self.assertNotEqual(*(group(workflow, context(name, ref=MAIN, run=r, all=True)) for r in (1, 2)))
                self.assertNotEqual(*(group(workflow, context(name, ref=MAIN, run=r, all=a)) for r, a in ((1, True), (2, False))))
            else:
                self.assertEqual(*(group(workflow, context(name, ref=MAIN, run=r, all=True)) for r in (1, 2)))
                self.assertEqual(*(group(workflow, context(name, ref=MAIN, run=r, all=a)) for r, a in ((1, True), (2, False))))

    def test_message(self):
        for name, (workflow, filter) in GUARDED.items():
            job = workflow["jobs"].get("select") or workflow["jobs"]["guard"]
            step = next(s for s in job["steps"] if s.get("name", "").startswith("Refuse"))
            result = subprocess.run(["bash", "-e", "-c", step["run"]], capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertRegex(result.stdout, rf"^::error::{name} .*-f {filter}='.*-f all=true")

    def test_prove_refuses_targeted_lean_off_main(self):
        workflow = GUARDED["prove"][0]
        step = next(s for s in workflow["jobs"]["select"]["steps"] if s.get("name") == "Refuse a Lean dispatch off main")
        self.assertIn("just prove lean --changed", step["run"])
        self.assertIn("-f all=true", step["run"])
        self.assertEqual(step["if"], "${{ !inputs.mode && github.ref != 'refs/heads/main' && !inputs.all && contains(format(' {0} ', inputs.jobs), ' lean ') }}")
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                ["bash", "-e", "-c", step["run"]],
                env={**os.environ, "GITHUB_REF": BRANCH}, capture_output=True, text=True,
            )
            self.assertEqual(result.returncode, 1)
            self.assertIn("just prove lean --changed", result.stdout)


class Check(unittest.TestCase):
    def check(self, name=None, old="", new=""):
        """sh/select-jobs.sh --check's status and errors with one workflow edited."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "sh").mkdir()
            shutil.copy(ROOT / "sh/select-jobs.sh", root / "sh")
            shutil.copytree(ROOT / ".github/workflows", root / ".github/workflows")
            if name:
                path = root / f".github/workflows/{name}.yml"
                text = path.read_text()
                self.assertIn(old, text)
                path.write_text(text.replace(old, new, 1))
            result = subprocess.run(["bash", root / "sh/select-jobs.sh", "--check"], capture_output=True, text=True)
            return result.returncode, result.stderr

    def test_check(self):
        self.assertEqual(self.check(), (0, ""))
        for name, old, new, error in [
            ("bench", "      all:\n", "      whole:\n", "no boolean input all"),
            ("fuzz", "type: boolean", "type: string", "workflow_call-only input called"),
            ("fuzz", "-${{ inputs.targets }}", "", "a run it refuses can cancel another"),
            ("bench", "FILTER: ${{ inputs.benches }}", "FILTER: x", "no step of"),
            ("fuzz", "[^[:space:]]", ".", "no step of"),
            ("fuzz", "          exit 1\n", "", "no step of a select or guard job fails"),
            ("bench", "\njobs:\n  # Fails", "\njobs:\n  other: {}\n  # Fails", None),
            ("prove", "        if: ${{ !inputs.mode &&", "        if: ${{ !inputs.called &&", "no step of"),
            ("ctgrind", "name: ctgrind\n", "name: constant time\n", None),
            ("fuzz", "&& format('-{0}', github.run_id)", "&& 'x'", "a run it refuses can cancel another"),
            ("ctgrind", "(needs.select.result == 'skipped' &&", "(!inputs.jobs &&", "build can run after select fails"),
        ]:
            status, errors = self.check(name, old, new)
            self.assertEqual(status, 1 if error else 0, (name, old, errors))
            self.assertIn(error or "", errors)


GH = r"""#!/usr/bin/env bash
case "$1 $2" in
"pr view") echo "{\"state\":\"OPEN\",\"url\":\"pr\",\"headRefName\":\"release-plz-1\",\"headRefOid\":\"$HEAD\",\"isCrossRepository\":false}" ;;
"api --silent") ;;
"workflow run") echo "${*:3}" >>"$LOG"; echo https://github.com/o/r/actions/runs/1 ;;
"run view") echo "{\"status\":\"completed\",\"conclusion\":\"success\",\"headSha\":\"$HEAD\",\"url\":\"run\"}" ;;
*) echo "unexpected $*" >&2; exit 96 ;;
esac
"""


class ReleaseCheck(unittest.TestCase):
    def dispatched(self, edit=lambda root: None):
        """The arguments sh/release-check.sh dispatches each workflow with."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "bin").mkdir()
            for name, text in (("gh", GH), ("sleep", "#!/bin/sh\n")):
                (root / "bin" / name).write_text(text)
                (root / "bin" / name).chmod(0o755)
            repo = root / "repo"
            shutil.copytree(ROOT / ".github/workflows", repo / ".github/workflows")
            edit(repo)
            git = lambda *a: subprocess.run(
                ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgSign=false", *a],
                cwd=repo, check=True, capture_output=True, text=True).stdout.strip()
            git("init", "-q", "-b", "release-plz-1")
            git("add", ".")
            git("commit", "-qm", "release")
            git("remote", "add", "origin", str(repo))
            env = {**os.environ, "PATH": f"{root / 'bin'}{os.pathsep}{os.environ['PATH']}",
                   "HEAD": git("rev-parse", "HEAD"), "LOG": str(root / "log")}
            result = subprocess.run(["bash", ROOT / "sh/release-check.sh", "1"], cwd=repo, env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            return {line.split()[0].removesuffix(".yml"): line.split()[1:] for line in (root / "log").read_text().splitlines()}

    def test_no_dispatch_is_refused(self):
        dispatched = self.dispatched()
        self.assertEqual(GUARDED.keys() - dispatched.keys(), {"bench"})
        for name, args in dispatched.items():
            expected = ["--ref", "release-plz-1"] + ["-f", "all=true"] * (name in GUARDED)
            if name == "prove":
                expected.extend(["-f", "release_check=true"])
            self.assertEqual(args, expected, name)
            if name in GUARDED:
                ctx = context(name, ref="refs/heads/release-plz-1", all="all=true" in args)
                self.assertEqual(set(simulate(GUARDED[name][0], ctx).values()) - {"skipped"}, {"success"})

    def test_a_release_branch_without_the_input(self):
        # GitHub rejects a dispatch with an input the ref's workflow lacks.
        def edit(repo):
            path = repo / ".github/workflows/fuzz.yml"
            path.write_text(path.read_text().replace("      all:\n", "      whole:\n"))
        self.assertEqual(self.dispatched(edit)["fuzz"], ["--ref", "release-plz-1"])


if __name__ == "__main__":
    unittest.main()
