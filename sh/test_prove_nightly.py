#!/usr/bin/env python3
"""Test which of prove.yml's jobs each event runs, where they may trust a
cached verdict, and that no nightly run opens sh/release-proved.sh's gate."""

import json
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ".github/workflows/prove.yml"
NIGHTLY, WEEKLY = {"schedule": "23 8 * * *"}, {"schedule": "0 18 * * 0"}


def parsed(path):
    return json.loads(subprocess.check_output(["yq", "-o=json", ".", str(ROOT / path)], text=True))


PROVE = parsed(WORKFLOW)
JOBS = PROVE["jobs"]
ACTION = parsed(".github/actions/prove/action.yml")["runs"]["steps"]
TOKEN = re.compile(r"\s*('(?:[^']|'')*'|&&|\|\||[!=]=|[!(),]|[\w.-]+)")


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
    }
    text = "".join(
        python.get(t) or (repr(t[1:-1]) if t[0] == "'" else t if t in functions else f"get({t!r})") for t in tokens
    )
    # `not` binds looser than `==` in Python, so only a negation of an operand is safe.
    assert not re.search(r"not get\('[^']*'\)[!=]=", text), text
    return eval(text, {"get": lambda name: context.get(name, ""), **functions})


def context(event, ref="refs/heads/main", jobs="", release=False, schedule=""):
    selected = jobs.split()
    return {
        "github.event_name": event, "github.event.schedule": schedule, "github.ref": ref,
        "github.repository": "kixel-ai/rind", "inputs.jobs": jobs,
        "needs.select.outputs.jobs": json.dumps(selected) if selected else "",
        "needs.select.outputs.release": "true" if release else "",
        "needs.spec-server-build.result": "success",
    }


def ran(ctx):
    return {job for job, spec in JOBS.items() if "if" not in spec or evaluate(spec["if"], ctx)}


def step(steps, name):
    return next(s for s in steps if s.get("name") == name)


class Jobs(unittest.TestCase):
    night = context("schedule", **NIGHTLY)
    week = context("schedule", **WEEKLY)
    dispatch = context("workflow_dispatch")
    push = context("push")
    release = context("push", release=True)

    def test_schedules(self):
        self.assertEqual([s["cron"] for s in PROVE["on"]["schedule"]], [WEEKLY["schedule"], NIGHTLY["schedule"]])
        # A mistyped copy would run the whole suite each night.
        text = (ROOT / WORKFLOW).read_text()
        self.assertEqual(set(re.findall(r"github\.event\.schedule [!=]= '([^']*)'", text)), {NIGHTLY["schedule"]})

    def test_jobs(self):
        everything = JOBS.keys() - {"select"}
        self.assertEqual(ran(self.night), {"lean"})
        self.assertEqual(ran(self.week), everything)
        self.assertEqual(ran(self.dispatch), everything)
        self.assertNotIn("lean", ran(self.push))
        self.assertEqual(ran(self.release) - ran(self.push), {"lean"})
        self.assertEqual(ran(context("workflow_dispatch", "refs/heads/x", "lean cosim")), {"select", "lean", "cosim"})

    def test_name(self):
        name = JOBS["lean"]["name"]
        self.assertEqual(evaluate(name, self.night), "lean (nightly)")
        for ctx in (self.week, self.dispatch, self.release):
            self.assertEqual(evaluate(name, ctx), "lean")

    def test_cached_verdicts(self):
        key = step(JOBS["lean"]["steps"], "Key")["if"]
        for ctx, looks_up, restores in [
            (self.night, True, False), (self.release, True, True),
            (self.week, False, False), (self.dispatch, False, False),
        ]:
            inputs = {**ctx, "inputs.check": "lean", "inputs.key": "lean-key" if evaluate(key, ctx) else ""}
            self.assertEqual(bool(evaluate(step(ACTION, "Look up")["if"], inputs)), looks_up, ctx)
            inputs |= {"steps.cache.outcome": "success" if looks_up else "skipped"}
            self.assertEqual(bool(evaluate(step(ACTION, "Prefix")["if"], inputs)), restores, ctx)
            # A verdict for exactly this key is the only thing that skips the check.
            self.assertTrue(evaluate(step(ACTION, "Check")["if"], inputs))
            self.assertFalse(evaluate(step(ACTION, "Check")["if"], {**inputs, "steps.cache.outputs.cache-hit": "true"}))
        lookup = step(ACTION, "Look up")["with"]
        self.assertEqual((lookup["key"], lookup.get("restore-keys")), ("${{ inputs.key }}", None))


GH = r"""#!/usr/bin/env bash
filter=${*: -1}
case $2 in
*/pulls) echo '[{"head":{"ref":"release-plz-1"}}]' ;;
*/runs/*) echo "$FAKE_JOBS" ;;
*/runs?*) echo '{"workflow_runs":[{"id":1,"event":"schedule","status":"completed","conclusion":"success","html_url":"run"}]}' ;;
esac | jq -r "$filter"
"""


class Gate(unittest.TestCase):
    def passes(self, *names):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "bin").mkdir()
            (root / "bin/gh").write_text(GH)
            (root / "bin/gh").chmod(0o755)
            (root / ".github/workflows").mkdir(parents=True)
            (root / WORKFLOW).write_text((ROOT / WORKFLOW).read_text())
            env = {**os.environ, "PATH": f"{root / 'bin'}{os.pathsep}{os.environ['PATH']}", "GH_TOKEN": "x", "GH_REPO": "o/r",
                   "FAKE_JOBS": json.dumps({"jobs": [{"name": n, "conclusion": "success"} for n in names]})}
            for args in (["init", "-q"], ["add", "."], ["commit", "-qm", "release"]):
                subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgSign=false",
                                *args], cwd=root, check=True)
            result = subprocess.run(["bash", ROOT / "sh/release-proved.sh"], cwd=root, env=env, capture_output=True, text=True)
            self.assertIn("passed" if result.returncode == 0 else "did not pass with lean", result.stderr)
            return result.returncode == 0

    def test_only_a_run_of_everything_counts(self):
        self.assertFalse(self.passes(evaluate(JOBS["lean"]["name"], Jobs.night)))
        self.assertFalse(self.passes("bytes", "cosim"))
        self.assertTrue(self.passes("bytes", evaluate(JOBS["lean"]["name"], Jobs.release)))


if __name__ == "__main__":
    unittest.main()
