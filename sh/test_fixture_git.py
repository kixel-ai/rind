#!/usr/bin/env python3
"""Test that no script which makes a repository of its own touches the one that
GIT_DIR and its kin name, as they do in a Git hook."""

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

git_env.clear()

# `git init`, `clone`, or `worktree add`, after any options and a directory
# given to a `git()` helper, as shell words or as a list of strings, whose
# leading "git" may be elsewhere. Not one built from variables.
SEP = r"""[\s"',(\[]+"""
VERB = rf"(?:init|clone|worktree{SEP}add)"
MAKES = re.compile(rf"""
    \bgit (?: \((?:\w+,\s*)?["'] | (?!\(){SEP} )   # `git("`, `git(root, "`, `git ` or `"git", "`
    (?: -[cC]{SEP}(?:"[^"\n]*"|[^\s"',]+){SEP} | -(?![cC]\b)[^\s"',]+{SEP} )*
    {VERB}(?![\w`.-])
    | \[["']{VERB}["'] | ["']init["'],\ ["']-
""", re.VERBOSE)
# The scripts to run whole, or only the tests given, which make a repository.
RUN = {
    "admin/bench-report-test": ["Verified.test_summary_binds_sources_generators_and_results"],
    "admin/coverage-gate-test": ["Synthetic"],
    "admin/lean-modules-test": [],
    "admin/lean-translations-test": [],
    "admin/lean-verdicts-test": ["Merge.test_resolves_a_stopped_merge"],
    "admin/ledger-test": ["RenderTests.test_audit_scope", "RenderTests.test_vendored_proof"],
    "sh/test-dispatch.sh": [],
    "sh/test-release-attestation.sh": [],
    "sh/test-semver.sh": [],
    "sh/test_nightly.py": ["Preview"],
    "sh/test_prove_nightly.py": ["Gate"],
}
# Tested below on its own.
OTHER = {"admin/upstream", "sh/release-preview.sh"}
# Listed ahead of kixel-ai/rind#2664, which adds it.
PENDING = {"admin/coverage-gate-test"}
# Needs Lean, so only its text is checked.
UNRUN = {"admin/test-lean-dependencies"}
IDENTITY = ["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgSign=false"]


def git(cwd, *args):
    return subprocess.run(["git", *IDENTITY, *args], cwd=cwd, check=True, capture_output=True, text=True).stdout.strip()


def contents(root):
    return {p.relative_to(root).as_posix(): p.read_bytes() for p in sorted(root.rglob("*")) if p.is_file()}


class Outer(unittest.TestCase):
    def setUp(self):
        self.scratch = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.outer = self.scratch / "outer"
        main, linked = self.outer / "main", self.outer / "linked"
        main.mkdir(parents=True)
        git(main, "init", "-q")
        (main / "file").write_text("outer\n")
        git(main, "add", ".")
        git(main, "commit", "-qm", "first")
        git(main, "commit", "-qm", "outer", "--allow-empty")
        git(main, "worktree", "add", "-q", str(linked))
        self.linked = linked
        # What Git gives the hooks of a linked worktree.
        gitdir = main / ".git/worktrees/linked"
        self.env = {**os.environ, "GIT_DIR": str(gitdir), "GIT_INDEX_FILE": str(gitdir / "index")}

    def run_apart(self, command, cwd=ROOT, env={}):
        before = contents(self.outer)
        result = subprocess.run(command, cwd=cwd, env={**self.env, **env}, capture_output=True, text=True)
        after = contents(self.outer)
        changed = sorted(p for p in before.keys() | after.keys() if before.get(p) != after.get(p))
        self.assertEqual(changed, [], "it wrote to the outer repository")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result

    def test_what_makes_a_repository(self):
        for text in (
            'git init -q "$dir"', 'git -C "$dir" init -q', 'git -c a.b=c clone . x', "git worktree add x", "git --bare init",
            '["git", "init", root]', '["git", "clone", url, root]', '["git", "worktree", "add", root]', "['git', 'init', root]",
            '["git", "-C", root, "init"]', '["git", "-c", "a.b=c", "init"]', '["git", "-C", str(root), "init"]',
            'git("init")', 'self.git("clone", url)', 'git(main, "worktree", "add", root)', 'for args in (["init"], ["add", "."]):', 'run("init", "-q")',
        ):
            self.assertRegex(text, MAKES)
        for text in (
            "`git init`, `add`", 'git -C "$clone" show', '["git", "-C", clone, "show", rev]', 'git(clone, "show")', "git worktree list",
            '["git", "worktree", "prune"]', 'parser.add_argument("clone", nargs="?")', '("implemented_by", "init", "export")', 'git commit -m "init"',
        ):
            self.assertNotRegex(text, MAKES)

    def test_every_script_is_listed(self):
        tracked = git(ROOT, "ls-files", "--cached", "--others", "--exclude-standard", "admin", "sh").splitlines()
        makes = {p for p in tracked if (ROOT / p).is_file() and MAKES.search((ROOT / p).read_text(errors="replace"))}
        absent = {p for p in PENDING if not (ROOT / p).exists()}
        self.assertEqual(makes - {"sh/test_fixture_git.py"}, (RUN.keys() | OTHER | UNRUN) - absent)

    def test_scripts(self):
        for script, tests in RUN.items():
            if script in PENDING and not (ROOT / script).exists():
                continue
            with self.subTest(script):
                shell = script.endswith(".sh")
                # A lone `git init` writes to the outer repository only when
                # its worktree is named too.
                env = {"GIT_WORK_TREE": str(self.linked)} if script == "admin/lean-translations-test" else {}
                self.run_apart(["bash" if shell else sys.executable, script, *tests], env=env)

    def test_unrun_scripts_clear_first(self):
        for script in UNRUN:
            text = (ROOT / script).read_text()
            self.assertLess(text.index("\ngit_env.clear()\n"), MAKES.search(text).start(), script)

    def test_upstream(self):
        source = self.scratch / "source"
        source.mkdir()
        git(source, "init", "-q")
        git(source, "commit", "-qm", "upstream", "--allow-empty")
        rev = git(source, "rev-parse", "HEAD")
        config = self.scratch / "gitconfig"
        config.write_text(f'[url "{source.as_uri()}"]\n\tinsteadOf = https://github.com/aws/aws-lc\n')
        # A copy, since it checks out below its own parent directory.
        (self.scratch / "rind/admin").mkdir(parents=True)
        script = self.scratch / "rind/admin/upstream"
        script.write_text((ROOT / "admin/upstream").read_text())
        self.run_apart(["bash", script, "aws-lc", rev], env={"GIT_CONFIG_GLOBAL": str(config)})
        self.assertEqual(git(self.scratch / f"rind/.tmp/upstream/aws-lc@{rev}", "rev-parse", "HEAD"), rev)

    def test_release_preview(self):
        # From the outer worktree itself, whose commits it does read.
        stubs = self.scratch / "bin"
        stubs.mkdir()
        for name, text in {"release-plz": "", "cargo": "echo '{\"packages\": [{\"name\": \"rind\", \"version\": \"0.1.0\", \"publish\": null}]}'\n"}.items():
            (stubs / name).write_text("#!/usr/bin/env bash\n" + text)
            (stubs / name).chmod(0o755)
        result = self.run_apart(["bash", ROOT / "sh/release-preview.sh", git(self.linked, "rev-parse", "HEAD~")], self.linked,
                                {"IN_RIND_DEV_SHELL": "1", "PATH": f"{stubs}{os.pathsep}{os.environ['PATH']}"})
        self.assertIn('"0.1.0"', result.stdout)


if __name__ == "__main__":
    unittest.main()
