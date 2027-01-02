#!/usr/bin/env python3
"""Test that scripts which make a repository of their own leave alone the one that
GIT_DIR and its kin name, as they do in a Git hook."""

from concurrent.futures import ThreadPoolExecutor
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "admin"))

import git_env

git_env.clear()

# Scripts, and those of their tests that make a repository. Other tests that call
# git_env.clear() read proofs/ or take longer, and run in their own tasks.
RUN = {
    "admin/audit-test": "HygieneTests.test_reads_each_form_of_citation",
    "admin/check-upstream-license-test": "LicenseTests.test_refuses_a_lost_attribution",
    "admin/lean-verdicts-test": "Shards.test_disjoint_refreshes_merge",
    "admin/ledger-test": "RenderTests.test_audit_scope",
    "admin/panic-guard-test": "Checkout.test_ratchet_reads_the_base",
    "sh/test_nightly.py": "Preview",
    "sh/test_prove_nightly.py": "Gate",
}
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

    def test_scripts(self):
        for script, test in RUN.items():
            with self.subTest(script):
                self.run_apart([sys.executable, script, test])

    def test_prove(self):
        self.run_apart(["bash", "sh/test-prove.sh"])

    def test_upstream(self):
        source = self.scratch / "source"
        source.mkdir()
        git(source, "init", "-q")
        (source / "file").write_bytes(b"upstream\n")
        git(source, "add", "file")
        git(source, "commit", "-qm", "upstream")
        rev = git(source, "rev-parse", "HEAD")
        bare = self.scratch / "source.git"
        git(self.scratch, "clone", "-q", "--bare", str(source), str(bare))
        config = self.scratch / "gitconfig"
        config.write_text(
            f'[url "{bare.as_uri()}"]\n\tinsteadOf = https://github.com/aws/aws-lc\n'
            '[maintenance]\n\tauto = true\n[gc]\n\tauto = 1\n'
        )
        cache = self.scratch / "cache"
        env = {"GIT_CONFIG_GLOBAL": str(config), "XDG_CACHE_HOME": str(cache)}
        entry = cache / f"rind/upstream/aws-lc@{rev}"

        def checkout(name, *args):
            admin = self.scratch / name / "admin"
            admin.mkdir(parents=True, exist_ok=True)
            script = admin / "upstream"
            script.write_text((ROOT / "admin/upstream").read_text())
            (admin / "import-aws-lc").write_text(f'REV = "{rev}"\n')
            self.run_apart(["bash", script, "aws-lc", *args], env=env)
            link = admin.parent / ".tmp/upstream" / (f"aws-lc@{rev}" if args else "aws-lc")
            self.assertTrue(link.samefile(entry))
            self.assertEqual(git(link, "rev-parse", "HEAD"), rev)
            self.assertEqual((link / "file").read_bytes(), b"upstream\n")
            self.assertEqual(git(link, "config", "--local", "--get", "maintenance.auto"), "false")
            self.assertEqual(git(link, "config", "--local", "--get", "gc.auto"), "0")
            self.assertFalse((entry / ".git/objects/maintenance.lock").exists())
            writable = [path for path in link.rglob("*") if path.is_file() and path.stat().st_mode & 0o222]
            self.assertEqual(writable, [])

        # Simultaneous cold callers share one fetch, even with different names
        # in .tmp/upstream. Both a new worktree and a repeat then work offline.
        with ThreadPoolExecutor(2) as pool:
            first = pool.submit(checkout, "one", rev)
            checkout("two")
            first.result()
        # A dirty entry is replaced whole, and what a killed fetch left goes.
        (entry / "stray").touch()
        orphan = entry.with_name(f".openssl@{rev}.partial")
        orphan.mkdir()
        checkout("two")
        self.assertFalse((entry / "stray").exists())
        self.assertEqual([path.name for path in entry.parent.iterdir() if path.suffix != ".lock"], [entry.name])
        bare.rename(self.scratch / "offline")
        checkout("one", rev)
        checkout("three")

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
