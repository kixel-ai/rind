"""Keeps a fixture repository apart from the one this process was started for.

A Git hook runs with GIT_DIR and GIT_INDEX_FILE set, and Git follows those over
the directory it runs in, so a fixture's `git init`, `add`, and `commit` would
write to the caller's repository.
"""

import os
import subprocess


def clear():
    """Drop every variable that names a repository, for this process and its children."""
    for name in subprocess.check_output(["git", "rev-parse", "--local-env-vars"], text=True).split():
        os.environ.pop(name, None)
