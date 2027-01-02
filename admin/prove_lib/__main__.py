"""Runs `admin/prove`."""

import sys
from pathlib import Path

sys.dont_write_bytecode = True
# In place of this directory, whose modules are imported only by the package's name.
sys.path[0] = str(Path(__file__).resolve().parents[1])

from prove_lib import cli  # noqa: E402

if __name__ == "__main__":
    sys.exit(cli.main(sys.argv[1:]))
