"""What `admin/prove` runs: `cli` reads the command line, and each check has a
module of its own. `keys` hashes the modules a check imports into its key, so
a module that only another check needs stays out of its imports."""
