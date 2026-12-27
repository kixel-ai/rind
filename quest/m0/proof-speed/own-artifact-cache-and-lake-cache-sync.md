# [M] Own the artifact-cache Worker and lake-cache-sync daemon

## Goal

Import `kixel-ai/rind`'s Lake and translation artifact-cache Cloudflare Worker (including its `Package` Durable Object, `v1` SQLite migration, and `lake/*` / `rind/translations/*` / generic object routes) into `admin/artifact-cache/` and its host Lake cache sync daemon (`lake-cache-sync`, incorporating the fixes from `kixel-ai/dotfiles#1854` and preserving `--prepare-scratch`) into `admin/lake-cache-sync`, scrubbed of private account IDs, secret key names, and fleet runbooks for public `kixel-ai/rind`. Expose `packages.<system>.lake-cache-sync` in `flake.nix`, wire both the Worker (`node --test`) and daemon (`unittest`) unit tests into `quest.toml` / `sh/tasks/` so `just check`, `just ci`, and the merge queue run them, keep `wrangler deploy` manual, and refresh [Share Lake builds with on-demand lake cache get/put](/quest/m0/proof-speed/lake-on-demand-cache.md)'s retired-Fedora and dotfiles references so `kixel-ai/dotfiles`'s `extract-lake-cache-to-rind.md` can delete its copy.

Non-goals: adding a Cloudflare Worker deploy workflow or Cloudflare API secret in `kixel-ai/rind`; modifying `admin/translation-cache.sh`, `admin/prove`, or `.github/workflows/{prove,nanoda}.yml`; changing `artifacts.kixel.quest`'s R2 bucket name, Durable Object class/migration, or wire protocol; or editing `kixel-ai/dotfiles` (its cleanup and systemd/boot switchover remain in `kixel-ai/dotfiles`'s `extract-lake-cache-to-rind.md`).

## Plan

Settled 2026-12-27 (maintainer, #3029 triage):
- ✅ Place imported Worker files in `admin/artifact-cache/` and the sync daemon in `admin/lake-cache-sync` (with unit tests in `admin/` wired into `quest.toml` / `sh/tasks/`), keep `wrangler deploy` manual, omit hardcoded Cloudflare account IDs (matching `site/deploy/wrangler.jsonc`, using `CLOUDFLARE_ACCOUNT_ID` at deploy time), and keep private secret-manager key names and fleet host runbooks in `kixel-ai/dotfiles` (rejected: adding a `main`-only Cloudflare deploy workflow with a new secret in `rind`; top-level `artifact-cache/`).
- ✅ Expose `packages.<system>.lake-cache-sync` in `flake.nix` wrapped with `pkgs.python3` and preserve `--prepare-scratch` so `kixel-ai/dotfiles`'s boot hooks (`nixos/modules/azure-vm.nix` and `nixos/scripts/azure-mbx-stores.sh`) get a drop-in replacement (rejected: moving `--prepare-scratch` into `dotfiles`'s `azure-mbx-stores.sh`).

Implementation steps:

1. **Import and scrub the Cloudflare Worker into `admin/artifact-cache/`:**
   - Copy `artifact-cache/{main.mjs,worker.mjs,worker.test.mjs,upload.mjs,upload.test.mjs,lake-hash.mjs,lake-hash.json,wrangler.jsonc,README.md}` from `kixel-ai/dotfiles` (`main`, which already includes `kixel-ai/dotfiles#1854`'s duplicate-PUT and transient GET-500 fixes) into `admin/artifact-cache/`.
   - Preserve the live Worker's deployment identity and state bindings in `admin/artifact-cache/wrangler.jsonc`: `"name": "kixel-artifacts"`, `"main": "main.mjs"`, `"durable_objects"` binding `PACKAGES` -> `Package`, `"migrations"` tag `"v1"` (`new_sqlite_classes: ["Package"]`), `"r2_buckets"` binding `ARTIFACTS` -> `"kixel-artifacts"`, custom domain route `artifacts.kixel.quest`, `nodejs_compat`, `limits.cpu_ms`, and error-only `observability`.
   - Scrub all private data from `admin/artifact-cache/`:
     - Omit `"account_id"` from `admin/artifact-cache/wrangler.jsonc` (matching `site/deploy/wrangler.jsonc`; operators supply `CLOUDFLARE_ACCOUNT_ID` and `CLOUDFLARE_API_TOKEN` in the environment for manual `wrangler deploy`).
     - Replace the hardcoded `<account_id>.r2.cloudflarestorage.com` host in `admin/artifact-cache/upload.mjs` with a Worker secret `env.R2_ACCOUNT_ID` (validated against `/^[0-9a-f]{32}$/` so `host = `${env.R2_ACCOUNT_ID}.r2.cloudflarestorage.com`` fails loud with HTTP 500 if unset or malformed) and add `"R2_ACCOUNT_ID"` to `wrangler.jsonc`'s `secrets.required` alongside `"WRITER"`, `"ACCESS_KEY_ID"`, and `"SECRET_ACCESS_KEY"`. Update `admin/artifact-cache/upload.test.mjs` to pass a synthetic 32-hex `R2_ACCOUNT_ID` in its test `env` and assert rejection when missing or malformed.
     - Rewrite `admin/artifact-cache/README.md` to document the public wire protocol (`rind/translations/*`, immutable `lake/a/*`, SHA-256 checksums, presigned uploads up to 1 GiB, `union.jsonl` merges, Lake S3 credential auth, no-eviction invariant) and generic manual `wrangler deploy` instructions (including setting the four required Worker secret bindings via `wrangler secret` and preserving the `Package` DO namespace and `v1` SQLite migration), without any private secret-manager key names, `bws` commands, or fleet host runbooks.
     - Update internal comments in `admin/artifact-cache/{lake-hash.mjs,worker.mjs}` that reference `bin/lake-cache-sync` or retired hosts to reference `admin/lake-cache-sync` and the protocol directly.

2. **Import and scrub `lake-cache-sync` and its unit tests into `admin/`:**
   - Copy `bin/lake-cache-sync` from `kixel-ai/dotfiles` (`main`, with `kixel-ai/dotfiles#1854` fixes) to executable `admin/lake-cache-sync`, replacing the dotfiles-specific shebang with `#!/usr/bin/env python3`.
   - Preserve `--prepare-scratch` (`LAKE_CACHE_SCRATCH_DIR`, `LAKE_CACHE_TRASH_DIR`, `prepare_cache(..., boot=...)`), `LAKE_CACHE_SYNC_BUDGET_GIB`, `ELAN_HOME`, `LAKE_CONFIG`, `XDG_CONFIG_HOME`, `XDG_STATE_HOME`, `SIGTERM` handling, `SERVICE = 'kixel'`, and the local `fedora`-to-`kixel` mapping migration.
   - Scrub private data and dotfiles-specific strings from `admin/lake-cache-sync`:
     - Replace the hardcoded `<account_id>.r2.cloudflarestorage.com` `R2_HOST` constant so presigned uploads (`size > 90 << 20`) validate `signed.netloc` against `^[0-9a-f]{32}\.r2\.cloudflarestorage\.com\Z` and connect to `signed.netloc` when not using the loopback proxy (keeping `packages.<system>.lake-cache-sync` a true drop-in replacement with zero new required host config), while optionally pinning an exact host when `ARTIFACT_CACHE_R2_HOST` or `${XDG_CONFIG_HOME:-$HOME/.config}/artifact-cache/r2-host` is configured (validating it against the same pattern and failing loud if malformed).
     - Update the missing-token diagnostic (remove `Run dotfiles-update.`), `User-Agent` (`rind-lake-cache-sync`), and docstring references (`admin/artifact-cache/worker.mjs`, removing dotfiles/secret-manager/host-specific timer details).
   - Copy `tests/test_lake_cache.py` to executable `admin/lake-cache-sync-test` (`#!/usr/bin/env python3`, `unittest.main()`), updating paths to `admin/lake-cache-sync` and `admin/artifact-cache/lake-hash.json`, and adding unit tests for presigned R2 hostname validation (rejecting non-R2/malformed hosts), optional `ARTIFACT_CACHE_R2_HOST` / `r2-host` exact pinning, and both direct HTTPS and loopback proxy paths.
   - Do **not** modify `admin/translation-cache.sh`, `admin/translation-cache-test`, `admin/prove`, `.github/workflows/prove.yml`, or `.github/workflows/nanoda.yml`; their `artifacts.kixel.quest` / `~/.config/artifact-cache/{url,token}` interface is already compatible.

3. **Package `lake-cache-sync` and add a Node test shell in `flake.nix`:**
   - In `flake.nix`'s `packages` attrset, expose `lake-cache-sync` via `pkgs.runCommand "lake-cache-sync" { meta.mainProgram = "lake-cache-sync"; }` installing `admin/lake-cache-sync` to `$out/bin/lake-cache-sync` with line 1 patched to `#!${pkgs.python3}/bin/python3` (keeping `$out/bin/lake-cache-sync` a valid Python script so both direct execution via `lib.getExe` / systemd `ExecStart` with direct `SIGTERM` delivery and `python3 <path> --prepare-scratch` in `dotfiles`'s boot script work cleanly).
   - Add a minimal `devShells.artifact-cache` containing `[ pkgs.nodejs pkgs.python3 ]` (pinned `nixpkgs` ships Node `24.22.3`, which provides `node:test` and `node:sqlite` natively with no `package.json` or npm lockfile; keeping it out of `devShells.default` avoids bloating Rust dev/queue shells) and add `"devShells.artifact-cache"` to `[repo] cache` in `quest.toml`.

4. **Wire unit tests and package smoke test into `rind`'s CI (`quest.toml`, `sh/tasks/`, `sh/test_affected.py`):**
   - Add a `tier = "pr"` task `[tests.artifact-cache]` in `quest.toml` covering `paths = ["admin/artifact-cache/", "admin/lake-cache-sync", "admin/lake-cache-sync-test"]` and `inputs = ["flake.nix", "flake.lock", "sh/subshell.sh", "sh/dispatch.sh", "sh/tasks/lib.sh", "sh/tasks/artifact-cache.sh"]` (a separate task rather than `prove-test` so edits to `admin/artifact-cache/` or `admin/lake-cache-sync` stay isolated from `prove.yml`'s push filter and `sh/test_affected.py`'s `test_prove` invariant).
   - Add executable `sh/tasks/artifact-cache.sh` running `run python3 admin/lake-cache-sync-test`, `run sh/subshell.sh artifact-cache -- node --test admin/artifact-cache/*.test.mjs`, and a fast package smoke check (`nix build --no-link --print-out-paths .#lake-cache-sync`, running `$out/bin/lake-cache-sync --prepare-scratch` both directly and via `python3` against temporary `ELAN_HOME` and `LAKE_CACHE_SCRATCH_DIR` directories so any break to `flake.nix`'s packaging or shebang patch fails CI immediately).
   - Register `module artifact-cache tools='python3 nix' check` in `sh/tasks/lib.sh` so `just check` runs it on affected diffs (and skips cleanly when `nix` is absent), and add selection assertions in `sh/test_affected.py`.

5. **Refresh `quest/m0/proof-speed/lake-on-demand-cache.md`:**
   - Update [Share Lake builds with on-demand lake cache get/put](/quest/m0/proof-speed/lake-on-demand-cache.md) to replace its retired `fedora` / `fedora/artifact-cache.py` references with the live `kixel` service (`artifacts.kixel.quest` / `admin/artifact-cache/`) and update its Goal and Non-goals so that instead of leaving `bin/lake-cache-sync` retirement to `kixel-ai/dotfiles`'s deleted `quest/m1/feature-diet/delete-lake-cache-sync.md`, it retires `admin/lake-cache-sync`, `admin/lake-cache-sync-test`, and `packages.<system>.lake-cache-sync` in `rind` (keeping `admin/artifact-cache/` for `rind/translations/*` and Lake storage, while leaving systemd timer/boot removal in `kixel-ai/dotfiles`), preserving its `## Waiting` on `leanprover/lean4` (`lean4#16461` + `lean4#16951`).

6. **Verify:**
   - Confirm no hardcoded Cloudflare account ID, secret-manager key name, or private runbook string remains anywhere in the diff.
   - Run `sh/dispatch.sh task artifact-cache`, `just check`, and `just ci`.

## Hosts

- linux - builds `packages.<system>.lake-cache-sync` and runs the Node and Python test suites via `just ci`

## Closes

- https://github.com/kixel-ai/rind/issues/3029

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
- [Share Lake builds with on-demand lake cache get/put](/quest/m0/proof-speed/lake-on-demand-cache.md) - future Lake 4.38 replacement whose retired-Fedora and dotfiles references this quest refreshes
