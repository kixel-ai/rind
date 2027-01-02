# Lake and translation cache

The Worker at `https://artifacts.kixel.quest` stores public build outputs in
R2. Anyone can read them. Only publish data suitable for public distribution.
Run `sh/dispatch.sh task artifact-cache` from the repository root in the Nix
dev shell to test the Worker, sync client and packaged executable locally.

Lake output mappings from a shared writer are unsuitable for executable
builds. The sync client exchanges only `.ilean` indexes, individually or
in lists. It removes old service mappings for other outputs. The Worker
refuses new module records and executable filenames, including in lists.
`admin/prove` uses separate local caches for both Lean toolchains and never
installs these mappings, even if the Worker has yet to update.

## Protocol

Use `GET` or `HEAD` to read an object. Its ETag works with `If-None-Match`
for conditional reads. Writes require `Authorization: Bearer <writer-token>`
or Lake's S3 authorization header with that token as the credential's access
key ID (`LAKE_CACHE_KEY=<writer-token>:unused`). The Worker checks the token
itself and ignores the Lake signature. Protect the entire header as a bearer
credential. Use HTTPS or a trusted loopback forwarder.

- `rind/translations/<digest>.tar.gz` names a translation by its inputs.
  Like other objects outside `lake/`, a `PUT` with `Content-Length` can
  replace it up to 100 MB. Send `If-None-Match: *` for create-only writes.
- `lake/a/<toolchain>/<package>/<hash>.art` is immutable. A direct `PUT`
  up to 100 MB must match the 16-digit Lake hash. If present, the Worker
  also verifies the base64 `x-amz-checksum-sha256` and returns it on reads.
  Duplicate uploads must match the stored SHA-256, computed from the stored
  bytes for older objects. A match returns 200, or 412 for a create-only
  request. Different bytes return 409.
- `lake/r/<toolchain>/<package>/<revision>.jsonl` addresses one shared
  `union.jsonl` for all revisions. The `Package` Durable Object serializes
  merges for each toolchain and package. A `PUT` of up to 64 MiB starts with
  the JSON string `"2026-03-17"`, followed by one `[input hash, outputs]`
  pair per line. Existing inputs keep their first published outputs.
  The Worker verifies that newly referenced artifacts exist before publishing
  the union and returns the number of rows added. Split requests that refer
  to more than 9,997 new artifacts. `GET /lake/r/<toolchain>/` lists package
  ETags as JSON.

**Never evict shared Lake objects or enable lifecycle deletion on the bucket.**
A merge trusts every artifact named by the existing union. Deleting one would
leave a published mapping that clients cannot fetch.

### Large artifacts

For uploads up to 1 GiB, send an authenticated `POST` to the artifact path
with `?upload=presign&size=<bytes>&sha256=<lowercase hex>`. Use the returned
URL within 15 minutes for a direct `PUT` to R2. Send the exact `Content-Length`,
`If-None-Match: *`, and the base64 digest as both `x-amz-checksum-sha256`
and `x-amz-meta-sha256`. R2 verifies the signed checksum. The client must
check the Lake hash itself since the bytes bypass the Worker. On 412, check
the existing artifact's SHA-256 before treating the upload as successful.
Keep the URL private and omit the Worker authorization header from this PUT.

## Sync client

`nix run .#lake-cache-sync` runs one sync for the toolchains installed under
`ELAN_HOME`, and for each `vjeux--slean---<tag>` cache beside theirs. Each is a scope of its own under one local
budget. slean versions unused for 14 days are deleted.

Lake keys a module by the native plugins it loads, so stock modules that load
Aeneas's, and all those above them, slean's included, have one key per
architecture. An x86_64 host's build of those does not save an aarch64 host any.

Configure the service in `~/.lake/config.toml` or `LAKE_CONFIG`.

```toml
[[cache.service]]
name = "kixel"
kind = "s3"
artifactEndpoint = "https://artifacts.kixel.quest/lake/a"
revisionEndpoint = "https://artifacts.kixel.quest/lake/r"
```

Pushes read the writer token from `$XDG_CONFIG_HOME/artifact-cache/token`
(default `~/.config/artifact-cache/token`). Above 90 MiB, the client accepts
presigned destinations only at `<32 lowercase hex digits>.r2.cloudflarestorage.com`.
To pin one account, set `ARTIFACT_CACHE_R2_HOST` or put the exact hostname in
`r2-host` beside the token. The environment takes precedence.
`LAKE_CACHE_SYNC_BUDGET_GIB` controls local eviction. The default is 40 GiB.

Use `--prepare-scratch` only before builds start. It links each installed
toolchain's cache into an existing `LAKE_CACHE_SCRATCH_DIR`, moving old cache
directories to `LAKE_CACHE_TRASH_DIR` if set and **deleting them otherwise**.
It also restores the slean caches that the last sync recorded and a lost scratch
disk held, for the next sync to refill.

## Manual deployment

Run Wrangler from `admin/artifact-cache/` with `CLOUDFLARE_ACCOUNT_ID` and
`CLOUDFLARE_API_TOKEN` in the operator's environment. Supply missing bindings
interactively. Keep the current writer token and bucket credentials when
updating the existing Worker. `R2_ACCOUNT_ID` is the bucket owner's account ID
in lowercase hex.

```sh
wrangler secret put WRITER
wrangler secret put ACCESS_KEY_ID
wrangler secret put SECRET_ACCESS_KEY
wrangler secret put R2_ACCOUNT_ID
wrangler deploy
```

Keep the Worker and bucket named `kixel-artifacts`, the `ARTIFACTS` binding,
and the custom domain. Preserve the `PACKAGES` binding to the existing
`Package` namespace and the `v1` SQLite migration in `wrangler.jsonc`.
