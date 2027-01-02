# Lake and translation cache

The Worker at `https://artifacts.kixel.quest` stores public build outputs in
R2. Anyone can read them. Only publish data suitable for public distribution.
Run `sh/dispatch.sh task artifact-cache` from the repository root in the Nix
dev shell to test the Worker, sync client and packaged executable locally.

Lake bundles module parts, indexes and executable imports in one mapping.
A shared writer controls both the mapping and its digests. The local timer
no longer transfers Lake mappings or artifacts. The Worker refuses new
module, executable and bare numeric artifact mappings. It still serves old
unions and accepts index filenames and non-artifact metadata.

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

## Host cache maintenance

The existing timer runs `nix run .#lake-cache-sync` locally. It removes
old kixel and fedora mappings, repairs empty artifacts and evicts the
least recently used builds across elan and the proof driver's stock and
slean caches. `LAKE_CACHE_SYNC_BUDGET_GIB` defaults to 40 GiB, excluding
files still hard-linked to a checkout. Unused proof toolchains retire
after 14 days. No network or token is required.

Use `--prepare-scratch` only before builds start. It links each installed
toolchain's cache into an existing `LAKE_CACHE_SCRATCH_DIR`, moving old cache
directories to `LAKE_CACHE_TRASH_DIR` if set and **deleting them otherwise**.
It also restores the slean caches that the last sync recorded and a lost scratch
disk held. The next local build populates them.

## Manual deployment

Update timer clients first. Older clients will receive HTTP 400 for
module uploads once the Worker changes. The proof driver isolates its
own builds independently of either rollout.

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
