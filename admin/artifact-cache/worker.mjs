import { createHash } from 'node:crypto';
import { allowedOutput, upload } from './upload.mjs';
import { LakeHash, empty } from './lake-hash.mjs';

const schema = '"2026-03-17"';
const name = /^[A-Za-z0-9_][A-Za-z0-9._-]{0,127}$/;
const hash = /^[0-9a-f]{16}$/;
// S3's header for a base64 SHA-256 of the whole object.
const checksum = 'x-amz-checksum-sha256';
const create = new Headers({ 'If-None-Match': '*' });
// Cloudflare's 10,000 subrequests per invocation, less a merge's two reads
// and one write of the union.
const maxDigests = 10_000 - 3;

// The protocol allows paths longer than R2's 1024-byte keys. The marker
// namespace cannot collide with a validated prefix.
function objectKey(path) {
    return path.length <= 1024 ? path : '~/' + createHash('sha256').update(path).digest('hex');
}

function route(url) {
    const parts = url.pathname.slice(1).split('/');
    const [prefix, kind, toolchain, pkg, file] = parts;
    if (prefix !== 'lake') {
        if (parts.length < 2 || parts.length > 17 || !parts.every(part => name.test(part))) return;
        return { kind: 'object', key: objectKey(parts.join('/')), parts };
    }
    if (!toolchain || !name.test(toolchain)) return;
    if (kind === 'r' && parts.length === 4 && pkg === '') return { kind: 'index', key: 'lake/r/' + toolchain + '/' };
    if (parts.length !== 5 || !name.test(pkg)) return;
    const artifacts = 'lake/a/' + toolchain + '/' + pkg + '/';
    if (kind === 'a' && /^[0-9a-f]{16}\.art$/.test(file)) return { kind: 'artifact', key: artifacts + file, artifacts };
    if (kind === 'r' && file.endsWith('.jsonl')) {
        return { kind: 'map', key: 'lake/r/' + toolchain + '/' + pkg + '/union.jsonl', artifacts };
    }
}

async function* list(bucket, prefix) {
    let cursor;
    do {
        const page = await bucket.list({ prefix, cursor });
        yield* page.objects;
        cursor = page.truncated ? page.cursor : undefined;
    } while (cursor);
}

async function read(bucket, request, { kind, key }) {
    const head = request.method === 'HEAD';
    const headers = new Headers({ 'Cache-Control': 'no-store' });
    if (kind === 'index') {
        const index = Object.create(null);
        for await (const item of list(bucket, key)) index[item.key.slice(key.length).split('/')[0]] = item.httpEtag;
        const body = JSON.stringify(index);
        headers.set('Content-Type', 'application/json');
        headers.set('Content-Length', body.length);
        return new Response(head ? null : body, { headers });
    }
    const object = head ? await bucket.head(key) : await bucket.get(key);
    if (!object || object.customMetadata?.directory) return new Response(null, { status: 404 });
    headers.set('ETag', object.httpEtag);
    if (request.headers.get('If-None-Match') === object.httpEtag) {
        await object.body?.cancel();
        return new Response(null, { status: 304, headers });
    }
    // Present on artifacts uploaded with a digest.
    const sha256 = object.customMetadata?.sha256;
    if (sha256) headers.set(checksum, sha256);
    headers.set('Content-Length', object.size);
    headers.set('Content-Type', kind === 'map' ? 'application/vnd.reservoir.outputs+json-lines' : 'application/octet-stream');
    return new Response(head ? null : object.body, { headers });
}

function references(output, needed) {
    if (output === null || typeof output === 'boolean') return;
    if (typeof output === 'object') {
        for (const item of Object.values(output)) references(item, needed);
    } else if (typeof output === 'bigint' && output >= 0n && output < 2n ** 64n) {
        needed.add(output.toString(16).padStart(16, '0'));
    } else if (typeof output === 'string' && /^[0-9a-f]{16}(\.[A-Za-z0-9._-]+)?$/.test(output)) {
        needed.add(output.slice(0, 16));
    } else throw new SyntaxError('invalid output');
}

// Lake's numeric hashes can exceed Number.MAX_SAFE_INTEGER.
function exact(_, value, context) {
    if (typeof value !== 'number') return value;
    if (!/^\d+$/.test(context.source)) throw new SyntaxError('expected uint64');
    return BigInt(context.source);
}

// Keep the original JSON. A reviver slows parsing about tenfold, so only rows
// that may hold a bare number get one; references() rejects any it missed.
function entry(line, needed, incoming = false) {
    const pair = JSON.parse(line, /[[,:]\s*-?\d/.test(line) ? exact : undefined);
    if (!Array.isArray(pair) || pair.length !== 2 || typeof pair[0] !== 'string' || !hash.test(pair[0])) {
        throw new SyntaxError('expected [input hash, outputs]');
    }
    // Existing unions may still contain old executable outputs.
    if (incoming && !allowedOutput(pair[1])) throw new SyntaxError('unsupported upload');
    references(pair[1], needed);
    return pair[0];
}

const encoder = new TextEncoder();

// Keep only a chunk and the unfinished row. SQLite's row limit applies to
// incoming entries, not to the total length of the package history.
async function* rows(body, limit = 64 * 2 ** 20) {
    const decoder = new TextDecoder('utf-8', { fatal: true });
    let tail = '';
    let header = true;
    for await (const chunk of body) {
        const lines = (tail + decoder.decode(chunk, { stream: true })).split('\n');
        tail = lines.pop();
        for (const line of lines) {
            if (header) {
                if (line.trim() !== schema) throw new SyntaxError('unexpected Lake schema');
                header = false;
            } else if (line.trim()) yield line;
        }
        if (tail.length > limit) throw new RangeError('Lake entry too large');
    }
    tail += decoder.decode();
    if (header) {
        if (tail.trim() !== schema) throw new SyntaxError('unexpected Lake schema');
    } else if (tail.trim()) yield tail;
}

// A conditional PUT lost to the object already there.
class Superseded extends Error {}

class Corrupt extends Error {}

// Holds back the last chunk until the bytes hash to the artifact's name, so
// R2 never receives the declared length of a corrupt upload to commit. They
// must also match the base64 sha256, if the client declared one.
async function* verified(body, size, digest, sha256) {
    const hasher = new LakeHash(size);
    const strong = sha256 && createHash('sha256');
    let held;
    try {
        for await (const chunk of body ?? []) {
            hasher.update(chunk);
            strong?.update(chunk);
            if (held) yield held;
            held = chunk;
        }
        if (hasher.digest() !== digest) throw new Corrupt('Artifact bytes do not match its hash');
        if (strong && strong.digest('base64') !== sha256) throw new Corrupt('Artifact bytes do not match their SHA-256');
    } catch (error) {
        if (error instanceof RangeError) throw new Corrupt('Artifact length does not match Content-Length');
        throw error;
    }
    if (held) yield held;
}

// An empty object stands for an artifact only when its name is the empty hash.
function intact(item) {
    return item && (item.size > 0 || item.key.endsWith('/' + empty + '.art'));
}

async function unchanged(bucket, key, previous) {
    const current = await bucket.get(key, { onlyIf: { etagMatches: previous.etag } });
    if (!current?.body) throw new Superseded();
    return current.body;
}

function busy() {
    return new Response('Package busy', { status: 503, headers: { 'Retry-After': '1' } });
}

async function publish(bucket, key, previous, size, chunks, customMetadata, verifySuperseded = false) {
    const stream = new FixedLengthStream(size);
    const onlyIf = previous ? { etagMatches: previous.etag } : create;
    const writer = stream.writable.getWriter();
    let reading = false;
    const pump = async () => {
        try {
            // A rejected write would make for-await close verified() before
            // R2 tells us whether this was a duplicate.
            for (;;) {
                reading = true;
                const { value, done } = await chunks.next();
                reading = false;
                if (done) break;
                await writer.write(value);
            }
            await writer.close();
        } catch (error) {
            await writer.abort(error);
            throw error;
        }
    };
    const body = pump();
    const put = (async () => {
        const stored = await bucket.put(key, stream.readable, { onlyIf, customMetadata });
        if (!stored) throw new Superseded();
        return stored;
    })();
    try {
        const [stored] = await Promise.all([put, body]);
        return stored;
    } catch (error) {
        if (!stream.readable.locked) await stream.readable.cancel(error).catch(() => {});
        const [sent, pumped] = await Promise.allSettled([put, body, writer.abort(error)]);
        // A corrupt upload or lost precondition explains R2's failure.
        // Otherwise R2's own error, which busy() needs, explains the pump's,
        // which can reject first once R2 drops the stream.
        const known = reason => reason instanceof Corrupt || reason instanceof Superseded;
        const cause = known(pumped.reason) ? pumped.reason : sent.reason ?? error;
        if (cause instanceof Superseded) {
            // Finish verifying an artifact even if R2 refused the upload
            // before reading any of it, so corrupt duplicate bytes get 400.
            if (verifySuperseded) {
                // A failed input read closes the generator too. Never mistake
                // that for a verified EOF when R2 has cancelled its reader.
                if (reading) throw pumped.reason;
                while (!(await chunks.next()).done) {}
            }
            return null;
        }
        throw cause;
    } finally {
        await chunks.return();
    }
}

async function sha256Of(chunks) {
    const hasher = createHash('sha256');
    for await (const chunk of chunks) hasher.update(chunk);
    return hasher.digest('base64');
}

// Create-only PUTs need no coordinator: the first writer wins, and a later one
// succeeds only with the same bytes. The name alone does not prove that, since
// Lake's 64-bit hash can be collided.
async function artifact(bucket, request, target) {
    if (['GET', 'HEAD'].includes(request.method)) return read(bucket, request, target);
    const { key } = target;
    const size = Number(request.headers.get('Content-Length'));
    let sha256 = request.headers.get(checksum);
    if (sha256 !== null && !/^[A-Za-z0-9+/]{43}=$/.test(sha256)) {
        return new Response(`Expected ${checksum} in base64`, { status: 400 });
    }
    const chunks = verified(request.body, size, key.slice(-20, -4), sha256);
    // Lake sends no SHA-256. Look first so that we can hash its request
    // on a duplicate. A declared digest needs no HEAD on a new upload.
    let existing = sha256 ? null : await bucket.head(key);
    try {
        if (existing) sha256 = await sha256Of(chunks);
        else if (await publish(bucket, key, null, size, chunks, sha256 ? { sha256 } : undefined, true)) {
            return new Response(null);
        }
    } catch (error) {
        if (!(error instanceof Corrupt)) throw error;
        return new Response(error.message, { status: 400 });
    }
    if (!sha256) return busy();
    existing ??= await bucket.head(key);
    if (!existing) return busy();
    let stored = existing.customMetadata?.sha256;
    if (stored === undefined) {
        const legacy = await bucket.get(key);
        if (!legacy) return busy();
        stored = await sha256Of(legacy.body);
    }
    if (stored !== sha256) {
        return new Response('A different artifact is already stored under this hash', { status: 409 });
    }
    return new Response(null, { status: request.headers.get('If-None-Match') === '*' ? 412 : 200 });
}

// Merges maps into the union, one instance per Lake toolchain/package.
export class Coordinator {
    queue = Promise.resolve();

    constructor(sql, bucket) {
        this.sql = sql;
        this.bucket = bucket;
        sql.exec('CREATE TABLE IF NOT EXISTS incoming (input TEXT PRIMARY KEY, line TEXT)');
        sql.exec('CREATE TABLE IF NOT EXISTS needed (digest TEXT PRIMARY KEY)');
    }

    // Serialize union changes across R2 awaits without holding a
    // blockConcurrencyWhile gate.
    serialize(task) {
        const next = this.queue.then(task);
        this.queue = next.catch(() => {});
        return next;
    }

    async fetch(request) {
        const target = route(new URL(request.url));
        // During a deploy, an isolate of the previous Worker can still forward artifacts here.
        if (target.kind === 'artifact') return artifact(this.bucket, request, target);
        return this.serialize(() => this.merge(request, target));
    }

    async merge(request, { key, artifacts }) {
        const sql = this.sql;
        sql.exec('DELETE FROM incoming');
        sql.exec('DELETE FROM needed');
        // Artifacts this request names that no row of the union does.
        const unmapped = new Set();
        try {
            for await (const line of rows(request.body, 2 ** 21)) {
                const value = line.trim();
                const input = entry(value, unmapped, true);
                if (encoder.encode(value).length + input.length > 2 ** 21) throw new RangeError('Lake entry too large');
                sql.exec('INSERT OR REPLACE INTO incoming VALUES (?,?)', input, value);
            }
        } catch (error) {
            if (!(error instanceof SyntaxError || error instanceof TypeError || error instanceof RangeError)) throw error;
            return new Response('Invalid Lake map', { status: 400 });
        }
        const previous = await this.bucket.get(key);
        if (previous) {
            for await (const line of rows(previous.body)) {
                const input = entry(line, { add: digest => unmapped.delete(digest) });
                sql.exec('DELETE FROM incoming WHERE input=?', input);
            }
        }
        const [{ count, bytes }] = sql.exec(
            'SELECT count(*) AS count,sum(length(CAST(line AS BLOB))+1) AS bytes FROM incoming');
        if (!count) return new Response('0\n');
        for (const { line } of sql.exec('SELECT line FROM incoming')) {
            const needed = new Set();
            entry(line, needed);
            for (const digest of needed) sql.exec('INSERT OR IGNORE INTO needed VALUES (?)', digest);
        }
        // The union vouches for the artifacts it names: a merge checked each, and
        // nothing deletes one. The rest take one HEAD each, six at a time: a
        // Worker's limit on connections awaiting headers. Listing the package
        // instead grows with its history.
        const digests = [...sql.exec('SELECT digest FROM needed')].map(row => row.digest).filter(digest => unmapped.has(digest));
        if (digests.length > maxDigests) {
            return new Response(`Lake map names ${digests.length} new artifacts, over ${maxDigests}; split it`, { status: 413 });
        }
        for (let i = 0; i < digests.length; i += 6) {
            const wave = digests.slice(i, i + 6);
            const found = await Promise.all(wave.map(digest => this.bucket.head(artifacts + digest + '.art')));
            const absent = wave.find((_, j) => !intact(found[j]));
            if (absent) return new Response('Missing artifact ' + absent, { status: 409 });
        }
        const initial = encoder.encode(schema + '\n');
        const bucket = this.bucket;
        async function* append() {
            if (previous) {
                yield* await unchanged(bucket, key, previous);
            } else yield initial;
            for (const { line } of sql.exec('SELECT line FROM incoming ORDER BY rowid')) yield encoder.encode(line + '\n');
        }
        const stored = await publish(bucket, key, previous, (previous?.size ?? initial.length) + bytes, append());
        if (!stored) return busy();
        sql.exec('DELETE FROM incoming');
        return new Response(count + '\n');
    }
}

// An object and its directory marker contend for the same key. Once
// created, neither changes kind, including during concurrent first writes.
async function plain(bucket, request, { parts, key }, conditional) {
    for (let i = 2; i < parts.length; i++) {
        const parent = objectKey(parts.slice(0, i).join('/'));
        const existing = await bucket.head(parent);
        if (existing?.customMetadata?.directory) continue;
        if (existing || (!await bucket.put(parent, null, { onlyIf: create, customMetadata: { directory: '1' } })
            && !(await bucket.head(parent))?.customMetadata?.directory)) return new Response(null, { status: 409 });
    }
    const current = await bucket.head(key);
    if (current?.customMetadata?.directory) return new Response(null, { status: 409 });
    if (current && conditional) return new Response(null, { status: 412 });
    const stored = await bucket.put(key, request.body, { onlyIf: current ? undefined : create });
    if (!stored) {
        if ((await bucket.head(key))?.customMetadata?.directory) return new Response(null, { status: 409 });
        return new Response(null, { status: conditional ? 412 : 503 });
    }
    return new Response(null);
}

// R2 signals throttled lists and competing writes with 10058, and asks to
// retry an internal error (10001) or unavailability (10043). A read can fail
// with those for one object indefinitely, so only R2's put, which the client
// repeats, passes them off as transient.
function transient(error) {
    return error.retryable || error.overloaded || /\(10058\)|^put: .*\((10001|10043)\)$/.test(error.message);
}

// Serve the Lake S3 paths and plain translation objects from the same bucket.
export default {
    async fetch(request, env) {
        try {
            return await handle(request, env.ARTIFACTS, env);
        } catch (error) {
            console.error(request.method, new URL(request.url).pathname, error);
            if (!transient(error)) throw error;
            return busy();
        }
    },
};

async function handle(request, bucket, env) {
    const target = route(new URL(request.url));
    if (!target) return new Response(null, { status: 404 });
    const { kind, key } = target;
    const reading = ['GET', 'HEAD'].includes(request.method);
    if (!reading) {
        if (kind === 'index') return new Response(null, { status: 405 });
        const response = upload(request, env, kind, key);
        if (response) return response;
    }
    if (kind === 'artifact') return artifact(bucket, request, target);
    if (kind === 'map' && !reading) return env.PACKAGES.getByName(target.artifacts).fetch(request);
    if (reading) return read(bucket, request, target);
    return plain(bucket, request, target, request.headers.get('If-None-Match') === '*');
}
