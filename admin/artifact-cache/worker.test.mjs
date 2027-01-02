import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { DatabaseSync } from 'node:sqlite';
import { LakeHash, empty } from './lake-hash.mjs';
import worker, { Coordinator } from './worker.mjs';

globalThis.FixedLengthStream = class extends TransformStream {
    constructor(size) {
        super({
            transform(chunk, controller) { size -= chunk.byteLength; controller.enqueue(chunk); },
            flush() { assert.equal(size, 0); },
        });
    }
};

function lake(bytes) {
    const hasher = new LakeHash(bytes.length);
    hasher.update(bytes);
    return hasher.digest();
}

// Artifact paths named by the Lake hash of their text.
const path = text => `/lake/a/v/rind/${lake(new TextEncoder().encode(text))}.art`;
const digestOf = text => path(text).slice(-20, -4);
const token = 'w'.repeat(64);
const artifact = path('one');
const other = path('two');
const map = '/lake/r/v/rind/rev.jsonl';
const unionKey = 'lake/r/v/rind/union.jsonl';
const schema = '"2026-03-17"\n';
const first = `["aaaaaaaaaaaaaaaa",["${digestOf('one')}.ilean"]]\n`;
// Lake writes a bare uint64 for an `.art` output, here past 2^53.
const legacy = BigInt('0x' + digestOf('one'));
const second = `["bbbbbbbbbbbbbbbb","${digestOf('two')}.ilean"]\n`;
assert.ok(BigInt('0x' + digestOf('two')) > BigInt(Number.MAX_SAFE_INTEGER));

function cache() {
    const files = new Map();
    const bucket = {
        async head(key) { return files.get(key) ?? null; },
        async get(key) {
            const file = files.get(key);
            if (!file) return null;
            return { ...file, body: new Response(file.bytes).body };
        },
        async put(key, value, { onlyIf, customMetadata } = {}) {
            const bytes = await new Response(value).arrayBuffer();
            const current = files.get(key);
            if (onlyIf instanceof Headers && onlyIf.get('If-None-Match') === '*' && current) return null;
            if (onlyIf?.etagMatches && current?.etag !== onlyIf.etagMatches) return null;
            const etag = createHash('md5').update(new Uint8Array(bytes)).digest('hex');
            const file = { key, customMetadata, bytes, etag, httpEtag: '"' + etag + '"', size: bytes.byteLength };
            files.set(key, file);
            return file;
        },
        async list({ prefix, cursor }) {
            const matches = [...files.values()].filter(file => file.key.startsWith(prefix) && (!cursor || file.key > cursor))
                .sort((a, b) => a.key.localeCompare(b.key));
            return { objects: matches.slice(0, 1), truncated: matches.length > 1, cursor: matches[0]?.key };
        },
    };
    const packages = new Map();
    const PACKAGES = {
        getByName(prefix) {
            if (!packages.has(prefix)) {
                const db = new DatabaseSync(':memory:');
                const sql = { exec(query, ...params) { return db.prepare(query).all(...params); } };
                packages.set(prefix, new Coordinator(sql, bucket));
            }
            return packages.get(prefix);
        },
    };
    const send = (path, body, headers = {}, method = body === undefined ? 'GET' : 'PUT') => {
        if (body !== undefined) headers = { Authorization: 'Bearer ' + token, 'Content-Length': String(body.length), ...headers };
        return worker.fetch(new Request('https://artifacts.kixel.quest' + path, { method, headers, body }),
            { WRITER: token, ARTIFACTS: bucket, PACKAGES });
    };
    return Object.assign(send, { bucket, packages: PACKAGES, coordinator: PACKAGES.getByName('lake/a/v/rind/') });
}

test('plain keys replace, Lake artifacts stay immutable, and conditional writes report conflicts', async () => {
    const send = cache();
    const plain = '/rind/translations/test.tar.gz';
    assert.equal((await send(plain, 'value', { Authorization: '' })).status, 401);
    for (const path of [plain, artifact]) {
        // A repeat artifact upload can only carry the same bytes.
        const again = path === plain ? 'two' : 'one';
        assert.equal((await send(path, 'one')).status, 200);
        assert.equal((await send(path, again, { 'If-None-Match': '*' })).status, 412);
        assert.equal((await send(path, again)).status, 200);
        const head = await send(path, undefined, {}, 'HEAD');
        assert.equal(head.body, null);
        assert.equal(head.headers.get('Content-Length'), '3');
        assert.equal((await send(path, undefined, { 'If-None-Match': head.headers.get('ETag') })).status, 304);
        assert.equal(await (await send(path)).text(), path === plain ? 'two' : 'one');
    }
    assert.equal((await send('/lake/r/v/rind/union.jsonl/extra', 'bad')).status, 404);
});

test('even an authorized writer cannot publish executable mappings', async () => {
    const send = cache();
    await send(artifact, 'one');
    for (const ext of ['ir', 'ir.sig', 'olean', 'ltar', 'so']) {
        const data = { r: digestOf('one') + '.' + ext };
        assert.equal((await send(map, schema + JSON.stringify(['a'.repeat(16), data]) + '\n')).status, 400);
    }
    for (const data of [legacy, `[${legacy}]`, '"0123456789abcdef.ir"', '{"o":["0123456789abcdef.ilean"]}']) {
        assert.equal((await send(map, schema + `["aaaaaaaaaaaaaaaa",${data}]\n`)).status, 400);
    }
    assert.equal((await send(map)).status, 404);
});

test('only complete maps publish across concurrent writers', async () => {
    const send = cache();
    assert.equal((await send(map, schema + first)).status, 409);
    assert.equal((await send(map)).status, 404);
    assert.equal((await send(map, schema + '["bbbbbbbbbbbbbbbb",18446744073709551616]\n')).status, 400);
    await send(artifact, 'one');
    await send(other, 'two');
    const responses = await Promise.all([send(map, schema + first), send(map, schema + second)]);
    for (const response of responses) assert.equal(await response.text(), '1\n');
    assert.equal(await (await send(map, schema + second.replaceAll('b', 'a'))).text(), '0\n');
    const union = await send(map.replace('rev', 'other'));
    assert.deepEqual((await union.text()).trim().split('\n').sort(), [schema.trim(), first.trim(), second.trim()].sort());
    await send(map.replace('rind', 'foo'), schema + '["aaaaaaaaaaaaaaaa",null]\n');
    const index = await (await send('/lake/r/v/')).json();
    assert.deepEqual(Object.keys(index).sort(), ['foo', 'rind']);
    assert.equal(index.rind, union.headers.get('ETag'));
    const extra = '["cccccccccccccccc",true]\n';
    const added = await Promise.all([send(map, schema + extra), send(map, schema + extra)]);
    assert.deepEqual((await Promise.all(added.map(r => r.text()))).sort(), ['0\n', '1\n']);
});

test('a plain key cannot also be a directory, including on concurrent creation', async () => {
    const send = cache();
    const key = '/tool/dir';
    const writes = await Promise.all([send(key, 'parent'), send(key + '/file', 'child')]);
    assert.deepEqual(writes.map(r => r.status).sort(), [200, 409]);
    assert.equal((await send('/tool/other/file', 'value')).status, 200);
    assert.equal((await send('/tool/other', 'replace')).status, 409);
    assert.equal((await send('/tool/other')).status, 404);
});

test('checks every artifact in waves of six HEADs, never a listing, before publishing any mapping', async () => {
    const send = cache();
    const texts = Array.from({ length: 20 }, (_, i) => 'data' + i);
    const body = schema + texts.map((text, i) => `["${String(i).padStart(16, '0')}","${digestOf(text)}.ilean"]\n`).join('');
    for (const text of texts.slice(0, -1)) await send(path(text), text);
    send.bucket.list = () => assert.fail('must not list the package');
    const { head } = send.bucket;
    let running = 0;
    let peak = 0;
    send.bucket.head = async key => {
        peak = Math.max(peak, ++running);
        await new Promise(setImmediate);
        running--;
        return head(key);
    };
    const missing = await send(map, body);
    assert.equal(missing.status, 409);
    assert.equal(await missing.text(), 'Missing artifact ' + digestOf(texts.at(-1)));
    assert.equal((await send(map)).status, 404);
    await send(path(texts.at(-1)), texts.at(-1));
    assert.equal(await (await send(map, body)).text(), '20\n');
    assert.equal(peak, 6);
});

test('an artifact the union names needs no HEAD, however its row spells it, but a new one does', async () => {
    const send = cache();
    await send(artifact, 'one');
    await send(other, 'two');
    const old = `["bbbbbbbbbbbbbbbb",${BigInt('0x' + digestOf('two'))}]\n`;
    await send.bucket.put(unionKey, schema + first + old);
    const { head } = send.bucket;
    const checked = [];
    send.bucket.head = key => { checked.push(key.slice(-20, -4)); return head(key); };
    // Old unions used exact uint64s even beyond the JS safe integer range.
    const known = `["cccccccccccccccc",["${digestOf('one')}.ilean","${digestOf('two')}.ilean"]]\n`;
    assert.equal(await (await send(map, schema + known)).text(), '1\n');
    assert.deepEqual(checked, []);
    const mixed = `["dddddddddddddddd",["${digestOf('one')}.ilean","${digestOf('three')}.ilean"]]\n`;
    const missing = await send(map, schema + mixed);
    assert.equal(missing.status, 409);
    assert.equal(await missing.text(), 'Missing artifact ' + digestOf('three'));
    assert.deepEqual(checked, [digestOf('three')]);
    assert.equal(await (await send(map)).text(), schema + first + old + known);
});

test('an input the union already maps vouches for nothing its repeat names', async () => {
    const send = await seeded();
    const repeat = first.replace(digestOf('one'), digestOf('two'));
    // Dropped as a duplicate, so its missing artifact does not matter.
    assert.equal(await (await send(map, schema + repeat)).text(), '0\n');
    const missing = await send(map, schema + repeat + second);
    assert.equal(await missing.text(), 'Missing artifact ' + digestOf('two'));
    // The last of two rows for one input wins, so only its artifact is checked.
    const twice = second.replace(/,.*]/, `,"${digestOf('three')}.ilean"]`) + second;
    await send(other, 'two');
    assert.equal(await (await send(map, schema + twice)).text(), '1\n');
    assert.equal(await (await send(map)).text(), schema + first + second);
});

test('artifacts the union names do not count toward what one invocation can check', async () => {
    const send = cache();
    const row = (key, digests) => `["${key.repeat(16)}",[${digests}]]\n`;
    const digests = Array.from({ length: 9_998 }, (_, i) => `"${i.toString(16).padStart(16, '0')}.ilean"`);
    await send.bucket.put(unionKey, schema + row('a', digests));
    send.bucket.head = () => assert.fail('must not check any');
    assert.equal(await (await send(map, schema + row('b', digests))).text(), '1\n');
});

test('a map naming more artifacts than one invocation can check is refused before any check', async () => {
    const send = cache();
    send.bucket.head = () => assert.fail('must not check any');
    const digests = Array.from({ length: 9_998 }, (_, i) => `"${i.toString(16).padStart(16, '0')}.ilean"`);
    assert.equal((await send(map, schema + `["aaaaaaaaaaaaaaaa",[${digests}]]\n`)).status, 413);
    assert.equal((await send(map)).status, 404);
});

async function seeded() {
    const send = cache();
    await send(artifact, 'one');
    await send(map, schema + first);
    return send;
}

test('transient coordinator failures tell clients to retry', async t => {
    t.mock.method(console, 'error', () => {});
    const send = cache();
    for (const flag of ['retryable', 'overloaded']) {
        send.coordinator.fetch = async () => { throw Object.assign(new Error('reset'), { [flag]: true }); };
        const response = await send(map, schema + first);
        assert.equal(response.status, 503);
        assert.equal(response.headers.get('Retry-After'), '1');
    }
});

test('artifacts are served without the coordinator', async () => {
    const send = cache();
    send.packages.getByName = () => { throw new Error('coordinator reached'); };
    assert.equal((await send(artifact, 'one')).status, 200);
    assert.equal((await send(artifact, undefined, {}, 'HEAD')).headers.get('Content-Length'), '3');
    assert.equal(await (await send(artifact)).text(), 'one');
    await assert.rejects(send(map, schema + first), /coordinator reached/);
});

test('the coordinator serves artifacts a previous Worker forwards during a deploy', async () => {
    const { coordinator } = cache();
    const forward = (method, body) => coordinator.fetch(new Request('https://artifacts.kixel.quest' + artifact,
        { method, body, headers: body && { 'Content-Length': String(body.length), 'If-None-Match': '*' } }));
    assert.equal((await forward('PUT', 'two')).status, 400);
    assert.equal((await forward('PUT', 'one')).status, 200);
    assert.equal((await forward('PUT', 'one')).status, 412);
    assert.equal((await forward('HEAD')).headers.get('Content-Length'), '3');
    assert.equal(await (await forward('GET')).text(), 'one');
});

// R2 can drop the stream, failing the pump, before its own result arrives.
function dropped(result) {
    return async (key, body) => {
        const reader = body.getReader();
        await reader.read();
        await reader.cancel(new Error('stream dropped'));
        await new Promise(setImmediate);
        return result();
    };
}

test('a dropped stream keeps the outcome R2 reports', async t => {
    t.mock.method(console, 'error', () => {});
    const send = cache();
    // Another writer stores the artifact first.
    const { put } = send.bucket;
    const sha256 = { 'x-amz-checksum-sha256': createHash('sha256').update('one').digest('base64') };
    const lost = dropped(() => null);
    send.bucket.put = async (...args) => { await put(artifact.slice(1), 'one'); return lost(...args); };
    // Its bytes are gone unhashed, so a PUT that declared no digest must retry.
    assert.equal((await send(artifact, 'one')).status, 503);
    assert.equal((await send(artifact, 'one', { ...sha256 })).status, 200);
    assert.equal((await send(artifact, 'one', { ...sha256, 'If-None-Match': '*' })).status, 412);
    send.bucket.head = async () => null;
    for (const code of [10001, 10043, 10058]) {
        send.bucket.put = dropped(() => { throw new Error(`put: failed (${code})`); });
        assert.equal((await send(artifact, 'one')).status, 503);
    }
    send.bucket.put = dropped(() => { throw new Error('put: failed (10002)'); });
    await assert.rejects(send(artifact, 'one'), /10002/);
});

test('an object R2 cannot read fails loudly, even during a PUT', async t => {
    const log = t.mock.method(console, 'error', () => {});
    const send = await seeded();
    send.bucket.get = async () => { throw new Error('get: failed (10043)'); };
    await assert.rejects(send(artifact), /10043/);
    assert.deepEqual(log.mock.calls[0].arguments.slice(0, 2), ['GET', artifact]);
    await assert.rejects(send(map, schema + first.replace('aaaaaaaaaaaaaaaa', 'cccccccccccccccc')), /10043/);
});

test('lost union preconditions release the queue even without a body consumer', async () => {
    const send = await seeded();
    const extra = schema + first.replace('aaaaaaaaaaaaaaaa', 'cccccccccccccccc');
    const { get, put } = send.bucket;
    send.bucket.get = (key, condition) => condition ? {} : get(key);
    assert.equal((await send(map, extra)).status, 503);
    send.bucket.get = get;
    send.bucket.put = async () => null;
    assert.equal((await send(map, extra)).status, 503);
    send.bucket.put = put;
    assert.equal(await (await send(map, extra)).text(), '1\n');
});

test('a committed append survives a lost acknowledgement, and its retry adds nothing', async () => {
    const send = await seeded();
    const { put } = send.bucket;
    const extra = first.replace('aaaaaaaaaaaaaaaa', 'cccccccccccccccc');
    send.bucket.put = async (...args) => { await put(...args); throw new Error('lost'); };
    await assert.rejects(send(map, schema + extra), /lost/);
    send.bucket.put = put;
    assert.equal(await (await send(map, schema + extra)).text(), '0\n');
    assert.equal(await (await send(map)).text(), schema + first + extra);
});

test('stored rows can exceed the incoming SQLite limit', async () => {
    const send = cache();
    const large = schema + '["aaaaaaaaaaaaaaaa",true' + ' '.repeat(2 ** 21) + ']\n';
    await send.bucket.put(unionKey, large);
    const get = send.bucket.get;
    send.bucket.get = async key => {
        const file = await get(key);
        const bytes = new Uint8Array(file.bytes);
        return { ...file, body: [bytes.slice(0, -2), bytes.slice(-2)] };
    };
    assert.equal((await send(map, large)).status, 400);
    assert.equal(await (await send(map, schema + '["bbbbbbbbbbbbbbbb",true]\n')).text(), '1\n');
});

test('Lake hashes match the vectors admin/lake-cache-sync also checks, however the bytes arrive', () => {
    const { vectors } = JSON.parse(readFileSync(new URL('./lake-hash.json', import.meta.url)));
    assert.equal(vectors[0].hash, empty);
    for (const vector of vectors) {
        const bytes = vector.hex === undefined
            ? Uint8Array.from({ length: vector.counter }, (_, i) => (i * 31 + 7) & 255)
            : Uint8Array.from(Buffer.from(vector.hex, 'hex'));
        for (const step of [1, 3, 8, 1 << 16, bytes.length || 1]) {
            const hasher = new LakeHash(bytes.length);
            for (let i = 0; i < bytes.length; i += step) hasher.update(bytes.subarray(i, i + step));
            assert.equal(hasher.digest(), vector.hash, `${vector.counter ?? vector.source} in ${step}-byte chunks`);
        }
    }
    const short = new LakeHash(2);
    short.update(new Uint8Array(1));
    assert.throws(() => short.digest(), RangeError);
    assert.throws(() => short.update(new Uint8Array(2)), RangeError);
});

test('only the empty hash names an empty artifact, on PUT, presign and publication', async () => {
    const send = cache();
    const blank = `/lake/a/v/rind/${empty}.art`;
    const presign = (path, size) => worker.fetch(new Request(`https://local${path}?upload=presign&size=${size}&sha256=${'0'.repeat(64)}`,
        { method: 'POST', headers: { Authorization: 'Bearer ' + token } }),
    { WRITER: token, ACCESS_KEY_ID: 'test', SECRET_ACCESS_KEY: 'test', R2_ACCOUNT_ID: '0'.repeat(32),
        PACKAGES: { getByName: () => send.coordinator } });
    assert.equal((await send(artifact, '')).status, 400);
    assert.equal((await presign(artifact, 0)).status, 400);
    assert.equal((await presign(blank, 0)).status, 200);
    assert.equal((await send(blank, '')).status, 200);
    assert.equal(await (await send(map, schema + `["cccccccccccccccc","${empty}.ilean"]\n`)).text(), '1\n');
    // A poisoned object, from before this check or a presigned PUT, cannot be named.
    await send.bucket.put(artifact.slice(1), '');
    assert.equal(await (await send(map, schema + first)).text(), `Missing artifact ${digestOf('one')}`);
    const many = Array.from({ length: 7 }, (_, i) => 'many' + i);
    for (const text of many) await send(path(text), text);
    const listed = schema + `["dddddddddddddddd",[${[...many, 'one'].map(text => `"${digestOf(text)}.ilean"`).join(',')}]]\n`;
    assert.equal((await send(map, listed)).status, 409);
});

test('a stored artifact accepts only the same bytes again, whether or not the PUT declares its SHA-256', async () => {
    const send = cache();
    const declare = text => ({ 'x-amz-checksum-sha256': createHash('sha256').update(text).digest('base64') });
    assert.equal((await send(artifact, 'one', declare('two'))).status, 400);
    assert.equal((await send(artifact, 'one', { 'x-amz-checksum-sha256': 'one' })).status, 400);
    assert.equal((await send(artifact, undefined, {}, 'HEAD')).status, 404);
    assert.equal((await send(artifact, 'one', declare('one'))).status, 200);
    for (const method of ['GET', 'HEAD']) {
        assert.equal((await send(artifact, undefined, {}, method)).headers.get('x-amz-checksum-sha256'),
            declare('one')['x-amz-checksum-sha256']);
    }
    for (const headers of [{}, declare('one')]) {
        assert.equal((await send(artifact, 'one', { ...headers })).status, 200);
        assert.equal((await send(artifact, 'one', { ...headers, 'If-None-Match': '*' })).status, 412);
    }
    // Other bytes under the name, as a collision of the Lake hash would store.
    await send.bucket.put(artifact.slice(1), 'collision');
    for (const headers of [{}, declare('one'), { 'If-None-Match': '*' }]) {
        assert.equal((await send(artifact, 'one', { ...headers })).status, 409);
    }
    const read = await send(artifact);
    assert.equal(read.headers.get('x-amz-checksum-sha256'), null);
    assert.equal(await read.text(), 'collision');
});

test('a duplicate PUT uses the stored checksum metadata without rereading R2', async () => {
    const send = cache();
    const checksum = { 'x-amz-checksum-sha256': createHash('sha256').update('one').digest('base64') };
    assert.equal((await send(artifact, 'one', checksum)).status, 200);
    send.bucket.get = async () => assert.fail('duplicate PUT must use head metadata');
    assert.equal((await send(artifact, 'one')).status, 200);
    assert.equal((await send(artifact, 'one', { ...checksum, 'If-None-Match': '*' })).status, 412);
});

test('a duplicate PUT verifies the tail even if R2 never reads it or drops the stream first', async () => {
    const send = cache();
    const checksum = createHash('sha256').update('one').digest('base64');
    await send.bucket.put(artifact.slice(1), 'one', { customMetadata: { sha256: checksum } });
    send.bucket.get = () => assert.fail('must not reread R2');
    // Each byte is a separate chunk. An early failed write leaves the last
    // byte unread, and only that byte differs.
    const upload = body => worker.fetch(new Request('https://local' + artifact, {
        method: 'PUT', duplex: 'half', body: ReadableStream.from(body),
        headers: { Authorization: 'Bearer ' + token, 'Content-Length': '3', 'If-None-Match': '*',
            'x-amz-checksum-sha256': checksum },
    }), { WRITER: token, ARTIFACTS: send.bucket });
    for (const put of [async () => null, dropped(() => null)]) {
        let attempts = 0;
        send.bucket.put = (...args) => { attempts++; return put(...args); };
        const bytes = text => [...text].map(c => Buffer.from(c));
        assert.equal((await upload(bytes('onx'))).status, 400);
        assert.equal((await upload(bytes('one'))).status, 412);
        assert.equal(attempts, 2);
    }
});

test('a legacy duplicate PUT falls back to reading the stored object', async () => {
    const send = cache();
    await send.bucket.put(artifact.slice(1), 'one');
    const get = send.bucket.get;
    let reads = 0;
    send.bucket.get = async (...args) => { reads++; return get(...args); };
    assert.equal((await send(artifact, 'one')).status, 200);
    assert.equal(reads, 1);
});

test('a direct PUT whose bytes miss its hash never reaches its full length in R2', async () => {
    const send = cache();
    const put = send.bucket.put;
    let received = 0;
    send.bucket.put = async (key, value, options) => {
        if (!key.startsWith('lake/a/')) return put(key, value, options);
        const reader = value.getReader();
        for (let chunk; !(chunk = await reader.read()).done;) received += chunk.value.byteLength;
        return put(key, new Uint8Array(received), options);
    };
    const response = await send(artifact, 'two');
    assert.equal(response.status, 400);
    assert.match(await response.text(), /do not match/);
    assert.ok(received < 3);
    assert.equal((await send(artifact, undefined, {}, 'HEAD')).status, 404);
    send.bucket.put = put;
    assert.equal((await send(artifact, 'one')).status, 200);
    assert.equal(await (await send(artifact)).text(), 'one');
});
