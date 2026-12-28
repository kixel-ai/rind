import assert from 'node:assert/strict';
import { createHash, createHmac } from 'node:crypto';
import test from 'node:test';
import { upload } from './upload.mjs';

const env = { WRITER: 'a'.repeat(64), ACCESS_KEY_ID: 'example', SECRET_ACCESS_KEY: 'test', R2_ACCOUNT_ID: 'ab'.repeat(16) };
const key = 'lake/a/toolchain/rind/0123456789abcdef.art';
const bearer = 'Bearer ' + env.WRITER;

function put(size, authorization = bearer, kind = 'object') {
    const headers = { Authorization: authorization, 'Content-Length': String(size) };
    return upload(new Request('https://artifacts.kixel.quest/rind/translations/file', { method: 'PUT', headers }), env, kind);
}

const sha256 = 'ab'.repeat(32);
const checksum = Buffer.from(sha256, 'hex').toString('base64');

function sign(size, kind = 'artifact', authorization = bearer, digest = `&sha256=${sha256}`, bindings = env) {
    const url = `https://artifacts.kixel.quest/${key}?upload=presign&size=${size}${digest}`;
    return upload(new Request(url, { method: 'POST', headers: { Authorization: authorization } }), bindings, kind, key);
}

test('accepts the bearer or the Lake S3 credential, never a partial match', () => {
    const lake = `AWS4-HMAC-SHA256 Credential=${env.WRITER}/20261212/auto/s3/aws4_request, SignedHeaders=host, Signature=abc`;
    assert.equal(put(1, lake), null);
    assert.equal(put(1, lake.replace('Credential=', 'Credential=x')).status, 401);
    assert.equal(put(1, bearer.slice(0, -1) + 'b').status, 401);
    assert.equal(sign(1, 'artifact', '').status, 401);
});

test('plain objects stop at 100 MB and maps at 64 MiB', async () => {
    assert.equal(put(100_000_000), null);
    const rejected = put(100_000_001);
    assert.equal(rejected.status, 413);
    assert.match(await rejected.text(), /100000000 bytes/);
    assert.equal(put(2 ** 26 + 1, bearer, 'map').status, 413);
    assert.equal(sign(1, 'object').status, 405);
});

test('presigning requires a valid R2 account binding', () => {
    for (const R2_ACCOUNT_ID of [undefined, '', 'a'.repeat(31), 'A'.repeat(32), env.R2_ACCOUNT_ID + '.example.org']) {
        assert.equal(sign(1, 'artifact', bearer, undefined, { ...env, R2_ACCOUNT_ID }).status, 500);
    }
});

test('presigned Lake PUTs are create-only and bound to a size up to 1 GiB and a SHA-256', async () => {
    assert.equal(sign(2 ** 30 + 1).status, 413);
    assert.equal(sign('-1').status, 400);
    for (const digest of ['', '&sha256=', '&sha256=UNSIGNED-PAYLOAD', `&sha256=${sha256.toUpperCase()}`]) {
        assert.equal(sign(1, 'artifact', bearer, digest).status, 400);
    }
    const response = sign(2 ** 30);
    assert.equal(response.headers.get('Cache-Control'), 'no-store');
    const url = new URL(await response.text());
    assert.equal(url.origin, `https://${env.R2_ACCOUNT_ID}.r2.cloudflarestorage.com`);
    assert.equal(url.pathname, '/kixel-artifacts/' + key);
    assert.equal(url.searchParams.get('X-Amz-SignedHeaders'), 'content-length;host;if-none-match;x-amz-checksum-sha256;x-amz-meta-sha256');
    // As R2 recomputes it from the headers the client sends.
    const verify = (length, checksum) => {
        const query = new URLSearchParams(url.searchParams);
        query.delete('X-Amz-Signature');
        const date = query.get('X-Amz-Date');
        const scope = query.get('X-Amz-Credential').slice('example/'.length);
        const canonical = `PUT\n${url.pathname}\n${query}\ncontent-length:${length}\nhost:${url.host}\nif-none-match:*\n`
            + `x-amz-checksum-sha256:${checksum}\nx-amz-meta-sha256:${checksum}\n\n`
            + `${query.get('X-Amz-SignedHeaders')}\nUNSIGNED-PAYLOAD`;
        const hash = createHash('sha256').update(canonical).digest('hex');
        const signing = scope.split('/').reduce((k, part) => createHmac('sha256', k).update(part).digest(), 'AWS4test');
        return url.searchParams.get('X-Amz-Signature')
            === createHmac('sha256', signing).update(`AWS4-HMAC-SHA256\n${date}\n${scope}\n${hash}`).digest('hex');
    };
    assert.ok(verify(2 ** 30, checksum));
    assert.ok(!verify(1, checksum));
    assert.ok(!verify(2 ** 30, Buffer.alloc(32).toString('base64')));
});
