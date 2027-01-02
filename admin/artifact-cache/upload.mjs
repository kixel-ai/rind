// Workers with nodejs_compat and the Linux protocol tests use the same signer.
import { createHash, createHmac, timingSafeEqual } from 'node:crypto';
import { Buffer } from 'node:buffer';
import { empty } from './lake-hash.mjs';

// Lifetime of the create-only upload grant.
const signSeconds = 900;
const algorithm = 'AWS4-HMAC-SHA256';

// Lake uses the writer token as its access key ID and a dummy signing secret.
// The ID itself is the bearer credential. Never log the Authorization header.
function authorized(request, token) {
    const header = request.headers.get('Authorization') ?? '';
    const bearer = /^Bearer (\S+)$/.exec(header);
    const lake = /^AWS4-HMAC-SHA256 Credential=([^/\s,]+)\/\d{8}\/[^/\s,]+\/s3\/aws4_request,/.exec(header);
    const supplied = Buffer.from(bearer?.[1] ?? lake?.[1] ?? '');
    const expected = Buffer.from(token);
    return expected.length >= 32 && supplied.length === expected.length && timingSafeEqual(supplied, expected);
}

// An artifact URL only carries a hash. The map assigns the file type and
// role. Never grant writers a module, IR, native code or archive mapping.
// Untyped protocol values remain readable, but proof clients take no maps.
export function allowedOutput(data) {
    return data === null || typeof data === 'boolean' || typeof data === 'bigint'
        || (typeof data === 'string' && /^[0-9a-f]{16}\.ilean$/.test(data))
        || (Array.isArray(data) && data.every(allowedOutput));
}

// Validate before reading a body or minting a URL. The router supplies the
// validated Lake artifact key for presigning, never an arbitrary bucket path.
export function upload(request, env, kind, key) {
    if (!authorized(request, env.WRITER)) return new Response('Writer token required', { status: 401 });
    const url = new URL(request.url);
    const sign = request.method === 'POST' && kind === 'artifact' && url.searchParams.get('upload') === 'presign';
    if (!sign && request.method !== 'PUT') return new Response(null, { status: 405 });
    const size = sign ? url.searchParams.get('size') : request.headers.get('Content-Length');
    if (!size || !/^(0|[1-9]\d*)$/.test(size)) {
        return new Response(sign ? 'Expected size in bytes' : 'Content-Length required', { status: sign ? 400 : 411 });
    }
    // Lake trusts any file at an artifact's path, so an empty one poisons
    // every host. Presigned bytes skip the Worker's hash check (worker.mjs).
    if (kind === 'artifact' && size === '0' && key.slice(-20, -4) !== empty) {
        return new Response('Empty artifact', { status: 400 });
    }
    const limit = sign ? 2 ** 30 : kind === 'map' ? 64 * 2 ** 20 : 100_000_000;
    if (Number(size) > limit) {
        return new Response(`Upload exceeds ${limit} bytes`, { status: 413 });
    }
    if (!sign) return null;
    const sha256 = url.searchParams.get('sha256');
    if (!/^[0-9a-f]{64}$/.test(sha256 ?? '')) return new Response('Expected sha256 in hex', { status: 400 });
    if (typeof env.R2_ACCOUNT_ID !== 'string' || !/^[0-9a-f]{32}$/.test(env.R2_ACCOUNT_ID)) {
        return new Response('Invalid R2 account configuration', { status: 500 });
    }
    return new Response(presign(env, key, size, sha256), { headers: { 'Cache-Control': 'no-store' } });
}

// Bind the exact length, create-only condition and SHA-256 to the PUT. R2 checks
// these headers even though the payload itself streams directly from the host.
// The metadata records the digest for reads (worker.mjs), since a Worker cannot
// see the checksum of an S3 upload. SigV4 fixes a presigned URL's payload line to
// UNSIGNED-PAYLOAD, so the signed checksum header binds the bytes instead.
function presign(env, key, size, sha256) {
    const host = `${env.R2_ACCOUNT_ID}.r2.cloudflarestorage.com`;
    const timestamp = new Date().toISOString().replace(/[:-]|\.\d{3}/g, '');
    const scope = `${timestamp.slice(0, 8)}/auto/s3/aws4_request`;
    const path = `/kixel-artifacts/${key}`;
    const checksum = Buffer.from(sha256, 'hex').toString('base64');
    const headers = 'content-length;host;if-none-match;x-amz-checksum-sha256;x-amz-meta-sha256';
    const query = new URLSearchParams({
        'X-Amz-Algorithm': algorithm,
        'X-Amz-Credential': `${env.ACCESS_KEY_ID}/${scope}`,
        'X-Amz-Date': timestamp,
        'X-Amz-Expires': String(signSeconds),
        'X-Amz-SignedHeaders': headers,
    });
    const canonical = ['PUT', path, query, `content-length:${size}\nhost:${host}\nif-none-match:*\n`
        + `x-amz-checksum-sha256:${checksum}\nx-amz-meta-sha256:${checksum}\n`, headers, 'UNSIGNED-PAYLOAD'].join('\n');
    const hash = createHash('sha256').update(canonical).digest('hex');
    let signingKey = 'AWS4' + env.SECRET_ACCESS_KEY;
    for (const part of scope.split('/')) signingKey = createHmac('sha256', signingKey).update(part).digest();
    const signature = createHmac('sha256', signingKey).update([algorithm, timestamp, scope, hash].join('\n')).digest('hex');
    return `https://${host}${path}?${query}&X-Amz-Signature=${signature}`;
}
