// Lake names each artifact by its content hash, `mixHash(1723, hash bytes)`:
// Lean's MurmurHash64A with seed 11, then `lean_uint64_mix_hash` (lean.h).
// lake-hash.json holds the vectors this and admin/lake-cache-sync both check.

// The hash of zero bytes, the only artifact that may be empty.
export const empty = '21c42906adea99f5';

const mHi = 0xc6a4a793, mLo = 0x5bd1e995;
const two32 = 2 ** 32;

// 64-bit values as unsigned 32-bit halves; product() leaves (hi, lo) mod 2^64.
let hi = 0, lo = 0;
function product(ah, al, bh, bl) {
    const a0 = al & 0xffff, a1 = al >>> 16, b0 = bl & 0xffff, b1 = bl >>> 16;
    const middle = a1 * b0 + a0 * b1;
    const low = a0 * b0 + (middle % 65536) * 65536;
    const carry = Math.floor(low / two32);
    lo = low >>> 0;
    hi = (a1 * b1 + Math.floor(middle / 65536) + carry + Math.imul(ah, bl) + Math.imul(al, bh)) >>> 0;
}

// k * m, then k ^= k >> 47, the step both the blocks and mixHash take.
function scramble(kh, kl) {
    product(kh, kl, mHi, mLo);
    lo = (lo ^ (hi >>> 15)) >>> 0;
}

function hex(h, l) {
    return h.toString(16).padStart(8, '0') + l.toString(16).padStart(8, '0');
}

// Streams one artifact of a declared length; digest() throws on any other.
export class LakeHash {
    constructor(size) {
        if (!Number.isSafeInteger(size) || size < 0) throw new RangeError('invalid size');
        this.size = size;
        this.seen = 0;
        // h = 11 ^ (size * m)
        product(Math.floor(size / two32), size >>> 0, mHi, mLo);
        this.hi = hi;
        this.lo = (lo ^ 11) >>> 0;
        this.tail = new Uint8Array(8);
        this.held = 0;
    }

    block(view, offset) {
        scramble(view.getUint32(offset + 4, true), view.getUint32(offset, true));
        product(hi, lo, mHi, mLo);
        product((this.hi ^ hi) >>> 0, (this.lo ^ lo) >>> 0, mHi, mLo);
        this.hi = hi;
        this.lo = lo;
    }

    update(chunk) {
        const bytes = chunk instanceof Uint8Array ? chunk : new Uint8Array(chunk);
        this.seen += bytes.length;
        if (this.seen > this.size) throw new RangeError('more bytes than declared');
        let offset = 0;
        if (this.held) {
            offset = Math.min(8 - this.held, bytes.length);
            this.tail.set(bytes.subarray(0, offset), this.held);
            this.held += offset;
            if (this.held < 8) return;
            this.block(new DataView(this.tail.buffer), 0);
            this.held = 0;
        }
        const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
        for (; offset + 8 <= bytes.length; offset += 8) this.block(view, offset);
        this.tail.set(bytes.subarray(offset));
        this.held = bytes.length - offset;
    }

    digest() {
        if (this.seen !== this.size) throw new RangeError('fewer bytes than declared');
        let h = this.hi, l = this.lo;
        if (this.held) {
            let th = 0, tl = 0;
            for (let i = this.held - 1; i >= 0; i--) {
                if (i >= 4) th = th * 256 + this.tail[i];
                else tl = tl * 256 + this.tail[i];
            }
            product((h ^ th) >>> 0, (l ^ tl) >>> 0, mHi, mLo);
            h = hi;
            l = lo;
        }
        // h ^= h >> 47; h *= m; h ^= h >> 47
        l = (l ^ (h >>> 15)) >>> 0;
        product(h, l, mHi, mLo);
        h = hi;
        l = (lo ^ (hi >>> 15)) >>> 0;
        // mixHash(1723, h): k *= m; k ^= k >> 47; k ^= m; h ^= k; h *= m
        scramble(h, l);
        product((hi ^ mHi) >>> 0, (lo ^ mLo ^ 1723) >>> 0, mHi, mLo);
        return hex(hi, lo);
    }
}
