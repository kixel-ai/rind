//! RFC 9106 §3.5, indexing the matrix directly so no SIMD packing or
//! scatter/gather code is shared with the compression drivers.
use super::{Rind, Run, Vector, hex};

type Block = [u64; 128];

fn mix(a: u64, b: u64) -> u64 {
    let product = (a & 0xffff_ffff) * (b & 0xffff_ffff);
    a.wrapping_add(b).wrapping_add(product << 1)
}

fn permute(v: &mut Block, at: impl Fn(usize) -> usize) {
    for stride in [0, 1] {
        for col in 0..4 {
            let [a, b, c, d] = [0, 1, 2, 3].map(|row| at(4 * row + (col + row * stride) % 4));
            for (r, s) in [(32, 24), (16, 63)] {
                v[a] = mix(v[a], v[b]);
                v[d] = (v[d] ^ v[a]).rotate_right(r);
                v[c] = mix(v[c], v[d]);
                v[b] = (v[b] ^ v[c]).rotate_right(s);
            }
        }
    }
}

fn encode(block: &Block) -> String {
    hex(block.map(u64::to_le_bytes).as_flattened())
}

fn check(run: &mut Run, from: crate::From, x: Block, y: Block, old: Option<Block>) {
    let mut v = std::array::from_fn(|i| x[i] ^ y[i]);
    for row in 0..8 {
        permute(&mut v, |i| 16 * row + i);
    }
    for col in 0..8 {
        permute(&mut v, |i| 16 * (i / 2) + 2 * col + i % 2);
    }
    for (i, word) in v.iter_mut().enumerate() {
        *word ^= x[i] ^ y[i] ^ old.as_ref().map_or(0, |b| b[i]);
    }
    let dest = old.as_ref().map_or_else(|| "-".into(), encode);
    let request = ["argon-block", &encode(&x), &encode(&y), &dest];
    let reply = run.ask(from, &request);
    let names = ["scalar", "avx2", "avx512", "ssse3", "neon", "sha3"];
    let expected = encode(&v);
    let mut outputs = reply.split(' ');
    for name in names {
        let got = outputs.next().unwrap_or("missing");
        if got != expected {
            run.fail(format!(
                "argon-block {name}: {}\n  spec: {got}\n  want: {expected}",
                request.join(" ")
            ));
        }
    }
    if outputs.next().is_some() {
        run.fail("argon-block: unexpected extra output".into());
    }
}

pub(super) fn random(run: &mut Run) {
    let xor = run.rng.below(2) != 0;
    let mut block = || std::array::from_fn(|_| run.rng.u64());
    let (x, y, old) = (block(), block(), xor.then(block));
    check(run, Rind, x, y, old);
}

pub(super) fn run(run: &mut Run) {
    check(run, Vector, [0; 128], [0; 128], None);
    let ramp = std::array::from_fn(|i| i as u64);
    check(run, Vector, ramp, [u64::MAX; 128], None);
    check(run, Vector, [u64::MAX; 128], ramp, Some(ramp));
    for _ in 0..run.random {
        random(run);
    }
}
