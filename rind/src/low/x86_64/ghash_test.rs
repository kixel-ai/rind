// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::low::generic::{ghash as model, splitmix::Rng};
use crate::low::{ct, x86_64::ct_sde};

#[test]
fn pairwise() {
    check(0, b"");
    check(0, b"hello");
    check(1, b"");
    check(1, b"hello");
    let k = 0x00112233_44556677_8899aabb_ccddeeffu128;
    check(k, b"hello");
    check(k, b"hello world!");
    check(k, &[b'a'; 32]);
    check(k, &[b'b'; 64]);
    check(k, &[b'c'; 512 + 64 + 32 + 16]);

    let mut pattern = [0; 512 + 64 + 32 + 16];
    for (i, p) in pattern.iter_mut().enumerate() {
        *p = i as u8;
    }
    check(k, &pattern);

    let k = 0xffeeeedd_ffeeeedd_ff0000dd_ff0000ddu128;
    for (i, p) in pattern.iter_mut().enumerate() {
        *p = 0xf0 | (i & 0xf) as u8;
    }
    check(k, &pattern);
}

// The assembly at every block count through three groups of up to eight, from
// a state other than zero, on a secret key, state, and message so that
// `admin/ctgrind` checks it.
#[test]
fn hash_blocks_matches_model() {
    let Some(hw) = HaveAesHardware::check() else {
        return;
    };
    let mut rng = Rng(1);
    for n in 1..=25 {
        let h = ct::into_secret(block(&mut rng));
        let mut message: Vec<_> = (0..n).map(|_| block(&mut rng)).collect();
        let mut state = ct::into_secret(block(&mut rng));
        ct::secret_slice(&mut message);

        // Hashing from a state is hashing from zero with it XORed into the
        // first block.
        let table = model::GhashTable::new(u128::from_be_bytes(h));
        let mut want = model::Ghash::new(&table);
        let mut first = message.clone();
        first[0] = (u128::from_ne_bytes(first[0]) ^ u128::from_ne_bytes(state)).to_ne_bytes();
        want.add(first.as_flattened());

        let table = ClmulTable::new(u128::from_be_bytes(h), hw);
        table.clmul().ghash(&mut state, &message);
        assert_eq!(
            ct::into_public(state),
            ct::into_public(want.into_bytes()),
            "{n}"
        );
    }
}

// Every path the CPU can take, through the whole dispatch, from a state other
// than zero and at block counts around the 512-bit GHASH's groups of 16, with
// and without a partial block after them.
#[test]
fn long_inputs_match_model() {
    let mut rng = Rng(3);
    for n in [1, 15, 16, 17, 31, 32, 33, 48, 255, 256, 257] {
        let h = u128::from_be_bytes(block(&mut rng));
        let first = block(&mut rng);
        let message: Vec<_> = (0..n).map(|_| block(&mut rng)).collect();
        for cut in [0, 1, 15] {
            let message = &message.as_flattened()[..16 * n - cut];
            let table = model::GhashTable::new(h);
            let mut want = model::Ghash::new(&table);
            want.add(&first);
            want.add(message);
            let want = want.into_bytes();

            let mut tables = vec![GhashTable::new(h)];
            if let Some(hw) = HaveAesHardware::check() {
                tables.push(GhashTable::Clmul(ClmulTable::new(h, hw)));
            }
            for table in &tables {
                let mut got = Ghash::new(table);
                got.add(&first);
                got.add(message);
                assert_eq!(got.current, want, "{n} blocks less {cut} bytes");
            }
        }
    }
}

// The powers `key_powers` makes are those a VAES kernel's setup writes,
// which the PCLMULQDQ path reads in their place.
#[test]
fn powers_match_vaes() {
    let (Some(hw), Some(token)) = (HaveAesHardware::check(), HaveVaesAvx2ForAesGcm::check()) else {
        return;
    };
    let mut rng = Rng(2);
    let keys = [0, 1, 1 << 127, u128::MAX].into_iter();
    for h in keys.chain((0..64).map(|_| u128::from_be_bytes(block(&mut rng)))) {
        let vaes = VaesKernel::avx2(h, token);
        assert_eq!(
            ClmulTable::new(h, hw).clmul().0,
            vaes.low_powers().0,
            "{h:x}"
        );
    }
}

// The key setup, and one call for a group of eight blocks and a shorter one.
#[test]
#[ignore = "admin/ct-sde runs it under Intel SDE"]
fn ct_sde_ghash_clmul() {
    let mut rng = Rng(ct_sde::seed());
    let hw = HaveAesHardware::check().expect("AES-NI and PCLMULQDQ");
    let h = u128::from_be_bytes(block(&mut rng));
    let mut state = block(&mut rng);
    let message: [_; 13] = core::array::from_fn(|_| block(&mut rng));
    ct_sde::traced(|| {
        let table = ClmulTable::new(h, hw);
        table.clmul().ghash(&mut state, &message);
    });
}

fn block(rng: &mut Rng) -> [u8; 16] {
    let [a, b] = [rng.next(), rng.next()];
    (u128::from(a) << 64 | u128::from(b)).to_be_bytes()
}

// Every length a partial block can have, each byte distinct, and a store
// that leaves the bytes past its slice alone.
#[test]
fn partial_blocks() {
    let bytes: [u8; 16] = core::array::from_fn(|i| 0xa0 + i as u8);
    for n in 0..16 {
        let mut want = [0u8; 16];
        want[..n].copy_from_slice(&bytes[..n]);
        assert_eq!(load_partial(&bytes[..n]), want, "{n}");

        let mut out = [0x55u8; 17];
        store_partial(&mut out[..n], bytes);
        assert_eq!(out[..n], bytes[..n], "{n}");
        assert!(out[n..].iter().all(|&b| b == 0x55), "{n}");
    }
}

// Checks the table the CPU picks, and every slower one it can run: the
// integer and SSSE3 tables, and PCLMULQDQ where the CPU picks VAES.
fn check(key: u128, input: &[u8]) {
    println!("check: input={input:02x?}");
    let tb = model::GhashTable::new(key);
    let mut b = model::Ghash::new(&tb);
    b.add(input);
    let fb = b.into_bytes();

    let mut tables = vec![
        GhashTable::new(key),
        GhashTable::Nohw(NohwTable::new(&key.to_be_bytes())),
    ];
    if let Some(token) = HaveSsse3::check() {
        tables.push(GhashTable::Ssse3(Ssse3Table::new(
            &key.to_be_bytes(),
            token,
        )));
    }
    if let Some(hw) = HaveAesHardware::check() {
        tables.push(GhashTable::Clmul(ClmulTable::new(key, hw)));
    }
    for ta in &tables {
        let mut a = Ghash::new(ta);
        a.add(input);
        let fa = a.current;

        if fa != fb {
            panic!("for input: {input:02x?}:\n\n impl  {fa:02x?}\n    !=\nmodel  {fb:02x?}");
        }
    }
}
