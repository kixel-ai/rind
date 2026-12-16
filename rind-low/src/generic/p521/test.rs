// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use proptest::prelude::*;

use super::*;
use crate::low;
use crate::low::ct::{into_public, into_secret};

const P: [u64; 9] = [
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    u64::MAX,
    0x1ff,
];

/// Any 576-bit value, biased towards the moduli's edges.
fn raw() -> impl Strategy<Value = [u64; 9]> {
    prop_oneof![
        8 => any::<[u64; 9]>(),
        1 => prop_oneof![
            Just([0; 9]),
            Just([1, 0, 0, 0, 0, 0, 0, 0, 0]),
            Just(add_small(P, -1)),
            Just(P),
            Just(add_small(N, -1)),
            Just(N),
            Just(add_small(N, 1)),
            Just(HALF_N),
            Just(add_small(HALF_N, 1)),
            Just([u64::MAX; 9]),
        ],
    ]
}

/// `x + d`, for a low word that neither carries nor borrows.
fn add_small(mut x: [u64; 9], d: i64) -> [u64; 9] {
    x[0] = x[0].checked_add_signed(d).unwrap();
    x
}

/// A field element below p, including 0, 1, and p - 1.
fn field() -> impl Strategy<Value = [u64; 9]> {
    prop_oneof![
        8 => any::<[u64; 9]>().prop_map(|mut x| {
            x[8] &= 0x1ff;
            if x == P { [0; 9] } else { x }
        }),
        1 => prop_oneof![
            Just([0; 9]),
            Just([1, 0, 0, 0, 0, 0, 0, 0, 0]),
            Just(add_small(P, -1)),
        ],
    ]
}

/// A scalar below n, including 0, 1, and n - 1.
fn scalar() -> impl Strategy<Value = [u64; 9]> {
    raw().prop_map(|x| {
        let mut r = [0; 9];
        low::bignum_mod_n521(&mut r, &x);
        r
    })
}

/// A Jacobian point: a multiple of G with a random nonzero z.
fn point() -> impl Strategy<Value = [u64; 27]> {
    (0..64u32, field()).prop_map(|(doublings, lambda)| {
        let mut p = GENERATOR;
        for _ in 0..doublings {
            let q = p;
            low::p521_jdouble(&mut p, &q);
        }
        let lambda = if lambda == [0; 9] {
            [1, 0, 0, 0, 0, 0, 0, 0, 0]
        } else {
            lambda
        };
        rescale(&p, &lambda)
    })
}

/// (x * l^2, y * l^3, z * l), the same point for a nonzero l.
fn rescale(p: &[u64; 27], lambda: &[u64; 9]) -> [u64; 27] {
    let mut l2 = [0; 9];
    low::bignum_sqr_p521(&mut l2, lambda);
    let mut l3 = [0; 9];
    low::bignum_mul_p521(&mut l3, &l2, lambda);
    let mut r = [0; 27];
    let (out, _) = r.as_chunks_mut::<9>();
    let (coords, _) = p.as_chunks::<9>();
    low::bignum_mul_p521(&mut out[0], &coords[0], &l2);
    low::bignum_mul_p521(&mut out[1], &coords[1], &l3);
    low::bignum_mul_p521(&mut out[2], &coords[2], lambda);
    r
}

/// (x / z^2, y / z^3), or `None` at infinity.
fn affine(p: &[u64; 27]) -> Option<[u64; 18]> {
    let (coords, _) = p.as_chunks::<9>();
    if coords[2] == [0; 9] {
        return None;
    }
    let mut z = [0; 9];
    low::bignum_inv_p521(&mut z, &coords[2]);
    let (mut z2, mut z3) = ([0; 9], [0; 9]);
    low::bignum_sqr_p521(&mut z2, &z);
    low::bignum_mul_p521(&mut z3, &z2, &z);
    let mut r = [0; 18];
    let (out, _) = r.as_chunks_mut::<9>();
    low::bignum_mul_p521(&mut out[0], &coords[0], &z2);
    low::bignum_mul_p521(&mut out[1], &coords[1], &z3);
    Some(r)
}

fn same_point(a: &[u64; 27], b: &[u64; 27]) -> bool {
    affine(a) == affine(b)
}

// The reference results are public but marked so anyway: memcheck can
// count the secret arithmetic's stale flags against a flag a reference
// routine sets itself, such as the `stc` before `bignum_add_p521`'s
// `adc` chain on x86_64. See UPSTREAM.md, "Memcheck blames a public
// flag on a secret carry".
proptest! {
    #[test]
    fn field_ops(x in field(), y in field()) {
        let (sx, sy) = (into_secret(x), into_secret(y));
        let (mut ours, mut theirs) = ([0; 9], [0; 9]);

        bignum_mul_p521(&mut ours, &sx, &sy);
        low::bignum_mul_p521(&mut theirs, &x, &y);
        prop_assert_eq!(into_public(ours), into_public(theirs));

        bignum_sqr_p521(&mut ours, &sx);
        low::bignum_sqr_p521(&mut theirs, &x);
        prop_assert_eq!(into_public(ours), into_public(theirs));

        bignum_add_p521(&mut ours, &sx, &sy);
        low::bignum_add_p521(&mut theirs, &x, &y);
        prop_assert_eq!(into_public(ours), into_public(theirs));

        bignum_neg_p521(&mut ours, &sx);
        low::bignum_neg_p521(&mut theirs, &x);
        prop_assert_eq!(into_public(ours), into_public(theirs));
    }

    #[test]
    fn field_inv(x in raw()) {
        // s2n-bignum leaves the inverse of a multiple of p unspecified.
        let mut low = x;
        low[8] &= 0x1ff;
        let high = [x[8] >> 9, 0, 0, 0, 0, 0, 0, 0, 0];
        prop_assume!(words(&fe_add(&fe(&low), &fe(&high))) != [0; 9]);
        let (mut ours, mut theirs) = ([0; 9], [0; 9]);
        bignum_inv_p521(&mut ours, &into_secret(x));
        low::bignum_inv_p521(&mut theirs, &x);
        prop_assert_eq!(into_public(ours), into_public(theirs));
    }

    #[test]
    fn point_add(p in point(), q in point()) {
        prop_assume!(!same_point(&p, &q));
        let mut neg_q = q;
        low::bignum_neg_p521(&mut neg_q.as_chunks_mut::<9>().0[1], &q.as_chunks::<9>().0[1]);
        prop_assume!(!same_point(&p, &neg_q));
        let (sp, sq) = (into_secret(p), into_secret(q));
        let (mut ours, mut theirs) = ([0; 27], [0; 27]);
        p521_jadd(&mut ours, &sp, &sq);
        low::p521_jadd(&mut theirs, &p, &q);
        prop_assert_eq!(into_public(ours), into_public(theirs));
    }

    #[test]
    fn point_mixadd(p in point(), q in point()) {
        prop_assume!(!same_point(&p, &q));
        let q = affine(&q).unwrap();
        let mut neg = [0; 27];
        neg[..18].copy_from_slice(&q);
        neg[18] = 1;
        low::bignum_neg_p521(&mut neg.as_chunks_mut::<9>().0[1], &q.as_chunks::<9>().0[1]);
        prop_assume!(!same_point(&p, &neg));
        let (sp, sq) = (into_secret(p), into_secret(q));
        let (mut ours, mut theirs) = ([0; 27], [0; 27]);
        p521_jmixadd(&mut ours, &sp, &sq);
        low::p521_jmixadd(&mut theirs, &p, &q);
        prop_assert_eq!(into_public(ours), into_public(theirs));
    }

    #[test]
    fn point_double(p in point()) {
        let sp = into_secret(p);
        let (mut ours, mut theirs) = ([0; 27], [0; 27]);
        p521_jdouble(&mut ours, &sp);
        low::p521_jdouble(&mut theirs, &p);
        prop_assert_eq!(into_public(ours), into_public(theirs));
    }

    #[test]
    fn point_select(table in prop::collection::vec(any::<u64>(), 288), index: u8) {
        let index = index % 20;
        let (mut ours, mut theirs) = ([0; 18], [0; 18]);
        bignum_aff_point_select_p521(&mut ours, &table, into_secret(index));
        low::bignum_aff_point_select_p521(&mut theirs, &table, index);
        prop_assert_eq!(into_public(ours), into_public(theirs));
    }
}

// Each case scalar-multiplies or inverts, which is slow in a debug build.
proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn scalar_multiply(k in raw(), p in point()) {
        let (mut ours, mut theirs) = ([0; 27], [0; 27]);
        p521_jscalarmul(&mut ours, &into_secret(k), &into_secret(p));
        low::p521_jscalarmul(&mut theirs, &k, &p);
        let ours = into_public(ours);
        prop_assert!(same_point(&ours, &into_public(theirs)));
    }

    #[test]
    fn twin_multiply(g in scalar(), p in scalar(), c in 1..40u64) {
        check_twin_multiply(&g, &p, c);
    }

    #[test]
    fn scalar_ops(x in scalar(), y in scalar(), raw in raw()) {
        let (sx, sy, sraw) = (into_secret(x), into_secret(y), into_secret(raw));
        let (mut ours, mut theirs) = ([0; 9], [0; 9]);

        bignum_mod_n521(&mut ours, &sraw);
        low::bignum_mod_n521(&mut theirs, &raw);
        prop_assert_eq!(into_public(ours), into_public(theirs));

        bignum_montmul(&mut ours, &sx, &sy, &N);
        low::bignum_montmul(&mut theirs, &x, &y, &N);
        prop_assert_eq!(into_public(ours), into_public(theirs));

        bignum_demont(&mut ours, &sx, &N);
        low::bignum_demont(&mut theirs, &x, &N);
        prop_assert_eq!(into_public(ours), into_public(theirs));

        bignum_modadd(&mut ours, &sx, &sy, &N);
        low::bignum_modadd(&mut theirs, &x, &y, &N);
        prop_assert_eq!(into_public(ours), into_public(theirs));

        // s2n-bignum leaves the inverse of zero unspecified.
        if x != [0; 9] {
            bignum_modinv(&mut ours, &sx, &N, &mut [0; 27]);
            low::bignum_modinv(&mut theirs, &x, &N, &mut [0; 27]);
            prop_assert_eq!(into_public(ours), into_public(theirs));
        }
    }
}

#[test]
fn scalar_multiply_edges() {
    // Zero, n, and either side of n / 2, where the scalar is negated.
    for k in [
        [0; 9],
        N,
        HALF_N,
        add_small(HALF_N, 1),
        add_small(N, -1),
        [1, 0, 0, 0, 0, 0, 0, 0, 0],
    ] {
        let (mut ours, mut theirs) = ([0; 27], [0; 27]);
        p521_jscalarmul(&mut ours, &k, &GENERATOR);
        low::p521_jscalarmul(&mut theirs, &k, &GENERATOR);
        assert!(same_point(&ours, &theirs), "{k:x?}");
    }
}

/// Check the portable public sum against s2n-bignum's multiplication by g + c * p.
fn check_twin_multiply(g: &[u64; 9], p: &[u64; 9], c: u64) {
    let multiple = |k: u64, point: &[u64; 27]| {
        let mut r = [0; 27];
        low::p521_jscalarmul(&mut r, &[k, 0, 0, 0, 0, 0, 0, 0, 0], point);
        affine(&r).unwrap()
    };
    let mut point = [0; 27];
    point[..18].copy_from_slice(&multiple(c, &GENERATOR));
    point[18] = 1;
    let g_table = core::array::from_fn(|i| multiple(2 * i as u64 + 1, &GENERATOR));
    let p_table = core::array::from_fn(|i| multiple(2 * i as u64 + 1, &point));
    let (mut gd, mut pd) = ([0; 522], [0; 522]);
    low::public_naf::<5>(g, &mut gd);
    low::public_naf::<5>(p, &mut pd);
    let sum = PublicSum::from_nafs(&gd, &g_table, &pd, &p_table);
    let ours = sum.into_words();

    let (mut cp, mut k) = ([0; 9], [0; 9]);
    low::bignum_montmul(&mut cp, &[c, 0, 0, 0, 0, 0, 0, 0, 0], p, &N);
    let cp_mont = cp;
    low::bignum_montmul(&mut cp, &cp_mont, &MM, &N);
    low::bignum_modadd(&mut k, g, &cp, &N);
    let mut theirs = [0; 27];
    low::p521_jscalarmul(&mut theirs, &k, &GENERATOR);
    assert!(same_point(&ours, &theirs), "{g:x?} {p:x?} {c}");
    let expected = affine(&theirs);
    assert_eq!(sum.public_is_infinity(), expected.is_none());
    if let Some(mut opposite) = expected {
        let y = opposite.as_chunks::<9>().0[1];
        low::bignum_neg_p521(&mut opposite.as_chunks_mut::<9>().0[1], &y);
        assert!(sum.add(&opposite).public_is_infinity());
    }
}

#[test]
fn twin_multiply_exceptional() {
    // With P = G or 2G, the accumulator meets the point it adds: equal,
    // which must double, or opposite, which must give infinity.
    let small = |k: u64| [k, 0, 0, 0, 0, 0, 0, 0, 0];
    let n_minus = |k: i64| add_small(N, -k);
    for c in [1, 2] {
        for (g, p) in [
            (small(0), small(0)),
            (small(1), small(0)),
            (small(0), small(1)),
            (small(1), small(1)),
            (small(3), small(3)),
            (small(2), small(1)),
            (small(6), small(3)),
            (small(1), n_minus(1)),
            (n_minus(5), small(5)),
            (n_minus(2), small(1)),
            (n_minus(1), n_minus(1)),
        ] {
            check_twin_multiply(&g, &p, c);
        }
    }
}

/// An inclusive tight bound can set the bit above every limb's width.
/// Compare the shift-based packing with fiat-crypto's byte encoding there.
#[test]
fn tight_endpoints() {
    for n in 0..=FE_LIMBS {
        for fill in [false, true] {
            let x = Fe(core::array::from_fn(|i| {
                let radix = 1 << (offset(i + 1) - offset(i));
                if i < n {
                    radix
                } else if fill {
                    radix - 1
                } else {
                    0
                }
            }));
            let mut bytes = [0; 66];
            fp::fiat_p521_to_bytes(&mut bytes, &x);
            let out = into_public(words(&into_secret(x)));
            let packed = out.map(u64::to_le_bytes);
            assert_eq!(&packed.as_flattened()[..66], &bytes);
            assert_eq!(&packed.as_flattened()[66..], &[0; 6]);
        }
    }
}

#[test]
fn montifier() {
    let (mut ours, mut theirs) = ([0; 9], [0; 9]);
    bignum_montifier(&mut ours, &N, &mut [0; 9]);
    low::bignum_montifier(&mut theirs, &N, &mut [0; 27]);
    assert_eq!(ours, theirs);
}

// Only the top bit set is where an exclusive or of `x` and `-x` would
// drop it, and only words sharing a bit cancel in an exclusive or.
#[test]
fn nonzero_at_the_top_bit() {
    assert_eq!(nonzero(&fe(&[0; 9])), 0);
    assert_eq!(nonzero(&fe(&[1 << 63, 0, 0, 0, 0, 0, 0, 0, 0])), 1);
    assert_eq!(nonzero(&fe(&[1, 1, 0, 0, 0, 0, 0, 0, 0])), 1);
    assert_eq!((nonzero_u8(0), nonzero_u8(1), nonzero_u8(0x80)), (0, 1, 1));
}

#[test]
#[should_panic]
fn other_modulus_refused() {
    bignum_modadd(&mut [0; 9], &[1; 9], &[1; 9], &P);
}

/// G, with z = 1.
const GENERATOR: [u64; 27] = [
    0xf97e_7e31_c2e5_bd66,
    0x3348_b3c1_856a_429b,
    0xfe1d_c127_a2ff_a8de,
    0xa14b_5e77_efe7_5928,
    0xf828_af60_6b4d_3dba,
    0x9c64_8139_053f_b521,
    0x9e3e_cb66_2395_b442,
    0x858e_06b7_0404_e9cd,
    0x0000_0000_0000_00c6,
    0x88be_9476_9fd1_6650,
    0x353c_7086_a272_c240,
    0xc550_b901_3fad_0761,
    0x97ee_7299_5ef4_2640,
    0x17af_bd17_273e_662c,
    0x98f5_4449_579b_4468,
    0x5c8a_5fb4_2c7d_1bd9,
    0x3929_6a78_9a3b_c004,
    0x0000_0000_0000_0118,
    1,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
];
