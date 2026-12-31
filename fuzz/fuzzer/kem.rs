#![no_main]

//! ML-KEM decapsulating what aws-lc-rs and RustCrypto encapsulate, tampered
//! with, in each parameter set, and RustCrypto decapsulating what rind
//! encapsulates.
//!
//! rind recovers each one's secret exactly when the ciphertext is untouched.
//! Both also load rind's key from its expanded encoding, and give the same
//! implicit-rejection secret for a tampered ciphertext. RustCrypto judges a
//! tampered encoding of a key too: aws-lc-rs checks only its length.

use aws_lc_rs::kem as theirs;
use libfuzzer_sys::arbitrary::{Arbitrary, Unstructured};
use libfuzzer_sys::fuzz_target;
use ml_kem::{Decapsulate, KeyExport};
use rind::kem as ours;
use sha2::Digest;

mod edit;

// The input is the parameter set and the edit alone, so corpora from before
// the independent oracle still decode alike; its message and seed are
// hashed from it, since any value exercises the same constant-time code.
fuzz_target!(|data: &[u8]| {
    let Ok((set, edit)) = <(u8, edit::Edit)>::arbitrary_take_rest(Unstructured::new(data)) else {
        return;
    };
    let m: [u8; 32] = sha2::Sha256::digest(data).into();
    let seed: [u8; 64] = sha2::Sha512::digest(data).into();
    match set % 3 {
        0 => check!(
            ours::MlKem512,
            ml_kem::MlKem512,
            theirs::ML_KEM_512,
            edit,
            m,
            seed
        ),
        1 => check!(
            ours::MlKem768,
            ml_kem::MlKem768,
            theirs::ML_KEM_768,
            edit,
            m,
            seed
        ),
        _ => check!(
            ours::MlKem1024,
            ml_kem::MlKem1024,
            theirs::ML_KEM_1024,
            edit,
            m,
            seed
        ),
    }
});

/// Another implementation's decapsulation with a key it holds.
type Oracle<'a> = &'a dyn Fn(&[u8]) -> Vec<u8>;

/// Decapsulates `edit` of aws-lc-rs's encapsulation to a new key of set
/// `$ours`, and of RustCrypto's from message `m`, and encapsulates to
/// RustCrypto's key of `seed`, which decapsulates rind's secret. rind's key of
/// `seed` is RustCrypto's, and `edit` of its encoding loads if it is sound.
macro_rules! check {
    ($ours:ty, $independent:ty, $theirs:expr, $edit:expr, $m:expr, $seed:expr) => {{
        let key = ours::DecapsulationKey::<$ours>::generate().unwrap();
        let public = key.public_key();
        let (ciphertext, secret) = theirs::EncapsulationKey::new(&$theirs, public.as_ref())
            .unwrap()
            .encapsulate()
            .unwrap();
        let expanded = key.to_bytes();
        let theirs_key = theirs::DecapsulationKey::new(&$theirs, expanded.as_ref()).unwrap();
        #[allow(deprecated)]
        let independent_key = ml_kem::DecapsulationKey::<$independent>::from_expanded(
            expanded.as_ref().try_into().unwrap(),
        )
        .expect("RustCrypto refused rind's decapsulation key");
        let decapsulators: [&dyn Fn(&[u8]) -> Vec<u8>; 2] = [
            &|ciphertext| {
                let secret = theirs_key.decapsulate(ciphertext.into()).unwrap();
                secret.as_ref().to_vec()
            },
            &|ciphertext| {
                let secret = independent_key.decapsulate(ciphertext.try_into().unwrap());
                secret.to_vec()
            },
        ];
        let loaded = ours::DecapsulationKey::<$ours>::new(expanded.as_ref()).unwrap();
        for key in [&key, &loaded] {
            decapsulate(
                key,
                ciphertext.as_ref(),
                secret.as_ref(),
                &$edit,
                &decapsulators,
            );
        }

        let independent =
            ml_kem::EncapsulationKey::<$independent>::new(public.as_ref().try_into().unwrap())
                .expect("RustCrypto refused rind's encapsulation key");
        let (ciphertext, secret) = independent.encapsulate_deterministic(&$m.into());
        decapsulate(&key, &ciphertext, &secret, &$edit, &decapsulators);

        let independent = ml_kem::DecapsulationKey::<$independent>::from_seed($seed.into());
        let public = independent.encapsulation_key().to_bytes();
        let (ciphertext, secret) = ours::EncapsulationKey::<$ours>::new(&public)
            .unwrap()
            .encapsulate()
            .unwrap();
        let decapsulated = independent.decapsulate(ciphertext.as_ref().try_into().unwrap());
        assert_eq!(secret.as_ref(), &decapsulated[..]);

        let key = ours::DecapsulationKey::<$ours>::from_seed(&$seed);
        assert_eq!(key.public_key().as_ref(), &public[..]);
        assert_eq!(
            key.decapsulate(&ciphertext).as_ref(),
            secret.as_ref(),
            "the key of one seed"
        );
        let mut expanded = key.to_bytes().as_ref().to_vec();
        $edit.apply(&mut expanded);
        #[allow(deprecated)]
        let sound = <&[u8] as TryInto<&_>>::try_into(&expanded).is_ok_and(|expanded| {
            ml_kem::DecapsulationKey::<$independent>::from_expanded(expanded).is_ok()
        });
        // RustCrypto reduces the secret vector, `dkPKE`, which starts the
        // key and is as long as its rank's 12-bit coefficients, where FIPS
        // 203 has none of q or over. `ek` is `dkPKE`'s length and 32 more.
        let vector = &expanded[..expanded.len().min(public.len() - 32)];
        let sound = sound
            && vector.chunks_exact(3).all(|b| {
                let (a, b, c) = (u16::from(b[0]), u16::from(b[1]), u16::from(b[2]));
                a | (b & 0xf) << 8 < 3329 && b >> 4 | c << 4 < 3329
            });
        assert_eq!(
            ours::DecapsulationKey::<$ours>::new(&expanded).is_ok(),
            sound
        );
    }};
}
use check;

/// Decapsulates `edit` of `ciphertext`, which encapsulates `secret` to
/// `key`: the same secret exactly when the edit leaves it untouched, always
/// the secret each of `theirs` finds with the same key, and a refusal when it
/// changes the length.
fn decapsulate<A: ours::Algorithm>(
    key: &ours::DecapsulationKey<A>,
    ciphertext: &[u8],
    secret: &[u8],
    edit: &edit::Edit,
    theirs: &[Oracle<'_>],
) {
    let mut ciphertext = ciphertext.to_vec();
    let len = ciphertext.len();
    let changed = edit.apply(&mut ciphertext);

    match (
        ciphertext.len() == len,
        ours::Ciphertext::<A>::new(&ciphertext),
    ) {
        (true, Ok(c)) => {
            let ours = key.decapsulate(&c);
            assert_eq!(ours.as_ref() == secret, !changed);
            for theirs in theirs {
                assert_eq!(ours.as_ref(), theirs(&ciphertext));
            }
        }
        (true, Err(e)) => panic!("refused a ciphertext of the right length: {e:?}"),
        (false, result) => assert_eq!(result.err(), Some(rind::Error::WrongLength)),
    }
}
