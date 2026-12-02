//! The impls upstream offers that the differential tests do not reach: each
//! type's `Debug`, which prints none of its state, and HMAC's `KeyInit::new`
//! from a block-sized key.

use digest::{Key, KeyInit, Mac};
use rind_digest::hmac::Hmac;
use rind_digest::sha2::{Sha256, Sha384, Sha512, Sha512_256};
use rind_digest::sha3::{Sha3_256, Sha3_384, Sha3_512};

#[test]
fn debug_prints_no_state() {
    assert_eq!(format!("{:?}", Sha256::default()), "Sha256 { .. }");
    assert_eq!(format!("{:?}", Sha384::default()), "Sha384 { .. }");
    assert_eq!(format!("{:?}", Sha512::default()), "Sha512 { .. }");
    assert_eq!(format!("{:?}", Sha512_256::default()), "Sha512_256 { .. }");
    assert_eq!(format!("{:?}", Sha3_256::default()), "Sha3_256 { .. }");
    assert_eq!(format!("{:?}", Sha3_384::default()), "Sha3_384 { .. }");
    assert_eq!(format!("{:?}", Sha3_512::default()), "Sha3_512 { .. }");
    let key = [7u8; 20];
    let hmac = <Hmac<Sha256> as KeyInit>::new_from_slice(&key).unwrap();
    assert_eq!(format!("{hmac:?}"), "Hmac { ... }");
}

#[test]
fn a_block_sized_key_is_the_same_key_as_its_slice() {
    fn check<M: KeyInit + Mac>() {
        let key = Key::<M>::default();
        let a = <M as KeyInit>::new(&key).chain_update(b"key").finalize();
        let b = <M as KeyInit>::new_from_slice(key.as_slice())
            .unwrap()
            .chain_update(b"key")
            .finalize();
        assert!(a == b);
    }
    check::<Hmac<Sha256>>();
    check::<Hmac<Sha384>>();
    check::<Hmac<Sha512>>();
}

/// `io::copy` streams a reader into each hasher and into HMAC, as it does into
/// `sha2` 0.10's types, and `flush` does nothing.
#[cfg(feature = "std")]
#[test]
fn hashers_are_writers() {
    use std::io::Write;

    let data = [0x5au8; 10_000];

    macro_rules! hashers {
        ($($ours:ty => $theirs:ty;)*) => {$({
            let mut ours = <$ours>::default();
            let mut theirs = <$theirs as digest::Digest>::new();
            std::io::copy(&mut &data[..], &mut ours).unwrap();
            ours.flush().unwrap();
            std::io::copy(&mut &data[..], &mut theirs).unwrap();
            assert_eq!(
                digest::Digest::finalize(ours)[..],
                digest::Digest::finalize(theirs)[..]
            );
        })*};
    }
    hashers! {
        Sha256 => sha2::Sha256;
        Sha384 => sha2::Sha384;
        Sha512 => sha2::Sha512;
        Sha512_256 => sha2::Sha512_256;
        Sha3_256 => sha3::Sha3_256;
        Sha3_384 => sha3::Sha3_384;
        Sha3_512 => sha3::Sha3_512;
    }

    macro_rules! macs {
        ($($hash:ident),*) => {$({
            let mut ours = <Hmac<$hash> as KeyInit>::new_from_slice(b"key").unwrap();
            let mut theirs = <hmac::Hmac<sha2::$hash> as KeyInit>::new_from_slice(b"key").unwrap();
            ours.write_all(&data).unwrap();
            ours.flush().unwrap();
            theirs.write_all(&data).unwrap();
            assert_eq!(
                ours.finalize().into_bytes()[..],
                theirs.finalize().into_bytes()[..]
            );
        })*};
    }
    macs!(Sha256, Sha384, Sha512);
}
