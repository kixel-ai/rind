use std::ptr::null_mut;

use boring_sys as b;

pub struct Key(pub(super) *mut b::EC_KEY);
impl Drop for Key {
    fn drop(&mut self) {
        // SAFETY: every constructor transfers one reference to this wrapper.
        unsafe { b::EC_KEY_free(self.0) }
    }
}
impl Key {
    fn new(nid: i32) -> Self {
        // SAFETY: built-in curve identifier, result checked before use.
        let key = unsafe { b::EC_KEY_new_by_curve_name(nid) };
        assert!(!key.is_null());
        Self(key)
    }
    pub fn generate(nid: i32) -> Self {
        let key = Self::new(nid);
        // SAFETY: fresh key with group set.
        unsafe { assert_eq!(b::EC_KEY_generate_key(key.0), 1) }
        key
    }
    pub fn parse(nid: i32, bytes: &[u8]) -> Self {
        let key = Self::new(nid);
        // SAFETY: the key owns its group and oct2key consumes the slice synchronously.
        unsafe {
            assert_eq!(
                b::EC_KEY_oct2key(key.0, bytes.as_ptr(), bytes.len(), null_mut()),
                1
            )
        }
        key
    }
    pub fn public(&self) -> ([u8; 133], usize) {
        let mut bytes = [0; 133];
        // SAFETY: both borrows are tied to this key. P-521 takes 133 bytes.
        let n = unsafe {
            b::EC_POINT_point2oct(
                b::EC_KEY_get0_group(self.0),
                b::EC_KEY_get0_public_key(self.0),
                b::point_conversion_form_t::POINT_CONVERSION_UNCOMPRESSED,
                bytes.as_mut_ptr(),
                bytes.len(),
                null_mut(),
            )
        };
        assert_ne!(n, 0);
        (bytes, n)
    }
    pub fn agree(&self, peer: &Self) -> ([u8; 66], usize) {
        let mut out = [0; 66];
        // SAFETY: the peer point stays alive and out holds the largest field element.
        let n = unsafe {
            b::ECDH_compute_key(
                out.as_mut_ptr().cast(),
                out.len(),
                b::EC_KEY_get0_public_key(peer.0),
                self.0,
                None,
            )
        };
        assert!(n > 0);
        (out, n as usize)
    }
    pub fn sign(&self, digest: &[u8]) -> ([u8; 132], usize) {
        let mut sig = [0; 132];
        let mut n = 0;
        // SAFETY: sig has room for two P-521 scalars. BoringSSL checks capacity.
        unsafe {
            assert_eq!(
                b::ECDSA_sign_p1363(
                    digest.as_ptr(),
                    digest.len(),
                    sig.as_mut_ptr(),
                    &mut n,
                    sig.len(),
                    self.0
                ),
                1
            )
        }
        (sig, n)
    }
    pub fn verify(&self, digest: &[u8], sig: &[u8], der: bool) {
        // SAFETY: both input slices and the parsed key stay live during verification.
        unsafe {
            let ok = if der {
                b::ECDSA_verify(
                    0,
                    digest.as_ptr(),
                    digest.len(),
                    sig.as_ptr(),
                    sig.len(),
                    self.0,
                )
            } else {
                b::ECDSA_verify_p1363(
                    digest.as_ptr(),
                    digest.len(),
                    sig.as_ptr(),
                    sig.len(),
                    self.0,
                )
            };
            assert_eq!(ok, 1);
        }
    }
}
macro_rules! curve {
    ($nid:ident,$alg:ident,$hash:ident,$len:literal,$msg:literal,$verify_alg:ident,
    $keygen:ident,$ecdh:ident,$stored:ident,$sign:ident,$sign_digest:ident,$verify:ident,$der:ident,$parsed:ident,$digest:ident) => {
        use ec::Key;
        const NID: i32 = b::$nid;
        const MSG: &[u8] = $msg;
        fn digest() -> [u8; $len] {
            let mut out = [0; $len];
            // SAFETY: the array is the selected SHA-2 digest's size.
            unsafe { assert!(!b::$hash(MSG.as_ptr(), MSG.len(), out.as_mut_ptr()).is_null()) }
            out
        }
        fn checked() -> Key {
            let key = Key::generate(NID);
            let (pk, n) = key.public();
            let (sig, len) = key.sign(&digest());
            rind::ecdsa::PublicKey::new(&rind::ecdsa::verify::$verify_alg, &pk[..n])
                .unwrap()
                .verify(MSG, &sig[..len])
                .unwrap();
            key
        }
        fn peer() -> Vec<u8> {
            let peer = rind::agreement::PrivateKey::generate(&rind::agreement::$alg).unwrap();
            let bytes = peer.public_key().as_ref();
            let key = Key::generate(NID);
            let (pk, n) = key.public();
            let (secret, len) = key.agree(&Key::parse(NID, bytes));
            assert_eq!(
                &secret[..len],
                peer.agree(
                    &rind::agreement::PublicKey::new(&rind::agreement::$alg, &pk[..n]).unwrap()
                )
                .unwrap()
                .as_ref()
            );
            bytes.to_vec()
        }
        mod $keygen {
            use super::*;
            fn setup() {
                checked();
            }
            #[swole::bench(setup = setup)]
            fn boringssl(_: &()) {
                std::hint::black_box(Key::generate(NID).public());
            }
        }
        mod $ecdh {
            use super::*;
            #[swole::bench(setup = peer)]
            fn boringssl(bytes: &[u8]) -> ([u8; 66], usize) {
                let key = Key::generate(NID);
                std::hint::black_box(key.public());
                key.agree(&Key::parse(NID, bytes))
            }
        }
        mod $stored {
            use super::*;
            fn setup() -> (Key, Vec<u8>) {
                (Key::generate(NID), peer())
            }
            #[swole::bench(setup = setup)]
            fn boringssl((key, bytes): &(Key, Vec<u8>)) -> ([u8; 66], usize) {
                key.agree(&Key::parse(NID, bytes))
            }
        }
        mod $sign {
            use super::*;
            #[swole::bench(setup = checked)]
            fn boringssl(key: &Key) -> ([u8; 132], usize) {
                key.sign(&digest())
            }
        }
        mod $sign_digest {
            use super::*;
            fn setup() -> (Key, [u8; $len]) {
                (checked(), digest())
            }
            #[swole::bench(setup = setup)]
            fn boringssl((key, d): &(Key, [u8; $len])) -> ([u8; 132], usize) {
                key.sign(d)
            }
        }
        fn signed(der: bool) -> (Vec<u8>, Vec<u8>) {
            let key = checked();
            let (pk, n) = key.public();
            let (sig, len) = key.sign(&digest());
            let sig = if der {
                rind_bench_common::der_signature(&sig[..len])
            } else {
                sig[..len].to_vec()
            };
            Key::parse(NID, &pk[..n]).verify(&digest(), &sig, der);
            (pk[..n].to_vec(), sig)
        }
        mod $verify {
            use super::*;
            fn setup() -> (Vec<u8>, Vec<u8>) {
                signed(false)
            }
            #[swole::bench(setup = setup)]
            fn boringssl((pk, sig): &(Vec<u8>, Vec<u8>)) {
                Key::parse(NID, pk).verify(&digest(), sig, false)
            }
        }
        mod $der {
            use super::*;
            fn setup() -> (Vec<u8>, Vec<u8>) {
                signed(true)
            }
            #[swole::bench(setup = setup)]
            fn boringssl((pk, sig): &(Vec<u8>, Vec<u8>)) {
                Key::parse(NID, pk).verify(&digest(), sig, true)
            }
        }
        fn parsed() -> (Key, Vec<u8>, [u8; $len]) {
            let (pk, sig) = signed(false);
            (Key::parse(NID, &pk), sig, digest())
        }
        mod $parsed {
            use super::*;
            #[swole::bench(setup = parsed)]
            fn boringssl((key, sig, _): &(Key, Vec<u8>, [u8; $len])) {
                key.verify(&digest(), sig, false)
            }
        }
        mod $digest {
            use super::*;
            #[swole::bench(setup = parsed)]
            fn boringssl((key, sig, d): &(Key, Vec<u8>, [u8; $len])) {
                key.verify(d, sig, false)
            }
        }
    };
}
