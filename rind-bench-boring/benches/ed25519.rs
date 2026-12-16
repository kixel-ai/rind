// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
mod ed25519_keygen {
    use super::*;
    fn setup() {
        let (bytes, n) = boringssl(&());
        rind::ed25519::KeyPair::from_pkcs8(&bytes[..n]).unwrap();
    }
    #[swole::bench(setup = setup)]
    fn boringssl(_: &()) -> ([u8; 64], usize) {
        let mut buf = [0; 64];
        let mut cbb = std::mem::MaybeUninit::uninit();
        // SAFETY: the fixed builder borrows buf until cleanup. The generated
        // key is checked before marshaling and freed exactly once.
        unsafe {
            let key = b::EVP_PKEY_generate_from_alg(b::EVP_pkey_ed25519());
            assert!(!key.is_null());
            assert_eq!(
                b::CBB_init_fixed(cbb.as_mut_ptr(), buf.as_mut_ptr(), buf.len()),
                1
            );
            assert_eq!(b::EVP_marshal_private_key(cbb.as_mut_ptr(), key), 1);
            let n = b::CBB_len(cbb.as_ptr());
            b::CBB_cleanup(cbb.as_mut_ptr());
            b::EVP_PKEY_free(key);
            (buf, n)
        }
    }
}
#[cfg(unix)]
mod ed25519_sign {
    use super::*;
    const MSG: &[u8] = b"123400";
    fn setup() -> [u8; 64] {
        let mut pk = [0; 32];
        let mut sk = [0; 64];
        // SAFETY: both disjoint outputs have Ed25519's documented sizes.
        unsafe { b::ED25519_keypair(pk.as_mut_ptr(), sk.as_mut_ptr()) }
        let sig = boringssl(&sk);
        rind::ed25519::PublicKey::new(&pk)
            .unwrap()
            .verify(MSG, &sig)
            .unwrap();
        sk
    }
    #[swole::bench(setup = setup)]
    fn boringssl(sk: &[u8; 64]) -> [u8; 64] {
        let mut sig = [0; 64];
        // SAFETY: sk and sig are both 64 bytes and MSG is live.
        unsafe {
            assert_eq!(
                b::ED25519_sign(sig.as_mut_ptr(), MSG.as_ptr(), MSG.len(), sk.as_ptr()),
                1
            )
        }
        sig
    }
}
#[cfg(unix)]
mod ed25519_verify {
    use super::*;
    const MSG: &[u8] = b"Test";
    fn setup() -> ([u8; 32], [u8; 64]) {
        let key = rind::ed25519::KeyPair::generate().unwrap();
        let input = (
            key.public_key().as_ref().try_into().unwrap(),
            key.sign(MSG).as_ref().try_into().unwrap(),
        );
        boringssl(&input);
        input
    }
    #[swole::bench(setup = setup)]
    fn boringssl((pk, sig): &([u8; 32], [u8; 64])) {
        // SAFETY: the signature and key arrays have the required widths.
        unsafe {
            assert_eq!(
                b::ED25519_verify(MSG.as_ptr(), MSG.len(), sig.as_ptr(), pk.as_ptr()),
                1
            )
        }
    }
}
