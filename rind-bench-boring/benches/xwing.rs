// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;
#[cfg(unix)]
struct Key(*mut b::EVP_PKEY);
#[cfg(unix)]
impl Drop for Key {
    fn drop(&mut self) {
        // SAFETY: the parser and generator each transfer one reference.
        unsafe { b::EVP_PKEY_free(self.0) }
    }
}
#[cfg(unix)]
fn generate() -> Key {
    // SAFETY: built-in X-Wing algorithm with no caller-owned parameters.
    let key = unsafe { b::EVP_PKEY_generate_from_alg(b::EVP_pkey_xwing()) };
    assert!(!key.is_null());
    Key(key)
}
#[cfg(unix)]
fn checked() -> (Key, Vec<u8>) {
    use rind::kem::*;
    let key = generate();
    let mut pk = [0; 1216];
    let mut n = pk.len();
    // SAFETY: the output capacity is supplied and checked by EVP.
    unsafe {
        assert_eq!(
            b::EVP_PKEY_get_raw_public_key(key.0, pk.as_mut_ptr(), &mut n),
            1
        )
    }
    let (ct, secret) = EncapsulationKey::<XWing>::new(&pk[..n])
        .unwrap()
        .encapsulate()
        .unwrap();
    let input = (key, ct.as_ref().to_vec());
    assert_eq!(xwing_decaps::boringssl(&input), secret.as_ref());
    input
}
#[cfg(unix)]
mod xwing_keygen {
    use super::*;
    fn setup() {
        checked();
    }
    #[swole::bench(setup = setup)]
    fn boringssl(_: &()) {
        std::hint::black_box(generate());
    }
}
#[cfg(unix)]
mod xwing_encaps {
    use super::*;
    fn setup() -> Vec<u8> {
        use rind::kem::*;
        let key = DecapsulationKey::<XWing>::generate().unwrap();
        let bytes = key.public_key().as_ref();
        let (ct, secret) = boringssl(bytes);
        assert_eq!(
            key.decapsulate(&Ciphertext::new(&ct).unwrap()).as_ref(),
            secret
        );
        bytes.to_vec()
    }
    #[swole::bench(setup = setup)]
    fn boringssl(bytes: &[u8]) -> ([u8; 1120], [u8; 32]) {
        let mut ct = [0; 1120];
        let mut secret = [0; 32];
        // SAFETY: the parser consumes the live slice. The KEM checks both sizes.
        unsafe {
            let p =
                b::EVP_PKEY_from_raw_public_key(b::EVP_pkey_xwing(), bytes.as_ptr(), bytes.len());
            assert!(!p.is_null());
            let key = Key(p);
            assert_eq!(
                b::EVP_KEM_encap(
                    b::EVP_kem_xwing(),
                    ct.as_mut_ptr(),
                    ct.len(),
                    secret.as_mut_ptr(),
                    secret.len(),
                    key.0
                ),
                1
            );
        }
        (ct, secret)
    }
}
#[cfg(unix)]
mod xwing_decaps {
    use super::*;
    #[swole::bench(setup = checked)]
    pub(super) fn boringssl((key, ct): &(Key, Vec<u8>)) -> [u8; 32] {
        let mut secret = [0; 32];
        // SAFETY: live key, ciphertext and output with exact lengths.
        unsafe {
            assert_eq!(
                b::EVP_KEM_decap(
                    b::EVP_kem_xwing(),
                    secret.as_mut_ptr(),
                    secret.len(),
                    ct.as_ptr(),
                    ct.len(),
                    key.0
                ),
                1
            )
        }
        secret
    }
}
fn main() {
    #[cfg(unix)]
    swole::main();
}
