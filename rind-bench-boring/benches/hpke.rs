// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
mod suite {
    use std::mem::MaybeUninit;

    use rind::hpke::*;
    use rind_bench_common::Size;

    use super::*;
    const INFO: &[u8] = b"rind-bench info";
    const AAD: &[u8] = b"rind-bench aad";
    const MESSAGE: [u8; 1350] = [0x5a; 1350];
    pub const SIZE: [Size; 1] = [Size::new(1350, "1350B")];
    const SUITE: Suite = Suite {
        kdf: &HKDF_SHA256,
        aead: &AES_128_GCM,
    };
    pub struct Key(*mut b::EVP_HPKE_KEY);
    pub struct Context(MaybeUninit<b::EVP_HPKE_CTX>);
    impl Drop for Key {
        fn drop(&mut self) {
            // SAFETY: sole owner of this allocated key.
            unsafe { b::EVP_HPKE_KEY_free(self.0) }
        }
    }
    impl Drop for Context {
        fn drop(&mut self) {
            // SAFETY: only successful setup constructs Context, which owns its state.
            unsafe { b::EVP_HPKE_CTX_cleanup(self.0.as_mut_ptr()) }
        }
    }
    pub fn sender(pk: &[u8]) -> (Context, [u8; 32]) {
        let mut enc = [0; 32];
        let mut n = 0;
        // SAFETY: fresh context, live public key, and room for an X25519 encapsulation.
        unsafe {
            let mut ctx = MaybeUninit::uninit();
            assert_eq!(
                b::EVP_HPKE_CTX_setup_sender(
                    ctx.as_mut_ptr(),
                    enc.as_mut_ptr(),
                    &mut n,
                    32,
                    b::EVP_hpke_x25519_hkdf_sha256(),
                    b::EVP_hpke_hkdf_sha256(),
                    b::EVP_hpke_aes_128_gcm(),
                    pk.as_ptr(),
                    pk.len(),
                    INFO.as_ptr(),
                    INFO.len()
                ),
                1
            );
            assert_eq!(n, 32);
            (Context(ctx), enc)
        }
    }
    pub fn recipient(key: &Key, enc: &[u8]) -> Context {
        // SAFETY: fresh context, initialized key and live encapsulation.
        unsafe {
            let mut ctx = MaybeUninit::uninit();
            assert_eq!(
                b::EVP_HPKE_CTX_setup_recipient(
                    ctx.as_mut_ptr(),
                    key.0,
                    b::EVP_hpke_hkdf_sha256(),
                    b::EVP_hpke_aes_128_gcm(),
                    enc.as_ptr(),
                    enc.len(),
                    INFO.as_ptr(),
                    INFO.len()
                ),
                1
            );
            Context(ctx)
        }
    }
    pub fn seal(ctx: &mut Context, buf: &mut [u8]) {
        buf[..1350].copy_from_slice(&MESSAGE);
        // SAFETY: exact aliasing is allowed, with room for the tag.
        unsafe {
            assert_eq!(
                b::EVP_HPKE_CTX_seal(
                    ctx.0.as_mut_ptr(),
                    buf.as_mut_ptr(),
                    &mut 0,
                    buf.len(),
                    buf.as_ptr(),
                    MESSAGE.len(),
                    AAD.as_ptr(),
                    AAD.len()
                ),
                1
            )
        }
    }
    pub fn open(ctx: &mut Context, buf: &mut [u8]) -> usize {
        let mut n = 0;
        // SAFETY: exact aliasing is allowed, and plaintext fits in ciphertext.
        unsafe {
            assert_eq!(
                b::EVP_HPKE_CTX_open(
                    ctx.0.as_mut_ptr(),
                    buf.as_mut_ptr(),
                    &mut n,
                    buf.len(),
                    buf.as_ptr(),
                    buf.len(),
                    AAD.as_ptr(),
                    AAD.len()
                ),
                1
            )
        }
        n
    }
    pub fn checked_sender() -> Vec<u8> {
        let key = PrivateKey::generate(&DHKEM_X25519_HKDF_SHA256).unwrap();
        let pk = key.public_key().as_ref();
        let (mut ctx, enc) = sender(pk);
        let mut buf = [0; 1366];
        seal(&mut ctx, &mut buf);
        let mut r = Recipient::new(SUITE, &key, &enc, INFO).unwrap();
        assert_eq!(r.open_in_place(AAD, &mut buf).unwrap(), MESSAGE);
        pk.to_vec()
    }
    pub fn checked_recipient() -> (Key, Vec<u8>, Vec<u8>) {
        let sk = PrivateKey::generate(&DHKEM_X25519_HKDF_SHA256).unwrap();
        let (enc, mut s) = Sender::new(SUITE, sk.public_key(), INFO).unwrap();
        let mut ct = MESSAGE.to_vec();
        s.seal_in_place_append_tag(AAD, &mut ct).unwrap();
        let raw = sk.to_bytes();
        // SAFETY: init reads the live private bytes and retains its own key.
        let key = unsafe {
            let k = b::EVP_HPKE_KEY_new();
            assert!(!k.is_null());
            assert_eq!(
                b::EVP_HPKE_KEY_init(
                    k,
                    b::EVP_hpke_x25519_hkdf_sha256(),
                    raw.as_ref().as_ptr(),
                    raw.as_ref().len()
                ),
                1
            );
            Key(k)
        };
        let mut buf = ct.clone();
        let n = open(&mut recipient(&key, enc.as_ref()), &mut buf);
        assert_eq!(buf[..n], MESSAGE);
        (key, enc.as_ref().to_vec(), ct)
    }
}
#[cfg(unix)]
mod hpke_x25519_setup_sender {
    use super::suite::*;
    #[swole::bench(setup = checked_sender)]
    fn boringssl(pk: &[u8]) {
        std::hint::black_box(sender(pk));
    }
}
#[cfg(unix)]
mod hpke_x25519_setup_recipient {
    use super::suite::*;
    #[swole::bench(setup = checked_recipient)]
    fn boringssl((key, enc, _): &(Key, Vec<u8>, Vec<u8>)) {
        std::hint::black_box(recipient(key, enc));
    }
}
#[cfg(unix)]
mod hpke_x25519_aes128_gcm_seal {
    use super::suite::*;
    fn setup(_: rind_bench_common::Size) -> (Context, Vec<u8>) {
        (sender(&checked_sender()).0, vec![0; 1366])
    }
    #[swole::bench(args = SIZE, setup = setup)]
    fn boringssl((ctx, buf): &mut (Context, Vec<u8>)) {
        seal(ctx, buf)
    }
}
#[cfg(unix)]
mod hpke_x25519_aes128_gcm_open {
    use super::suite::*;
    fn setup(_: rind_bench_common::Size) -> (Context, Vec<u8>) {
        let (key, enc, ct) = checked_recipient();
        (recipient(&key, &enc), ct)
    }
    #[swole::bench(args = SIZE, setup = setup)]
    fn boringssl((mut ctx, mut buf): (Context, Vec<u8>)) -> impl Sized + use<> {
        (open(&mut ctx, &mut buf), ctx, buf)
    }
}
