use std::hint::black_box;

use boring_sys as b;

fn main() {
    let msg = black_box(b"build cost");
    let mut hash = [0; 32];
    let mut ct = [0; 26];
    let mut pt = [0; 10];
    let mut n = 0;
    // SAFETY: the message is ten bytes. The ciphertext has room for a full
    // tag and the plaintext buffer has room for the original message.
    unsafe {
        assert!(!b::SHA256(msg.as_ptr(), msg.len(), hash.as_mut_ptr()).is_null());
        let ctx = b::EVP_AEAD_CTX_new(b::EVP_aead_aes_128_gcm(), [0x42; 16].as_ptr(), 16, 16);
        assert!(!ctx.is_null());
        assert_eq!(
            b::EVP_AEAD_CTX_seal(
                ctx,
                ct.as_mut_ptr(),
                &mut n,
                ct.len(),
                [0; 12].as_ptr(),
                12,
                msg.as_ptr(),
                msg.len(),
                std::ptr::null(),
                0
            ),
            1
        );
        assert_eq!(
            b::EVP_AEAD_CTX_open(
                ctx,
                pt.as_mut_ptr(),
                &mut n,
                pt.len(),
                [0; 12].as_ptr(),
                12,
                ct.as_ptr(),
                ct.len(),
                std::ptr::null(),
                0
            ),
            1
        );
        b::EVP_AEAD_CTX_free(ctx);
        assert_eq!(&pt, msg);
    }
    let mut sig = [0; 72];
    let mut len = 0;
    // SAFETY: a P-256 DER signature fits in 72 bytes. The key stays live
    // through verification and is freed once.
    unsafe {
        let key = b::EC_KEY_new_by_curve_name(b::NID_X9_62_prime256v1);
        assert!(!key.is_null());
        assert_eq!(b::EC_KEY_generate_key(key), 1);
        assert_eq!(
            b::ECDSA_sign(
                0,
                hash.as_ptr(),
                hash.len(),
                sig.as_mut_ptr(),
                &mut len,
                key
            ),
            1
        );
        assert_eq!(
            b::ECDSA_verify(
                0,
                hash.as_ptr(),
                hash.len(),
                sig.as_ptr(),
                len as usize,
                key
            ),
            1
        );
        b::EC_KEY_free(key);
    }
    let mut secret = [0; 32];
    // SAFETY: all X25519 inputs and outputs have exactly 32 bytes.
    unsafe {
        let mut sk = [0; 32];
        let mut pk = [0; 32];
        b::X25519_keypair([0; 32].as_mut_ptr(), sk.as_mut_ptr());
        b::X25519_keypair(pk.as_mut_ptr(), [0; 32].as_mut_ptr());
        assert_eq!(b::X25519(secret.as_mut_ptr(), sk.as_ptr(), pk.as_ptr()), 1);
    }
    black_box((hash, secret));
}
