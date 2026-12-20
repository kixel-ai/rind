//! Instantiate the actual downstream drop glue and capture its target layout.
//!
//! Only `glue!` entries have certificates. The inventory build additionally
//! exports every `pending!` entry so the compiler and ELF symbol check cover
//! the full list tracked by `admin/drop-manifest`.
#![no_std]

macro_rules! glue {
    ($name:ident, $size:ident, $ty:ty) => {
        #[unsafe(no_mangle)]
        pub static $size: usize = size_of::<$ty>();

        #[unsafe(no_mangle)]
        pub unsafe fn $name(value: *mut $ty) {
            // SAFETY: proof entry points take one live, exclusively owned value.
            unsafe { core::ptr::drop_in_place(value) }
        }
    };
}

glue!(drop_private, SIZE_PRIVATE, rind::agreement::PrivateKey);
glue!(drop_secret, SIZE_SECRET, rind::agreement::SharedSecret);
glue!(drop_ed25519, SIZE_ED25519, rind::ed25519::KeyPair);
glue!(drop_hmac, SIZE_HMAC, rind::hmac::Key);

// Promote an entry only with matching x86_64 and aarch64 certificates.
macro_rules! pending {
    ($name:ident, $size:ident, $ty:ty) => {
        #[cfg(inventory)]
        glue!($name, $size, $ty);
    };
}

pending!(drop_aead_key, SIZE_AEAD_KEY, rind::aead::Key);
pending!(drop_aead_randomized_nonce_key, SIZE_AEAD_RANDOMIZED_NONCE_KEY, rind::aead::RandomizedNonceKey);
pending!(drop_aead_sealer, SIZE_AEAD_SEALER, rind::aead::Sealer<'static>);
pending!(drop_gcm_key, SIZE_GCM_KEY, rind::aead::gcm::Key);
pending!(drop_quic_header_protection_key, SIZE_QUIC_HEADER_PROTECTION_KEY, rind::aead::quic::HeaderProtectionKey);
pending!(drop_agreement_scalar, SIZE_AGREEMENT_SCALAR, rind::agreement::Scalar);
pending!(drop_argon2_secret, SIZE_ARGON2_SECRET, rind::argon2::Secret);
pending!(drop_aes, SIZE_AES, rind::cipher::Aes);
pending!(drop_aes_cbc_decrypting_key, SIZE_AES_CBC_DECRYPTING_KEY, rind::cipher::AesCbcDecryptingKey);
pending!(drop_aes_cbc_encrypting_key, SIZE_AES_CBC_ENCRYPTING_KEY, rind::cipher::AesCbcEncryptingKey);
pending!(drop_aes_ctr, SIZE_AES_CTR, rind::cipher::AesCtr);
pending!(drop_chacha20, SIZE_CHACHA20, rind::cipher::ChaCha20);
pending!(drop_ecdsa_key_pair, SIZE_ECDSA_KEY_PAIR, rind::ecdsa::KeyPair);
pending!(drop_ecdsa_scalar, SIZE_ECDSA_SCALAR, rind::ecdsa::Scalar);
pending!(drop_ed25519_seed, SIZE_ED25519_SEED, rind::ed25519::Seed);
pending!(drop_ed448_key_pair, SIZE_ED448_KEY_PAIR, rind::ed448::KeyPair);
pending!(drop_ed448_seed, SIZE_ED448_SEED, rind::ed448::Seed);
pending!(drop_pkcs8, SIZE_PKCS8, rind::encoding::Pkcs8);
pending!(drop_sec1, SIZE_SEC1, rind::encoding::Sec1);
pending!(drop_hkdf_prk, SIZE_HKDF_PRK, rind::hkdf::Prk);
pending!(drop_hkdf_salt, SIZE_HKDF_SALT, rind::hkdf::Salt);
pending!(drop_hmac_context, SIZE_HMAC_CONTEXT, rind::hmac::Context);
pending!(drop_hpke_exporter, SIZE_HPKE_EXPORTER, rind::hpke::Exporter);
pending!(drop_hpke_private_key, SIZE_HPKE_PRIVATE_KEY, rind::hpke::PrivateKey);
pending!(drop_hpke_private_key_bytes, SIZE_HPKE_PRIVATE_KEY_BYTES, rind::hpke::PrivateKeyBytes);
pending!(drop_hpke_recipient, SIZE_HPKE_RECIPIENT, rind::hpke::Recipient);
pending!(drop_hpke_sender, SIZE_HPKE_SENDER, rind::hpke::Sender);
pending!(drop_aes_kek, SIZE_AES_KEK, rind::key_wrap::AesKek);
pending!(drop_pbkdf2_secret, SIZE_PBKDF2_SECRET, rind::pbkdf2::Secret);
pending!(drop_rsa_decrypting_key, SIZE_RSA_DECRYPTING_KEY, rind::rsa::DecryptingKey);
pending!(drop_rsa_key_pair, SIZE_RSA_KEY_PAIR, rind::rsa::KeyPair);
pending!(drop_kem_message, SIZE_KEM_MESSAGE, rind::kem::Message);
pending!(drop_ml_dsa_seed, SIZE_ML_DSA_SEED, rind::ml_dsa::Seed);
pending!(drop_boxed_rsa_key_pair, SIZE_BOXED_RSA_KEY_PAIR, rind::Boxed<rind::rsa::KeyPair>);
pending!(drop_boxed_ml_dsa_44, SIZE_BOXED_ML_DSA_44, rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>>);
pending!(drop_boxed_ml_dsa_65, SIZE_BOXED_ML_DSA_65, rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>>);
pending!(drop_boxed_ml_dsa_87, SIZE_BOXED_ML_DSA_87, rind::Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>>);
pending!(drop_kem_seed_512, SIZE_KEM_SEED_512, rind::kem::Seed<rind::kem::MlKem512>);
pending!(drop_kem_seed_768, SIZE_KEM_SEED_768, rind::kem::Seed<rind::kem::MlKem768>);
pending!(drop_kem_seed_1024, SIZE_KEM_SEED_1024, rind::kem::Seed<rind::kem::MlKem1024>);
pending!(drop_kem_seed_xwing, SIZE_KEM_SEED_XWING, rind::kem::Seed<rind::kem::XWing>);
pending!(drop_kem_decapsulation_key_512, SIZE_KEM_DECAPSULATION_KEY_512, rind::kem::DecapsulationKey<rind::kem::MlKem512>);
pending!(drop_kem_decapsulation_key_768, SIZE_KEM_DECAPSULATION_KEY_768, rind::kem::DecapsulationKey<rind::kem::MlKem768>);
pending!(drop_kem_decapsulation_key_1024, SIZE_KEM_DECAPSULATION_KEY_1024, rind::kem::DecapsulationKey<rind::kem::MlKem1024>);
pending!(drop_kem_decapsulation_key_xwing, SIZE_KEM_DECAPSULATION_KEY_XWING, rind::kem::DecapsulationKey<rind::kem::XWing>);
pending!(drop_kem_encapsulation_key_512, SIZE_KEM_ENCAPSULATION_KEY_512, rind::kem::EncapsulationKey<rind::kem::MlKem512>);
pending!(drop_kem_encapsulation_key_768, SIZE_KEM_ENCAPSULATION_KEY_768, rind::kem::EncapsulationKey<rind::kem::MlKem768>);
pending!(drop_kem_encapsulation_key_1024, SIZE_KEM_ENCAPSULATION_KEY_1024, rind::kem::EncapsulationKey<rind::kem::MlKem1024>);
pending!(drop_kem_encapsulation_key_xwing, SIZE_KEM_ENCAPSULATION_KEY_XWING, rind::kem::EncapsulationKey<rind::kem::XWing>);
pending!(drop_kem_shared_secret_512, SIZE_KEM_SHARED_SECRET_512, rind::kem::SharedSecret<rind::kem::MlKem512>);
pending!(drop_kem_shared_secret_768, SIZE_KEM_SHARED_SECRET_768, rind::kem::SharedSecret<rind::kem::MlKem768>);
pending!(drop_kem_shared_secret_1024, SIZE_KEM_SHARED_SECRET_1024, rind::kem::SharedSecret<rind::kem::MlKem1024>);
pending!(drop_kem_shared_secret_xwing, SIZE_KEM_SHARED_SECRET_XWING, rind::kem::SharedSecret<rind::kem::XWing>);
pending!(drop_kem_decapsulation_key_bytes_512, SIZE_KEM_DECAPSULATION_KEY_BYTES_512, rind::kem::DecapsulationKeyBytes<rind::kem::MlKem512>);
pending!(drop_kem_decapsulation_key_bytes_768, SIZE_KEM_DECAPSULATION_KEY_BYTES_768, rind::kem::DecapsulationKeyBytes<rind::kem::MlKem768>);
pending!(drop_kem_decapsulation_key_bytes_1024, SIZE_KEM_DECAPSULATION_KEY_BYTES_1024, rind::kem::DecapsulationKeyBytes<rind::kem::MlKem1024>);
pending!(drop_ml_dsa_key_pair_44, SIZE_ML_DSA_KEY_PAIR_44, rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>);
pending!(drop_ml_dsa_key_pair_65, SIZE_ML_DSA_KEY_PAIR_65, rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>);
pending!(drop_ml_dsa_key_pair_87, SIZE_ML_DSA_KEY_PAIR_87, rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>);
pending!(drop_slh_dsa_sha2_128f, SIZE_SLH_DSA_SHA2_128F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_128f>);
pending!(drop_slh_dsa_sha2_192f, SIZE_SLH_DSA_SHA2_192F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_192f>);
pending!(drop_slh_dsa_sha2_256f, SIZE_SLH_DSA_SHA2_256F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_256f>);
pending!(drop_slh_dsa_shake128f, SIZE_SLH_DSA_SHAKE128F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake128f>);
pending!(drop_slh_dsa_shake192f, SIZE_SLH_DSA_SHAKE192F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake192f>);
pending!(drop_slh_dsa_shake256f, SIZE_SLH_DSA_SHAKE256F, rind::slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake256f>);
