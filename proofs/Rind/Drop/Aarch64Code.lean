module
public import Rind.Drop.Aarch64
@[expose] public section

/-!
# The AArch64 release drops proven on Arm's Sail model

`code` is the release build's own machine code, every word and relocation.
`proofs/DropCheck.lean` requires the release ELF to hold it, as
`admin/drop-glue`'s `code` mode prints it without decoding. After a Rust or
LLVM change alters it, copy the words that check prints.
`Rind.Drop.Aarch64Witness` has an image that loads it.
-/

namespace Rind.Drop.AArch64
open VG ArmPilot ArmPilot.Routine

abbrev tail (off : Nat) (sym : String) : Rind.AArch64.Reloc := ⟨off, "R_AARCH64_JUMP26", sym, 0⟩
abbrev call (off : Nat) (sym : String) : Rind.AArch64.Reloc := ⟨off, "R_AARCH64_CALL26", sym, 0⟩

/-- `stp x29, x30, [sp, #-32]!`, `str x19, [sp, #16]`, `mov x29, sp`,
`mov x19, x0`: a frame that keeps the value's address across calls. -/
def save : List Nat := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3]
/-- `mov x0, x19` -/
def self : Nat := 0xaa1303e0
/-- `ldr x19, [sp, #16]`, `ldp x29, x30, [sp], #32` -/
def restore : List Nat := [0xf9400bf3, 0xa8c27bfd]

/-- The glue of a type whose drops of itself and of a field each wipe: it
calls `outer` and tail-calls `inner`. -/
def twice (entry outer inner : String) : Fun where
  name := "drop_" ++ entry
  words := save ++ [0x94000000, self] ++ restore ++ [0x14000000]
  relocs := [call 16 outer, tail 32 inner]

/-- An SLH-DSA `f` key's glue: a wipe of the `n` bytes at `2 * n`, and one of
the `2 * n` before them. -/
def slh (set : String) (n : Nat) : Fun where
  name := "drop_slh_dsa_" ++ set
  words := save ++ [0x91000000 + 0x800 * n, 0x52800001 + 0x20 * n, 0x94000000, self, 0x52800001 + 0x40 * n] ++
    restore ++ [0x14000000]
  relocs := [call 24 zeroName, tail 44 zeroName]

/-- An AES key's glue: it calls `outer`, then drops the fallback `soft`, 16
bytes in, if the first byte says the key is one: `ldrb w8, [x19]`,
`cbz w8, 1f`, `add x0, x19, #16`. The drops before it wiped that byte to zero. -/
def aes (outer soft : String) : Fun where
  name := "drop_aes"
  words := save ++ [0x94000000, 0x39400268, 0x340000a8, 0x91004260] ++ restore ++ [0x14000000] ++ restore ++ [0xd65f03c0]
  relocs := [call 16 outer, tail 40 soft]

/-- The glue of an AES mode's key, which calls the mode's own drop first. -/
def aesMode (mode outer inner soft : String) : Fun where
  name := "drop_aes_" ++ mode
  words := save ++ [0x94000000, self, 0x94000000, 0x39400268, 0x340000a8, 0x91004260] ++ restore ++ [0x14000000] ++
    restore ++ [0xd65f03c0]
  relocs := [call 16 outer, call 24 inner, tail 48 soft]

/-- `mov w1, #n` -/
def len (n : Nat) : Nat := 0x52800001 + 0x20 * n
/-- `mov w8, #off` and `add x0, x<n>, x8`, for an offset too large for one `add`. -/
def far (off : Nat) : Nat := 0x52800008 + 0x20 * off
def past (n : Nat) : Nat := 0x8b080000 + 0x20 * n

/-- An RSA private key's glue: it calls `outer`, then the key's own drop, and
wipes its nine other numbers. -/
def rsa (entry outer : String) : Fun where
  name := "drop_rsa_" ++ entry
  words := save ++ [0x94000000, self, 0x94000000] ++
    [0x91206260, len 520, 0x94000000, 0x91288260, len 520, 0x94000000, 0x9130a260, len 1032, 0x94000000] ++
    [4144, 4664, 5184, 5704, 6224].flatMap (fun off => [far off, len 520, past 19, 0x94000000]) ++
    [far 6744, past 19, len 520] ++ restore ++ [0x14000000]
  relocs := [call 16 outer, call 24 "<rind::mid::rsa_priv::RsaPrivateKey as core::ops::drop::Drop>::drop"] ++
    [36, 48, 60, 76, 92, 108, 124, 140].map (call · zeroName) ++ [tail 164 zeroName]

/-- An RSA key type's own drop, which wipes its public key. -/
def rsaDrop (ty : String) : Fun where
  name := "<" ++ ty ++ " as core::ops::drop::Drop>::drop"
  words := [far 7296, len 3176, past 0, 0x14000000]
  relocs := [tail 12 zeroName]

/-- The accessor of a `rind::KeyPair` variant, the address of the payload at
`off` where the first byte is `k`, or null: `ldrb w8, [x0], #off`,
`cmp w8, #k`, `csel x0, x0, xzr, eq`, `ret`. -/
def accessor (variant : String) (k off : Nat) : Fun where
  name := "variant_key_pair_" ++ variant
  words := [0x38400408 + 0x1000 * off, 0x7100011f + 0x400 * k, 0x9a9f0000, 0xd65f03c0]

/-- Entries that tail-call their type's `Drop::drop`, or that LLVM inlined it
into, and that tail-calls the wipe. -/
def leaves : List String :=
  ["aead_randomized_nonce_key", "aead_sealer", "aes_kek", "agreement_scalar", "chacha20",
   "ecdsa_key_pair", "ecdsa_scalar", "ed25519_seed", "hkdf_prk", "hkdf_salt", "hmac",
   "hmac_context", "hpke_private_key_bytes", "kem_decapsulation_key_bytes_512",
   "kem_decapsulation_key_bytes_768", "kem_decapsulation_key_bytes_1024", "kem_message",
   "kem_seed_512", "kem_seed_768", "kem_seed_1024", "kem_seed_xwing", "kem_shared_secret_512",
   "kem_shared_secret_768", "kem_shared_secret_1024", "kem_shared_secret_xwing", "ml_dsa_seed",
   "private", "sec1", "secret"]

/-- Entries that keep a frame to wipe more than once. -/
def framed : List String :=
  ["aes", "aes_cbc_decrypting_key", "aes_cbc_encrypting_key", "aes_ctr", "ed25519", "hpke_exporter",
   "pbkdf2_secret", "quic_header_protection_key",
   "slh_dsa_sha2_128f", "slh_dsa_sha2_192f", "slh_dsa_sha2_256f",
   "slh_dsa_shake128f", "slh_dsa_shake192f", "slh_dsa_shake256f"]

/-- Entries that keep a frame and call a function that keeps its own. -/
def nested : List String := ["rsa_decrypting_key", "rsa_key_pair"]

/-- The exported entries of `admin/drop-glue.rs` proven here, and the bytes of
stack each uses. -/
def entries : List (String × Nat) := leaves.map (·, 0) ++ framed.map (·, 32) ++ nested.map (·, 64)

/-- Those entries, every function they name but the wipe, and the enums' accessors. -/
def code : List Fun :=
  [aes "<rind::low::aarch64::aes::AesKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::vpaes_armv8::VpaesKey as core::ops::drop::Drop>::drop",
   aesMode "cbc_decrypting_key" "<rind::mid::aes_cbc::AesCbcDecryptingKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::aes::AesDecKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::vpaes_armv8::VpaesDecKey as core::ops::drop::Drop>::drop",
   aesMode "cbc_encrypting_key" "<rind::mid::aes_cbc::AesCbcEncryptingKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::aes::AesKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::vpaes_armv8::VpaesKey as core::ops::drop::Drop>::drop",
   aesMode "ctr" "<rind::mid::aes::AesCtr as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::aes::AesKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::vpaes_armv8::VpaesKey as core::ops::drop::Drop>::drop",
   twice "ed25519" "<rind::high::signature::ed25519::KeyPair as core::ops::drop::Drop>::drop"
     "<rind::mid::ed25519::SigningKey as core::ops::drop::Drop>::drop",
   twice "hpke_exporter" "<rind::high::hpke::Exporter as core::ops::drop::Drop>::drop"
     "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop",
   -- `tbz w8, #0` on the wiped tag, past a `ret` and to the inner key's drop.
   { name := "drop_pbkdf2_secret",
     words := save ++ [0x94000000, 0x39400268, 0x36000088] ++ restore ++ [0xd65f03c0, 0x91002260] ++ restore ++ [0x14000000],
     relocs := [call 16 "<rind::high::pbkdf2::Secret as core::ops::drop::Drop>::drop",
       tail 52 "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop"] },
   { name := "drop_quic_header_protection_key",
     words := save ++ [0x94000000, 0x39400268, 0x360000a8, 0x91002260] ++ restore ++ [0x14000000, 0x91004260, 0x94000000,
       0x39404268, 0x340000a8, 0x91008260] ++ restore ++ [0x14000000] ++ restore ++ [0xd65f03c0],
     relocs := [call 16 "<rind::aead::quic::Key as core::ops::drop::Drop>::drop",
       tail 40 "<rind::mid::chacha20::ChaCha20 as core::ops::drop::Drop>::drop",
       call 48 "<rind::low::aarch64::aes::AesKey as core::ops::drop::Drop>::drop",
       tail 72 "<rind::low::aarch64::vpaes_armv8::VpaesKey as core::ops::drop::Drop>::drop"] },
   rsa "decrypting_key" "<rind::high::oaep::DecryptingKey as core::ops::drop::Drop>::drop",
   rsa "key_pair" "<rind::high::signature::rsa::KeyPair as core::ops::drop::Drop>::drop",
   slh "sha2_128f" 32,
   slh "sha2_192f" 48,
   slh "sha2_256f" 64,
   slh "shake128f" 32,
   slh "shake192f" 48,
   slh "shake256f" 64,
   { name := "drop_aead_randomized_nonce_key",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::xchacha20poly1305::XChaCha20Poly1305 as core::ops::drop::Drop>::drop"] },
   { name := "drop_aead_sealer",
     words := [0x14000000], relocs := [tail 0 "<rind::aead::Sealer as core::ops::drop::Drop>::drop"] },
   { name := "drop_aes_kek",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::aes_kw::AesKek as core::ops::drop::Drop>::drop"] },
   { name := "drop_agreement_scalar",
     words := [0x14000000], relocs := [tail 0 "<rind::high::agreement::Scalar as core::ops::drop::Drop>::drop"] },
   { name := "drop_chacha20",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::chacha20::ChaCha20 as core::ops::drop::Drop>::drop"] },
   { name := "drop_ecdsa_key_pair",
     words := [0x14000000], relocs := [tail 0 "<rind::high::signature::ecdsa::KeyPair as core::ops::drop::Drop>::drop"] },
   { name := "drop_ecdsa_scalar",
     words := [0x14000000], relocs := [tail 0 "<rind::high::signature::ecdsa::Scalar as core::ops::drop::Drop>::drop"] },
   { name := "drop_ed25519_seed",
     words := [0x14000000], relocs := [tail 0 "<rind::high::signature::ed25519::Seed as core::ops::drop::Drop>::drop"] },
   { name := "drop_hkdf_prk",
     words := [0x14000000], relocs := [tail 0 "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop"] },
   { name := "drop_hkdf_salt",
     words := [0x14000000], relocs := [tail 0 "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop"] },
   { name := "drop_hmac",
     words := [0x14000000], relocs := [tail 0 "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop"] },
   { name := "drop_hmac_context",
     words := [0x14000000], relocs := [tail 0 "<rind::high::hmac::Context as core::ops::drop::Drop>::drop"] },
   { name := "drop_hpke_private_key_bytes",
     words := [0x14000000], relocs := [tail 0 "<rind::high::hpke::PrivateKeyBytes as core::ops::drop::Drop>::drop"] },
   { name := "drop_kem_decapsulation_key_bytes_512",
     words := [0x5280cc01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_decapsulation_key_bytes_768",
     words := [0x52812c01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_decapsulation_key_bytes_1024",
     words := [0x52818c01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_message",
     words := [0x14000000], relocs := [tail 0 "<rind::high::kem::Message as core::ops::drop::Drop>::drop"] },
   { name := "drop_kem_seed_1024",
     words := [0x52800801, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_seed_512",
     words := [0x52800801, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_seed_768",
     words := [0x52800801, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_seed_xwing",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_shared_secret_1024",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::mlkem::SharedSecret as core::ops::drop::Drop>::drop"] },
   { name := "drop_kem_shared_secret_512",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::mlkem::SharedSecret as core::ops::drop::Drop>::drop"] },
   { name := "drop_kem_shared_secret_768",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::mlkem::SharedSecret as core::ops::drop::Drop>::drop"] },
   { name := "drop_kem_shared_secret_xwing",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::xwing::SharedSecret as core::ops::drop::Drop>::drop"] },
   { name := "drop_ml_dsa_seed",
     words := [0x14000000], relocs := [tail 0 "<rind::high::signature::ml_dsa::Seed as core::ops::drop::Drop>::drop"] },
   { name := "drop_private",
     words := [0x14000000], relocs := [tail 0 "<rind::high::agreement::PrivateKey as core::ops::drop::Drop>::drop"] },
   { name := "drop_sec1",
     words := [0x14000000], relocs := [tail 0 "<rind::high::signature::Sec1 as core::ops::drop::Drop>::drop"] },
   { name := "drop_secret",
     words := [0x14000000], relocs := [tail 0 "<rind::high::agreement::SharedSecret as core::ops::drop::Drop>::drop"] },
   { name := "<rind::aead::Sealer as core::ops::drop::Drop>::drop",
     words := [0x52801801, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::agreement::PrivateKey as core::ops::drop::Drop>::drop",
     words := [0x52801e01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::agreement::Scalar as core::ops::drop::Drop>::drop",
     words := [0x52800a01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::agreement::SharedSecret as core::ops::drop::Drop>::drop",
     words := [0x52800861, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::hmac::Context as core::ops::drop::Drop>::drop",
     words := [0x52803001, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop",
     words := [0x52801401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::hpke::PrivateKeyBytes as core::ops::drop::Drop>::drop",
     words := [0x52800a01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::kem::Message as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::Sec1 as core::ops::drop::Drop>::drop",
     words := [0x52802a01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::ecdsa::KeyPair as core::ops::drop::Drop>::drop",
     words := [0x52816701, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::ecdsa::Scalar as core::ops::drop::Drop>::drop",
     words := [0x52800a01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::ed25519::Seed as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::ml_dsa::Seed as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::aes_kw::AesKek as core::ops::drop::Drop>::drop",
     words := [0x52800501, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::chacha20::ChaCha20 as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::mlkem::SharedSecret as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::xchacha20poly1305::XChaCha20Poly1305 as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::xwing::SharedSecret as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::hpke::Exporter as core::ops::drop::Drop>::drop",
     words := [0x52801601, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::ed25519::KeyPair as core::ops::drop::Drop>::drop",
     words := [0x91032000, 0x52800d01, 0x14000000], relocs := [tail 8 zeroName] },
   { name := "<rind::low::aarch64::aes::AesDecKey as core::ops::drop::Drop>::drop",
     words := [0x52802201, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::low::aarch64::aes::AesKey as core::ops::drop::Drop>::drop",
     words := [0x52802201, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::low::aarch64::vpaes_armv8::VpaesDecKey as core::ops::drop::Drop>::drop",
     words := [0x52802001, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::low::aarch64::vpaes_armv8::VpaesKey as core::ops::drop::Drop>::drop",
     words := [0x52802001, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::aes::AesCtr as core::ops::drop::Drop>::drop",
     words := [0x52802401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::aes_cbc::AesCbcDecryptingKey as core::ops::drop::Drop>::drop",
     words := [0x52802401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::aes_cbc::AesCbcEncryptingKey as core::ops::drop::Drop>::drop",
     words := [0x52802401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::ed25519::SigningKey as core::ops::drop::Drop>::drop",
     words := [0x52801901, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::pbkdf2::Secret as core::ops::drop::Drop>::drop",
     words := [len 168, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::aead::quic::Key as core::ops::drop::Drop>::drop",
     words := [len 304, 0x14000000], relocs := [tail 4 zeroName] },
   rsaDrop "rind::high::oaep::DecryptingKey",
   rsaDrop "rind::high::signature::rsa::KeyPair",
   -- `p0`, `q0` and the primes' bit lengths, then its own copy of the public key.
   { name := "<rind::mid::rsa_priv::RsaPrivateKey as core::ops::drop::Drop>::drop",
     words := save.take 3 ++ [far 7264, 0xaa0003f3, len 8, past 0, 0x94000000] ++
       [7272, 7280, 7288].flatMap (fun off => [far off, len 8, past 19, 0x94000000]) ++ [self, len 2072] ++ restore ++ [0x14000000],
     relocs := [28, 44, 60, 76].map (call · zeroName) ++ [tail 96 zeroName] },
   accessor "ecdsa_p256" 0 8,
   accessor "ecdsa_p384" 1 8,
   accessor "ecdsa_p521" 2 8,
   accessor "ed25519" 3 8,
   accessor "rsa" 4 8,
   accessor "ml_dsa_44" 5 8,
   accessor "ml_dsa_65" 6 8,
   accessor "ml_dsa_87" 7 8,
   accessor "slh_dsa_sha2_128s" 8 1,
   accessor "slh_dsa_sha2_128f" 9 1,
   accessor "slh_dsa_sha2_192s" 10 1,
   accessor "slh_dsa_sha2_192f" 11 1,
   accessor "slh_dsa_sha2_256s" 12 1,
   accessor "slh_dsa_sha2_256f" 13 1,
   accessor "slh_dsa_shake128s" 14 1,
   accessor "slh_dsa_shake128f" 15 1,
   accessor "slh_dsa_shake192s" 16 1,
   accessor "slh_dsa_shake192f" 17 1,
   accessor "slh_dsa_shake256s" 18 1,
   accessor "slh_dsa_shake256f" 19 1]

/-- An entry's function and its certificate in `RindIsa/Drop.lean`. -/
def certified (e : String) : Option (Fun × Glue) := do
  return (← code.find? (·.name == "drop_" ++ e), ← Rind.Drop.aarch64.find? (·.name == e))

/-- The paths found over Sail's decoder are exactly the ones admin/drop-glue
lifts from the same bytes, which `admin/prove` compares with the certificate. -/
theorem agrees : entries.all (fun (e, room) => (certified e).any fun (f, g) =>
    g.wipes == .whole && room < 2 ^ 64 && paths (step code g.size room) 200 { fn := f } == some g.paths) = true := by
  decide +kernel

/-- Every variant of every enum certified has an accessor whose paths find it,
in the bytes that `admin/drop-glue` reads the variant's tag and payload from. -/
theorem variants_agree : aarch64Enums.all (fun e => e.variants.all fun v =>
    (code.find? (·.name == e.accessor v)).any fun f =>
      (explore (step code e.size 0) 8 { fn := f }).any (v.found e)) = true := by decide +kernel

/-- Called at its symbol in any image that loads `code`, with the stack it
uses apart from its value, each entry returns to its caller with every byte of
the value zero and all other memory but that stack unchanged. -/
theorem drops {im : Image} (load : Loaded im code) {e : String} {room : Nat} (he : (e, room) ∈ entries) :
    ∃ g ∈ Rind.Drop.aarch64, g.name = e ∧ ∀ a, Ready a g.size room → a.pc = im.symbols ("drop_" ++ e) →
      ∃ pcs z, im.Runs a pcs z ∧ Returned a z ∧
        ∀ x, ¬ Below a.sp room x → z.mem x = Rind.Zero.wipe a.mem (a.x 0) g.size x := by
  have ok := List.all_eq_true.mp agrees _ he
  cases h : certified e with
  | none => simp [h] at ok
  | some fg =>
    obtain ⟨f, g⟩ := fg
    simp only [h, Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    simp only [certified, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq, Option.pure_def] at h
    obtain ⟨f', hf, g', hg, rfl, rfl⟩ := h
    have name := List.find?_some hf
    have entry := List.find?_some hg
    simp only [beq_iff_eq] at name entry
    refine ⟨g', List.mem_of_find?_eq_some hg, entry, fun a ready pc => ?_⟩
    exact wipes load (List.mem_of_find?_eq_some hf)
      (List.all_eq_true.mp aarch64_ok g' (List.mem_of_find?_eq_some hg)) ok.1.1 ok.2 ok.1.2 ready (name ▸ pc)

/-- Called at its symbol in any image that loads `code`, the accessor of a
variant returns the address of the variant's payload if the value is of that
variant, or null if not, and all memory unchanged. -/
theorem finds {im : Image} (load : Loaded im code) {e : Enum} (he : e ∈ aarch64Enums) {v : Variant}
    (hv : v ∈ e.variants) {a : Machine} (pc : a.pc = im.symbols (e.accessor v)) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z ∧ z.mem = a.mem ∧ z.x 0 = v.payload e a.mem (a.x 0) := by
  obtain ⟨f, hf, found⟩ := Option.any_eq_true _ _ |>.mp
    (List.all_eq_true.mp (List.all_eq_true.mp variants_agree e he) v hv)
  have name := List.find?_some hf
  simp only [beq_iff_eq] at name
  exact finds_at load (List.mem_of_find?_eq_some hf) found (name ▸ pc)

end Rind.Drop.AArch64
