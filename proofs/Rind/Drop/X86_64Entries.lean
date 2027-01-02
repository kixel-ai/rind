module
public import Rind.Drop.X86_64Listing
public import Rind.Drop.Tagged
@[expose] public section

/-!
# What the x86_64 drop theorems are about

The entries, what their values are, and which of the release build's functions
in `X86_64Listing.lean` each reaches. `proofs/DropPaths.lean` explores them
from here when `admin/drop-listings` looks for new paths.
-/

namespace Rind.Drop.X86_64
open VG

/-- What the entries, the boxes among them, and the enums' accessors reach but for the wipes, `detect_once` and
`__rust_dealloc`. -/
def code : List Fun := plainCode ++ hpkeShared ++ boxCode

/-- What the HPKE keys' glue reaches. -/
def hpkeCode : List Fun := hpkeKeyDrop :: hpkePublicDrop :: hpkeOnly ++ hpkeShared ++ boxCode

/-- The enum's glue, and `code` for what it calls. -/
def enumCode : List Fun := keyPairDrop :: keyPairOnly ++ code

/-- Every function of the drop and accessor theorems. -/
def all : List Fun := keyPairDrop :: keyPairOnly ++ hpkeKeyDrop :: hpkePublicDrop :: hpkeOnly ++ code

/-- A certificate, and the symbol it is of. -/
structure Entry where
  glue : String
  symbol : String

/-- The exported entries of `admin/drop-glue.rs` proven here, and the `free`s
that HPKE's key tables point to, of an 8-byte box of a key. -/
def entries : List Entry :=
  (["aes", "aes_cbc_decrypting_key", "aes_cbc_encrypting_key", "aes_ctr", "ed25519", "hpke_exporter",
    "pbkdf2_secret", "quic_header_protection_key_aes_128_gcm", "quic_header_protection_key_aes_256_gcm",
    "quic_header_protection_key_chacha20_poly1305", "rsa_decrypting_key", "rsa_key_pair", "rsa_plaintext",
    "aead_nonce_counter", "aead_randomized_nonce_key", "aead_sealer_aes_128_gcm", "aead_sealer_aes_192_gcm",
    "aead_sealer_aes_256_gcm", "aead_sealer_chacha20_poly1305", "aes_kek",
    "agreement_private_key_ecdh_p256", "agreement_private_key_ecdh_p384", "agreement_private_key_ecdh_p521",
    "agreement_private_key_x25519", "agreement_scalar_ecdh_p256", "agreement_scalar_ecdh_p384",
    "agreement_scalar_ecdh_p521", "agreement_scalar_x25519", "agreement_shared_secret_ecdh_p256",
    "agreement_shared_secret_ecdh_p384", "agreement_shared_secret_ecdh_p521", "agreement_shared_secret_x25519",
    "chacha20",
    "ecdsa_key_pair", "ecdsa_scalar", "ed25519_seed", "hkdf_prk", "hkdf_salt", "hmac",
    "hmac_context", "hpke_private_key_bytes", "kem_decapsulation_key_bytes_512",
    "kem_decapsulation_key_bytes_768", "kem_decapsulation_key_bytes_1024",
    "kem_seed_512", "kem_seed_768", "kem_seed_1024", "kem_seed_xwing", "kem_shared_secret_512",
    "kem_shared_secret_768", "kem_shared_secret_1024", "kem_shared_secret_xwing", "ml_dsa_seed",
    "sec1",
    "aead_key_aes_128_gcm", "aead_key_aes_192_gcm", "aead_key_aes_256_gcm", "aead_key_chacha20_poly1305",
    "gcm_key_aes_128_gcm", "gcm_key_aes_192_gcm", "gcm_key_aes_256_gcm", "hpke_recipient", "hpke_sender", "pkcs8",
    "cipher_aes_ctr_stream", "cipher_cha_cha20_stream",
    "ml_dsa_key_pair_44", "ml_dsa_key_pair_65", "ml_dsa_key_pair_87",
    "boxed_ml_dsa_44", "boxed_ml_dsa_65", "boxed_ml_dsa_87", "boxed_rsa_key_pair",
    "kem_encapsulation_key_512", "kem_encapsulation_key_768", "kem_encapsulation_key_1024", "kem_encapsulation_key_xwing",
    "kem_decapsulation_key_512", "kem_decapsulation_key_768", "kem_decapsulation_key_1024",
    "kem_decapsulation_key_xwing"].map fun e => ⟨e, "drop_" ++ e⟩) ++
  ["box_encapsulation_key_ml_kem512", "box_encapsulation_key_ml_kem768", "box_encapsulation_key_ml_kem1024",
   "box_encapsulation_key_xwing", "box_decapsulation_key_ml_kem512", "box_decapsulation_key_ml_kem768",
   "box_decapsulation_key_ml_kem1024", "box_decapsulation_key_xwing"].map fun e => ⟨e, e⟩

/-- What the value of an entry is. -/
def shape (e : String) (size : Nat) : Shape := { size, blocks := blocks 13040 e }

/-- An entry's function and its certificate in `RindIsa/Drop.lean`. -/
def certified (e : Entry) : Option (Fun × Glue) := do
  return (← code.find? (·.name == e.symbol), ← Rind.Drop.x86_64.find? (·.name == e.glue))

/-- The blocks of a certificate's value. -/
def table (e : String) : List Block := (shape e 0).blocks

/-- The entry depends on whether this key includes a decapsulation half. -/
def hpkeDrop (d : Option Nat) : Fun := if d.isSome then hpkeKeyDrop else hpkePublicDrop

def hpkeKeyShape : Option Nat → Nat → Shape := hpkeShape table

/-- For every encapsulation tag, exploration finds the certified paths, each
of which wipes the whole key. -/
def hpkeAgrees (d : Option Nat) : Bool := (List.range 5).all fun e =>
  let paths := hpkePaths Rind.Drop.x86_64 d e
  let sh := hpkeKeyShape d e
  paths.all (wipesLast sh.size ·.reverse) &&
    (explore (step hpkeCode sh) 20000 { loc := .fn (hpkeDrop d) 0 }).any (found paths)

end Rind.Drop.X86_64
