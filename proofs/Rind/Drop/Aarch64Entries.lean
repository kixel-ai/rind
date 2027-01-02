module
public import Rind.Drop.Aarch64Listing
public import Rind.Drop.Tagged
@[expose] public section

/-!
# What the AArch64 drop theorems are about

The entries, what their values are, and which of the release build's functions
in `Aarch64Listing.lean` each reaches. `proofs/DropPaths.lean` explores them
from here when `admin/drop-listings` looks for new paths.
-/

namespace Rind.Drop.AArch64
open VG ArmPilot ArmPilot.Routine

/-- What the entries, the boxes among them, and the enums' accessors reach but for the wipe and `__rust_dealloc`. -/
def code : List Fun := plainCode ++ hpkeShared ++ boxCode

/-- What the HPKE keys' glue reaches. -/
def hpkeCode : List Fun := hpkeKeyDrop :: hpkePublicDrop :: hpkeOnly ++ hpkeShared ++ boxCode

/-- The enum's glue, and `code` for what it calls. -/
def enumCode : List Fun := keyPairDrop :: keyPairOnly ++ code

/-- Every function of the drop and accessor theorems. -/
def all : List Fun := keyPairDrop :: keyPairOnly ++ hpkeKeyDrop :: hpkePublicDrop :: hpkeOnly ++ code

/-- A certificate, the symbol it is of, and the bytes of stack its code uses. -/
structure Entry where
  glue : String
  symbol : String
  room : Nat

/-- Entries that tail-call their type's `Drop::drop`, or that LLVM inlined it
into, and that tail-calls the wipe. -/
def leaves : List String :=
  ["aead_key_aes_128_gcm", "aead_key_aes_192_gcm", "aead_key_aes_256_gcm", "aead_key_chacha20_poly1305",
   "aead_nonce_counter", "aead_randomized_nonce_key", "aead_sealer_aes_128_gcm", "aead_sealer_aes_192_gcm",
   "aead_sealer_aes_256_gcm", "aead_sealer_chacha20_poly1305", "aes_kek",
   "agreement_private_key_ecdh_p256", "agreement_private_key_ecdh_p384", "agreement_private_key_ecdh_p521",
   "agreement_private_key_x25519", "agreement_scalar_ecdh_p256", "agreement_scalar_ecdh_p384",
   "agreement_scalar_ecdh_p521", "agreement_scalar_x25519", "agreement_shared_secret_ecdh_p256",
   "agreement_shared_secret_ecdh_p384", "agreement_shared_secret_ecdh_p521", "agreement_shared_secret_x25519",
   "chacha20", "cipher_aes_ctr_stream", "cipher_cha_cha20_stream",
   "ecdsa_key_pair", "ecdsa_scalar", "ed25519_seed", "gcm_key_aes_128_gcm", "gcm_key_aes_192_gcm", "gcm_key_aes_256_gcm", "hkdf_prk", "hkdf_salt", "hmac",
   "hmac_context", "hpke_private_key_bytes", "kem_decapsulation_key_bytes_512",
   "kem_decapsulation_key_bytes_768", "kem_decapsulation_key_bytes_1024",
   "kem_seed_512", "kem_seed_768", "kem_seed_1024", "kem_seed_xwing", "kem_shared_secret_512",
   "kem_shared_secret_768", "kem_shared_secret_1024", "kem_shared_secret_xwing", "ml_dsa_seed",
   "pbkdf2_secret", "rsa_plaintext", "sec1"]

/-- Entries that keep a frame to wipe more than once. -/
def framed : List String :=
  ["aes", "aes_cbc_decrypting_key", "aes_cbc_encrypting_key", "aes_ctr", "ed25519", "hpke_exporter",
   "hpke_recipient", "hpke_sender", "quic_header_protection_key_aes_128_gcm", "quic_header_protection_key_aes_256_gcm", "quic_header_protection_key_chacha20_poly1305"]

/-- Entries that keep a frame and call a function that keeps its own. -/
def nested : List String := ["rsa_decrypting_key", "rsa_key_pair"]

/-- Entries that free heap blocks, and the stack each uses. -/
def freeing : List (String × Nat) :=
  [("pkcs8", 80),
   ("ml_dsa_key_pair_44", 80), ("ml_dsa_key_pair_65", 80), ("ml_dsa_key_pair_87", 80),
   ("boxed_ml_dsa_44", 80), ("boxed_ml_dsa_65", 80), ("boxed_ml_dsa_87", 80), ("boxed_rsa_key_pair", 64),
   ("kem_encapsulation_key_512", 32), ("kem_encapsulation_key_768", 32), ("kem_encapsulation_key_1024", 32),
   ("kem_encapsulation_key_xwing", 64),
   ("kem_decapsulation_key_512", 32), ("kem_decapsulation_key_768", 32), ("kem_decapsulation_key_1024", 32),
   ("kem_decapsulation_key_xwing", 64)]

/-- The `free`s of an HPKE key's boxes, each 8 bytes that point to a key. -/
def boxes : List (String × Nat) :=
  [("box_encapsulation_key_ml_kem512", 32), ("box_encapsulation_key_ml_kem768", 32),
   ("box_encapsulation_key_ml_kem1024", 32), ("box_encapsulation_key_xwing", 32),
   ("box_decapsulation_key_ml_kem512", 64), ("box_decapsulation_key_ml_kem768", 64),
   ("box_decapsulation_key_ml_kem1024", 64), ("box_decapsulation_key_xwing", 64)]

/-- The exported entries of `admin/drop-glue.rs` proven here, and the boxes. -/
def entries : List Entry :=
  (leaves.map (·, 0) ++ framed.map (·, 32) ++ nested.map (·, 64) ++ freeing).map (fun (e, room) => ⟨e, "drop_" ++ e, room⟩) ++
    boxes.map fun (e, room) => ⟨e, e, room⟩

/-- What the value of an entry is. An AES-GCM key holds its powers inline, so
it owns no block. -/
def shape (e : String) (size : Nat) : Shape := { size, blocks := blocks 10472 e }

/-- An entry's function and its certificate in `RindIsa/Drop.lean`. -/
def certified (e : Entry) : Option (Fun × Glue) := do
  return (← code.find? (·.name == e.symbol), ← Rind.Drop.aarch64.find? (·.name == e.glue))

/-- The blocks of a certificate's value. -/
def table (e : String) : List Block := (shape e 0).blocks

/-- The entry depends on whether this key includes a decapsulation half. -/
def hpkeDrop (d : Option Nat) : Fun := if d.isSome then hpkeKeyDrop else hpkePublicDrop

def hpkeKeyShape : Option Nat → Nat → Shape := hpkeShape table

/-- For every encapsulation tag, exploration finds the certified paths, each
of which wipes the whole key. -/
def hpkeAgrees (d : Option Nat) : Bool := (List.range 5).all fun e =>
  let paths := hpkePaths Rind.Drop.aarch64 d e
  let sh := hpkeKeyShape d e
  paths.all (wipesLast sh.size ·.reverse) &&
    (explore (step hpkeCode sh 128) 4000 { fn := hpkeDrop d }).any (found paths)

end Rind.Drop.AArch64
