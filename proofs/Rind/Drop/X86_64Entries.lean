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

/-- What an HPKE private key's glue reaches, and what its static tables point to. -/
def hpkeCode : List Fun := hpkeKeyDrop :: hpkeOnly ++ hpkeShared ++ boxCode

/-- The enum's glue, and `code` for what it calls. -/
def enumCode : List Fun := keyPairDrop :: keyPairOnly ++ code

/-- Every function of the drop and accessor theorems. -/
def all : List Fun := keyPairDrop :: keyPairOnly ++ hpkeKeyDrop :: hpkeOnly ++ code

/-- A certificate, and the symbol it is of. -/
structure Entry where
  glue : String
  symbol : String

/-- The exported entries of `admin/drop-glue.rs` proven here, and the `free`s
that HPKE's key tables point to, of an 8-byte box of a key. -/
def entries : List Entry :=
  (["aes", "aes_cbc_decrypting_key", "aes_cbc_encrypting_key", "aes_ctr", "ed25519", "hpke_exporter",
    "pbkdf2_secret", "quic_header_protection_key", "rsa_decrypting_key", "rsa_key_pair",
    "slh_dsa_sha2_128f", "slh_dsa_sha2_192f", "slh_dsa_sha2_256f",
    "slh_dsa_shake128f", "slh_dsa_shake192f", "slh_dsa_shake256f",
    "aead_randomized_nonce_key", "aead_sealer", "aes_kek", "agreement_scalar", "chacha20",
    "ecdsa_key_pair", "ecdsa_scalar", "ed25519_seed", "hkdf_prk", "hkdf_salt", "hmac",
    "hmac_context", "hpke_private_key_bytes", "kem_decapsulation_key_bytes_512",
    "kem_decapsulation_key_bytes_768", "kem_decapsulation_key_bytes_1024", "kem_message",
    "kem_seed_512", "kem_seed_768", "kem_seed_1024", "kem_seed_xwing", "kem_shared_secret_512",
    "kem_shared_secret_768", "kem_shared_secret_1024", "kem_shared_secret_xwing", "ml_dsa_seed",
    "private", "sec1", "secret",
    "aead_key", "gcm_key", "hpke_recipient", "hpke_sender", "argon2_secret", "pkcs8",
    "ml_dsa_key_pair_44", "ml_dsa_key_pair_65", "ml_dsa_key_pair_87",
    "boxed_ml_dsa_44", "boxed_ml_dsa_65", "boxed_ml_dsa_87", "boxed_rsa_key_pair",
    "kem_encapsulation_key_512", "kem_encapsulation_key_768", "kem_encapsulation_key_1024", "kem_encapsulation_key_xwing",
    "kem_decapsulation_key_512", "kem_decapsulation_key_768", "kem_decapsulation_key_1024",
    "kem_decapsulation_key_xwing"].map fun e => ⟨e, "drop_" ++ e⟩) ++
  ["box_encapsulation_key_ml_kem512", "box_encapsulation_key_ml_kem768", "box_encapsulation_key_ml_kem1024",
   "box_encapsulation_key_xwing", "box_decapsulation_key_ml_kem512", "box_decapsulation_key_ml_kem768",
   "box_decapsulation_key_ml_kem1024", "box_decapsulation_key_xwing"].map fun e => ⟨e, e⟩

/-- What the value of an entry is. An AES-GCM key has a block of powers where
its first byte is zero, byte 448 is 5 and byte 384 is not zero. -/
def shape (e : String) (size : Nat) : Shape :=
  { size
    blocks := blocks [{ base := [392], size := .const 1088, align := 64
                        tags := [{ off := 0, k := 0, is := true }, { off := 448, k := 5, is := true },
                          { off := 384, k := 0, is := false }] }] 12528 e }

/-- An entry's function and its certificate in `RindIsa/Drop.lean`. -/
def certified (e : Entry) : Option (Fun × Glue) := do
  return (← code.find? (·.name == e.symbol), ← Rind.Drop.x86_64.find? (·.name == e.glue))

/-- The blocks of a certificate's value. -/
def table (e : String) : List Block := (shape e 0).blocks

/-- An HPKE private key, whose `tables` point to the certified `free`s. -/
def hpkeKeyShape : Nat → Nat → Shape := hpkeShape table id

/-- With the tag `d` on the first half and any on the other, the paths found are
the ones certified for them, each of which wipes the whole key. -/
def hpkeAgrees (d : Nat) : Bool := (List.range 5).all fun e =>
  (hpkePaths Rind.Drop.x86_64 d e).all (wipesLast 432 ·.reverse) &&
    (explore (step hpkeCode (hpkeKeyShape d e)) 20000 { loc := .fn hpkeKeyDrop 0 }).any (found (hpkePaths Rind.Drop.x86_64 d e))

end Rind.Drop.X86_64
