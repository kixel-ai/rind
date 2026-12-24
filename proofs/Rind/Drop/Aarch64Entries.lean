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

/-- What an HPKE private key's glue reaches, and what its static tables point to. -/
def hpkeCode : List Fun := hpkeKeyDrop :: hpkeOnly ++ hpkeShared ++ boxCode

/-- The enum's glue, and `code` for what it calls. -/
def enumCode : List Fun := keyPairDrop :: keyPairOnly ++ code

/-- Every function of the drop and accessor theorems. -/
def all : List Fun := keyPairDrop :: keyPairOnly ++ hpkeKeyDrop :: hpkeOnly ++ code

/-- A certificate, the symbol it is of, and the bytes of stack its code uses. -/
structure Entry where
  glue : String
  symbol : String
  room : Nat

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

/-- Entries that free heap blocks, and the stack each uses. -/
def freeing : List (String × Nat) :=
  [("aead_key", 32), ("gcm_key", 32), ("hpke_recipient", 64), ("hpke_sender", 64),
   ("argon2_secret", 80), ("pkcs8", 80),
   ("ml_dsa_key_pair_44", 80), ("ml_dsa_key_pair_65", 80), ("ml_dsa_key_pair_87", 80),
   ("boxed_ml_dsa_44", 80), ("boxed_ml_dsa_65", 80), ("boxed_ml_dsa_87", 80), ("boxed_rsa_key_pair", 64),
   ("kem_encapsulation_key_512", 32), ("kem_encapsulation_key_768", 32), ("kem_encapsulation_key_1024", 32),
   ("kem_encapsulation_key_xwing", 64),
   ("kem_decapsulation_key_512", 32), ("kem_decapsulation_key_768", 32), ("kem_decapsulation_key_1024", 32),
   ("kem_decapsulation_key_xwing", 64)]

/-- The `free`s that HPKE's key tables point to, of an 8-byte box of a key. -/
def boxes : List (String × Nat) :=
  [("box_encapsulation_key_ml_kem512", 32), ("box_encapsulation_key_ml_kem768", 32),
   ("box_encapsulation_key_ml_kem1024", 32), ("box_encapsulation_key_xwing", 32),
   ("box_decapsulation_key_ml_kem512", 64), ("box_decapsulation_key_ml_kem768", 64),
   ("box_decapsulation_key_ml_kem1024", 64), ("box_decapsulation_key_xwing", 64)]

/-- The exported entries of `admin/drop-glue.rs` proven here, and the boxes. -/
def entries : List Entry :=
  (leaves.map (·, 0) ++ framed.map (·, 32) ++ nested.map (·, 64) ++ freeing).map (fun (e, room) => ⟨e, "drop_" ++ e, room⟩) ++
    boxes.map fun (e, room) => ⟨e, e, room⟩

/-- What the value of an entry is. An AES-GCM key has its table where its
first byte's low bit is clear and byte 480 is not 2. -/
def shape (e : String) (size : Nat) : Shape :=
  { size, blocks := blocks [{
      base := [488], size := .const 448, align := 64
      tags := [{ off := 0, k := 0, is := true, mask := 1 }, { off := 480, k := 2, is := false }] }] 10472 e }

/-- An entry's function and its certificate in `RindIsa/Drop.lean`. -/
def certified (e : Entry) : Option (Fun × Glue) := do
  return (← code.find? (·.name == e.symbol), ← Rind.Drop.aarch64.find? (·.name == e.glue))

/-- The blocks of a certificate's value. -/
def table (e : String) : List Block := (shape e 0).blocks

/-- An HPKE private key, whose `tables` point to the certified `free`s. -/
def hpkeKeyShape : Nat → Nat → Shape := hpkeShape table id

/-- With the tag `d` on the first half and any on the other, the paths found are
the ones certified for them, each of which wipes the whole key. -/
def hpkeAgrees (d : Nat) : Bool := (List.range 5).all fun e =>
  (hpkePaths Rind.Drop.aarch64 d e).all (wipesLast 432 ·.reverse) &&
    (explore (step hpkeCode (hpkeKeyShape d e) 128) 4000 { fn := hpkeKeyDrop }).any (found (hpkePaths Rind.Drop.aarch64 d e))

end Rind.Drop.AArch64
