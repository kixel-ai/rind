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

/-- The exported entries of `admin/drop-glue.rs` proven here. Each tail-calls
its type's `Drop::drop`, or LLVM inlined it, and that tail-calls the wipe. -/
def entries : List String :=
  ["aead_randomized_nonce_key", "aead_sealer", "aes_kek", "agreement_scalar", "chacha20",
   "ecdsa_key_pair", "ecdsa_scalar", "ed25519_seed", "hkdf_prk", "hkdf_salt", "hmac",
   "hmac_context", "hpke_private_key_bytes", "kem_decapsulation_key_bytes_512",
   "kem_decapsulation_key_bytes_768", "kem_decapsulation_key_bytes_1024", "kem_message",
   "kem_seed_512", "kem_seed_768", "kem_seed_1024", "kem_seed_xwing", "kem_shared_secret_512",
   "kem_shared_secret_768", "kem_shared_secret_1024", "kem_shared_secret_xwing", "ml_dsa_seed",
   "private", "sec1", "secret"]

/-- Those entries and every function they reach but the wipe. -/
def code : List Fun :=
  [{ name := "drop_aead_randomized_nonce_key",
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
     words := [0x52816601, 0x14000000], relocs := [tail 4 zeroName] },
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
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] }]

/-- An entry's function and its certificate in `RindIsa/Drop.lean`. -/
def certified (e : String) : Option (Fun × Glue) := do
  return (← code.find? (·.name == "drop_" ++ e), ← Rind.Drop.aarch64.find? (·.name == e))

/-- The paths found over Sail's decoder are exactly the ones admin/drop-glue
lifts from the same bytes, which `admin/prove` compares with the certificate. -/
theorem agrees : entries.all (fun e => (certified e).any fun (f, g) =>
    g.wipes == .whole && paths (step code) 4 ⟨f, 0, []⟩ == some g.paths) = true := by decide +kernel

/-- Called at its symbol in any image that loads `code`, each entry returns to
its caller with every byte of its value zero and all other memory unchanged. -/
theorem drops {im : Image} (load : Loaded im code) {e : String} (he : e ∈ entries) {a : Machine}
    (pc : a.pc = im.symbols ("drop_" ++ e)) :
    ∃ g ∈ Rind.Drop.aarch64, g.name = e ∧
      ∃ pcs z, im.Runs a pcs z ∧ Returned a z (Rind.Zero.wipe a.mem (a.x 0) g.size) := by
  have ok := List.all_eq_true.mp agrees e he
  cases h : certified e with
  | none => simp [h] at ok
  | some fg =>
    obtain ⟨f, g⟩ := fg
    simp only [h, Option.any_some, Bool.and_eq_true, beq_iff_eq] at ok
    simp only [certified, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq, Option.pure_def] at h
    obtain ⟨f', hf, g', hg, rfl, rfl⟩ := h
    have name := List.find?_some hf
    have entry := List.find?_some hg
    simp only [beq_iff_eq] at name entry
    refine ⟨g', List.mem_of_find?_eq_some hg, entry, ?_⟩
    exact wipes load (List.mem_of_find?_eq_some hf)
      (List.all_eq_true.mp aarch64_ok g' (List.mem_of_find?_eq_some hg)) ok.1 ok.2 (name ▸ pc)

end Rind.Drop.AArch64
