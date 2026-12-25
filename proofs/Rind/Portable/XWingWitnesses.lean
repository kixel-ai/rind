module
public import Rind.Portable.MlKemApiWitnesses
public import Rind.Portable.XWingApi
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.portable.mlkem
open scoped Spec.Notations
namespace rind.portable.witness.xwingApi

private abbrev checks := MlKemApi.portable_dispatch .ML_KEM_768

theorem generate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% XWingApi.keygen := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, h3, hm, checks.2.1, checks.2.2.1, r, out, getrandom.fill_length hr, hr, trivial⟩

private abbrev input := (Array.repeat 32#usize 0#u8).to_slice

theorem fromSeed (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) : hypotheses_of% XWingApi.from_seed :=
  ⟨h, h3, hm, checks.2.1, checks.2.2.1, input, trivial⟩

theorem parse (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) : hypotheses_of% XWingApi.parse_encapsulation_key :=
  ⟨h, h3, hm, checks.2.2.1, (Array.repeat 1216#usize 0#u8).to_slice, trivial⟩

/-- The zero seed gives a key and its matching cached public key for both operations. -/
private theorem derived (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) :
    ∃ key seed, XWing.KeyAs XWingApi.DecapAs XWingApi.EkAs (rfcx25519 · 9) key seed := by
  have hh (hl : input.length = 32) :
      XWingApi.KeygenHalts (slice (xwing.expanded (MlKemCoding.toVec 32 input.val hl)) 0 32) := by
    have hz : MlKemCoding.toVec 32 input.val hl = Vector.replicate _ 0 := kem.zeros _ 32#usize _
    rw [hz]
    exact (XWingApi.keygenHalts_iff _).2 rind.witness.mlKem.expandedHalts
  obtain ⟨_, hr⟩ := WP.spec_exists ((XWingApi.from_seed h h3 hm checks.2.1 checks.2.2.1 input).1 hh)
  rw [ite_eq_left (show input.length = 32 by decide)] at hr
  obtain ⟨key, seed, _, _, hk⟩ := hr
  exact ⟨key, seed, hk⟩

theorem encapsulate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hf : getrandom.Returns 64#usize) :
    hypotheses_of% XWingApi.encapsulate := by
  obtain ⟨key, seed, hd⟩ := derived h h3 hm
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, h3, hm, checks.2.2.1, key.public, _, hd.cached, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem decapsulate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) : hypotheses_of% XWingApi.decapsulate := by
  obtain ⟨key, seed, hd⟩ := derived h h3 hm
  exact ⟨h, h3, hm, checks.2.1, key, seed, hd, ⟨Array.repeat 1120#usize 0#u8⟩, trivial⟩

theorem ciphertext : hypotheses_of% XWing.ciphertext_new :=
  ⟨(Array.repeat 1120#usize 0#u8).to_slice, trivial⟩

end rind.portable.witness.xwingApi
