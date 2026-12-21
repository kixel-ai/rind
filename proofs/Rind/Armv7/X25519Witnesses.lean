module
public import Rind.HypothesisWitness
public import Rind.Armv7.X25519Agreement
@[expose] public section
open rind.armv7.curve25519 rind.armv7.curves

open Aeneas Aeneas.Std Result rind.spec
namespace rind.armv7.witness

theorem x25519Generate (h : Runs) (hc : ∃ o, NeonCheck o) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% x25519_generate := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, ho, r, out, hr, trivial⟩

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice

theorem x25519FromScalar (h : Runs) (hc : ∃ o, NeonCheck o) :
    hypotheses_of% x25519_from_scalar := by
  obtain ⟨o, ho⟩ := hc
  exact ⟨o, h, ho, bytes 32#usize, trivial⟩

theorem x25519Agree (h : Runs) (hc : ∃ o, NeonCheck o) : hypotheses_of% x25519_agree := by
  obtain ⟨o, ho⟩ := hc
  let k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey :=
    ⟨Array.repeat 4#usize 0#u64, ()⟩
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.X25519, Array.repeat 133#usize 0#u8, 32#usize, .X25519 (Array.repeat 4#usize 0#u64)⟩
  exact ⟨o, h, ho, ⟨.X25519 k, pk⟩, k, rfl, pk, trivial⟩

theorem x25519ParseAgree (h : Runs) (hc : ∃ o, NeonCheck o) : hypotheses_of% x25519_parse_agree := by
  obtain ⟨o, h, hi, k, x, hk, _, _⟩ := x25519Agree h hc
  exact ⟨o, h, hi, k, x, hk, .X25519, bytes 32#usize, trivial⟩

theorem x25519Public : hypotheses_of% x25519_public_key := by
  let s := Array.repeat 4#usize 0#u64
  let d := wordsNat s.val
  let enc := curve25519.X25519 (curve25519.encodeLittleEndian 32 d)
    (curve25519.encodeLittleEndian 32 9)
  let b := enc.toList.map (fun x => (⟨x.toBitVec⟩ : U8))
  have hb : b.length = 32 := by simp [b]
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.X25519, Array.from (b ++ List.replicate 101 0#u8) (by simp [hb]), 32#usize, .X25519 (Array.repeat 4#usize 0#u64)⟩
  let k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey := ⟨s, ()⟩
  refine ⟨none, ⟨.X25519 k, pk⟩, d, ⟨k, rfl, rfl, ?_⟩, trivial⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  have hv : out.val = b := by
    simpa [pk, Array.from_val, List.slice, List.take_append_of_le_length, hb] using hout
  refine ⟨by simpa [Slice.length, hv] using hb, ?_⟩
  rw [hv]
  simp [b, cpuX25519Base, ← dalekX25519_eq_rfcx25519, dalekX25519, enc, leNat, curve25519.decodeLittleEndian,
    List.map_map, Function.comp_def]
  rfl

end rind.armv7.witness
