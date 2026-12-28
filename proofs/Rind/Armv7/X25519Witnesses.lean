module
public import Rind.HypothesisWitness
public import Rind.BytesWitness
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

private abbrev x25519ZeroPoint : mid.x25519.PublicKey := Array.repeat 4#usize 0#u64
private abbrev x25519ZeroPk : high.agreement.PublicKey :=
  ⟨high.agreement.X25519, Array.repeat 133#usize 0#u8, 32#usize, .X25519 x25519ZeroPoint⟩

theorem x25519AgreePeer (h : Runs) (hc : ∃ o, NeonCheck o) : hypotheses_of% x25519_agree_peer := by
  obtain ⟨o, ho⟩ := hc
  let k : mid.x25519.PrivateKey :=
    Array.repeat 4#usize 0#u64
  exact ⟨o, h, ho, ⟨.X25519 k, x25519ZeroPk⟩, k, rfl, x25519ZeroPk,
    wordsNat x25519ZeroPoint.val, ⟨x25519ZeroPoint, rfl, rfl⟩, trivial⟩

theorem x25519PublicKeyNew (h : Runs) : hypotheses_of% x25519_public_key_new :=
  ⟨h, bytes 32#usize, trivial⟩

theorem x25519Agree (h : Runs) (hc : ∃ o, NeonCheck o) : hypotheses_of% x25519_agree := by
  obtain ⟨o, ho⟩ := hc
  let k : mid.x25519.PrivateKey := Array.repeat 4#usize 0#u64
  exact ⟨o, h, ho, ⟨.X25519 k, x25519ZeroPk⟩, k, rfl, bytes 32#usize, trivial⟩

-- COPY-BEGIN armv7
theorem x25519AgreeOther : hypotheses_of% x25519_agree_other := by
  let k : mid.x25519.PrivateKey := Array.repeat 4#usize 0#u64
  let other : high.agreement.PublicKey :=
    ⟨high.agreement.ECDH_P256, Array.repeat 133#usize 0#u8, 65#usize,
      .P256 ⟨⟨Array.repeat 8#usize 0#u64⟩⟩⟩
  exact ⟨⟨.X25519 k, x25519ZeroPk⟩, k, rfl, other, (fun _ h => by cases h), trivial⟩
-- COPY-END armv7

theorem x25519Public : hypotheses_of% x25519_public_key := by
  let s := Array.repeat 4#usize 0#u64
  let d := wordsNat s.val
  have : NeZero hol.p_25519 := ⟨by decide⟩
  have hd : rfcx25519 d 9 < 2 ^ 256 :=
    (ZMod.val_lt (n := hol.p_25519) _).trans (by norm_num [hol.p_25519])
  obtain ⟨b, hb⟩ := exists_bytes hd
  have hbl : b.val.length = 32 := b.property
  obtain ⟨w, hw⟩ := WP.spec_exists (le_to_u64x4_spec b)
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.X25519, Array.from (b.val ++ List.replicate 101 0#u8) (by simp [hbl]), 32#usize, .X25519 w⟩
  let k : mid.x25519.PrivateKey := s
  refine ⟨none, ⟨.X25519 k, pk⟩, d, ⟨k, rfl, rfl, ⟨w, rfl, hw.trans hb⟩, ?_⟩, trivial⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  have hv : out.val = b.val := by
    simpa [pk, Array.from_val, List.slice, List.take_append_of_le_length, hbl] using hout
  exact ⟨by simp [Slice.length, hv], (congrArg leNat hv).trans hb⟩

end rind.armv7.witness
