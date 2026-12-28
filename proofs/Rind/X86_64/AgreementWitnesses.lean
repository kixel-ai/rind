module
public import Rind.HypothesisWitness
public import Rind.X86_64.AgreementKeyWitnesses
public import Rind.X86_64.AgreementPublicKey
public import Rind.X86_64.P521Agreement
public import Rind.X86_64.Ed25519
public import Rind.X86_64.X25519Agreement
-- COPY-BEGIN x86_64
public import Rind.X86_64.X25519S2n
-- COPY-END x86_64
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.vale
namespace rind.x86_64.witness
open rind.x86_64.nist rind.x86_64.curves rind.x86_64.curve25519

private abbrev peer := (Array.repeat 0#usize 0#u8).to_slice

open agreementKeys

theorem p256Agree (h : Runs) (hc : RunsP256) : hypotheses_of% p256_agree :=
  ⟨h, hc, ⟨.P256 p256k, pk256⟩, p256k, rfl, by decide, pk256, p256G, pk256Peer, trivial⟩

theorem p256AgreeOther : hypotheses_of% p256_agree_other :=
  ⟨⟨.P256 p256k, pk256⟩, p256k, rfl, pk384, (fun _ h => by cases h), trivial⟩

theorem p256NewAgree (h : Runs) (hc : RunsP256) (hh : Held) : hypotheses_of% p256_new_agree :=
  ⟨h, hc, hh, ⟨.P256 p256k, pk256⟩, p256k, rfl, by decide, peer, trivial⟩

theorem p384Agree (h : Runs) : hypotheses_of% p384_agree :=
  ⟨h, ⟨.P384 p384k, pk384⟩, p384k, rfl, pk384, p384G, pk384Peer, trivial⟩

theorem p384AgreeOther : hypotheses_of% p384_agree_other :=
  ⟨⟨.P384 p384k, pk384⟩, p384k, rfl, pk256, (fun _ h => by cases h), trivial⟩

theorem p384NewAgree (h : Runs) : hypotheses_of% p384_new_agree :=
  ⟨h, ⟨.P384 p384k, pk384⟩, p384k, rfl, peer, trivial⟩

theorem p521Agree (h : Runs) : hypotheses_of% p521_agree :=
  ⟨h, ⟨.P521 p521k, pk521⟩, p521k, rfl, pk521, p521G, pk521Peer, trivial⟩

theorem p521AgreeOther : hypotheses_of% p521_agree_other :=
  ⟨⟨.P521 p521k, pk521⟩, p521k, rfl, pk256, (fun _ h => by cases h), trivial⟩

theorem p521NewAgree (h : Runs) : hypotheses_of% p521_new_agree :=
  ⟨h, ⟨.P521 p521k, pk521⟩, p521k, rfl, peer, trivial⟩

theorem p521Secret : hypotheses_of% p521_shared_secret :=
  ⟨Array.repeat 66#usize 0#u8, trivial⟩

private abbrev x25519ZeroPoint : mid.x25519.PublicKey := Array.repeat 4#usize 0#u64
private abbrev x25519ZeroPk : high.agreement.PublicKey :=
  ⟨high.agreement.X25519, Array.repeat 133#usize 0#u8, 32#usize, .X25519 x25519ZeroPoint⟩
private theorem x25519ZeroPeer : x25519Peer x25519ZeroPk (wordsNat x25519ZeroPoint.val) :=
  ⟨x25519ZeroPoint, rfl, rfl⟩

-- COPY-BEGIN x86_64
private abbrev scalar := Array.repeat 4#usize 0#u64
private abbrev privateKey : mid.x25519.PrivateKey :=
  scalar

theorem x25519AgreePeer (h : Runs) (hc : NoCurveIfma) (ha : NoAvxIfma) : hypotheses_of% x25519_agree_peer :=
  ⟨none, h, ⟨hc, fun _ => ⟨none, ha⟩⟩, ⟨.X25519 privateKey, x25519ZeroPk⟩, privateKey, rfl,
    x25519ZeroPk, wordsNat x25519ZeroPoint.val, x25519ZeroPeer, trivial⟩

theorem x25519AgreeOther : hypotheses_of% x25519_agree_other :=
  ⟨⟨.X25519 privateKey, x25519ZeroPk⟩, privateKey, rfl, pk256, (fun _ h => by cases h), trivial⟩

theorem x25519PublicKeyNew (h : Runs) : hypotheses_of% x25519_public_key_new :=
  ⟨h, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem x25519Agree (h : Runs) (hc : NoCurveIfma) (ha : NoAvxIfma) : hypotheses_of% x25519_agree :=
  ⟨none, h, ⟨hc, fun _ => ⟨none, ha⟩⟩, ⟨.X25519 privateKey, x25519ZeroPk⟩, privateKey, rfl,
    (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem x25519GenerateS2n (h : Runs) (hc : NoCurveIfma) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% x25519_generate_s2n := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hc, r, out, hr, trivial⟩

theorem x25519FromScalarS2n (h : Runs) (hc : NoCurveIfma) : hypotheses_of% x25519_from_scalar_s2n :=
  ⟨h, hc, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem x25519AgreePeerS2n (h : Runs) (hc : NoCurveIfma) (ha : NoAvxIfma) : hypotheses_of% x25519_agree_peer_s2n :=
  ⟨h, hc, ha, ⟨.X25519 privateKey, x25519ZeroPk⟩, privateKey, rfl,
    x25519ZeroPk, wordsNat x25519ZeroPoint.val, x25519ZeroPeer, trivial⟩

theorem x25519AgreeS2n (h : Runs) (hc : NoCurveIfma) (ha : NoAvxIfma) : hypotheses_of% x25519_agree_s2n :=
  ⟨h, hc, ha, ⟨.X25519 privateKey, x25519ZeroPk⟩, privateKey, rfl,
    (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem x25519PublicS2n : hypotheses_of% x25519_public_key_s2n := by
  let d := wordsNat scalar.val
  let enc := VG.Spec.X25519.x25519 (VG.Spec.Ed25519.encodeLE 32 d) (VG.Spec.Ed25519.encodeLE 32 9)
  let b := enc.map (fun x => (⟨x⟩ : U8))
  have hb : b.length = 32 := by simp [b, enc, VG.Spec.X25519.x25519, VG.Spec.X25519.encodeUCoordinate]
  obtain ⟨w, hw⟩ := WP.spec_exists (le_to_u64x4_spec (Array.from b hb))
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.X25519, Array.from (b ++ List.replicate 101 0#u8) (by simp [hb]), 32#usize, .X25519 w⟩
  have hval : leNat b = cpuX25519Base none d := by
    rw [← decodeLE_bvs]
    simp [b, spec.bvs, cpuX25519Base, ← vgX25519_eq_rfcx25519, vgX25519, enc, List.map_map, Function.comp_def]
  refine ⟨⟨.X25519 privateKey, pk⟩, d, ⟨privateKey, rfl, rfl, ⟨w, rfl, by simpa [Array.from_val, hval] using hw⟩, ?_⟩, trivial⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  have hv : out.val = b := by
    simpa [pk, Array.from_val, List.slice, List.take_append_of_le_length, hb] using hout
  exact ⟨by simpa [Slice.length, hv] using hb, by rw [hv]; exact hval⟩

theorem x25519Public (hc : ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok (some t)) :
    hypotheses_of% x25519_public_key := by
  obtain ⟨t, -⟩ := hc
  obtain ⟨key, d, hkey, -⟩ := x25519PublicS2n
  exact ⟨some t, key, d, hkey, trivial⟩
-- COPY-END x86_64

/- COPY-BEGIN aarch64
theorem x25519AgreePeer (h : Runs) (hc : NoCurveIfma) : hypotheses_of% x25519_agree_peer := by
  let k : mid.x25519.PrivateKey :=
    Array.repeat 4#usize 0#u64
  exact ⟨none, h, hc, ⟨.X25519 k, x25519ZeroPk⟩, k, rfl,
    x25519ZeroPk, wordsNat x25519ZeroPoint.val, x25519ZeroPeer, trivial⟩

theorem x25519AgreeOther : hypotheses_of% x25519_agree_other := by
  let k : mid.x25519.PrivateKey := Array.repeat 4#usize 0#u64
  exact ⟨⟨.X25519 k, x25519ZeroPk⟩, k, rfl, pk256, (fun _ h => by cases h), trivial⟩

theorem x25519PublicKeyNew (h : Runs) : hypotheses_of% x25519_public_key_new :=
  ⟨h, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem x25519Agree (h : Runs) (hc : NoCurveIfma) : hypotheses_of% x25519_agree := by
  let k : mid.x25519.PrivateKey := Array.repeat 4#usize 0#u64
  exact ⟨none, h, hc, ⟨.X25519 k, x25519ZeroPk⟩, k, rfl, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem x25519Public : hypotheses_of% x25519_public_key := by
  let scalar := Array.repeat 4#usize 0#u64
  let k : mid.x25519.PrivateKey := scalar
  let d := wordsNat scalar.val
  obtain ⟨w, hw⟩ := WP.spec_exists (curve25519_x25519base_spec scalar scalar)
  obtain ⟨b, hb⟩ := WP.spec_exists (u64x4_to_le_spec w)
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.X25519, Array.from (b.val ++ List.replicate 101 0#u8) (by simp), 32#usize, .X25519 w⟩
  refine ⟨none, ⟨.X25519 k, pk⟩, d, ⟨k, rfl, rfl, ⟨w, rfl, hw⟩, ?_⟩, trivial⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  have hv : out.val = b.val := by
    simpa [pk, Array.from_val, List.slice, List.take_append_of_le_length] using hout
  exact ⟨by simp [Slice.length, hv], by rw [hv, hb, hw]; rfl⟩
COPY-END aarch64 -/

end rind.x86_64.witness
