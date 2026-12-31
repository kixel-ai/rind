module
public import Rind.HypothesisWitness
public import Rind.X86_64.AgreementKeyWitnesses
public import Rind.X86_64.AgreementPublicKey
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

theorem p256Agree (h : Runs) : hypotheses_of% p256_agree :=
  ⟨h, ⟨p256k, pk256⟩, by decide, pk256, p256G, pk256Peer, trivial⟩

theorem p384Agree (h : Runs) : hypotheses_of% p384_agree :=
  ⟨h, ⟨p384k, pk384⟩, pk384, p384G, pk384Peer, trivial⟩

theorem p521Agree (h : Runs) : hypotheses_of% p521_agree :=
  ⟨h, ⟨p521k, pk521⟩, pk521, p521G, pk521Peer, trivial⟩

theorem p256PublicKeyNew (h : Runs) (hh : Held) : hypotheses_of% p256_public_key_new :=
  ⟨h, hh, peer, trivial⟩

theorem p384PublicKeyNew (h : Runs) : hypotheses_of% p384_public_key_new :=
  ⟨h, peer, trivial⟩

theorem p521PublicKeyNew (h : Runs) : hypotheses_of% p521_public_key_new :=
  ⟨h, peer, trivial⟩

theorem p256NewAgree (h : Runs) (hh : Held) : hypotheses_of% p256_new_agree :=
  ⟨h, hh, ⟨p256k, pk256⟩, by decide, peer, trivial⟩

theorem p384NewAgree (h : Runs) : hypotheses_of% p384_new_agree :=
  ⟨h, ⟨p384k, pk384⟩, peer, trivial⟩

theorem p521NewAgree (h : Runs) : hypotheses_of% p521_new_agree :=
  ⟨h, ⟨p521k, pk521⟩, peer, trivial⟩

theorem p521Secret : hypotheses_of% p521_shared_secret :=
  ⟨Array.repeat 66#usize 0#u8, trivial⟩

private abbrev x25519k : mid.x25519.PrivateKey := Array.repeat 4#usize 0#u64
private abbrev x25519Zero : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8

theorem x25519PublicKeyNew (h : Runs) : hypotheses_of% x25519_public_key_new :=
  ⟨h, peer, trivial⟩

-- COPY-BEGIN x86_64
theorem x25519Agree (h : Runs) (hc : NoCurveIfma) (ha : NoAvxIfma) : hypotheses_of% x25519_agree :=
  ⟨none, h, ⟨hc, fun _ => ⟨none, ha⟩⟩, ⟨x25519k, x25519Zero⟩, x25519Zero, trivial⟩

theorem x25519NewAgree (h : Runs) (hc : NoCurveIfma) (ha : NoAvxIfma) : hypotheses_of% x25519_new_agree :=
  ⟨none, h, ⟨hc, fun _ => ⟨none, ha⟩⟩, ⟨x25519k, x25519Zero⟩, peer, trivial⟩

theorem x25519GenerateS2n (h : Runs) (hc : NoCurveIfma) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% x25519_generate_s2n := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hc, r, out, hr, trivial⟩

theorem x25519FromScalarS2n (h : Runs) (hc : NoCurveIfma) : hypotheses_of% x25519_from_scalar_s2n :=
  ⟨h, hc, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem x25519AgreeS2n (h : Runs) (hc : NoCurveIfma) (ha : NoAvxIfma) : hypotheses_of% x25519_agree_s2n :=
  ⟨h, hc, ha, ⟨x25519k, x25519Zero⟩, x25519Zero, trivial⟩

theorem x25519PublicS2n : hypotheses_of% x25519_public_key_s2n := by
  let d := wordsNat x25519k.val
  let enc := VG.Spec.X25519.x25519 (VG.Spec.Ed25519.encodeLE 32 d) (VG.Spec.Ed25519.encodeLE 32 9)
  let b := enc.map (fun x => (⟨x⟩ : U8))
  have hb : b.length = 32 := by simp [b, enc, VG.Spec.X25519.x25519, VG.Spec.X25519.encodeUCoordinate]
  refine ⟨⟨x25519k, Array.from b hb⟩, d, ⟨rfl, ?_⟩, trivial⟩
  rw [Array.from_val, ← decodeLE_bvs]
  simp [b, spec.bvs, cpuX25519Base, ← vgX25519_eq_rfcx25519, vgX25519, enc, List.map_map, Function.comp_def]

theorem x25519Public (hc : ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok (some t)) :
    hypotheses_of% x25519_public_key := by
  obtain ⟨t, -⟩ := hc
  obtain ⟨key, d, hkey, -⟩ := x25519PublicS2n
  exact ⟨some t, key, d, hkey, trivial⟩
-- COPY-END x86_64

/- COPY-BEGIN aarch64
theorem x25519Agree (h : Runs) (hc : NoCurveIfma) : hypotheses_of% x25519_agree :=
  ⟨none, h, hc, ⟨x25519k, x25519Zero⟩, x25519Zero, trivial⟩

theorem x25519NewAgree (h : Runs) (hc : NoCurveIfma) : hypotheses_of% x25519_new_agree :=
  ⟨none, h, hc, ⟨x25519k, x25519Zero⟩, peer, trivial⟩

theorem x25519Public : hypotheses_of% x25519_public_key := by
  obtain ⟨w, hw⟩ := WP.spec_exists (curve25519_x25519base_spec x25519k x25519k)
  obtain ⟨b, hb⟩ := WP.spec_exists (u64x4_to_le_spec w)
  exact ⟨none, ⟨x25519k, b⟩, wordsNat x25519k.val, ⟨rfl, by rw [hb, hw]; rfl⟩, trivial⟩
COPY-END aarch64 -/

end rind.x86_64.witness
