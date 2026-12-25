module
public import Rind.HypothesisWitness
-- BEGIN x86_64
public import Rind.X86_64.XWingApi
-- END x86_64
/- BEGIN aarch64
public import Rind.Aarch64.XWingDispatch
END aarch64 -/
public import Rind.X86_64.MlKemApiWitnesses
public import Rind.X86_64.PanicFree
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM
open scoped Spec.Notations
namespace rind.x86_64.witness
open rind.x86_64.mlkem rind.x86_64.curve25519 rind.x86_64.xwing
open XWing

/-! X-Wing's composition theorems take ML-KEM-768's operations as contracts.
Each witness discharges them with the proofs `XWingApi` does, over the
translated ML-KEM-768 and one key: the one the zero seed expands to, all nine
of whose `SampleNTT` calls finish. -/

namespace xwingApi

-- BEGIN x86_64
abbrev KeyProbe := ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = ok o
abbrev EncapsProbe := ∃ o, low.x86_64.mlkem768_vg.Encaps.check = ok o

theorem checks (hk : KeyProbe) : MlKemApi.VgKeyPairChecks .ML_KEM_768 := fun _ => hk

theorem encapsChecks (he : EncapsProbe) : MlKemKem.VgEncapsChecks .ML_KEM_768 := fun _ => he
-- END x86_64

/- BEGIN aarch64
theorem vgKeyChecks : hypotheses_of% XWingApi.vgKeyPairChecks := trivial

theorem vgChecks (h : RunsSha3) (hvg : RunsMlKemVg 3) : hypotheses_of% XWingApi.vgEncapsChecks := ⟨h, hvg, trivial⟩
END aarch64 -/

abbrev zero := Array.repeat 32#usize 0#u8
private abbrev input := zero.to_slice
abbrev bytes : Std.Array U8 1216#usize := Array.repeat 1216#usize 0#u8

theorem seedHalts : XWingApi.KeygenHalts (slice (xwing.expanded (arr zero)) 0 32) := by
  rw [show arr zero = Vector.replicate _ 0 from kem.zeros _ 32#usize _]
  exact (XWingApi.keygenHalts_iff _).2 rind.witness.mlKem.expandedHalts

theorem derived {o} (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : CurveIfma o)
    (hkc : MlKemApi.VgKeyPairChecks .ML_KEM_768) (hvg : MlKemKem.VgEncapsChecks .ML_KEM_768) :
    ∃ key seed, KeyAs XWingApi.DecapAs XWingApi.EkAs (cpuX25519Base o) key seed := by
  obtain ⟨_, hr⟩ := WP.spec_exists ((XWingApi.from_seed h h3 hm hkc hvg hc input).1 fun _ => seedHalts)
  rw [ite_eq_left (show input.length = 32 by decide)] at hr
  obtain ⟨key, seed, _, _, hk⟩ := hr
  exact ⟨key, seed, hk⟩

theorem generate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : ∃ o, CurveIfma o)
    -- BEGIN x86_64
    (hk : KeyProbe) (he : EncapsProbe)
    -- END x86_64
    /- BEGIN aarch64
    (hvg : RunsMlKemVg 3)
    END aarch64 -/
    (hf : getrandom.Returns 32#usize) : hypotheses_of% XWingApi.keygen := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, h3, hm,
    -- BEGIN x86_64
    checks hk, encapsChecks he,
    -- END x86_64
    /- BEGIN aarch64
    XWingApi.vgKeyPairChecks, XWingApi.vgEncapsChecks h3 hvg,
    END aarch64 -/
    ho, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem fromSeed (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : ∃ o, CurveIfma o)
    -- BEGIN x86_64
    (hk : KeyProbe) (he : EncapsProbe)
    -- END x86_64
    /- BEGIN aarch64
    (hvg : RunsMlKemVg 3)
    END aarch64 -/
    : hypotheses_of% XWingApi.from_seed := by
  obtain ⟨o, ho⟩ := hc
  exact ⟨o, h, h3, hm,
    -- BEGIN x86_64
    checks hk, encapsChecks he,
    -- END x86_64
    /- BEGIN aarch64
    XWingApi.vgKeyPairChecks, XWingApi.vgEncapsChecks h3 hvg,
    END aarch64 -/
    ho, input, trivial⟩

theorem parse (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt)
    -- BEGIN x86_64
    (he : EncapsProbe)
    -- END x86_64
    /- BEGIN aarch64
    (hvg : RunsMlKemVg 3)
    END aarch64 -/
    : hypotheses_of% XWingApi.parse_encapsulation_key :=
  ⟨h, h3, hm,
    -- BEGIN x86_64
    encapsChecks he,
    -- END x86_64
    /- BEGIN aarch64
    XWingApi.vgEncapsChecks h3 hvg,
    END aarch64 -/
    bytes.to_slice, trivial⟩

theorem encapsulate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : NoCurveIfma)
    -- BEGIN x86_64
    (ha : NoAvxIfma) (hk : KeyProbe) (he : EncapsProbe)
    -- END x86_64
    /- BEGIN aarch64
    (hvg : RunsMlKemVg 3)
    END aarch64 -/
    (hf : getrandom.Returns 64#usize) : hypotheses_of% XWingApi.encapsulate := by
  -- BEGIN x86_64
  have hl : CurveIfmaLadder none := ⟨hc, fun _ => ⟨none, ha⟩⟩
  have hkc := checks hk
  have hvg := encapsChecks he
  -- END x86_64
  /- BEGIN aarch64
  have hl : CurveIfmaLadder none := hc
  have hkc := XWingApi.vgKeyPairChecks
  have hvg := XWingApi.vgEncapsChecks h3 hvg
  END aarch64 -/
  obtain ⟨key, seed, hd⟩ := derived h h3 hm hc hkc hvg
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨none, h, h3, hm, hl, hvg, key.public, _, hd.cached, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem decapsulate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : NoCurveIfma)
    -- BEGIN x86_64
    (ha : NoAvxIfma) (hk : KeyProbe) (he : EncapsProbe)
    -- END x86_64
    /- BEGIN aarch64
    (hvg : RunsMlKemVg 3)
    END aarch64 -/
    : hypotheses_of% XWingApi.decapsulate := by
  -- BEGIN x86_64
  have hl : CurveIfmaLadder none := ⟨hc, fun _ => ⟨none, ha⟩⟩
  have hkc := checks hk
  have hvg := encapsChecks he
  -- END x86_64
  /- BEGIN aarch64
  have hl : CurveIfmaLadder none := hc
  have hkc := XWingApi.vgKeyPairChecks
  have hvg := XWingApi.vgEncapsChecks h3 hvg
  END aarch64 -/
  obtain ⟨key, seed, hd⟩ := derived h h3 hm hc hkc hvg
  exact ⟨none, h, h3, hm, hkc, hl, key, seed, hd, ⟨Array.repeat 1120#usize 0#u8⟩, trivial⟩

end xwingApi

open xwingApi (zero bytes)

theorem xwingGenerate (h : Runs) (h3 : RunsSha3) (hc : ∃ o, CurveIfma o) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% xwing_generate := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, h3, ho, XWingApi.DecapAs, r, out, hr, trivial⟩

theorem xwingFromSeed (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : ∃ o, CurveIfma o)
    -- BEGIN x86_64
    (hk : xwingApi.KeyProbe)
    -- END x86_64
    : hypotheses_of% xwing_from_seed := by
  obtain ⟨o, ho⟩ := hc
  -- BEGIN x86_64
  have hkc := xwingApi.checks hk
  -- END x86_64
  /- BEGIN aarch64
  have hkc := XWingApi.vgKeyPairChecks
  END aarch64 -/
  exact ⟨o, h, h3, ho, XWingApi.DecapAs, zero,
    XWingApi.expanded_keygen_holds h3 hm hkc _ xwingApi.seedHalts, trivial⟩

theorem xwingCombiner (h : RunsSha3) : hypotheses_of% combiner_spec := ⟨h, zero, zero, zero, zero, trivial⟩

private theorem zeroSlice {n : ℕ} (v : 𝔹 n) (hv : v = Vector.replicate n 0) (off len : ℕ) (h : off + len ≤ n) :
    slice v off len h = Vector.replicate len 0 := by
  rw [hv, rind.witness.mlKem.sliceZeros]

private theorem takeZeros (m n : ℕ) (h : m ≤ n) :
    bv ((List.replicate n 0#u8).take m) = (Vector.replicate m (0 : Byte)).toList := by
  simp [bv, List.take_replicate, Nat.min_eq_left h]

private theorem keyBytes : EncapsAs (fun ek E => arr (n := 1184#usize) ek.bytes = E)
    ⟨bytes, zero, ⟨Array.repeat 1184#usize 0#u8, zero, false, none⟩⟩ (arr bytes) := by
  have hb : arr bytes = Vector.replicate _ 0 := kem.zeros _ 1216#usize _
  exact ⟨rfl, (kem.zeros 32 32#usize _).trans (zeroSlice _ hb _ _ _).symm,
    (kem.zeros 1184 1184#usize _).trans (zeroSlice _ hb _ _ _).symm⟩

theorem xwingKeyBytes : hypotheses_of% xwing_encapsulation_key_bytes := ⟨_, _, _, keyBytes, trivial⟩

theorem xwingCiphertext : hypotheses_of% XWing.ciphertext_new :=
  ⟨(Array.repeat 1120#usize 0#u8).to_slice, trivial⟩

theorem xwingParseKey (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt)
    -- BEGIN x86_64
    (he : xwingApi.EncapsProbe)
    -- END x86_64
    /- BEGIN aarch64
    (hvg : RunsMlKemVg 3)
    END aarch64 -/
    : hypotheses_of% xwing_parse_encapsulation_key := by
  -- BEGIN x86_64
  have hvg := xwingApi.encapsChecks he
  -- END x86_64
  /- BEGIN aarch64
  have hvg := XWingApi.vgEncapsChecks h3 hvg
  END aarch64 -/
  refine ⟨h, MlKemKem.EkHas .ML_KEM_768, bytes.to_slice, fun _ b hb =>
    XWingApi.from_bytes_holds h h3 hm hvg b fun _ _ i hi j hj => ?_, trivial⟩
  have hz : arr b = Vector.replicate _ 0 := by
    apply vec_eq
    rw [arr_toList, hb, Std.Array.val_to_slice, Std.Array.repeat_val]
    exact takeZeros 1184 1216 (by decide)
  rw [zeroSlice (arr b) hz]
  exact rind.witness.mlKem.zeroHalts i hi j hj

theorem xwingEncapsulateOf {o} (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : CurveIfma o)
    (hl : CurveIfmaLadder o) (hkc : MlKemApi.VgKeyPairChecks .ML_KEM_768)
    (hvg : MlKemKem.VgEncapsChecks .ML_KEM_768) (hf : getrandom.Returns 64#usize) :
    hypotheses_of% xwing_encapsulate := by
  obtain ⟨key, _, hd⟩ := xwingApi.derived h h3 hm hc hkc hvg
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, h3, hc, hl, XWingApi.CanEncap, key.public.key, _,
    ⟨hd.cached.1, hd.cached.2.1, hd.cached.2.2.1, fun _ => hd.cached.2.2.2⟩, r, out, hr,
    fun m _ => XWingApi.encaps_holds h3 hm hvg _ m, trivial⟩

theorem xwingPublicKey (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : ∃ o, CurveIfma o)
    -- BEGIN x86_64
    (hk : xwingApi.KeyProbe) (he : xwingApi.EncapsProbe)
    -- END x86_64
    /- BEGIN aarch64
    (hvg : RunsMlKemVg 3)
    END aarch64 -/
    : hypotheses_of% xwing_public_key := by
  obtain ⟨o, ho⟩ := hc
  -- BEGIN x86_64
  have hkc := xwingApi.checks hk
  have hvg := xwingApi.encapsChecks he
  -- END x86_64
  /- BEGIN aarch64
  have hkc := XWingApi.vgKeyPairChecks
  have hvg := XWingApi.vgEncapsChecks h3 hvg
  END aarch64 -/
  obtain ⟨key, seed, hd⟩ := xwingApi.derived h h3 hm ho hkc hvg
  exact ⟨h, _, _, _, XWingApi.public_holds h hvg, key.key, arr seed, hd.expanded, trivial⟩

theorem xwingDecapsulate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : NoCurveIfma)
    -- BEGIN x86_64
    (ha : NoAvxIfma) (hk : xwingApi.KeyProbe) (he : xwingApi.EncapsProbe)
    -- END x86_64
    /- BEGIN aarch64
    (hvg : RunsMlKemVg 3)
    END aarch64 -/
    : hypotheses_of% xwing_decapsulate := by
  obtain ⟨o, _, _, _, hkc, hl, key, seed, hd, c, _⟩ := xwingApi.decapsulate h h3 hm hc
    -- BEGIN x86_64
    ha hk he
    -- END x86_64
    /- BEGIN aarch64
    hvg
    END aarch64 -/
  exact ⟨o, h, h3, hl, _, _, XWingApi.ciphertext_holds, XWingApi.decaps_holds h h3 hm hkc, key.key, arr seed,
    hd.expanded, key.public.key, c, trivial⟩

theorem mlkemDecapPanicFree (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) :
    hypotheses_of% mlkem_decapsulate_panic_free := by
  -- BEGIN x86_64
  obtain ⟨_, hs, _, _, ps, sk, hkc, d, hk, c, _⟩ := kem.decapsulate h h3 hm
  exact ⟨h, hs, h3, hm, ps, sk, d, hk, hkc, c, trivial⟩
  -- END x86_64
  /- BEGIN aarch64
  obtain ⟨_, hs, _, _, ps, sk, hkc, d, hk, c, _⟩ := kem.decapsulate h h3 hm
  exact ⟨h, hs, h3, hm, ps, sk, d, hk, hkc, c, trivial⟩
  END aarch64 -/

end rind.x86_64.witness
