module
public import Rind.HypothesisWitness
-- COPY-BEGIN x86_64
public import Rind.X86_64.XWingApi
-- COPY-END x86_64
/- COPY-BEGIN aarch64
public import Rind.Aarch64.XWingDispatch
COPY-END aarch64 -/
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

-- COPY-BEGIN x86_64
abbrev KeyProbe := ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = ok o
abbrev EncapsProbe := (∃ o, low.x86_64.mlkem768_vg.Encaps.check = ok o) ∧ KeyProbe

theorem checks (hk : KeyProbe) : MlKemApi.VgKeyPairChecks .ML_KEM_768 := fun _ => hk

theorem encapsChecks (he : EncapsProbe) : MlKemKem.VgEncapsChecks .ML_KEM_768 := fun _ => he
-- COPY-END x86_64

abbrev zero := Array.repeat 32#usize 0#u8
private abbrev input := zero.to_slice
abbrev bytes : Std.Array U8 1216#usize := Array.repeat 1216#usize 0#u8

theorem seedHalts : XWingApi.KeygenHalts (slice (xwing.expanded (arr zero)) 0 32) := by
  rw [show arr zero = Vector.replicate _ 0 from kem.zeros _ 32#usize _]
  exact (XWingApi.keygenHalts_iff _).2 rind.witness.mlKem.expandedHalts

theorem derived {o} (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : CurveIfma o)
    (hvgKey : MlKemApi.VgKeyPairChecks .ML_KEM_768) (hvgProbe : MlKemKem.VgEncapsChecks .ML_KEM_768) :
    ∃ key seed, KeyAs XWingApi.DecapAs XWingApi.EkAs (cpuX25519Base o) key seed := by
  obtain ⟨_, hr⟩ := WP.spec_exists ((XWingApi.from_seed h h3 hm hvgKey hvgProbe hc input).1 fun _ => seedHalts)
  rw [ite_eq_left (show input.length = 32 by decide)] at hr
  obtain ⟨key, seed, _, _, hk⟩ := hr
  exact ⟨key, seed, hk⟩

theorem generate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : ∃ o, CurveIfma o)
    -- COPY-BEGIN x86_64
    (hk : KeyProbe) (he : EncapsProbe)
    -- COPY-END x86_64
    (hf : getrandom.Returns 32#usize) : hypotheses_of% XWingApi.keygen := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, h3, hm,
    -- COPY-BEGIN x86_64
    checks hk, encapsChecks he,
    -- COPY-END x86_64
    ho, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem fromSeed (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : ∃ o, CurveIfma o)
    -- COPY-BEGIN x86_64
    (hk : KeyProbe) (he : EncapsProbe)
    -- COPY-END x86_64
    : hypotheses_of% XWingApi.from_seed := by
  obtain ⟨o, ho⟩ := hc
  exact ⟨o, h, h3, hm,
    -- COPY-BEGIN x86_64
    checks hk, encapsChecks he,
    -- COPY-END x86_64
    ho, input, trivial⟩

theorem parse (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt)
    -- COPY-BEGIN x86_64
    (he : EncapsProbe)
    -- COPY-END x86_64
    : hypotheses_of% XWingApi.parse_encapsulation_key :=
  ⟨h, h3, hm,
    -- COPY-BEGIN x86_64
    encapsChecks he,
    -- COPY-END x86_64
    bytes.to_slice, trivial⟩

theorem encapsulate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : NoCurveIfma)
    -- COPY-BEGIN x86_64
    (ha : NoAvxIfma) (hk : KeyProbe) (he : EncapsProbe)
    -- COPY-END x86_64
    (hf : getrandom.Returns 64#usize) : hypotheses_of% XWingApi.encapsulate := by
  -- COPY-BEGIN x86_64
  have hl : CurveIfmaLadder none := ⟨hc, fun _ => ⟨none, ha⟩⟩
  have hvgKey := checks hk
  have hvgProbe := encapsChecks he
  -- COPY-END x86_64
  /- COPY-BEGIN aarch64
  have hl : CurveIfmaLadder none := hc
  COPY-END aarch64 -/
  obtain ⟨key, seed, hd⟩ := derived h h3 hm hc hvgKey hvgProbe
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨none, h, h3, hm, hl, hvgProbe, key.public, _, hd.cached, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem decapsulate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : NoCurveIfma)
    -- COPY-BEGIN x86_64
    (ha : NoAvxIfma) (hk : KeyProbe) (he : EncapsProbe)
    -- COPY-END x86_64
    : hypotheses_of% XWingApi.decapsulate := by
  -- COPY-BEGIN x86_64
  have hl : CurveIfmaLadder none := ⟨hc, fun _ => ⟨none, ha⟩⟩
  have hvgKey := checks hk
  have hvgProbe := encapsChecks he
  -- COPY-END x86_64
  /- COPY-BEGIN aarch64
  have hl : CurveIfmaLadder none := hc
  COPY-END aarch64 -/
  obtain ⟨key, seed, hd⟩ := derived h h3 hm hc hvgKey hvgProbe
  exact ⟨none, h, h3, hm, hvgKey, hl, key, seed, hd, ⟨Array.repeat 1120#usize 0#u8⟩, trivial⟩

end xwingApi

open xwingApi (zero bytes)

theorem xwingGenerate (h : Runs) (h3 : RunsSha3) (hc : ∃ o, CurveIfma o) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% xwing_generate := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, h3, ho, XWingApi.DecapAs, r, out, hr, trivial⟩

theorem xwingFromSeed (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : ∃ o, CurveIfma o)
    -- COPY-BEGIN x86_64
    (hk : xwingApi.KeyProbe)
    -- COPY-END x86_64
    : hypotheses_of% xwing_from_seed := by
  obtain ⟨o, ho⟩ := hc
  -- COPY-BEGIN x86_64
  have hvgKey := xwingApi.checks hk
  -- COPY-END x86_64
  exact ⟨o, h, h3, ho, XWingApi.DecapAs, zero,
    XWingApi.expanded_keygen_holds h3 hm hvgKey _ xwingApi.seedHalts, trivial⟩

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
    -- COPY-BEGIN x86_64
    (he : xwingApi.EncapsProbe)
    -- COPY-END x86_64
    : hypotheses_of% xwing_parse_encapsulation_key := by
  -- COPY-BEGIN x86_64
  have hvgProbe := xwingApi.encapsChecks he
  -- COPY-END x86_64
  refine ⟨h, MlKemKem.EkHas .ML_KEM_768, bytes.to_slice, fun _ b hb =>
    XWingApi.from_bytes_holds h h3 hm hvgProbe b fun _ _ i hi j hj => ?_, trivial⟩
  have hz : arr b = Vector.replicate _ 0 := by
    apply vec_eq
    rw [arr_toList, hb, Std.Array.val_to_slice, Std.Array.repeat_val]
    exact takeZeros 1184 1216 (by decide)
  rw [zeroSlice (arr b) hz]
  exact rind.witness.mlKem.zeroHalts i hi j hj

theorem xwingEncapsulateOf {o} (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : CurveIfma o)
    (hl : CurveIfmaLadder o) (hvgKey : MlKemApi.VgKeyPairChecks .ML_KEM_768)
    (hvgProbe : MlKemKem.VgEncapsChecks .ML_KEM_768) (hf : getrandom.Returns 64#usize) :
    hypotheses_of% xwing_encapsulate := by
  obtain ⟨key, _, hd⟩ := xwingApi.derived h h3 hm hc hvgKey hvgProbe
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, h3, hc, hl, XWingApi.CanEncap, key.public.key, _,
    ⟨hd.cached.1, hd.cached.2.1, hd.cached.2.2.1, fun _ => hd.cached.2.2.2⟩, r, out, hr,
    fun m _ => XWingApi.encaps_holds h3 hm hvgProbe _ m, trivial⟩

theorem xwingPublicKey (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : ∃ o, CurveIfma o)
    -- COPY-BEGIN x86_64
    (hk : xwingApi.KeyProbe) (he : xwingApi.EncapsProbe)
    -- COPY-END x86_64
    : hypotheses_of% xwing_public_key := by
  obtain ⟨o, ho⟩ := hc
  -- COPY-BEGIN x86_64
  have hvgKey := xwingApi.checks hk
  have hvgProbe := xwingApi.encapsChecks he
  -- COPY-END x86_64
  obtain ⟨key, seed, hd⟩ := xwingApi.derived h h3 hm ho hvgKey hvgProbe
  exact ⟨h, _, _, _, XWingApi.public_holds h
    (MlKemKem.vg_encaps_hashed_checks .ML_KEM_768 hvgProbe _ (MlKemApi.params_set _)), key.key, arr seed, hd.expanded, trivial⟩

theorem xwingDecapsulate (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) (hc : NoCurveIfma)
    -- COPY-BEGIN x86_64
    (ha : NoAvxIfma) (hk : xwingApi.KeyProbe) (he : xwingApi.EncapsProbe)
    -- COPY-END x86_64
    : hypotheses_of% xwing_decapsulate := by
  obtain ⟨o, _, _, _, hvgKey, hl, key, seed, hd, c, _⟩ := xwingApi.decapsulate h h3 hm hc
    -- COPY-BEGIN x86_64
    ha hk he
    -- COPY-END x86_64
  exact ⟨o, h, h3, hl, _, _, XWingApi.ciphertext_holds, XWingApi.decaps_holds h h3 hm hvgKey, key.key, arr seed,
    hd.expanded, key.public.key, c, trivial⟩

theorem mlkemDecapPanicFree (h : Runs) (h3 : RunsSha3) (hm : kem.Mcdt) :
    hypotheses_of% mlkem_decapsulate_panic_free := by
  obtain ⟨_, hs, _, _, ps, sk, hvgKey, d, hk, c, _⟩ := kem.decapsulate h h3 hm
  exact ⟨h, hs, h3, hm, ps, sk, d, hk, hvgKey, c, trivial⟩

end rind.x86_64.witness
