module
public import Rind.X86_64.MlKemDecapKey
public import Rind.X86_64.S2nBignum
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.x86_64.mlkem

/-!
# ML-KEM's API on x86_64

`high::kem`'s ML-KEM methods for each parameter set `ps`, over `impl Params`
and `impl Operations` for `MlKem512`, `MlKem768`, and `MlKem1024` (`params ps`
and `operations ps`) and the entry points
`Rind.X86_64.MlKemKem` and `Rind.X86_64.MlKemDecapKey` prove, where rind's
arithmetic runs, on a CPU whose routines `Simd` names, and, for ML-KEM-768,
where pyca/verified-garbage's routines run: key generation and decapsulation
on every CPU whose check for VG's `KeyPair` returns (`VgKeyPairChecks`, a
premise only of the target that has those routines, and there held outright for
ML-KEM-512 and ML-KEM-1024, the sets VG does not handle), and the encapsulation
key check and encapsulation on every CPU, through VG's where they run.
`admin/prove` writes each target's copy from x86_64's.

A key `DecapsulationKey::from_seed`, `generate`, or `new` returns holds the
FIPS 203 decapsulation key `D` it encodes (`KeyHolds`): its fields, its
encapsulation key's hash and decoded form, and the public key `public_key`
returns, which holds its decoded form only where VG's encapsulation does not
run (`EkHas`), so `decapsulate` is Algorithm 21's `ML-KEM.Decaps` on `D` for every
ciphertext (`decapsulate_fips`). A key VG's key generation made holds no
decoded form either: `decapsulate` runs VG's decapsulation on its encoding. `EncapsulationKey::new`, `encapsulate`, and
`Message::encapsulate` are FIPS 203's encapsulation key check and
`ML-KEM.Encaps_internal`; a key `EncapsulationKey::new` parsed with VG's
check holds neither its hash nor its decoded form, since VG's encapsulation
hashes the key itself. Each theorem refuses invalid inputs before sampling
unconditionally. When sampling is needed, the operation returns FIPS 203's
result exactly when `SampleNTT` finishes on every matrix input. Otherwise it
diverges without failing or panicking, including when VG reports its bound
and rind falls back to its own arithmetic. The entry guards need `Runs`,
SHA-3 `RunsSha3`, and `public_key`'s check for VG's encapsulation
`VgEncapsChecks`, unless it is SHA-3's own, as on aarch64, or VG never runs.
Each, like `Simd` and `VgKeyPairChecks`, reads only the CPU. What may run
aarch64's VG routines also takes their contracts (`RunsMlKemVg`), which
`VgMlKemAudit` proves.
-/

namespace rind.x86_64

/-- `DecapsulationKey::new`, which Aeneas names after its type arguments. -/
abbrev high.kem.DecapsulationKey.new :=
  @high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.new

/-- `DecapsulationKey::to_bytes`, named likewise. -/
abbrev high.kem.DecapsulationKey.to_bytes :=
  @high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.to_bytes

namespace MlKemApi

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemSample MlKemKeygen MlKemKem MlKemDecapKey
open MlKemCbd (toVec_toList)
open MlKemSample (toVec_congr)
open scoped Spec.Notations

/-! ## `impl Params for MlKem512`, `MlKem768`, and `MlKem1024` -/

/-- Each parameter set's marker type, such as `mid::mlkem::MlKem768`. -/
def Marker : ParameterSet → Type
  | .ML_KEM_512 => mid.mlkem.MlKem512
  | .ML_KEM_768 => mid.mlkem.MlKem768
  | .ML_KEM_1024 => mid.mlkem.MlKem1024

/-- Each `impl Operations`, such as `MlKem768`'s, which Aeneas names after all of
its types. -/
def operations : (ps : ParameterSet) → mid.mlkem.Operations (Marker ps) (Vec ps) (Mat ps) (EkBytes ps) (CtBytes ps)
    (DkBytes ps) (Cache ps) (Enc ps)
  | .ML_KEM_512 =>
    mid.mlkem.MlKem512.Insts.RindMidMlkemOperationsArrayMlkemPoly2ArrayMlkemPoly4ArrayU8800ArrayU8768ArrayU81632ArrayMlkemMulCache2ArrayArrayU83842
  | .ML_KEM_768 =>
    mid.mlkem.MlKem768.Insts.RindMidMlkemOperationsArrayMlkemPoly3ArrayMlkemPoly9ArrayU81184ArrayU81088ArrayU82400ArrayMlkemMulCache3ArrayArrayU83843
  | .ML_KEM_1024 =>
    mid.mlkem.MlKem1024.Insts.RindMidMlkemOperationsArrayMlkemPoly4ArrayMlkemPoly16ArrayU81568ArrayU81568ArrayU83168ArrayMlkemMulCache4ArrayArrayU83844

/-- Each `impl Params`. -/
abbrev params (ps : ParameterSet) : Params ps (Marker ps) := (operations ps).ParamsInst

/-- Each parameter set's `impl Algorithm`. -/
abbrev inst (ps : ParameterSet) : high.kem.Algorithm (Marker ps) (DecapKey ps (Marker ps))
    (EncapKey ps (Marker ps)) (CtBytes ps) mid.mlkem.SharedSecret (Std.Array U8 64#usize) :=
  high.kem.AlgorithmPDecapKeyEncapKeyCiphertextSharedSecretArrayU864.Blanket (operations ps)

/-- Each parameter set's `impl MlKem`. -/
abbrev mlkem (ps : ParameterSet) : high.kem.MlKem (Marker ps) (Vec ps) (Mat ps) (EkBytes ps) (CtBytes ps)
    (DkBytes ps) (Cache ps) (Enc ps) (Std.Array U8 64#usize) :=
  high.kem.MlKemPClause0_Clause0_VectorClause0_Clause0_MatrixClause0_Clause0_EncapKeyBytesClause0_Clause0_CiphertextBytesClause0_Clause0_DecapKeyBytesClause0_Clause0_Clause4_MulCacheClause0_Clause0_Clause4_EncodedArrayU864.Blanket
    (operations ps)

/-- `DecapsulationKey<A>` at `inst ps`. -/
abbrev DecapsulationKey (ps : ParameterSet) := high.kem.DecapsulationKey (Marker ps) (DecapKey ps (Marker ps))
  (EncapKey ps (Marker ps)) (CtBytes ps) mid.mlkem.SharedSecret (Std.Array U8 64#usize)

/-- `EncapsulationKey<A>` at `inst ps`. -/
abbrev EncapsulationKey (ps : ParameterSet) := high.kem.EncapsulationKey (Marker ps) (DecapKey ps (Marker ps))
  (EncapKey ps (Marker ps)) (CtBytes ps) mid.mlkem.SharedSecret (Std.Array U8 64#usize)

/-! Each `Operations` method enters Intel's MXCSR mitigation, which no Lean
value holds, and calls its `_mitigated` function. -/

theorem operations_keygen (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (seed : Std.Array U8 64#usize) :
    (operations ps).keygen () seed = mid.mlkem.DecapKey.keygen_mitigated (params ps) seed := by
  obtain ⟨g, hg⟩ := hmcdt
  cases ps <;> exact by rw [← bind_ok g fun _ => mid.mlkem.DecapKey.keygen_mitigated _ seed, ← hg]; rfl

theorem operations_decaps (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (key : DecapKey ps (Marker ps)) (ek : EncapKey ps (Marker ps)) (c : CtBytes ps) :
    (operations ps).decaps () key ek c = mid.mlkem.DecapKey.decaps_mitigated (params ps) key ek c := by
  obtain ⟨g, hg⟩ := hmcdt
  cases ps <;> exact by rw [← bind_ok g fun _ => mid.mlkem.DecapKey.decaps_mitigated _ key ek c, ← hg]; rfl

theorem operations_parse (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet) (input : EkBytes ps) :
    (operations ps).parse () input = mid.mlkem.EncapKey.parse_mitigated (params ps) input := by
  obtain ⟨g, hg⟩ := hmcdt
  cases ps <;> exact by rw [← bind_ok g fun _ => mid.mlkem.EncapKey.parse_mitigated _ input, ← hg]; rfl

theorem operations_parse_decap_key (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet) (dk : DkBytes ps) :
    (operations ps).parse_decap_key () dk = mid.mlkem.DecapKey.parse_mitigated (params ps) dk := by
  obtain ⟨g, hg⟩ := hmcdt
  cases ps <;> exact by rw [← bind_ok g fun _ => mid.mlkem.DecapKey.parse_mitigated _ dk, ← hg]; rfl

theorem operations_encaps (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (key : EncapKey ps (Marker ps)) (m : mid.mlkem.Message) :
    (operations ps).encaps () key m = mid.mlkem.EncapKey.encaps_mitigated (params ps) key m := by
  obtain ⟨g, hg⟩ := hmcdt
  cases ps <;> exact by rw [← bind_ok g fun _ => mid.mlkem.EncapKey.encaps_mitigated _ key m, ← hg]; rfl

/-! Each byte array's impl. -/

theorem params_ek (ps : ParameterSet) : (params ps).FixedArraySelf_EncapKeyBytesU8Inst =
    Array.Insts.RindMidMlkemFixedArray (ekU ps) core.marker.CopyU8 core.fmt.DebugU8 := by
  cases ps <;> rfl

theorem params_ct (ps : ParameterSet) : (params ps).FixedArraySelf_CiphertextBytesU8Inst =
    Array.Insts.RindMidMlkemFixedArray (ctU ps) core.marker.CopyU8 core.fmt.DebugU8 := by
  cases ps <;> rfl

theorem params_dk (ps : ParameterSet) : (params ps).FixedArraySelf_DecapKeyBytesU8Inst =
    Array.Insts.RindMidMlkemFixedArray (dkU ps) core.marker.CopyU8 core.fmt.DebugU8 := by
  cases ps <;> rfl

theorem isArray {T : Type} (L : Usize) (c : core.marker.Copy T) (d : core.fmt.Debug T)
    (hc : ∀ x, c.cloneInst.clone x = ok x) : IsArray (Array.Insts.RindMidMlkemFixedArray L c d) where
  as_ref := rfl
  as_mut := rfl
  filled _ := rfl
  clone := mid.mlkem.array_clone L c d hc
  from_slice s h := by rw [mid.mlkem.array_from_slice, dite_eq_left h]; rfl

private theorem clone_bytes (a : Std.Array U8 384#usize) :
    (Array.Insts.CoreMarkerCopy 384#usize core.marker.CopyU8).cloneInst.clone a = ok a :=
  mid.mlkem.array_clone _ core.marker.CopyU8 core.fmt.DebugU8 (fun _ => rfl) a

/-- Each `impl Params`' constants and impls are its parameter set's. -/
theorem params_set (ps : ParameterSet) : IsSet ps (params ps) := by
  cases ps <;>
    exact ⟨by simp only [params, operations, global_simps]; rfl, by simp only [params, operations, global_simps]; rfl,
      by simp only [params, operations, global_simps]; rfl, by simp only [params, operations, global_simps]; rfl,
      isArray _ _ _ fun _ => rfl, isArray _ _ _ fun _ => rfl, isArray _ _ _ clone_bytes, isArray _ _ _ fun _ => rfl,
      isArray _ _ _ fun _ => rfl, isArray _ _ _ fun _ => rfl, isArray _ _ _ fun _ => rfl⟩

theorem mlkem_dk (ps : ParameterSet) :
    (mlkem ps).midmlkemOperationsInst.ParamsInst.FixedArraySelf_DecapKeyBytesU8Inst =
      Array.Insts.RindMidMlkemFixedArray (dkU ps) core.marker.CopyU8 core.fmt.DebugU8 := params_dk ps

theorem inst_seed (ps : ParameterSet) : (inst ps).midmlkemFixedArraySelf_SeedU8Inst =
    Array.Insts.RindMidMlkemFixedArray 64#usize core.marker.CopyU8 core.fmt.DebugU8 := rfl
theorem inst_generate (ps : ParameterSet) :
    (inst ps).generate () = mid.mlkem.DecapKey.generate (operations ps) := rfl
theorem inst_from_seed (ps : ParameterSet) :
    (inst ps).from_seed () = mid.mlkem.DecapKey.from_seed (operations ps) := rfl
theorem inst_public_key (ps : ParameterSet) :
    (inst ps).public_key () = mid.mlkem.DecapKey.split_encapsulation_key (params ps) := rfl
theorem inst_decapsulate (ps : ParameterSet) :
    (inst ps).decapsulate () = mid.mlkem.DecapKey.decaps_with (operations ps) := rfl
theorem inst_parse_encapsulation_key (ps : ParameterSet) :
    (inst ps).parse_encapsulation_key () =
      high.kem.AlgorithmPDecapKeyEncapKeyCiphertextSharedSecretArrayU864.Blanket.parse_encapsulation_key
        (operations ps) () := rfl
theorem inst_encapsulate (ps : ParameterSet) :
    (inst ps).encapsulate () = mid.mlkem.EncapKey.encaps (operations ps) := rfl
theorem inst_ciphertext_as_ref (ps : ParameterSet) :
    (inst ps).coreconvertAsRefSelf_CiphertextSliceU8Inst.as_ref =
      mid.mlkem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref (params ps) := rfl
theorem inst_parse_ciphertext (ps : ParameterSet) :
    (inst ps).parse_ciphertext () = mid.mlkem.Ciphertext.from_slice (params ps) := rfl
theorem inst_shared_secret_as_ref (ps : ParameterSet) (s : mid.mlkem.SharedSecret) :
    (inst ps).coreconvertAsRefSelf_SharedSecretArrayU832Inst.as_ref s = ok s := rfl
theorem inst_encapsulation_key_bytes (ps : ParameterSet) (ek : EncapKey ps (Marker ps)) :
    (inst ps).encapsulation_key_bytes () ek = Array.Insts.CoreConvertAsRefSlice.as_ref ek.bytes := by
  show high.kem.AlgorithmPDecapKeyEncapKeyCiphertextSharedSecretArrayU864.Blanket.encapsulation_key_bytes
    (operations ps) () ek = _
  unfold high.kem.AlgorithmPDecapKeyEncapKeyCiphertextSharedSecretArrayU864.Blanket.encapsulation_key_bytes
    mid.mlkem.EncapKey.as_bytes
  rw [bind_ok, (params_set ps).ek.as_ref]

/-! ## pyca/verified-garbage -/

-- BEGIN x86_64
/-- pyca/verified-garbage's check for its key generation and decapsulation,
which reads only the CPU, returns, where it runs at all: for ML-KEM-768,
whose `vg_key_pair` is `KeyPair::check`. No other target has these routines. -/
def VgKeyPairChecks (ps : ParameterSet) : Prop := KeyPairProbe (k ps)
-- END x86_64

theorem vg_key_pair_checks (ps : ParameterSet) (hvgKey : VgKeyPairChecks ps) :
    ∃ o, mid.mlkem.vg_key_pair (params ps) = ok o := by
  unfold mid.mlkem.vg_key_pair
  simp only [(params_set _).K, bind_ok]
  rcases ps
  · exact ⟨none, rfl⟩
  · exact keyPair_check hvgKey
  · exact ⟨none, rfl⟩

/-! ## The keys' invariants -/

/-- The API's decapsulation key `sk` is the FIPS 203 decapsulation key `D`:
its key holds `D` (`DkHolds`), FIPS 203's decapsulation input check passes on
`D`, and its public key holds the encapsulation key `D` holds, with the
decoded form, if either holds one, that decapsulation reads. -/
structure KeyHolds (ps : ParameterSet) (sk : DecapsulationKey ps) (D : 𝔹 (768 * k ps + 96)) :
    Prop where
  key : DkHolds ps sk.key D
  check : Decaps.KeyCheck ps D = true
  «public» : EkHas ps sk.public.key (slice D (384 * k ps) (384 * k ps + 32))

/-! ## The public key -/

/-- `DecapKey::encapsulation_key` returns the key's encapsulation key, with
its decoded form or, where VG encapsulates, without. -/
theorem encapsulation_key_has (h : Runs) (ps : ParameterSet) {X : Type} (P : Params ps X)
    (hP : IsSet ps P) (hvg : ∃ o, mid.mlkem.vg_encaps P = ok o) (key : DecapKey ps X) (E : 𝔹 (384 * k ps + 32))
    (he : EkHas ps key.ek_pke E) :
    mid.mlkem.DecapKey.encapsulation_key P key ⦃ ek => EkHas ps ek E ⦄ := by
  obtain ⟨o, hvg⟩ := hvg
  unfold mid.mlkem.DecapKey.encapsulation_key
  step with new_public_spec h
  simp only [hvg, bind_ok]
  cases o with
  | some _ =>
    simp only [hP.ek.clone, bind_ok]
    apply (WP.spec_ok _).2
    exact ⟨he.bytes, he.h_ek, fun D hD => by cases hD⟩
  | none =>
    simp only [mid.mlkem.EncapKey.Insts.CoreCloneClone.clone, hP.ek.clone, bind_ok]
    cases hd : key.ek_pke.decoded with
    | none =>
      simp only [core.option.Option.Insts.CoreCloneClone.clone, bind_ok]
      apply (WP.spec_ok _).2
      exact ⟨he.bytes, he.h_ek, fun D hD => by cases hD⟩
    | some D =>
      simp only [core.option.Option.Insts.CoreCloneClone.clone, alloc.boxed.CloneBox.clone, decoded_clone ps P hP,
        bind_ok]
      apply (WP.spec_ok _).2
      exact ⟨he.bytes, he.h_ek, fun D' hD' => by cases hD'; exact he.decoded D hd⟩

/-- `DecapKey::split_encapsulation_key` of a key holding `D` returns the
encapsulation key `D` holds and the key, still holding `D`: where VG
encapsulates, the key unchanged and an encapsulation key without its decoded
form, and otherwise with the key's decoded form moved to the encapsulation
key, so that one of the two holds it if the key did. -/
theorem split_encapsulation_key_has (h : Runs) (ps : ParameterSet) {X : Type} (P : Params ps X)
    (hP : IsSet ps P) (hvg : ∃ o, mid.mlkem.vg_encaps P = ok o) (key : DecapKey ps X) (D : 𝔹 (768 * k ps + 96))
    (hk : DkHolds ps key D) :
    mid.mlkem.DecapKey.split_encapsulation_key P key ⦃ r =>
      EkHas ps r.1 (slice D (384 * k ps) (384 * k ps + 32)) ∧ DkHolds ps r.2 D ∧
        (key.ek_pke.decoded.isSome → r.2.ek_pke.decoded.isSome ∨ r.1.decoded.isSome) ⦄ := by
  obtain ⟨o, hvg⟩ := hvg
  unfold mid.mlkem.DecapKey.split_encapsulation_key
  step with new_public_spec h
  simp only [hvg, bind_ok]
  cases o with
  | some _ =>
    simp only [hP.ek.clone, bind_ok]
    apply (WP.spec_ok _).2
    exact ⟨⟨hk.ek.bytes, hk.ek.h_ek, fun D hD => by cases hD⟩, hk, Or.inl⟩
  | none =>
    simp only [hP.ek.clone, bind_ok]
    apply (WP.spec_ok _).2
    exact ⟨⟨hk.ek.bytes, hk.ek.h_ek, hk.ek.decoded⟩, ⟨hk.bytes, hk.ek.bytes, hk.ek.h_ek, fun D hD => by cases hD⟩,
      Or.inr⟩

theorem from_parts_spec (h : Runs) (ps : ParameterSet)
    (hvg : ∃ o, mid.mlkem.vg_encaps (params ps) = ok o) (key : DecapKey ps (Marker ps))
    (D : 𝔹 (768 * k ps + 96)) (hk : DkHolds ps key D) (seed : Option (Std.Array U8 64#usize)) :
    high.kem.DecapsulationKey.from_parts (inst ps) key seed ⦃ sk =>
      DkHolds ps sk.key D ∧ EkHas ps sk.public.key (slice D (384 * k ps) (384 * k ps + 32)) ∧
        (key.ek_pke.decoded.isSome → sk.key.ek_pke.decoded.isSome ∨ sk.public.key.decoded.isSome) ∧
        sk.seed.held = (if seed.isSome then 1#u64 else 0#u64) ∧ ∀ s, seed = some s → sk.seed.bytes = s ⦄ := by
  unfold high.kem.DecapsulationKey.from_parts
  rw [inst_public_key]
  step with split_encapsulation_key_has h ps (params ps) (params_set ps) hvg key D hk
    as ⟨pk, key', hek, hdk, hdec⟩
  cases seed with
  | none =>
    simp [core.convert.FromU64Bool, core.convert.num.FromU64Bool.from,
      core.option.Option.unwrap_or_else,
      high.kem.DecapsulationKey.from_parts.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_Seed.call_once,
      Array.Insts.RindMidMlkemFixedArray.filled, hek, hdk]
    exact hdec
  | some s =>
    simp [core.convert.FromU64Bool, core.convert.num.FromU64Bool.from,
      core.option.Option.unwrap_or_else, hek, hdk]
    exact hdec

/-- `EncapsulationKey::as_ref` of a key holding `E` is `E`'s bytes. -/
theorem encapsulation_key_as_ref_spec (ps : ParameterSet) (ek : EncapsulationKey ps)
    (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E) :
    high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref (inst ps) ek ⦃ s =>
      ∃ hs : s.length = 384 * k ps + 32, toVec _ s.val hs = E ⦄ := by
  unfold high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [inst_encapsulation_key_bytes]
  simp only [Array.Insts.CoreConvertAsRefSlice.as_ref]
  apply (WP.spec_ok _).2
  exact ⟨by simp [Slice.length, ek_length ps ek.key.bytes], by rw [← he.bytes]; exact toVec_congr _ _ _ _ _ (by simp)⟩

/-! ## Key generation -/

/-- `DecapKey::from_seed` of `d ‖ z` holds `ML-KEM.KeyGen_internal(d, z)`. -/
theorem keygen_internal_fips (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgKey : VgKeyPairChecks ps) (seed : Std.Array U8 64#usize) :
    ((∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (K_PKE.KeyGen ps (slice (toVec 64 seed.val seed.property) 0 32)).1 (384 * k ps) 32 ‖
          #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.keygen_internal (operations ps) seed ⦃ key =>
        DkHolds ps key (KeyGen_internal ps (slice (toVec 64 seed.val seed.property) 0 32)
          (slice (toVec 64 seed.val seed.property) 32 32)).2 ⦄) ∧
    (¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (K_PKE.KeyGen ps (slice (toVec 64 seed.val seed.property) 0 32)).1 (384 * k ps) 32 ‖
          #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.keygen_internal (operations ps) seed ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold mid.mlkem.DecapKey.keygen_internal
    rw [operations_keygen hmcdt]
    apply WP.spec_mono ((keygen_mitigated_fips hs h3 ps _ (params_set ps) (vg_key_pair_checks ps hvgKey) seed).1 hH)
    rintro key ⟨hek, hdk, hk⟩
    obtain ⟨hdk_ek, -⟩ := keygen_holds_ek ps (slice (toVec 64 seed.val seed.property) 0 32)
      (slice (toVec 64 seed.val seed.property) 32 32)
    exact ⟨hdk, by rw [hdk_ek, ← hek]; exact hk⟩
  · intro hn
    unfold mid.mlkem.DecapKey.keygen_internal
    rw [operations_keygen hmcdt]
    exact (keygen_mitigated_fips hs h3 ps _ (params_set ps) (vg_key_pair_checks ps hvgKey) seed).2 hn

/-- `DecapsulationKey::from_seed` refuses a seed of any length but 64 bytes
before sampling, and from `d ‖ z` returns a key holding
`ML-KEM.KeyGen_internal(d, z)`'s decapsulation key, whose public key holds its
encapsulation key, and the seed, which `to_seed` returns, when `SampleNTT`
finishes on each matrix input. It diverges without failing or panicking
otherwise. -/
theorem from_seed_fips (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgKey : VgKeyPairChecks ps) (hvgProbe : VgEncapsChecks ps) (seed : Slice U8) :
    ((∀ s : Std.Array U8 64#usize, s.val = seed.val → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (K_PKE.KeyGen ps (slice (toVec 64 s.val s.property) 0 32)).1 (384 * k ps) 32 ‖
          #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      high.kem.DecapsulationKey.from_seed (inst ps) seed ⦃ r =>
        if seed.length = 64 then ∃ sk, r = .Ok sk ∧ sk.seed.bytes.val = seed.val ∧ sk.seed.held = 1#u64 ∧
            KeyHolds ps sk (KeyGen_internal ps (slice (toVec 64 sk.seed.bytes.val sk.seed.bytes.property) 0 32)
              (slice (toVec 64 sk.seed.bytes.val sk.seed.bytes.property) 32 32)).2 ∧
            toVec _ sk.public.key.bytes.val (ek_length ps sk.public.key.bytes) =
              (KeyGen_internal ps (slice (toVec 64 sk.seed.bytes.val sk.seed.bytes.property) 0 32)
                (slice (toVec 64 sk.seed.bytes.val sk.seed.bytes.property) 32 32)).1
        else r = .Err (.KeyRejected .WrongLength) ⦄) ∧
    (∀ s : Std.Array U8 64#usize, s.val = seed.val →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (K_PKE.KeyGen ps (slice (toVec 64 s.val s.property) 0 32)).1 (384 * k ps) 32 ‖
          #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      high.kem.DecapsulationKey.from_seed (inst ps) seed ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.DecapsulationKey.from_seed
    by_cases hl : seed.length = 64
    · rw [inst_seed, mid.mlkem.array_from_slice]
      simp -proj only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ↓reduceIte, bind_ok]
      run_try
      rw [inst_from_seed]
      unfold mid.mlkem.DecapKey.from_seed
      step with new_secret_spec h
      set s := Std.Array.make 64#usize seed.val hl
      step with (keygen_internal_fips hs h3 hmcdt ps hvgKey s).1
        (hH s (Std.Array.make_val _ _ _)) as ⟨key, hkey⟩
      refine WP.spec_bind (from_parts_spec h ps (vg_encaps_checks ps hvgProbe _ (params_set ps)) key _ hkey (some s)) ?_
      rintro sk ⟨hk1, hk2, -, hk3, hk4⟩
      have hb : sk.seed.bytes = s := hk4 s rfl
      obtain ⟨hdk_ek, hc⟩ := keygen_holds_ek ps (slice (toVec 64 s.val s.property) 0 32)
        (slice (toVec 64 s.val s.property) 32 32)
      refine (WP.spec_ok _).2 ⟨sk, rfl, by rw [hb]; exact Std.Array.make_val _ _ _, by simpa using hk3, ?_, ?_⟩
      · rw [hb]
        exact ⟨hk1, hc, hk2⟩
      · rw [hb, ← hdk_ek]
        exact hk2.bytes
    · rw [inst_seed, mid.mlkem.array_from_slice]
      simp -proj only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ↓reduceIte, bind_ok]
      run_try
      exact (WP.spec_ok _).2 rfl
  · intro s hsval hn
    have hl : seed.length = 64 := by show seed.val.length = 64; rw [← hsval]; exact s.property
    unfold high.kem.DecapsulationKey.from_seed
    rw [inst_seed, mid.mlkem.array_from_slice]
    simp -proj only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, bind_ok]
    run_try
    rw [inst_from_seed]
    unfold mid.mlkem.DecapKey.from_seed
    step with new_secret_spec h
    set s' := Std.Array.make 64#usize seed.val hl
    have hsd : slice (toVec 64 s'.val s'.property) 0 32 = slice (toVec 64 s.val s.property) 0 32 := by
      rw [show toVec 64 s'.val _ = toVec 64 s.val s.property from toVec_congr _ _ _ _ _ (by simp [s', Std.Array.make_val, hsval])]
    step with (keygen_internal_fips hs h3 hmcdt ps hvgKey s').2
      (by rw [hsd]; exact hn)

/-- `DecapKey::generate`: for the 64 bytes the system random source drew,
`keygen_internal` of them, and the seed; a failed draw is refused before
sampling. -/
theorem decap_key_generate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgKey : VgKeyPairChecks ps)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out)) :
    ((r = .Ok () → ∀ s : Std.Array U8 64#usize, s.val = out.val → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (K_PKE.KeyGen ps (slice (toVec 64 s.val s.property) 0 32)).1 (384 * k ps) 32 ‖
          #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.generate (operations ps) ⦃ res =>
        match (generalizing := false) r with
        | .Ok _ => ∃ key s, res = core.result.Result.Ok (key, s) ∧ s.val = out.val ∧
            DkHolds ps key (KeyGen_internal ps (slice (toVec 64 s.val s.property) 0 32)
              (slice (toVec 64 s.val s.property) 32 32)).2
        | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄) ∧
    (r = .Ok () →
      ∀ s : Std.Array U8 64#usize, s.val = out.val →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (K_PKE.KeyGen ps (slice (toVec 64 s.val s.property) 0 32)).1 (384 * k ps) 32 ‖
          #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.generate (operations ps) ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold mid.mlkem.DecapKey.generate
    step with new_secret_spec h
    step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
    have hsl0 : sl = (Std.Array.repeat 64#usize 0#u8).to_slice := by
      apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
    subst hsl0 hback
    unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
    simp only [hfill, bind_ok]
    rcases r with _ | err
    · run_try
      set s := Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) out
      have hval : s.val = out.val := Std.Array.from_slice_val _ _ hout
      step with (keygen_internal_fips hs h3 hmcdt ps hvgKey s).1 (hH rfl s hval) as ⟨key, hkey⟩
      exact ⟨key, s, rfl, hval, hkey⟩
    · run_try
      simp [mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
  · intro hr s hsval hn
    subst hr
    unfold mid.mlkem.DecapKey.generate
    step with new_secret_spec h
    step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
    have hsl0 : sl = (Std.Array.repeat 64#usize 0#u8).to_slice := by
      apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
    subst hsl0 hback
    unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
    simp only [hfill, bind_ok]
    run_try
    set s' := Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) out
    have hval : s'.val = out.val := Std.Array.from_slice_val _ _ hout
    have hsd : slice (toVec 64 s'.val s'.property) 0 32 = slice (toVec 64 s.val s.property) 0 32 := by
      rw [show toVec 64 s'.val _ = toVec 64 s.val s.property from toVec_congr _ _ _ _ _ (by simp [hval, hsval])]
    step with (keygen_internal_fips hs h3 hmcdt ps hvgKey s').2 (by rw [hsd]; exact hn)

/-- `DecapsulationKey::generate`: for the 64 bytes the system random source
drew, the key `from_seed` returns from them; a failed draw is refused before
sampling. The draw itself is outside the functional spec. -/
theorem generate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgKey : VgKeyPairChecks ps) (hvgProbe : VgEncapsChecks ps)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out)) :
    ((r = .Ok () → ∀ s : Std.Array U8 64#usize, s.val = out.val → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (K_PKE.KeyGen ps (slice (toVec 64 s.val s.property) 0 32)).1 (384 * k ps) 32 ‖
          #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      high.kem.DecapsulationKey.generate (inst ps) ⦃ res =>
        match (generalizing := false) r with
        | .Ok _ => ∃ sk, res = core.result.Result.Ok sk ∧ sk.seed.bytes.val = out.val ∧ sk.seed.held = 1#u64 ∧
            KeyHolds ps sk (KeyGen_internal ps (slice (toVec 64 sk.seed.bytes.val sk.seed.bytes.property) 0 32)
              (slice (toVec 64 sk.seed.bytes.val sk.seed.bytes.property) 32 32)).2 ∧
            toVec _ sk.public.key.bytes.val (ek_length ps sk.public.key.bytes) =
              (KeyGen_internal ps (slice (toVec 64 sk.seed.bytes.val sk.seed.bytes.property) 0 32)
                (slice (toVec 64 sk.seed.bytes.val sk.seed.bytes.property) 32 32)).1
        | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄) ∧
    (r = .Ok () →
      ∀ s : Std.Array U8 64#usize, s.val = out.val →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (K_PKE.KeyGen ps (slice (toVec 64 s.val s.property) 0 32)).1 (384 * k ps) 32 ‖
          #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      high.kem.DecapsulationKey.generate (inst ps) ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.DecapsulationKey.generate
    rw [inst_generate]
    step with (decap_key_generate_fips h hs h3 hmcdt ps hvgKey r out hout hfill).1 hH as ⟨res, hres⟩
    rcases r with _ | err
    · obtain ⟨key, s, rfl, hval, hkey⟩ := hres
      run_try
      refine WP.spec_bind (from_parts_spec h ps (vg_encaps_checks ps hvgProbe _ (params_set ps)) key _ hkey (some s)) ?_
      rintro sk ⟨hk1, hk2, -, hk3, hk4⟩
      have hb : sk.seed.bytes = s := hk4 s rfl
      obtain ⟨hdk_ek, hc⟩ := keygen_holds_ek ps (slice (toVec 64 s.val s.property) 0 32)
        (slice (toVec 64 s.val s.property) 32 32)
      refine (WP.spec_ok _).2 ⟨sk, rfl, by rw [hb, hval], by simpa using hk3, ?_, ?_⟩
      · rw [hb]
        exact ⟨hk1, hc, hk2⟩
      · rw [hb, ← hdk_ek]
        exact hk2.bytes
    · subst hres
      run_try
      exact (WP.spec_ok _).2 rfl
  · intro hr s hsval hn
    unfold high.kem.DecapsulationKey.generate
    rw [inst_generate]
    exact WP.dspec_bind ((decap_key_generate_fips h hs h3 hmcdt ps hvgKey r out hout hfill).2 hr s hsval hn)
      (fun _ h => h.elim)

/-- `DecapsulationKey::to_seed` returns the seed the key holds, if it holds
one. -/
theorem to_seed_spec (h : Runs) (held : low.entry.Entry.assert_secret_held = ok ()) (ps : ParameterSet) (sk : DecapsulationKey ps) :
    high.kem.DecapsulationKey.to_seed (inst ps) sk ⦃ o =>
      o = if sk.seed.held = 0#u64 then none else some sk.seed.bytes ⦄ := by
  unfold high.kem.DecapsulationKey.to_seed
  split
  · simp_all
  · rename_i hne
    step with new_secret_spec h
    rw [held, bind_ok, show core.array.CloneArray.clone core.clone.CloneU8 sk.seed.bytes = ok sk.seed.bytes from
      mid.mlkem.array_clone _ core.marker.CopyU8 core.fmt.DebugU8 (fun _ => rfl) _, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-! ## Decapsulation -/

/-- `DecapsulationKey::decapsulate` of a key holding `D` is Algorithm 21's
`ML-KEM.Decaps(D, c)` for every ciphertext `c`, implicit rejection included;
where neither the key nor its public key holds the decoded form, it
diverges without failing or panicking unless
`SampleNTT` finishes on each matrix input. -/
theorem decapsulate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (sk : DecapsulationKey ps)
    (hvgKey : sk.key.ek_pke.decoded = none → sk.public.key.decoded = none → VgKeyPairChecks ps)
    (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D) (c : CtBytes ps) :
    ((sk.key.ek_pke.decoded = none → sk.public.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (slice D (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32 ‖
          #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.DecapsulationKey.decapsulate (inst ps) sk c ⦃ ss =>
        Decaps ps D (toVec _ c.val (ct_length ps c)) = some (toVec 32 ss.val ss.property) ⦄) ∧
    (sk.key.ek_pke.decoded = none → sk.public.key.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (slice D (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32 ‖
          #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.DecapsulationKey.decapsulate (inst ps) sk c ⦃ _ => False ⦄div) := by
  have hs := decaps_split_fips hs h3 ps _ (params_set ps) sk.key sk.public.key
    (fun hd he => vg_key_pair_checks ps (hvgKey hd he)) D hk.check hk.key hk.public c
  constructor
  · intro hH
    unfold high.kem.DecapsulationKey.decapsulate
    rw [inst_decapsulate]
    unfold mid.mlkem.DecapKey.decaps_with
    step with new_secret_spec h
    rw [operations_decaps hmcdt]
    step with hs.1 hH as ⟨ss, hss⟩
    exact hss.symm
  · intro hd he hn
    unfold high.kem.DecapsulationKey.decapsulate
    rw [inst_decapsulate]
    unfold mid.mlkem.DecapKey.decaps_with
    step with new_secret_spec h
    rw [operations_decaps hmcdt]
    step with hs.2 hd he hn

/-- `DecapsulationKey::public_key` returns the key's public key. -/
theorem public_key_spec (ps : ParameterSet) (sk : DecapsulationKey ps) :
    high.kem.DecapsulationKey.public_key (inst ps) sk = ok sk.public := rfl

/-! ## FIPS 203's expanded decapsulation key -/

/-- `DecapsulationKey::new` refuses an encoding of any length but
`768 k + 96` bytes or failing `Accepted` (FIPS 203's decapsulation input check,
its encapsulation key check on the `ek` the encoding holds, and the same modulus
check on `dkPKE`, exactly what `DecapKey::parse` checks) before sampling, and
otherwise returns a key holding the encoding, no seed, and its encapsulation
key's decoded form, in the key or its public key, when `SampleNTT` finishes on
each matrix input, diverging without failing or panicking otherwise. That
second case negates the first's condition whole: `Accepted` as a premise of its
own would count as an open assumption. -/
theorem new_fips (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgProbe : VgEncapsChecks ps) (bytes : Slice U8) :
    ((∀ hl : bytes.length = 768 * k ps + 96, Accepted ps (toVec _ bytes.val hl) →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (slice (toVec _ bytes.val hl) (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32 ‖
            #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.DecapsulationKey.new (mlkem ps) bytes ⦃ r =>
        if hl : bytes.length = 768 * k ps + 96 then
          match r with
          | .Ok sk => Accepted ps (toVec _ bytes.val hl) ∧ KeyHolds ps sk (toVec _ bytes.val hl) ∧
              sk.seed.held = 0#u64 ∧ (sk.key.ek_pke.decoded.isSome ∨ sk.public.key.decoded.isSome)
          | .Err _ => ¬ Accepted ps (toVec _ bytes.val hl)
        else r = .Err (.KeyRejected .WrongLength) ⦄) ∧
    (¬ (∀ hl : bytes.length = 768 * k ps + 96, Accepted ps (toVec _ bytes.val hl) →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (slice (toVec _ bytes.val hl) (384 * k ps) (384 * k ps + 32)) (384 * k ps) 32 ‖
            #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.DecapsulationKey.new (mlkem ps) bytes ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.DecapsulationKey.new
      high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.new
    rw [mlkem_dk, mid.mlkem.array_from_slice]
    by_cases hl : bytes.length = 768 * k ps + 96
    · have hl' : bytes.length = (dkU ps).val := by rw [hl, dkU_val]
      simp -proj only [hl', dkU_val, ↓reduceDIte, bind_ok]
      run_try
      set dk := Std.Array.make (dkU ps) bytes.val hl'
      unfold mid.mlkem.DecapKey.parse
      step with new_secret_spec h
      rw [operations_parse_decap_key hmcdt]
      have hdk : toVec _ dk.val (dk_length ps dk) = toVec _ bytes.val hl :=
        toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
      step with (MlKemDecapKey.parse_mitigated_fips hs h3 ps _ (params_set ps) dk).1
        (by rw [hdk]; exact hH hl) as ⟨r, hr⟩
      rw [hdk] at hr
      cases r with
      | Err e => run_try; exact (WP.spec_ok _).2 hr
      | Ok key =>
        obtain ⟨hacc, hkey, hdec⟩ := hr
        run_try
        simp only [high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.new.closure.Insts.CoreOpsFunctionFnOnceTupleDecapKeyDecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.call_once]
        refine WP.spec_bind (from_parts_spec h ps (vg_encaps_checks ps hvgProbe _ (params_set ps)) key _ hkey none) ?_
        rintro sk ⟨hk1, hk2, hk3, hk4, -⟩
        exact (WP.spec_ok _).2 ⟨hacc, ⟨hk1, hacc.1, hk2⟩, by simpa using hk4, hk3 hdec⟩
    · have hl' : ¬ bytes.length = (dkU ps).val := by rw [dkU_val]; exact hl
      simp -proj only [hl', hl, ↓reduceDIte, bind_ok]
      run_try
      exact (WP.spec_ok _).2 rfl
  · intro hH
    obtain ⟨hl, hn⟩ := not_forall.1 hH
    obtain ⟨hacc, hn⟩ := Classical.not_imp.1 hn
    unfold high.kem.DecapsulationKey.new
      high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.new
    rw [mlkem_dk, mid.mlkem.array_from_slice]
    have hl' : bytes.length = (dkU ps).val := by rw [hl, dkU_val]
    simp -proj only [hl', dkU_val, ↓reduceDIte, bind_ok]
    run_try
    set dk := Std.Array.make (dkU ps) bytes.val hl'
    unfold mid.mlkem.DecapKey.parse
    step with new_secret_spec h
    rw [operations_parse_decap_key hmcdt]
    have hdk : toVec _ dk.val (dk_length ps dk) = toVec _ bytes.val hl :=
      toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
    step with (MlKemDecapKey.parse_mitigated_fips hs h3 ps _ (params_set ps) dk).2
      (by rw [hdk]; exact hacc) (by rw [hdk]; exact hn)

/-- `DecapsulationKey::to_bytes` of a key holding `D` writes `D`. -/
theorem to_bytes_spec (h : Runs) (ps : ParameterSet) (sk : DecapsulationKey ps)
    (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D) :
    high.kem.DecapsulationKey.to_bytes (mlkem ps) sk ⦃ b => toVec _ b.val (dk_length ps b) = D ⦄ := by
  unfold high.kem.DecapsulationKey.to_bytes
    high.kem.DecapsulationKeyADecapKeyEncapKeyCiphertextSharedSecretClause0_Clause1_Seed.to_bytes
    mid.mlkem.DecapKey.as_bytes
  step with new_secret_spec h
  step with encode_spec ps _ (params_set ps) sk.key as ⟨b, hb⟩
  rw [hb]
  exact hk.key.bytes

/-! ## Encapsulation -/

/-- `EncapsulationKey::new` refuses a key of any length but `384 k + 32`
bytes or failing FIPS 203's encapsulation key check before sampling; otherwise
it returns a key holding them (unconditionally where VG's check runs, and
exactly when `SampleNTT` finishes on each matrix input where rind's arithmetic
runs, diverging without failing or panicking otherwise). -/
theorem encapsulation_key_new_fips (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgRuns : VgEncapsChecks ps) (bytes : Slice U8) :
    ((NoVgEncaps ps → ∀ hl : bytes.length = 384 * k ps + 32,
        Encaps.KeyCheck ps (toVec _ bytes.val hl) = true → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (toVec _ bytes.val hl) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.EncapsulationKey.new (inst ps) bytes ⦃ r =>
        if hl : bytes.length = 384 * k ps + 32 then
          match r with
          | .Ok ek => Encaps.KeyCheck ps (toVec _ bytes.val hl) = true ∧ EkHas ps ek.key (toVec _ bytes.val hl)
          | .Err _ => Encaps.KeyCheck ps (toVec _ bytes.val hl) = false
        else r = .Err (.KeyRejected .WrongLength) ⦄) ∧
    (NoVgEncaps ps → ∀ hl : bytes.length = 384 * k ps + 32,
      Encaps.KeyCheck ps (toVec _ bytes.val hl) = true →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (toVec _ bytes.val hl) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.EncapsulationKey.new (inst ps) bytes ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.EncapsulationKey.new
    rw [inst_parse_encapsulation_key]
    unfold high.kem.AlgorithmPDecapKeyEncapKeyCiphertextSharedSecretArrayU864.Blanket.parse_encapsulation_key
    rw [params_ek, mid.mlkem.array_from_slice]
    by_cases hl : bytes.length = 384 * k ps + 32
    · have hl' : bytes.length = (ekU ps).val := by rw [hl, ekU_val]
      simp -proj only [hl', ekU_val, ↓reduceDIte, bind_ok]
      run_try
      set ek := Std.Array.make (ekU ps) bytes.val hl'
      unfold mid.mlkem.EncapKey.from_bytes
      step with new_public_spec h
      rw [operations_parse hmcdt]
      have hek : toVec _ ek.val (ek_length ps ek) = toVec _ bytes.val hl :=
        toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
      step with (MlKemKem.parse_mitigated_fips hs h3 ps hvgRuns _ (params_set ps) ek).1
        (fun hvg hkc => by
          rw [hek]
          exact hH ((vg_encaps_none_iff ps _ (params_set ps)).1 hvg) hl (by rwa [← hek])) as ⟨r, hr⟩
      rw [hek] at hr
      cases r with
      | Err e => run_try; exact (WP.spec_ok _).2 hr
      | Ok key =>
        run_try
        simp only [high.kem.EncapsulationKey.new.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_EncapKeyEncapsulationKey.call_once, bind_ok]
        exact (WP.spec_ok _).2 hr
    · have hl' : ¬ bytes.length = (ekU ps).val := by rw [ekU_val]; exact hl
      simp -proj only [hl', hl, ↓reduceDIte, bind_ok]
      run_try
      exact (WP.spec_ok _).2 rfl
  · intro hvg hl hkc hn
    unfold high.kem.EncapsulationKey.new
    rw [inst_parse_encapsulation_key]
    unfold high.kem.AlgorithmPDecapKeyEncapKeyCiphertextSharedSecretArrayU864.Blanket.parse_encapsulation_key
    rw [params_ek, mid.mlkem.array_from_slice]
    have hl' : bytes.length = (ekU ps).val := by rw [hl, ekU_val]
    simp -proj only [hl', ekU_val, ↓reduceDIte, bind_ok]
    run_try
    set ek := Std.Array.make (ekU ps) bytes.val hl'
    unfold mid.mlkem.EncapKey.from_bytes
    step with new_public_spec h
    rw [operations_parse hmcdt]
    have hek : toVec _ ek.val (ek_length ps ek) = toVec _ bytes.val hl :=
      toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
    step with (MlKemKem.parse_mitigated_fips hs h3 ps hvgRuns _ (params_set ps) ek).2
      ((vg_encaps_none_iff ps _ (params_set ps)).2 hvg) (by rw [hek]; exact hkc) (by rw [hek]; exact hn)

/-- `encaps_internal` from a key holding `E` is `ML-KEM.Encaps_internal(E, m)`. -/
theorem encaps_internal_fips (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgRuns : VgEncapsChecks ps) (ek : EncapKey ps (Marker ps)) (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek E)
    (m : mid.mlkem.Message) :
    ((ek.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.encaps_internal (operations ps) ek m ⦃ r =>
        toVec 32 r.1.val r.1.property = (Encaps_internal ps E (toVec 32 m.val m.property)).1 ∧
          toVec _ r.2.val (ct_length ps r.2) = (Encaps_internal ps E (toVec 32 m.val m.property)).2 ⦄) ∧
    (ek.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.encaps_internal (operations ps) ek m ⦃ _ => False ⦄div) := by
  unfold mid.mlkem.EncapKey.encaps_internal
  rw [operations_encaps hmcdt]
  exact encaps_mitigated_fips hs h3 ps hvgRuns _ (params_set ps) ek E he m

/-- `EncapKey::encaps` to a key holding `E`: for the 32 bytes `m` the system random source
drew, `ML-KEM.Encaps_internal(E, m)`'s secret and ciphertext; a failed draw is
refused before sampling. -/
theorem encaps_fips (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgRuns : VgEncapsChecks ps) (ek : EncapKey ps (Marker ps)) (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek E)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    ((r = .Ok () → ek.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.encaps (operations ps) ek ⦃ res =>
        match (generalizing := false) r with
        | .Ok _ => ∃ (ss : mid.mlkem.SharedSecret) (c : CtBytes ps), res = core.result.Result.Ok (ss, c) ∧
            toVec 32 ss.val ss.property = (Encaps_internal ps E (toVec 32 out.val hout)).1 ∧
            toVec (32 * (dᵤ ps * k ps + dᵥ ps)) c.val (ct_length ps c) = (Encaps_internal ps E (toVec 32 out.val hout)).2
        | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄) ∧
    (r = .Ok () → ek.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.encaps (operations ps) ek ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold mid.mlkem.EncapKey.encaps
    step with new_secret_spec h
    step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
    have hsl0 : sl = (Std.Array.repeat 32#usize 0#u8).to_slice := by
      apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
    subst hsl0 hback
    unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
    simp only [hfill, bind_ok]
    rcases r with _ | err
    · run_try
      set m := Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out
      have hm : toVec 32 m.val m.property = toVec 32 out.val hout :=
        toVec_congr _ _ _ _ _ (Std.Array.from_slice_val _ _ hout)
      step with (encaps_internal_fips hs h3 hmcdt ps hvgRuns ek E he m).1 (hH rfl) as ⟨res, hss, hc⟩
      rw [hm] at hss hc
      exact ⟨res.1, res.2, rfl, hss, hc⟩
    · run_try
      simp [mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
  · intro hr hd hn
    subst hr
    unfold mid.mlkem.EncapKey.encaps
    step with new_secret_spec h
    step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
    have hsl0 : sl = (Std.Array.repeat 32#usize 0#u8).to_slice := by
      apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
    subst hsl0 hback
    unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
    simp only [hfill, bind_ok]
    run_try
    step with (encaps_internal_fips hs h3 hmcdt ps hvgRuns ek E he _).2 hd hn

/-- `EncapsulationKey::encapsulate` to a key holding `E`: for the 32 bytes `m`
the system random source drew, `ML-KEM.Encaps_internal(E, m)`'s ciphertext and
secret; a failed draw is refused before sampling. -/
theorem encapsulate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgRuns : VgEncapsChecks ps) (ek : EncapsulationKey ps) (E : 𝔹 (384 * k ps + 32))
    (he : EkHas ps ek.key E)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    ((r = .Ok () → ek.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.EncapsulationKey.encapsulate (inst ps) ek ⦃ res =>
        match (generalizing := false) r with
        | .Ok _ => ∃ (c : CtBytes ps) (ss : mid.mlkem.SharedSecret),
            res = core.result.Result.Ok (c, ss) ∧
            toVec 32 ss.val ss.property = (Encaps_internal ps E (toVec 32 out.val hout)).1 ∧
            toVec (32 * (dᵤ ps * k ps + dᵥ ps)) c.val (ct_length ps c) = (Encaps_internal ps E (toVec 32 out.val hout)).2
        | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄) ∧
    (r = .Ok () → ek.key.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.EncapsulationKey.encapsulate (inst ps) ek ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.EncapsulationKey.encapsulate
    rw [inst_encapsulate]
    step with (encaps_fips h hs h3 hmcdt ps hvgRuns ek.key E he r out hout hfill).1 hH as ⟨res, hres⟩
    rcases r with _ | err
    · obtain ⟨ss, c, rfl, hss, hc⟩ := hres
      run_try
      exact (WP.spec_ok _).2 ⟨c, ss, rfl, hss, hc⟩
    · subst hres
      run_try
      exact (WP.spec_ok _).2 rfl
  · intro hr hd hn
    unfold high.kem.EncapsulationKey.encapsulate
    rw [inst_encapsulate]
    exact WP.dspec_bind ((encaps_fips h hs h3 hmcdt ps hvgRuns ek.key E he r out hout hfill).2 hr hd hn)
      (fun _ h => h.elim)

/-- `Message::encapsulate` to a key holding `E` is `ML-KEM.Encaps_internal(E, m)` of the
message's bytes. -/
theorem message_encapsulate_fips (h : Runs) (hs : Simd) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (ps : ParameterSet)
    (hvgRuns : VgEncapsChecks ps) (m : mid.mlkem.Message)
    (ek : EncapsulationKey ps) (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek.key E) :
    ((ek.key.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.Message.encapsulate (mlkem ps) m ek ⦃ r =>
        toVec 32 r.2.val r.2.property = (Encaps_internal ps E (toVec 32 m.val m.property)).1 ∧
          toVec _ r.1.val (ct_length ps r.1) = (Encaps_internal ps E (toVec 32 m.val m.property)).2 ⦄) ∧
    (ek.key.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      high.kem.Message.encapsulate (mlkem ps) m ek ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold high.kem.Message.encapsulate
    step with new_secret_spec h
    step with (encaps_internal_fips hs h3 hmcdt ps hvgRuns ek.key E he m).1 hH as ⟨ss, c, hss, hc⟩
    exact ⟨hss, hc⟩
  · intro hd hn
    unfold high.kem.Message.encapsulate
    step with new_secret_spec h
    step with (encaps_internal_fips hs h3 hmcdt ps hvgRuns ek.key E he m).2 hd hn

/-! ## Ciphertexts -/

/-- `Ciphertext::new` refuses all but `32 (d_u k + d_v)` bytes, and holds
those. -/
theorem ciphertext_new_spec (ps : ParameterSet) (bytes : Slice U8) :
    high.kem.Ciphertext.new (inst ps) bytes ⦃ r =>
      if bytes.length = 32 * (dᵤ ps * k ps + dᵥ ps) then ∃ c, r = .Ok c ∧ c.val = bytes.val
      else r = .Err .WrongLength ⦄ := by
  unfold high.kem.Ciphertext.new
  rw [inst_parse_ciphertext]
  simp only [mid.mlkem.Ciphertext.from_slice, params_ct, mid.mlkem.array_from_slice]
  by_cases hl : bytes.length = 32 * (dᵤ ps * k ps + dᵥ ps) <;> simp [hl] <;> run_try <;>
    simp [high.kem.Ciphertext.constructor,
      P.Insts.CoreOpsFunctionFnOnceTupleClause0_CiphertextCiphertext.call_once]

/-- `Ciphertext::as_ref` is its bytes. -/
theorem ciphertext_as_ref_spec (ps : ParameterSet) (c : CtBytes ps) :
    high.kem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref (inst ps) c ⦃ s => s.val = c.val ⦄ := by
  unfold high.kem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [inst_ciphertext_as_ref]
  unfold mid.mlkem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [(params_set ps).ct.as_ref]
  exact Array.Insts.CoreConvertAsRefSlice.as_ref.spec c

/-- `SharedSecret::as_ref` is its bytes. -/
theorem shared_secret_as_ref_spec (ps : ParameterSet) (ss : mid.mlkem.SharedSecret) :
    high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref (inst ps) ss = ok (Std.Array.to_slice ss) := by
  unfold high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref
  rw [inst_shared_secret_as_ref, bind_ok]

end MlKemApi

end rind.x86_64
