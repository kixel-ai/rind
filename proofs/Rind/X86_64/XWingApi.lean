module
public import Rind.X86_64.XWing
public import Rind.X86_64.MlKemApi
public import Rind.PanicFree
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.xwing rind.x86_64.mlkem
open scoped Spec.Notations

/-!
# The X-Wing KEM API on x86_64

`admin/prove` writes the aarch64 and portable copies. The two VG
checks are independent. A generated key may keep a decoded matrix or only
its encoding. Its invariant carries the nine successful samples across
public-key export, parsing, and any resampling after VG reaches its bound.
-/

namespace rind.x86_64.XWingApi

open XWing (arr arr_toList vec_eq KeyAs EncapsAs)
open MlKemCoding (toVec)
open MlKemSample (toVec_congr)
open MlKemKem (EkHas vg_encaps_checks vg_encaps_hashed_checks)
open MlKemDecapKey (DkHolds keygen_holds_ek)
open MlKemApi (operations params params_set)
-- COPY-BEGIN x86_64
open MlKemKem (VgEncapsChecks)
open MlKemApi (VgKeyPairChecks)
-- COPY-END x86_64

private theorem simd (h3 : RunsSha3) : MlKemLayout.Simd := by
  unfold RunsSha3 at h3
  unfold MlKemLayout.Simd
  tauto

/-- Each of key generation's nine SampleNTT calls finishes. -/
def KeygenHalts (d : 𝔹 32) : Prop :=
  ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    Halts (Vector.append (Vector.append (slice (K_PKE.KeyGen .ML_KEM_768 d).1 1152 32) #v[(j : Byte)])
      #v[(i : Byte)]).toList

/-- `KeygenHalts` over the `ρ` that key generation expands from its seed. -/
theorem keygenHalts_iff (d : 𝔹 32) :
    KeygenHalts d ↔ ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (Vector.append (Vector.append (MlKemKeygen.kgG .ML_KEM_768 d).1 #v[(j : Byte)]) #v[(i : Byte)]).toList := by
  rw [← MlKemKeygen.keygen_rho]
  rfl

/-- Each of public-key parsing's nine SampleNTT calls finishes. -/
def ParseHalts (E : 𝔹 1184) : Prop :=
  ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    Halts (Vector.append (Vector.append (slice E 1152 32) #v[(i : Byte)]) #v[(j : Byte)]).toList

/-- The ML-KEM key holds the FIPS 203 decapsulation key `D`, which passes
FIPS 203's input check and holds the encapsulation key `E`, whose matrix
`SampleNTT` finishes sampling, so decapsulation needs no decoded form. -/
def DecapAs (key : XWing.MlDecapKey) (E : 𝔹 1184) (D : 𝔹 2400) : Prop :=
  DkHolds .ML_KEM_768 key D ∧ slice D 1152 1184 = E ∧ Decaps.KeyCheck .ML_KEM_768 D = true ∧ ParseHalts E

/-- The ML-KEM-768 encapsulation key holds `E`, whose matrix `SampleNTT`
finishes sampling, so encapsulation needs no decoded form. -/
def EkAs (ek : XWing.MlEncapKey) (E : 𝔹 1184) : Prop := EkHas .ML_KEM_768 ek E ∧ ParseHalts E

private theorem keygen_holds (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgKey : VgKeyPairChecks .ML_KEM_768)
    (seed : Std.Array U8 64#usize) (hH : KeygenHalts (slice (arr seed) 0 32)) :
    XWing.KeygenHolds DecapAs seed := by
  unfold XWing.KeygenHolds
  apply WP.spec_mono ((MlKemApi.keygen_internal_fips (simd h3) h3 hmcdt .ML_KEM_768 hvgKey seed).1 hH)
  intro key hk
  obtain ⟨hek, hc⟩ := keygen_holds_ek .ML_KEM_768 (slice (arr seed) 0 32) (slice (arr seed) 32 32)
  exact ⟨hk, hek, hc, fun i hi j hj => hH j hj i hi⟩

private theorem keygen_div (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgKey : VgKeyPairChecks .ML_KEM_768)
    (seed : Std.Array U8 64#usize) (hH : ¬ KeygenHalts (slice (arr seed) 0 32)) :
    mid.mlkem.DecapKey.keygen_internal XWing.operations seed ⦃ _ => False ⦄div :=
  (MlKemApi.keygen_internal_fips (simd h3) h3 hmcdt .ML_KEM_768 hvgKey seed).2 hH

theorem expanded_keygen_holds (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgKey : VgKeyPairChecks .ML_KEM_768) (sk : 𝔹 32)
    (hH : KeygenHalts (slice (expanded sk) 0 32)) (seed : Std.Array U8 64#usize)
    (hs : arr seed = slice (expanded sk) 0 64) : XWing.KeygenHolds DecapAs seed := by
  apply keygen_holds h3 hmcdt hvgKey seed
  rw [hs]
  suffices slice (slice (expanded sk) 0 64) 0 32 = slice (expanded sk) 0 32 by rw [this]; exact hH
  apply vec_eq
  simp [XWing.slice_toList, List.take_take]

private theorem expanded_keygen_div (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgKey : VgKeyPairChecks .ML_KEM_768) (sk : 𝔹 32)
    (hH : ¬ KeygenHalts (slice (expanded sk) 0 32)) (seed : Std.Array U8 64#usize)
    (hs : arr seed = slice (expanded sk) 0 64) : mid.mlkem.DecapKey.keygen_internal XWing.operations seed ⦃ _ => False ⦄div := by
  apply keygen_div h3 hmcdt hvgKey seed
  rw [hs]
  suffices slice (slice (expanded sk) 0 64) 0 32 = slice (expanded sk) 0 32 by rw [this]; exact hH
  apply vec_eq
  simp [XWing.slice_toList, List.take_take]

theorem public_holds (h : Runs) (hvg : ∃ o, mid.mlkem.vg_encaps_hashed (params .ML_KEM_768) = ok o) :
    XWing.PublicHolds DecapAs EkAs := by
  constructor
  · intro dk E D ⟨hd, hE, _, hH⟩
    rw [← hE] at hH ⊢
    apply WP.spec_mono (MlKemApi.encapsulation_key_has h .ML_KEM_768 (params .ML_KEM_768)
      (params_set .ML_KEM_768) hvg dk _ hd.ek)
    intro ek he
    exact ⟨he, hH⟩
  · intro ek E he
    exact (WP.spec_ok _).2 he.1.bytes

private theorem parse_eq (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (bytes : Std.Array U8 1184#usize) :
    (operations .ML_KEM_768).parse () bytes = mid.mlkem.EncapKey.parse_mitigated (params .ML_KEM_768) bytes :=
  MlKemApi.operations_parse hmcdt .ML_KEM_768 bytes

-- VG only checks the modulus here. The matrix witness for encapsulation
-- comes from the exported key, independently of what the parser caches.
theorem from_bytes_holds (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgProbe : VgEncapsChecks .ML_KEM_768)
    (bytes : Std.Array U8 1184#usize)
    (hH : mid.mlkem.vg_encaps (params .ML_KEM_768) = ok none →
      Encaps.KeyCheck .ML_KEM_768 (arr bytes) = true → ParseHalts (arr bytes)) :
    XWing.FromBytesHolds (EkHas .ML_KEM_768) bytes := by
  unfold XWing.FromBytesHolds
  change mid.mlkem.EncapKey.from_bytes (operations .ML_KEM_768) bytes ⦃ _ => _ ⦄
  unfold mid.mlkem.EncapKey.from_bytes
  step with new_public_spec h
  rw [parse_eq hmcdt]
  apply WP.spec_mono ((MlKemKem.parse_mitigated_fips (simd h3) h3 .ML_KEM_768 hvgProbe _ (params_set .ML_KEM_768) bytes).1 hH)
  intro r hr
  cases r <;> exact hr

private theorem from_bytes_div (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgProbe : VgEncapsChecks .ML_KEM_768)
    (hn : mid.mlkem.vg_encaps (params .ML_KEM_768) = ok none)
    (bytes : Std.Array U8 1184#usize) (hck : Encaps.KeyCheck .ML_KEM_768 (arr bytes) = true)
    (hH : ¬ ParseHalts (arr bytes)) :
    mid.mlkem.EncapKey.from_bytes XWing.operations bytes ⦃ _ => False ⦄div := by
  change mid.mlkem.EncapKey.from_bytes (operations .ML_KEM_768) bytes ⦃ _ => False ⦄div
  unfold mid.mlkem.EncapKey.from_bytes
  obtain ⟨e, he⟩ := XWing.runs_public h
  rw [he, bind_ok, parse_eq hmcdt]
  exact (MlKemKem.parse_mitigated_fips (simd h3) h3 .ML_KEM_768 hvgProbe _ (params_set .ML_KEM_768) bytes).2 hn hck hH

/-- A received key needs a sampling witness only when it has no decoded matrix. -/
def CanEncap (ek : XWing.MlEncapKey) (E : 𝔹 1184) : Prop :=
  EkHas .ML_KEM_768 ek E ∧ (ek.decoded = none → ParseHalts E)

theorem encaps_div (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgProbe : VgEncapsChecks .ML_KEM_768)
    (ek : XWing.MlEncapKey) (E : 𝔹 1184) (he : EkHas .ML_KEM_768 ek E)
    (hd : ek.decoded = none) (hn : ¬ ParseHalts E) (m : mid.mlkem.Message) :
    mid.mlkem.EncapKey.encaps_internal XWing.operations ek m ⦃ _ => False ⦄div :=
  (MlKemApi.encaps_internal_fips (simd h3) h3 hmcdt .ML_KEM_768 hvgProbe ek E he m).2 hd hn

theorem encaps_holds (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgProbe : VgEncapsChecks .ML_KEM_768) (E : 𝔹 1184) (m : mid.mlkem.Message) :
    XWing.EncapsHolds CanEncap E m := by
  intro ek ⟨he, hH⟩
  apply WP.spec_mono ((MlKemApi.encaps_internal_fips (simd h3) h3 hmcdt .ML_KEM_768 hvgProbe ek E he m).1 hH)
  rintro ⟨ss, c⟩ ⟨hss, hc⟩
  refine ⟨hss, ?_⟩
  apply WP.spec_mono (MlKemApi.ciphertext_as_ref_spec .ML_KEM_768 c)
  intro s hs
  change arr (n := 1088#usize) c = (Encaps_internal .ML_KEM_768 E (arr (n := 32#usize) m)).2 at hc
  rw [hs, ← hc]
  exact (arr_toList (n := 1088#usize) c).symm

theorem ciphertext_holds : XWing.CiphertextHolds (fun c C => arr c = C) := by
  intro s hs
  have hc : s.length = (MlKemPke.ctU .ML_KEM_768).val := by rw [hs]; rfl
  change mid.mlkem.Ciphertext.from_slice (params .ML_KEM_768) s ⦃ _ => _ ⦄
  simp only [mid.mlkem.Ciphertext.from_slice, MlKemApi.params_ct, mid.mlkem.array_from_slice]
  rw [dite_eq_left hc]
  run_try
  exact (WP.spec_ok _).2 ⟨_, rfl, toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)⟩

private theorem decaps_eq (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (dk : XWing.MlDecapKey) (ek : XWing.MlEncapKey)
    (c : XWing.MlCiphertext) : (operations .ML_KEM_768).decaps () dk ek c =
      mid.mlkem.DecapKey.decaps_mitigated (params .ML_KEM_768) dk ek c :=
  MlKemApi.operations_decaps hmcdt .ML_KEM_768 dk ek c

theorem decaps_holds (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgKey : VgKeyPairChecks .ML_KEM_768) :
    XWing.DecapsHolds DecapAs (fun c C => arr c = C) := by
  intro dk E D c C ⟨hd, hE, hk, hH⟩ hc
  change mid.mlkem.DecapKey.decaps (operations .ML_KEM_768) dk c ⦃ _ => _ ⦄
  unfold mid.mlkem.DecapKey.decaps
  step with new_secret_spec h
  rw [decaps_eq hmcdt]
  rw [← hE] at hH
  apply WP.spec_mono ((MlKemDecapKey.decaps_parsed_fips (simd h3) h3 .ML_KEM_768 _ (params_set .ML_KEM_768) dk
    (fun _ => MlKemApi.vg_key_pair_checks .ML_KEM_768 hvgKey)
    D hk hd c).1 (fun _ => hH))
  intro ss hss
  change toVec 1088 c.val c.property = C at hc
  subst hc
  unfold Decaps at hss
  simp only [hk, ite_true, Option.some.injEq] at hss
  exact hss

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}

/-- The public constructor refuses a failed random draw, expands the drawn seed
and caches its public key when `SampleNTT` finishes on all nine matrix inputs,
and diverges without failing or panicking otherwise. -/
theorem keygen (h : Runs) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgKey : VgKeyPairChecks .ML_KEM_768)
    (hvgProbe : VgEncapsChecks .ML_KEM_768) (hc : CurveIfma o)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    ((∀ u, r = .Ok u → KeygenHalts (slice (expanded (toVec 32 out.val hout)) 0 32)) →
      high.kem.DecapsulationKey.generate XWing.inst ⦃ res =>
        match (generalizing := false) r with
        | .Ok _ => ∃ key seed, res = .Ok key ∧ seed.val = out.val ∧
            KeyAs DecapAs EkAs (cpuX25519Base o) key seed
        | .Err _ => res = .Err .RngFailed ⦄) ∧
    (∀ u, r = .Ok u → ¬ KeygenHalts (slice (expanded (toVec 32 out.val hout)) 0 32) →
      high.kem.DecapsulationKey.generate XWing.inst ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    exact XWing.generate_api DecapAs EkAs h h3 hc (public_holds h (vg_encaps_hashed_checks .ML_KEM_768 hvgProbe _ (params_set _)))
      r out hout hfill (fun u hu => expanded_keygen_holds h3 hmcdt hvgKey _ (hH u hu))
  · intro u hu hn
    subst hu
    exact XWing.generate_api_div h h3 u out hout hfill (expanded_keygen_div h3 hmcdt hvgKey _ hn)

/-- The seed import path refuses wrong lengths before sampling, accepts all
32-byte seeds, including zero, and constructs the same cached public key as the
generation path when `SampleNTT` finishes on all nine matrix inputs; it diverges
without failing or panicking otherwise. -/
theorem from_seed (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgKey : VgKeyPairChecks .ML_KEM_768)
    (hvgProbe : VgEncapsChecks .ML_KEM_768) (hc : CurveIfma o)
    (input : Slice U8) :
    ((∀ hl : input.length = 32, KeygenHalts (slice (expanded (toVec 32 input.val hl)) 0 32)) →
      high.kem.DecapsulationKey.from_seed XWing.inst input ⦃ res =>
        if input.length = 32 then ∃ key seed, res = .Ok key ∧ seed.val = input.val ∧
          KeyAs DecapAs EkAs (cpuX25519Base o) key seed
        else res = .Err (.KeyRejected .WrongLength) ⦄) ∧
    (∀ hl : input.length = 32, ¬ KeygenHalts (slice (expanded (toVec 32 input.val hl)) 0 32) →
      high.kem.DecapsulationKey.from_seed XWing.inst input ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    apply XWing.from_seed_api DecapAs EkAs h h3 hc (public_holds h (vg_encaps_hashed_checks .ML_KEM_768 hvgProbe _ (params_set _)))
    intro seed hb
    apply expanded_keygen_holds h3 hmcdt hvgKey
    have hl : input.length = 32 := by rw [Slice.length, ← hb]; exact seed.property
    have hs : arr seed = toVec 32 input.val hl := toVec_congr 32 _ _ _ _ hb
    rw [hs]
    exact hH hl
  · intro hl hn
    apply XWing.from_seed_api_div h h3 input hl
    intro seed hb
    apply expanded_keygen_div h3 hmcdt hvgKey
    have hs : arr seed = toVec 32 input.val hl := toVec_congr 32 _ _ _ _ hb
    rw [hs]
    exact hn

/-- Import checks length and the ML-KEM modulus. Only the non-VG path
samples the matrix here, diverging if a sample never finishes. -/
theorem parse_encapsulation_key (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgProbe : VgEncapsChecks .ML_KEM_768) (input : Slice U8) :
    ((mid.mlkem.vg_encaps (params .ML_KEM_768) = ok none → ∀ hl : input.length = 1216,
        Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = true →
        ParseHalts (slice (toVec 1216 input.val hl) 0 1184)) →
      high.kem.EncapsulationKey.new XWing.inst input ⦃ r =>
        if hl : input.length = 1216 then
          match r with
          | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = true ∧
              EncapsAs (EkHas .ML_KEM_768) ek.key (toVec 1216 input.val hl)
          | .Err _ => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = false
        else r = .Err (.KeyRejected .WrongLength) ⦄) ∧
    (mid.mlkem.vg_encaps (params .ML_KEM_768) = ok none → ∀ hl : input.length = 1216,
      Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = true →
      ¬ ParseHalts (slice (toVec 1216 input.val hl) 0 1184) →
      high.kem.EncapsulationKey.new XWing.inst input ⦃ _ => False ⦄div) := by
  have he (hl : input.length = 1216) (b : Std.Array U8 1184#usize) (hb : b.val = input.val.take 1184) :
      arr b = slice (toVec 1216 input.val hl) 0 1184 := by
    apply vec_eq
    have hs := XWing.slice_toList (toVec 1216 input.val hl) 0 1184 (by decide)
    rw [MlKemCbd.toVec_toList] at hs
    rw [arr_toList, hb, XWing.bv_take]
    simpa only [List.drop_zero] using hs.symm
  constructor
  · intro hH
    have hp (hl : input.length = 1216) (b : Std.Array U8 1184#usize) (hb : b.val = input.val.take 1184) :
        XWing.FromBytesHolds (EkHas .ML_KEM_768) b := by
      apply from_bytes_holds h h3 hmcdt hvgProbe
      rw [he hl b hb]
      exact fun hv => hH hv hl
    apply WP.spec_mono (XWing.encapsulation_key_new (EkHas .ML_KEM_768) h input hp)
    intro r hr
    by_cases hl : input.length = 1216
    · simp only [hl, ↓reduceDIte] at hr ⊢
      cases r <;> exact hr
    · simpa only [hl, ↓reduceDIte] using hr
  · intro hv hl hck hn
    apply XWing.encapsulation_key_new_div h input hl
    intro b hb
    apply from_bytes_div h h3 hmcdt hvgProbe hv b
    · rw [he hl b hb]; exact hck
    · rw [he hl b hb]; exact hn

/-- Export the cached public key, parse its bytes, and encapsulate using
the 64 bytes the random source drew. The modulus check takes place before
the draw. -/
theorem encapsulate (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hc : CurveIfmaLadder o) (hvgProbe : VgEncapsChecks .ML_KEM_768)
    (key : XWing.EncapsulationKey) (pk : 𝔹 1216) (hk : EncapsAs EkAs key.key pk)
    (rng : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (rng, out)) :
    (do
      let bytes ← high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref XWing.inst key
      let parsed ← high.kem.EncapsulationKey.new XWing.inst bytes
      match parsed with
      | .Err e => ok (core.result.Result.Err e)
      | .Ok ek => high.kem.EncapsulationKey.encapsulate XWing.inst ek) ⦃ res =>
        if Encaps.KeyCheck .ML_KEM_768 (slice pk 0 1184) then
          match (generalizing := false) rng with
          | .Ok _ => ∃ ct ss, res = .Ok (ct, ss) ∧
              (arr (n := 32#usize) ss, arr ct.bytes) = encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (toVec 64 out.val hout)
          | .Err _ => res = .Err .RngFailed
        else ∃ err, res = .Err err ⦄ := by
  unfold high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step with XWing.xwing_encapsulation_key_bytes EkAs key.key pk hk as ⟨b, hb⟩
  have hl : b.length = 1216 := by
    have := congrArg List.length hb
    simpa [XWing.bv_length] using this
  have hpk : toVec 1216 b.val hl = pk := by
    apply vec_eq
    rwa [MlKemCbd.toVec_toList]
  step with (parse_encapsulation_key h h3 hmcdt hvgProbe b).1 (by intro _ hl' _; rw [hpk]; exact hk.2.2.2) as ⟨parsed, hp⟩
  simp only [hl, ↓reduceDIte, hpk] at hp
  cases parsed with
  | Err e => simp [hp]
  | Ok ek =>
    obtain ⟨hcheck, hek⟩ := hp
    simp only [hcheck, ite_true]
    have holds : EncapsAs CanEncap ek.key pk := ⟨hek.1, hek.2.1, hek.2.2, fun _ => hk.2.2.2⟩
    have hbase : CurveIfma o := by unfold CurveIfmaLadder at hc; tauto
    apply WP.spec_mono (XWing.encapsulate_api CanEncap h h3 hbase hc ek pk holds rng out hout hfill
      (fun m _ => encaps_holds h3 hmcdt hvgProbe _ m))
    intro res hr
    cases rng <;> exact hr

/-- Export the received ciphertext, parse its bytes, and decapsulate with
the loaded key, including ML-KEM's implicit rejection. -/
theorem decapsulate (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgKey : VgKeyPairChecks .ML_KEM_768) (hc : CurveIfmaLadder o)
    (key : XWing.DecapsulationKey) (seed : Std.Array U8 32#usize)
    (hk : KeyAs DecapAs EkAs (cpuX25519Base o) key seed) (input : mid.xwing.Ciphertext) :
    (do
      let bytes ← high.kem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref XWing.inst input
      let parsed ← high.kem.Ciphertext.new XWing.inst bytes
      match parsed with
      | .Err e => ok (core.result.Result.Err e)
      | .Ok c =>
        let ss ← high.kem.DecapsulationKey.decapsulate XWing.inst key c
        ok (core.result.Result.Ok ss)) ⦃ res =>
          ∃ ss, res = core.result.Result.Ok ss ∧
            arr (n := 32#usize) ss = rind.spec.xwing.decapsulate (cpuX25519 o) (cpuX25519Base o) (arr input.bytes) (arr seed) ⦄ := by
  have href : high.kem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref XWing.inst input = ok input.bytes.to_slice := rfl
  rw [href, bind_ok]
  step with XWing.ciphertext_new input.bytes.to_slice as ⟨parsed, hp⟩
  have hl : input.bytes.to_slice.length = 1120 := by simp [Slice.length, Std.Array.val_to_slice]
  simp only [hl, ite_true] at hp
  obtain ⟨c, rfl, hbytes⟩ := hp
  unfold high.kem.DecapsulationKey.decapsulate
  step with XWing.xwing_decapsulate h h3 hc DecapAs _ ciphertext_holds
    (decaps_holds h h3 hmcdt hvgKey) key.key (arr seed) hk.expanded key.public.key c as ⟨ss, hss⟩
  exact ⟨ss, rfl, by rw [hss]; congr 1; apply vec_eq; rw [arr_toList, arr_toList, hbytes, Std.Array.val_to_slice]⟩

/-! ## Panic freedom

The `PanicFree` statements for this path: seed import and public-key
parsing return or diverge only where `SampleNTT` would, and decapsulating
any ciphertext under a key either constructor returns, which meets `KeyAs`,
never panics. -/

theorem from_seed_panic_free (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgKey : VgKeyPairChecks .ML_KEM_768)
    (hvgProbe : VgEncapsChecks .ML_KEM_768) (hc : CurveIfma o) (input : Slice U8) :
    PanicFree (high.kem.DecapsulationKey.from_seed XWing.inst input) := by
  obtain ⟨h1, h2⟩ := from_seed (o := o) h h3 hmcdt hvgKey hvgProbe hc input
  refine Classical.byContradiction fun hpf => hpf (.of_spec (h1 ?_))
  intro hl
  by_contra hH
  exact hpf (.of_dspec (h2 hl hH))

theorem encapsulation_key_new_panic_free (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgProbe : VgEncapsChecks .ML_KEM_768)
    (input : Slice U8) : PanicFree (high.kem.EncapsulationKey.new XWing.inst input) := by
  obtain ⟨h1, h2⟩ := parse_encapsulation_key h h3 hmcdt hvgProbe input
  refine Classical.byContradiction fun hpf => hpf (.of_spec (h1 ?_))
  intro hv hl hck
  by_contra hH
  exact hpf (.of_dspec (h2 hv hl hck hH))

theorem decapsulate_panic_free (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hvgKey : VgKeyPairChecks .ML_KEM_768)
    (hc : CurveIfmaLadder o) (key : XWing.DecapsulationKey) (seed : Std.Array U8 32#usize)
    (hk : KeyAs DecapAs EkAs (cpuX25519Base o) key seed) (c : mid.xwing.Ciphertext) :
    PanicFree (high.kem.DecapsulationKey.decapsulate XWing.inst key c) := by
  refine PanicFree.of_spec (P := fun _ => True) ?_
  unfold high.kem.DecapsulationKey.decapsulate
  step with XWing.xwing_decapsulate h h3 hc DecapAs _ ciphertext_holds
    (decaps_holds h h3 hmcdt hvgKey) key.key (arr seed) hk.expanded _ _

end rind.x86_64.XWingApi
