import Rind.Aarch64.XWing
import Rind.Aarch64.MlKemEncaps
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.xwing
open scoped Spec.Notations

/-!
# The X-Wing KEM API on aarch64 without SHA-3 instructions

The shared X-Wing wrapper proofs instantiated with the ML-KEM-768 methods in
`KemModel`. The SHA-3 feature check keeps both public-key parsing and
encapsulation on rind's proven arithmetic. The X25519 and SHA-3 proofs are
the same as in the shared composition.
-/

namespace rind.aarch64.XWingNoSha3

open XWing (arr arr_toList vec_eq KeyAs EncapsAs)
open MlKemCoding (toVec)
open MlKemSample (toVec_congr)
open MlKemLayout (noVgKeyPair)
open MlKemKem (seedD seedZ NoVgEncaps noVgEncaps_of_noSha3)
open MlKemKeygen (EkHolds kgG)
open MlKemDecapKey (DkHolds dkEk)
open MlKemApi (alg params base_is768 params_is768)

/-- This CPU's SHA-3 feature check returns no token. -/
def NoSha3 : Prop := low.aarch64.cpu.HaveSha3.check = ok none

/-- The ML-KEM-768 methods that `mid::xwing` calls. -/
@[reducible] def mlkem : mid.xwing.MlKem768 where
  DecapKey := alg.DecapKey
  EncapKey := alg.EncapKey
  Ciphertext := alg.Ciphertext
  keygen_internal := mid.mlkem.DecapKey.keygen_internal params
  encapsulation_key := mid.mlkem.DecapKey.encapsulation_key params
  decaps := mid.mlkem.DecapKey.decaps params
  from_bytes := mid.mlkem.EncapKey.from_bytes params
  as_bytes := mid.mlkem.EncapKey.as_bytes
  encaps_internal := mid.mlkem.EncapKey.encaps_internal params
  ciphertext_from_slice := mid.mlkem.Ciphertext.from_slice params
  ciphertext_as_ref := mid.mlkem.Ciphertext.as_ref params

abbrev xwing := high.kem.xwing mlkem

/-- The generated ML-KEM key holds both halves of the FIPS 203 key pair. -/
def DecapAs (key : mlkem.DecapKey) (E : 𝔹 1184) (D : 𝔹 2400) : Prop :=
  DkHolds key D ∧ dkEk D = E

/-- Each of key generation's nine SampleNTT calls finishes. -/
def KeygenHalts (d : 𝔹 32) : Prop :=
  ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    Halts (Vector.append (Vector.append (kgG d).1 #v[(j : Byte)]) #v[(i : Byte)]).toList

/-- Each of public-key parsing's nine SampleNTT calls finishes. -/
def ParseHalts (E : 𝔹 1184) : Prop :=
  ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    Halts (Vector.append (Vector.append (slice E 1152 32) #v[(i : Byte)]) #v[(j : Byte)]).toList

private theorem seedD_eq (seed : Std.Array U8 64#usize) : seedD seed = slice (arr seed) 0 32 := by
  apply vec_eq
  simp [seedD, MlKemPke.sub, MlKemCbd.toVec_toList, XWing.slice_toList, XWing.bv_take]

private theorem seedZ_eq (seed : Std.Array U8 64#usize) : seedZ seed = slice (arr seed) 32 32 := by
  apply vec_eq
  simp [seedZ, MlKemPke.sub, MlKemCbd.toVec_toList, XWing.slice_toList, XWing.bv_take, XWing.bv_drop]

private theorem keygen_holds (h3 : RunsSha3) (seed : Std.Array U8 64#usize) (hH : KeygenHalts (seedD seed)) :
    XWing.KeygenHolds mlkem DecapAs seed := by
  unfold XWing.KeygenHolds
  rw [← seedD_eq, ← seedZ_eq]
  apply WP.spec_mono (MlKemApi.keygen_internal_fips trivial h3 noVgKeyPair seed hH)
  intro key hk
  exact ⟨hk, (MlKemApi.keygen_dkEk (seedD seed) (seedZ seed)).1⟩

private theorem expanded_keygen_holds (h3 : RunsSha3) (sk : 𝔹 32)
    (hH : KeygenHalts (slice (expanded sk) 0 32)) (seed : Std.Array U8 64#usize)
    (hs : arr seed = slice (expanded sk) 0 64) : XWing.KeygenHolds mlkem DecapAs seed := by
  apply keygen_holds h3 seed
  rw [seedD_eq, hs]
  suffices slice (slice (expanded sk) 0 64) 0 32 = slice (expanded sk) 0 32 by rw [this]; exact hH
  apply vec_eq
  simp [XWing.slice_toList, List.take_take]

private theorem public_holds (h : Runs) (hvg : NoVgEncaps) : XWing.PublicHolds mlkem DecapAs EkHolds := by
  constructor
  · intro dk E D hd
    apply WP.spec_mono (MlKemDecapKey.encapsulation_key_spec h hvg params params_is768 dk)
    intro ek he
    simpa only [he, hd.2] using hd.1.ek
  · intro ek E he
    exact (WP.spec_ok _).2 he.bytes

private theorem from_bytes_holds (h : Runs) (h3 : RunsSha3) (hvg : NoVgEncaps)
    (bytes : Std.Array U8 1184#usize) (hH : ParseHalts (arr bytes)) :
    XWing.FromBytesHolds mlkem EkHolds bytes := by
  unfold XWing.FromBytesHolds
  change mid.mlkem.EncapKey.from_bytes params bytes ⦃ _ => _ ⦄
  unfold mid.mlkem.EncapKey.from_bytes
  step with new_public_spec h
  simp only [mid.mlkem.MlKem768.params]
  apply WP.spec_mono (MlKemKem.parse_mitigated_fips trivial h3 hvg _ base_is768 bytes hH)
  intro r hr
  cases r <;> exact hr

private theorem encaps_holds (h3 : RunsSha3) (hvg : NoVgEncaps) (E : 𝔹 1184) (m : mid.mlkem.Message) :
    XWing.EncapsHolds mlkem EkHolds E m := by
  intro ek he
  have hdecoded : ek.decoded ≠ none := by
    obtain ⟨_, _, _, D, hD, _⟩ := he
    rw [hD]
    exact Option.some_ne_none _
  apply WP.spec_mono (MlKemApi.encaps_internal_fips h3 hvg ek E
    (MlKemApi.EkHolds.has he) (fun hn => (hdecoded hn).elim) m)
  rintro ⟨ss, c⟩ ⟨hss, hc⟩
  refine ⟨hss, ?_⟩
  apply WP.spec_mono (MlKemApi.ciphertext_as_ref_spec c)
  intro s hs
  change arr (n := 1088#usize) c = (Encaps_internal .ML_KEM_768 E (arr (n := 32#usize) m)).2 at hc
  rw [hs, ← hc, arr_toList]

private theorem ciphertext_holds : XWing.CiphertextHolds mlkem (fun c C => arr c = C) := by
  intro s hs
  simp only [mlkem, mid.mlkem.Ciphertext.from_slice, MlKemApi.params_ct, mid.mlkem.FixedArray.array,
    UScalar.ofNatCore_val_eq, hs, ↓reduceDIte, WP.spec_ok]
  exact ⟨_, rfl, toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)⟩

private theorem decaps_holds (h : Runs) (h3 : RunsSha3) :
    XWing.DecapsHolds mlkem DecapAs (fun c C => arr c = C) := by
  intro dk E D c C hdk hc
  rcases hdk.1 with ⟨hd, hb, _, _, dec, hdec, hmat⟩
  change mid.mlkem.DecapKey.decaps params dk c ⦃ _ => _ ⦄
  unfold mid.mlkem.DecapKey.decaps
  step with new_secret_spec h
  apply WP.spec_mono (MlKemKem.decaps_mitigated_fips trivial h3 _ base_is768 dk dec hdec (by rw [hb]; exact hmat) c)
  intro ss hss
  change toVec 1088 c.val c.property = C at hc
  rw [hd, hc] at hss
  exact hss

variable {o : Option low.aarch64.curve25519_ifma.Curve25519Ifma}

/-- The public constructor expands the drawn seed and caches its public key. -/
theorem keygen (h : Runs) (h3 : RunsSha3) (hc : CurveIfma o) (hcpu : NoSha3)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (hH : KeygenHalts (slice (expanded (toVec 32 out.val hout)) 0 32)) :
    high.kem.DecapsulationKey.generate xwing ⦃ res =>
      match r with
      | .Ok _ => ∃ key seed, res = .Ok key ∧ seed.val = out.val ∧
          KeyAs mlkem DecapAs EkHolds (cpuX25519 o) key seed
      | .Err _ => res = .Err .RngFailed ⦄ :=
  XWing.generate_api mlkem DecapAs EkHolds h h3 hc (public_holds h (noVgEncaps_of_noSha3 hcpu))
    r out hout hfill (expanded_keygen_holds h3 _ hH)

/-- The seed import path accepts all 32-byte seeds, including zero, and
constructs the same cached public key as the generation path. -/
theorem from_seed (h : Runs) (h3 : RunsSha3) (hc : CurveIfma o) (hcpu : NoSha3)
    (input : Slice U8) (hH : ∀ hl : input.length = 32, KeygenHalts (slice (expanded (toVec 32 input.val hl)) 0 32)) :
    high.kem.DecapsulationKey.from_seed xwing input ⦃ res =>
      if input.length = 32 then ∃ key seed, res = .Ok key ∧ seed.val = input.val ∧
        KeyAs mlkem DecapAs EkHolds (cpuX25519 o) key seed
      else res = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply XWing.from_seed_api mlkem DecapAs EkHolds h h3 hc (public_holds h (noVgEncaps_of_noSha3 hcpu))
  intro seed hb
  apply expanded_keygen_holds h3
  have hl : input.length = 32 := by rw [Slice.length, ← hb]; exact seed.property
  have hs : arr seed = toVec 32 input.val hl := toVec_congr 32 _ _ _ _ hb
  rw [hs]
  exact hH hl

/-- Importing a public key checks length and the ML-KEM modulus, and keeps
the decoded key for encapsulation. -/
theorem parse_encapsulation_key (h : Runs) (h3 : RunsSha3) (hcpu : NoSha3) (input : Slice U8)
    (hH : ∀ hl : input.length = 1216, ParseHalts (slice (toVec 1216 input.val hl) 0 1184)) :
    high.kem.EncapsulationKey.new xwing input ⦃ r =>
      if hl : input.length = 1216 then
        match r with
        | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = true ∧
            EncapsAs mlkem EkHolds ek.key (toVec 1216 input.val hl)
        | .Err _ => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = false
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  have hp (hl : input.length = 1216) (b : Std.Array U8 1184#usize) (hb : b.val = input.val.take 1184) :
      XWing.FromBytesHolds mlkem EkHolds b := by
    apply from_bytes_holds h h3 (noVgEncaps_of_noSha3 hcpu)
    have he : arr b = slice (toVec 1216 input.val hl) 0 1184 := by
      apply vec_eq
      have hs := XWing.slice_toList (toVec 1216 input.val hl) 0 1184 (by decide)
      rw [MlKemCbd.toVec_toList] at hs
      rw [arr_toList, hb, XWing.bv_take]
      simpa only [List.drop_zero] using hs.symm
    rw [he]
    exact hH hl
  apply WP.spec_mono (XWing.encapsulation_key_new mlkem EkHolds h input hp)
  intro r hr
  by_cases hl : input.length = 1216
  · simp only [hl, ↓reduceDIte] at hr ⊢
    cases r <;> exact hr
  · simpa only [hl, ↓reduceDIte] using hr

/-- Export the cached public key, parse its bytes, and encapsulate using
the 64 bytes the random source drew. The modulus check takes place before
the draw. -/
theorem encapsulate (h : Runs) (h3 : RunsSha3) (hc : CurveIfma o) (hcpu : NoSha3)
    (key : high.kem.EncapsulationKey xwing) (pk : 𝔹 1216) (hk : EncapsAs mlkem EkHolds key.key pk)
    (hH : ParseHalts (slice pk 0 1184))
    (rng : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (rng, out)) :
    (do
      let bytes ← high.kem.EncapsulationKey.as_ref xwing key
      let parsed ← high.kem.EncapsulationKey.new xwing bytes
      match parsed with
      | .Err e => ok (core.result.Result.Err e)
      | .Ok ek => high.kem.EncapsulationKey.encapsulate xwing ek) ⦃ res =>
        if Encaps.KeyCheck .ML_KEM_768 (slice pk 0 1184) then
          match rng with
          | .Ok _ => ∃ ct ss, res = .Ok (ct, ss) ∧
              (arr (n := 32#usize) ss, arr ct.bytes) = encapsulateChecked (cpuX25519 o) pk (toVec 64 out.val hout)
          | .Err _ => res = .Err .RngFailed
        else ∃ err, res = .Err err ⦄ := by
  unfold high.kem.EncapsulationKey.as_ref
  step with XWing.xwing_encapsulation_key_bytes mlkem EkHolds key.key pk hk as ⟨b, hb⟩
  have hl : b.length = 1216 := by
    have := congrArg List.length hb
    simpa [XWing.bv_length] using this
  have hpk : toVec 1216 b.val hl = pk := by
    apply vec_eq
    rwa [MlKemCbd.toVec_toList]
  step with parse_encapsulation_key h h3 hcpu b (by intro hl'; rwa [hpk]) as ⟨parsed, hp⟩
  simp only [hl, ↓reduceDIte, hpk] at hp
  cases parsed with
  | Err e => simp [hp]
  | Ok ek =>
    obtain ⟨hcheck, hek⟩ := hp
    simp only [hcheck, ite_true]
    apply WP.spec_mono (XWing.encapsulate_api mlkem EkHolds h h3 hc hc ek pk hek rng out hout hfill
      (fun m _ => encaps_holds h3 (noVgEncaps_of_noSha3 hcpu) _ m))
    intro res hr
    cases rng <;> exact hr

/-- Export the received ciphertext, parse its bytes, and decapsulate with
the loaded key, including ML-KEM's implicit rejection. -/
theorem decapsulate (h : Runs) (h3 : RunsSha3) (hc : CurveIfma o)
    (key : high.kem.DecapsulationKey xwing) (seed : Std.Array U8 32#usize)
    (hk : KeyAs mlkem DecapAs EkHolds (cpuX25519 o) key seed) (input : high.kem.Ciphertext xwing) :
    (do
      let bytes ← high.kem.Ciphertext.as_ref xwing input
      let parsed ← high.kem.Ciphertext.new xwing bytes
      match parsed with
      | .Err e => ok (core.result.Result.Err e)
      | .Ok c =>
        let ss ← high.kem.DecapsulationKey.decapsulate xwing key c
        ok (core.result.Result.Ok ss)) ⦃ res =>
          ∃ ss, res = core.result.Result.Ok ss ∧
            arr (n := 32#usize) ss = rind.spec.xwing.decapsulate (cpuX25519 o) (arr input.bytes) (arr seed) ⦄ := by
  have href : high.kem.Ciphertext.as_ref xwing input = ok input.bytes.to_slice := rfl
  rw [href, bind_ok]
  step with XWing.ciphertext_new mlkem input.bytes.to_slice as ⟨parsed, hp⟩
  have hl : input.bytes.to_slice.length = 1120 := by simp [Slice.length, Std.Array.val_to_slice]
  simp only [hl, ite_true] at hp
  obtain ⟨c, rfl, hbytes⟩ := hp
  unfold high.kem.DecapsulationKey.decapsulate
  step with XWing.xwing_decapsulate mlkem h h3 hc DecapAs _ ciphertext_holds
    (decaps_holds h h3) key.key (arr seed) hk.expanded c as ⟨ss, hss⟩
  exact ⟨ss, rfl, by rw [hss]; congr 1; apply vec_eq; rw [arr_toList, arr_toList, hbytes, Std.Array.val_to_slice]⟩

end rind.aarch64.XWingNoSha3
