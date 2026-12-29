module
public import Rind.X86_64.XWing.Funs
public import Rind.X86_64.X25519
public import Rind.X86_64.Ed25519
public import Rind.X86_64.MlKemCbd
public import Rind.XWing
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.xwing rind.x86_64.mlkem rind.x86_64.xwing
  rind.x86_64.curve25519
open scoped Spec.Notations

/-!
# X-Wing's composition

draft-connolly-cfrg-xwing-kem's key generation, encapsulation, and
decapsulation (`Rind.XWing`) of `mid::xwing` and `high::kem`'s `impl
Algorithm for XWing`, over ML-KEM-768's, X25519's, SHA-3's, and the random
source's.

ML-KEM-768 enters as contracts in FIPS 203's terms, theorem parameters
rather than axioms, that each target's ML-KEM proofs discharge: `DkHolds dk
ek E D`, that its keys hold the key pair `(E, D)`; `EkHolds ek E`, that its
encapsulation key holds `E`; `CtHolds c C`, that its ciphertext holds `C`; and
the `*Holds` definitions below, what each operation returns. The contracts
that depend on their input, key generation's, parsing's, and encapsulation's,
are taken only at the inputs X-Wing passes. Key generation and parsing have
companion `*_div` theorems that propagate divergence when ML-KEM's `SampleNTT`
does not finish; encapsulation's contract (`EncapsHolds`) is a terminating
triple, which `Rind.X86_64.XWingApi` discharges from its key invariant.

The assembly targets need `CurveIfma` for fixed-base multiplication and
`CurveIfmaLadder` for peer shares. Portable uses rind's own X25519 without a CPU probe.
SHA-3's sponge needs `RunsSha3`, and the entry guards and random source
need `Runs`. `admin/prove` generates the aarch64 and portable copies.
-/

namespace rind.x86_64

namespace XWing

open MlKemCoding (returned toVec)
open MlKemCbd (shake256_congr toVec_toList)

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}

/-! ## ML-KEM-768 and X-Wing as instances

Aeneas names an impl after all of its types, so these name the ones `mid::xwing`
and `high::kem` use. -/

/-- `impl Params for MlKem768`. -/
abbrev params :=
  mid.mlkem.MlKem768.Insts.RindMidMlkemParamsArrayMlkemPoly3ArrayMlkemPoly9ArrayU81184ArrayU81088ArrayU82400ArrayMlkemMulCache3ArrayArrayU83843

/-- `impl Operations for MlKem768`. -/
abbrev operations :=
  mid.mlkem.MlKem768.Insts.RindMidMlkemOperationsArrayMlkemPoly3ArrayMlkemPoly9ArrayU81184ArrayU81088ArrayU82400ArrayMlkemMulCache3ArrayArrayU83843

/-- `mlkem::DecapKey<MlKem768>`. -/
abbrev MlDecapKey := mid.mlkem.DecapKey mid.mlkem.MlKem768 (Std.Array low.generic.mlkem.MlkemPoly 3#usize)
  (Std.Array low.generic.mlkem.MlkemPoly 9#usize) (Std.Array U8 1184#usize) (Std.Array U8 1088#usize)
  (Std.Array U8 2400#usize) (Std.Array low.generic.mlkem.MlkemMulCache 3#usize)
  (Std.Array (Std.Array U8 384#usize) 3#usize)

/-- `mlkem::EncapKey<MlKem768>`. -/
abbrev MlEncapKey := mid.mlkem.EncapKey mid.mlkem.MlKem768 (Std.Array low.generic.mlkem.MlkemPoly 3#usize)
  (Std.Array low.generic.mlkem.MlkemPoly 9#usize) (Std.Array U8 1184#usize) (Std.Array U8 1088#usize)
  (Std.Array U8 2400#usize) (Std.Array low.generic.mlkem.MlkemMulCache 3#usize)
  (Std.Array (Std.Array U8 384#usize) 3#usize)

/-- `mlkem::Ciphertext<MlKem768>`. -/
abbrev MlCiphertext := mid.mlkem.Ciphertext mid.mlkem.MlKem768 (Std.Array low.generic.mlkem.MlkemPoly 3#usize)
  (Std.Array low.generic.mlkem.MlkemPoly 9#usize) (Std.Array U8 1184#usize) (Std.Array U8 1088#usize)
  (Std.Array U8 2400#usize) (Std.Array low.generic.mlkem.MlkemMulCache 3#usize)
  (Std.Array (Std.Array U8 384#usize) 3#usize)

/-- `impl Algorithm for XWing`. -/
noncomputable abbrev inst :=
  high.kem.XWing.Insts.RindHighKemAlgorithmDecapKeyEncapKeyCiphertextSharedSecretArrayU832

/-- `DecapsulationKey<XWing>`. -/
abbrev DecapsulationKey := high.kem.DecapsulationKey high.kem.XWing mid.xwing.DecapKey mid.xwing.EncapKey
  mid.xwing.Ciphertext mid.xwing.SharedSecret (Std.Array U8 32#usize)

/-- `EncapsulationKey<XWing>`. -/
abbrev EncapsulationKey := high.kem.EncapsulationKey high.kem.XWing mid.xwing.DecapKey mid.xwing.EncapKey
  mid.xwing.Ciphertext mid.xwing.SharedSecret (Std.Array U8 32#usize)

/-! ## Bytes -/

theorem fillLength {n : Usize} {r} {out : Slice U8}
    (h : getrandom.fill (Std.Array.repeat n 0#u8).to_slice = ok (r, out)) : out.val.length = n.val := by
  simpa [Slice.length, Std.Array.val_to_slice] using getrandom.fill_length h

/-- An array's bytes as SymCrypt's byte string. -/
abbrev arr {n : Usize} (a : Std.Array U8 n) : 𝔹 n.val := toVec n.val a.val a.length_eq

theorem arr_toList {n : Usize} (a : Std.Array U8 n) : (arr a).toList = bv a.val :=
  toVec_toList _ _ _

theorem vec_eq {n : ℕ} (a b : 𝔹 n) (h : a.toList = b.toList) : a = b := Vector.toList_inj.mp h

theorem slice_toList {n : ℕ} (v : 𝔹 n) (off len : ℕ) (h : off + len ≤ n) :
    (slice v off len h).toList = (v.toList.drop off).take len := by
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp [slice, Vector.getElem_toList]

theorem append_toList {m n : ℕ} (a : 𝔹 m) (b : 𝔹 n) : (a ‖ b).toList = a.toList ++ b.toList :=
  Vector.toList_append

theorem bv_length (l : List U8) : (bv l).length = l.length := by simp [bv]

theorem bv_append (a b : List U8) : bv (a ++ b) = bv a ++ bv b := by simp [bv]

theorem bv_take (l : List U8) (n : ℕ) : bv (l.take n) = (bv l).take n := by simp [bv, List.map_take]

theorem bv_drop (l : List U8) (n : ℕ) : bv (l.drop n) = (bv l).drop n := by simp [bv, List.map_drop]

theorem numLE_toVec (n : ℕ) (l : List U8) (h : l.length = n) : numLE (toVec n l h) = leNat l := by
  simp only [numLE, toVec_toList, bv, leNat, List.map_map]
  rfl

theorem numLE_arr {n : Usize} (a : Std.Array U8 n) : numLE (arr a) = leNat a.val := numLE_toVec _ _ _

theorem bytesLE_toList (n x : ℕ) : (bytesLE n x).toList = bv (leBytesOf n x) := by
  simp only [bytesLE, Vector.toList_ofFn, leBytesOf, bv, List.map_map]
  rw [List.ofFn_eq_map, ← map_val_finRange, List.map_map]
  rfl

/-- 32 bytes are the little-endian bytes of the number they encode. -/
theorem bytesLE_leNat (l : List U8) (h : l.length = 32) : bytesLE 32 (leNat l) = toVec 32 l h := by
  apply vec_eq
  rw [bytesLE_toList, toVec_toList, ← h, leBytesOf_leNat]

/-- X25519's output, as RFC 7748's 32 bytes. -/
theorem x25519_bytes (X : ℕ → ℕ → ℕ) (s : Std.Array U8 32#usize) (k u : 𝔹 32)
    (hs : leNat s.val = X (numLE k) (numLE u)) : arr s = x25519 X k u := by
  rw [x25519, ← hs, bytesLE_leNat _ (by simp)]; rfl

/-- X25519's output of the base point, as RFC 7748's 32 bytes. -/
theorem x25519Base_bytes (Xb : ℕ → ℕ) (s : Std.Array U8 32#usize) (k : 𝔹 32)
    (hs : leNat s.val = Xb (numLE k)) : arr s = x25519Base Xb k := by
  rw [x25519Base, ← hs, bytesLE_leNat _ (by simp)]; rfl

/-! ## The combiner -/

theorem sha3_256_congr {n n' : ℕ} (B : 𝔹 n) (C : 𝔹 n') (h : B.toList = C.toList) :
    Spec.SHA3.sha3_256 B = Spec.SHA3.sha3_256 C := by
  have hn : n = n' := by rw [← B.length_toList, ← C.length_toList, h]
  subst hn
  rw [Vector.toList_inj.mp h]

theorem label_eq : bv mid.xwing.LABEL.val = label.toList := by
  simp [mid.xwing.LABEL, label, bv, Std.Array.make]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- `Runs` makes a public entry guard, on either target's form of it. -/
theorem runs_public (h : Runs) : ∃ e, low.entry.Entry.new_public = ok e := by
  first | exact h.2.1 | exact h.2

/-- `combiner` hashes exactly `ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ XWingLabel` with
SHA3-256: the draft's `Combiner`. -/
@[step]
theorem combiner_spec (h : RunsSha3) (ss_m ss_x ct_x pk_x : Std.Array U8 32#usize) :
    mid.xwing.combiner ss_m ss_x ct_x pk_x ⦃ s =>
      arr (n := 32#usize) s = combiner (arr ss_m) (arr ss_x) (arr ct_x) (arr pk_x) ⦄ := by
  unfold mid.xwing.combiner
  have hR : 0 < (136#usize).val ∧ (136#usize).val ≤ 200 := by decide
  step with sha3ctx_new_spec 136#usize 32#usize (by decide) (by decide) as ⟨c0, h0⟩
  simp only [lift, bind_ok]
  step with sha3ctx_update_spec h hR c0 _ h0 as ⟨c1, h1⟩
  step with sha3ctx_update_spec h hR c1 _ h1 as ⟨c2, h2⟩
  step with sha3ctx_update_spec h hR c2 _ h2 as ⟨c3, h3⟩
  step with sha3ctx_update_spec h hR c3 _ h3 as ⟨c4, h4⟩
  step with sha3ctx_update_spec h hR c4 _ h4 as ⟨c5, h5⟩
  have hR' : 8 ≤ (136#usize).val ∧ (136#usize).val < 200 ∧ (136#usize).val % 8 = 0 := by decide
  step with sha3ctx_finish_spec h hR' c5 _ h5 as ⟨d, hd⟩
  apply vec_eq
  rw [arr_toList, hd, combiner,
    sha3_256_congr _ (toB (bv (ss_m.val ++ ss_x.val ++ ct_x.val ++ pk_x.val) ++ label.toList))
      (by simp only [append_toList, arr_toList, toB, bv_append, List.append_assoc,
        Vector.toList_mk])]
  erw [← sha3_256_eq]
  simp only [rind.spec.sha3_256, Std.Array.val_to_slice, List.nil_append, bv_append, label_eq,
    List.append_assoc]

/-! ## Copies

Aeneas spells `copy_from_slice` of a range as an index and a copy. Each returns
the bytes it copied, whatever follows. -/

theorem copy_head {n : Usize} (d : Slice U8) (a : Std.Array U8 n) (e : Usize) (he : e.val ≤ n.val)
    (hd : d.length = e.val) :
    ∃ s : Slice U8, s.val = a.val.take e.val ∧ ∀ {β : Type} (f : Slice U8 → Result β),
      (do
        let t ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := e }
        let r ← core.slice.Slice.copy_from_slice core.marker.CopyU8 d t
        f r) = f s := by
  obtain ⟨t, ht, hv, hl⟩ := returned
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := e } a.to_slice
      (by simpa [Slice.length, Std.Array.val_to_slice] using he))
  obtain ⟨r, hr, rfl⟩ := returned
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 d t (by rw [hd, hl]))
  refine ⟨r, by simpa [Std.Array.val_to_slice] using hv, fun f => ?_⟩
  rw [Std.Array.index_SliceIndexRangeToUsizeSlice, ht, bind_ok, hr, bind_ok]

theorem copy_tail {n : Usize} (d : Slice U8) (a : Std.Array U8 n) (b : Usize) (hb : b.val ≤ n.val)
    (hd : d.length = n.val - b.val) :
    ∃ s : Slice U8, s.val = a.val.drop b.val ∧ ∀ {β : Type} (f : Slice U8 → Result β),
      (do
        let t ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a { start := b }
        let r ← core.slice.Slice.copy_from_slice core.marker.CopyU8 d t
        f r) = f s := by
  obtain ⟨t, ht, hv, hl⟩ := returned
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := b } a.to_slice
      (by simpa [Slice.length, Std.Array.val_to_slice] using hb))
  obtain ⟨r, hr, rfl⟩ := returned
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 d t
      (by rw [hd, hl]; simp [Slice.length, Std.Array.val_to_slice]))
  refine ⟨r, by simpa [Std.Array.val_to_slice] using hv, fun f => ?_⟩
  rw [Std.Array.index_SliceIndexRangeFromUsizeSlice, ht, bind_ok, hr, bind_ok]

theorem zeros_length (n : Usize) : (Std.Array.repeat n 0#u8).to_slice.length = n.val := by
  simp [Slice.length, Std.Array.val_to_slice]

/-- The array a copy of `N` of `a`'s bytes from `off` fills. -/
theorem copied {n N : Usize} (z : Std.Array U8 N) (a : Std.Array U8 n) (s : Slice U8) (off : ℕ)
    (h : off + N.val ≤ n.val) (hs : s.val = (a.val.drop off).take N.val) :
    arr (Std.Array.from_slice z s) = slice (arr a) off N.val h := by
  have hl : s.length = N.val := by
    rw [Slice.length, hs, List.length_take, List.length_drop, a.length_eq]
    omega
  apply vec_eq
  rw [arr_toList, slice_toList, arr_toList, Std.Array.from_slice_val _ _ hl, hs, bv_take, bv_drop]

/-- Two copies that fill an array, its head and then its tail. -/
theorem two_copies (z x y : List U8) (n : ℕ) (hx : x.length = n) (hz : z.length = n + y.length) :
    (z.setSlice! 0 x).setSlice! n y = x ++ y := by
  have h0 := setSlice!_at [] z x 0 rfl (by omega)
  simp only [List.nil_append] at h0
  rw [h0, setSlice!_at x _ y n hx (by simp; omega)]
  simp [hx, hz]

theorem slice_slice {n : ℕ} (v : 𝔹 n) (a b c d : ℕ) (h1 : a + b ≤ n) (h2 : c + d ≤ b) :
    slice (slice v a b h1) c d h2 = slice v (a + c) d (by omega) := by
  apply vec_eq
  simp only [slice_toList, List.drop_take, List.drop_drop, List.take_take]
  congr 1
  · omega

/-! ## ML-KEM-768's contracts -/

/-- `keygen_internal` of `s = d ‖ z` holds FIPS 203's
`ML-KEM.KeyGen_internal(d, z)`. -/
def KeygenHolds (DkHolds : MlDecapKey → MlEncapKey → 𝔹 1184 → 𝔹 2400 → Prop) (s : Std.Array U8 64#usize) : Prop :=
  mid.mlkem.DecapKey.keygen_internal operations s ⦃ key =>
    DkHolds key.1 key.2 (KeyGen_internal .ML_KEM_768 (slice (arr s) 0 32 (by simp)) (slice (arr s) 32 32 (by simp))).1
      (KeyGen_internal .ML_KEM_768 (slice (arr s) 0 32 (by simp)) (slice (arr s) 32 32 (by simp))).2 ⦄

/-- The encapsulation key of keys holding `(E, D)` holds `E`, and `as_bytes` of
one holding `E` is `E`. -/
def PublicHolds (DkHolds : MlDecapKey → MlEncapKey → 𝔹 1184 → 𝔹 2400 → Prop) (EkHolds : MlEncapKey → 𝔹 1184 → Prop) :
    Prop :=
  (∀ dk ek E D, DkHolds dk ek E D → EkHolds ek E) ∧
    ∀ ek E, EkHolds ek E → mid.mlkem.EncapKey.as_bytes params ek ⦃ b => arr b = E ⦄

/-! ## The encapsulation key -/

theorem slice_append_left {m n : ℕ} (a : 𝔹 m) (b : 𝔹 n) : slice (a ‖ b) 0 m (by omega) = a := by
  apply vec_eq
  rw [slice_toList, append_toList]
  simp

theorem slice_append_right {m n : ℕ} (a : 𝔹 m) (b : 𝔹 n) : slice (a ‖ b) m n (by omega) = b := by
  apply vec_eq
  rw [slice_toList, append_toList]
  simp

/-- `ek` is the encapsulation key `pk`: it holds `pk`, its `pk_X`, and
ML-KEM-768's key holding `pk_M`. -/
def EncapsAs (EkHolds : MlEncapKey → 𝔹 1184 → Prop) (ek : mid.xwing.EncapKey) (pk : 𝔹 1216) : Prop :=
  arr ek.bytes = pk ∧ arr ek.pk_x = slice pk 1184 32 ∧ EkHolds ek.mlkem (slice pk 0 1184)

/-! ## Key generation -/

/-- `key`, with the encapsulation key `ek` it came with, is
`expandDecapsulationKey(sk)`: their ML-KEM-768 keys hold `(pk_M, sk_M)`, X25519's scalar is `sk_X`, and it keeps `pk_X`. -/
def Expands (Xb : ℕ → ℕ) (DkHolds : MlDecapKey → MlEncapKey → 𝔹 1184 → 𝔹 2400 → Prop) (key : mid.xwing.DecapKey)
    (ek : mid.xwing.EncapKey) (sk : 𝔹 32) : Prop :=
  DkHolds key.mlkem ek.mlkem (expandDecapsulationKey Xb sk).pkM (expandDecapsulationKey Xb sk).skM ∧
    wordsNat key.x.val = numLE (expandDecapsulationKey Xb sk).skX ∧
    arr key.pk_x = (expandDecapsulationKey Xb sk).pkX

/-- `from_seed` draws `expanded(sk)`, SHAKE256's 96 bytes of the seed: ML-KEM-768's
key generation takes the first 64, and X25519's scalar is the rest. The
encapsulation key's bytes are the two public keys'. -/
theorem from_seed_eq (h : Runs) (h3 : RunsSha3) (seed : Std.Array U8 32#usize) :
    ∃ (s : Std.Array U8 64#usize) (x : Std.Array U8 32#usize),
      arr s = slice (expanded (arr seed)) 0 64 ∧ arr x = slice (expanded (arr seed)) 64 32 ∧
      mid.xwing.DecapKey.from_seed seed = (do
        let (mlkem, pk_m) ← mid.mlkem.DecapKey.keygen_internal operations s
        let x ← mid.x25519.PrivateKey.from_array x
        let pk ← mid.x25519.PrivateKey.public_key x
        let pk_x ← mid.x25519.PublicKey.as_bytes pk
        let (head, set_head) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (Std.Array.repeat 1216#usize 0#u8)
          { «end» := mid.xwing.MLKEM_KEY_LEN }
        let b ← mid.mlkem.EncapKey.as_bytes params pk_m
        let b ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice U8)) b ()
        let head ← core.slice.Slice.copy_from_slice core.marker.CopyU8 head b
        let (tail, set_tail) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) (set_head head)
          { start := mid.xwing.MLKEM_KEY_LEN }
        let tail ← core.slice.Slice.copy_from_slice core.marker.CopyU8 tail pk_x.to_slice
        ok ({ x, pk_x, mlkem }, { bytes := set_tail tail, pk_x, mlkem := pk_m })) := by
  obtain ⟨e, he⟩ := h.1
  have hR : 0 < (136#usize).val ∧ (136#usize).val ≤ 200 := by decide
  obtain ⟨sp, enew, hsp⟩ := returned (sponge_new_spec 136#usize (by decide) 31#u8)
  obtain ⟨sp1, eabsorb, hsp1⟩ := returned (sponge_absorb_spec h3 hR sp [] hsp seed.to_slice)
  obtain ⟨a, epad, ha⟩ := returned (padded_state_spec (by decide) sp1 _ hsp1)
  obtain ⟨⟨ss, out⟩, esqueeze, hol, hout, -⟩ := returned
    (squeeze_spec h3 hR { s := a } (Std.Array.repeat 96#usize 0#u8).to_slice)
  have hl : out.length = 96 := by simpa [Slice.length, Std.Array.val_to_slice] using hol
  have hex : arr (Std.Array.from_slice (Std.Array.repeat 96#usize 0#u8) out) = expanded (arr seed) := by
    apply vec_eq
    have hs := shake256_eq (bv seed.val) 96
    rw [arr_toList, Std.Array.from_slice_val _ _ hl, hout, ha, expanded,
      shake256_congr (arr seed) (toB (bv seed.val)) (by simp [arr_toList, toB])]
    erw [← hs]
    simp only [Std.Array.val_to_slice, List.nil_append, shake256, sponge]
    simp [Slice.length, Std.Array.val_to_slice]
    rfl
  obtain ⟨s, hs, copy_s⟩ := copy_head (Std.Array.repeat 64#usize 0#u8).to_slice
    (Std.Array.from_slice (Std.Array.repeat 96#usize 0#u8) out) 64#usize (by decide) (zeros_length _)
  obtain ⟨x, hx, copy_x⟩ := copy_tail (Std.Array.repeat 32#usize 0#u8).to_slice
    (Std.Array.from_slice (Std.Array.repeat 96#usize 0#u8) out) 64#usize (by decide) (zeros_length _)
  refine ⟨Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) s,
    Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) x, ?_, ?_, ?_⟩
  · rw [← hex]
    exact copied _ _ _ 0 (by decide) (by simpa using hs)
  · rw [← hex]
    refine copied _ _ _ 64 (by decide) ?_
    rw [hx, List.take_of_length_le (by simp)]
    rfl
  · unfold mid.xwing.DecapKey.from_seed mid.sha3.Sponge.finish
    simp only [he, enew, eabsorb, epad, mid.sha3.SqueezingSponge.new, esqueeze, lift, bind_ok,
      Std.Array.to_slice_mut, uncurry_apply_pair, copy_s, copy_x]

/-- `from_seed` is the draft's `expandDecapsulationKey`, given ML-KEM-768's
key generation from the seed's first 64 expanded bytes, with the encapsulation
key `GenerateKeyPairDerand` returns, `pk_M ‖ pk_X`. -/
theorem from_seed_spec (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (DkHolds : MlDecapKey → MlEncapKey → 𝔹 1184 → 𝔹 2400 → Prop) (EkHolds : MlEncapKey → 𝔹 1184 → Prop)
    (hp : PublicHolds DkHolds EkHolds) (seed : Std.Array U8 32#usize)
    (hkg : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 → KeygenHolds DkHolds s) :
    mid.xwing.DecapKey.from_seed seed ⦃ r =>
      Expands (cpuX25519Base o) DkHolds r.1 r.2 (arr seed) ∧
        EncapsAs EkHolds r.2 (publicKey (cpuX25519Base o) (arr seed)) ⦄ := by
  obtain ⟨s, xs, hs, hxs, heq⟩ := from_seed_eq h h3 seed
  rw [heq]
  have hk := hkg _ hs
  unfold KeygenHolds at hk
  step with hk as ⟨dk, ek, hdk⟩
  step with private_from_array_spec h _ as ⟨x, hx⟩
  step with public_key_spec h hi x as ⟨pk, hpk⟩
  step with as_bytes_spec h pk as ⟨pkx, hpkx⟩
  have hek := hp.1 _ _ _ _ hdk
  simp only [mid.xwing.MLKEM_KEY_LEN]
  step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 1216#usize 0#u8) { «end» := 1184#usize }
    (by decide) as ⟨s0, back0, _, hs0, hback0⟩
  step with hp.2 _ _ hek as ⟨b, hb⟩
  rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) b () =
    ok b.to_slice from rfl, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0 b.to_slice
    (by rw [hs0]; simp [Slice.length, Std.Array.val_to_slice]) as ⟨s1, hs1⟩
  step with Std.Array.index_mut_SliceIndexRangeFromUsizeSlice (back0 s1) { start := 1184#usize }
    (by decide) as ⟨s2, back2, _, hs2, hback2⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 pkx.to_slice
    (by rw [hs2]; simp [Slice.length, Std.Array.val_to_slice]) as ⟨s3, hs3⟩
  simp only [Expands, EncapsAs, publicKey, expandDecapsulationKey]
  generalize expanded (arr seed) = E at hs hxs ⊢
  have h0 : slice (slice E 0 64) 0 32 = slice E 0 32 := by
    apply vec_eq; simp [slice_toList, List.take_take]
  have h1 : slice (slice E 0 64) 32 32 = slice E 32 32 := by
    apply vec_eq; simp [slice_toList, List.drop_take, List.take_take]
  rw [hs, h0, h1] at hdk
  rw [hs, h0, h1] at hek hb
  have hX : arr pkx = x25519Base (cpuX25519Base o) (slice E 64 32) := by
    apply x25519Base_bytes
    rw [hpkx, hpk, hx, ← hxs, numLE_arr]
  refine ⟨⟨hdk, by rw [hx, ← hxs, numLE_arr], hX⟩, ?_, by rw [hX, slice_append_right], by rw [slice_append_left]; exact hek⟩
  apply vec_eq
  rw [arr_toList, hback2, hback0, hs1, hs3, Std.Array.val_to_slice, Std.Array.val_to_slice,
    two_copies _ _ _ 1184 b.length_eq (by rw [Std.Array.length_eq, Std.Array.length_eq]; rfl), bv_append,
    append_toList, ← hb, ← hX, arr_toList, arr_toList]

/-- `from_seed` diverges without failing when ML-KEM-768's key generation on
the seed's first 64 expanded bytes does. -/
theorem from_seed_div (h : Runs) (h3 : RunsSha3) (seed : Std.Array U8 32#usize)
    (hdiv : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 →
      mid.mlkem.DecapKey.keygen_internal operations s ⦃ _ => False ⦄div) :
    mid.xwing.DecapKey.from_seed seed ⦃ _ => False ⦄div := by
  obtain ⟨s, xs, hs, -, heq⟩ := from_seed_eq h h3 seed
  rw [heq]
  exact WP.dspec_bind (hdiv _ hs) (fun _ h => h.elim)

/-- A generated key's seed is the 32 bytes the random source drew, and the
key is its `expandDecapsulationKey`; a failed draw is refused. The draw itself
is outside the functional spec. -/
theorem generate_spec (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (DkHolds : MlDecapKey → MlEncapKey → 𝔹 1184 → 𝔹 2400 → Prop) (EkHolds : MlEncapKey → 𝔹 1184 → Prop)
    (hp : PublicHolds DkHolds EkHolds)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (hkg : ∀ u, r = .Ok u → ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (toVec 32 out.val (fillLength hfill))) 0 64 →
      KeygenHolds DkHolds s) :
    mid.xwing.DecapKey.generate ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ key ek seed, res = .Ok ((key, ek), seed) ∧ seed.val = out.val ∧
          Expands (cpuX25519Base o) DkHolds key ek (arr seed) ∧
          EncapsAs EkHolds ek (publicKey (cpuX25519Base o) (arr seed))
      | .Err _ => res = .Err .RngFailed ⦄ := by
  have hout : out.length = 32 := getrandom.fill_length hfill
  obtain ⟨e, he⟩ := h.1
  unfold mid.xwing.DecapKey.generate mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [he, lift, bind_ok, Std.Array.to_slice_mut, uncurry_apply_pair, hfill]
  rcases r with u | err
  · run_try
    simp only [low.ct.secret_slice, bind_ok, Aeneas.Std.Array.from_slice_self]
    have hval : (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out).val = out.val :=
      Std.Array.from_slice_val _ _ hout
    have harr : arr (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out) = toVec 32 out.val hout := by
      apply vec_eq; rw [arr_toList, hval]; simp [toVec]
    step with from_seed_spec h h3 hi DkHolds EkHolds hp _ (by rw [harr]; exact hkg u rfl) as ⟨p, hkey, hek⟩
    exact ⟨p.1, p.2, _, rfl, hval, hkey, hek⟩
  · run_try
    simp [mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- `generate` diverges without failing when the random draw succeeds and
ML-KEM-768's key generation on the drawn seed's first 64 expanded bytes does. -/
theorem generate_div (h : Runs) (h3 : RunsSha3)
    (u : Unit) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (.Ok u, out))
    (hdiv : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (toVec 32 out.val hout)) 0 64 →
      mid.mlkem.DecapKey.keygen_internal operations s ⦃ _ => False ⦄div) :
    mid.xwing.DecapKey.generate ⦃ _ => False ⦄div := by
  obtain ⟨e, he⟩ := h.1
  unfold mid.xwing.DecapKey.generate mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [he, lift, bind_ok, Std.Array.to_slice_mut, uncurry_apply_pair, hfill]
  run_try
  simp only [low.ct.secret_slice, bind_ok, Aeneas.Std.Array.from_slice_self]
  have harr : arr (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out) = toVec 32 out.val hout := by
    apply vec_eq; rw [arr_toList, Std.Array.from_slice_val _ _ hout]; simp [toVec]
  exact WP.dspec_bind (from_seed_div h h3 _ (by rw [harr]; exact hdiv)) (fun _ h => h.elim)

/-! ## Parsing -/

/-- ML-KEM-768's `from_bytes` of `b` accepts it exactly when FIPS 203's
encapsulation key check does, and its key then holds `b`. -/
def FromBytesHolds (EkHolds : MlEncapKey → 𝔹 1184 → Prop) (b : Std.Array U8 1184#usize) : Prop :=
  mid.mlkem.EncapKey.from_bytes operations b ⦃ r =>
    match r with
    | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (arr b) = true ∧ EkHolds ek (arr b)
    | .Err _ => Encaps.KeyCheck .ML_KEM_768 (arr b) = false ⦄

/-- `EncapKey::from_bytes` refuses all but 1,216 bytes, and of those accepts
exactly the ones whose first 1,184 pass ML-KEM-768's encapsulation key check,
whatever their last 32, X25519's. -/
theorem from_bytes_spec (h : Runs) (EkHolds : MlEncapKey → 𝔹 1184 → Prop) (input : Slice U8)
    (hfb : ∀ (_ : input.length = 1216) (b : Std.Array U8 1184#usize),
      b.val = input.val.take 1184 → FromBytesHolds EkHolds b) :
    mid.xwing.EncapKey.from_bytes input ⦃ r =>
      if hl : input.length = 1216 then
        match r with
        | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = true ∧
            EncapsAs EkHolds ek (toVec 1216 input.val hl)
        | .Err _ => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = false
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  obtain ⟨e, he⟩ := runs_public h
  unfold mid.xwing.EncapKey.from_bytes
  simp only [he, bind_ok, mid.xwing.MLKEM_KEY_LEN]
  obtain ⟨r, hr, hv⟩ := returned
    (core.array.TryFromArrayCopySlice.try_from.step 1216#usize core.marker.CopyU8 input)
  rw [hr, bind_ok]
  rcases r with a | _
  · obtain ⟨ha, hal⟩ := hv
    have hl : input.length = 1216 := by rw [Slice.length, ← ha]; exact hal
    obtain ⟨m, hm, copy_m⟩ := copy_head (Std.Array.repeat 1184#usize 0#u8).to_slice a 1184#usize (by decide) (zeros_length _)
    obtain ⟨x, hx, copy_x⟩ := copy_tail (Std.Array.repeat 32#usize 0#u8).to_slice a 1184#usize (by decide)
      (by rw [zeros_length]; decide)
    have hml : m.length = 1184 := by rw [Slice.length, hm, List.length_take, a.length_eq]; rfl
    run_try
    simp only [hl, ↓reduceDIte, lift, bind_ok, Std.Array.to_slice_mut, uncurry_apply_pair, copy_m, copy_x]
    have hb : arr a = toVec 1216 input.val hl := by apply vec_eq; rw [arr_toList, ha]; exact (toVec_toList _ _ _).symm
    have hf := hfb hl (Std.Array.from_slice (Std.Array.repeat 1184#usize 0#u8) m)
      (by rw [Std.Array.from_slice_val _ _ hml, hm, ha]; rfl)
    unfold FromBytesHolds at hf
    rw [copied _ a _ 0 (by decide) (by simpa using hm), hb] at hf
    step with hf as ⟨r, hr⟩
    rcases r with ek | err
    · run_try
      refine (WP.spec_ok _).2 ⟨hr.1, hb, ?_, hr.2⟩
      rw [copied _ a _ 1184 (by decide) (by rw [hx, List.take_of_length_le (by simp)]; rfl), hb]
      rfl
    · run_try
      exact (WP.spec_ok _).2 hr
  · have hl : ¬ input.length = 1216 := hv
    run_try
    simp [hl, mid.xwing.EncapKey.from_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorKeyFormatError.call_once]

/-- `EncapKey::from_bytes` diverges without failing on a 1,216-byte input when
ML-KEM-768's `from_bytes` on its first 1,184 bytes does. -/
theorem from_bytes_div (h : Runs) (input : Slice U8) (hl : input.length = 1216)
    (hdiv : ∀ b : Std.Array U8 1184#usize, b.val = input.val.take 1184 →
      mid.mlkem.EncapKey.from_bytes operations b ⦃ _ => False ⦄div) :
    mid.xwing.EncapKey.from_bytes input ⦃ _ => False ⦄div := by
  obtain ⟨e, he⟩ := runs_public h
  unfold mid.xwing.EncapKey.from_bytes
  simp only [he, bind_ok, mid.xwing.MLKEM_KEY_LEN]
  obtain ⟨a, hr, ha⟩ := returned (try_from_copy_ok 1216#usize core.marker.CopyU8 input hl)
  obtain ⟨a, rfl, ha⟩ := ha
  obtain ⟨m, hm, copy_m⟩ := copy_head (Std.Array.repeat 1184#usize 0#u8).to_slice a 1184#usize (by decide) (zeros_length _)
  have hml : m.length = 1184 := by rw [Slice.length, hm, List.length_take, a.length_eq]; rfl
  rw [hr, bind_ok]
  run_try
  simp only [lift, bind_ok, Std.Array.to_slice_mut, uncurry_apply_pair, copy_m]
  exact WP.dspec_bind (hdiv (Std.Array.from_slice (Std.Array.repeat 1184#usize 0#u8) m)
    (by rw [Std.Array.from_slice_val _ _ hml, hm, ha]; rfl)) (fun _ h => h.elim)

/-- `Ciphertext::from_slice` refuses all but 1,120 bytes, and keeps those. -/
theorem ciphertext_from_slice_spec (s : Slice U8) :
    mid.xwing.Ciphertext.from_slice s ⦃ r =>
      if s.length = 1120 then ∃ c, r = some c ∧ c.bytes.val = s.val else r = none ⦄ := by
  unfold mid.xwing.Ciphertext.from_slice
  step with core.array.TryFromArrayCopySlice.try_from.step 1120#usize core.marker.CopyU8 s as ⟨r, hr⟩
  rcases r with a | e
  · obtain ⟨ha, hal⟩ := hr
    have hs : s.length = 1120 := by simp [Slice.length, ← ha, hal]
    simp [hs, ha]
  · simp [hr]

/-! ## Encapsulation -/

/-- ML-KEM-768's `encaps_internal` from a key holding `E`, of the message `m`,
is FIPS 203's `ML-KEM.Encaps_internal(E, m)`: its shared secret, and the
ciphertext's bytes as `as_ref` returns them. -/
def EncapsHolds (EkHolds : MlEncapKey → 𝔹 1184 → Prop) (E : 𝔹 1184) (m : mid.mlkem.Message) : Prop :=
  ∀ ek, EkHolds ek E → mid.mlkem.EncapKey.encaps_internal operations ek m ⦃ r =>
    arr (n := 32#usize) r.1 = (Encaps_internal .ML_KEM_768 E (arr (n := 32#usize) m)).1 ∧
      mid.mlkem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref params r.2 ⦃ s =>
        bv s.val = (Encaps_internal .ML_KEM_768 E (arr (n := 32#usize) m)).2.toList ⦄ ⦄

/-- `encaps_internal` is the draft's `EncapsulateDerand` of the key's bytes
and `eseed`, past the encapsulation key check its parsing ran, given
ML-KEM-768's encapsulation of `eseed`'s first 32 bytes. The combiner takes
`ct_X` and `pk_X` as transmitted. -/
theorem encaps_internal_spec (h : Runs) (h3 : RunsSha3) (hb : CurveIfma o) (hi : CurveIfmaLadder o)
    (EkHolds : MlEncapKey → 𝔹 1184 → Prop) (ek : mid.xwing.EncapKey) (pk : 𝔹 1216)
    (hek : EncapsAs EkHolds ek pk) (eseed : Std.Array U8 64#usize)
    (hen : ∀ m : mid.mlkem.Message, arr (n := 32#usize) m = slice (arr eseed) 0 32 →
      EncapsHolds EkHolds (slice pk 0 1184) m) :
    mid.xwing.EncapKey.encaps_internal ek eseed ⦃ r =>
      (arr (n := 32#usize) r.1, arr r.2.bytes) = encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (arr eseed) ⦄ := by
  obtain ⟨-, hpkx, hekm⟩ := hek
  unfold mid.xwing.EncapKey.encaps_internal
  obtain ⟨m, hm, copy_m⟩ := copy_head (Std.Array.repeat 32#usize 0#u8).to_slice eseed 32#usize (by decide) (zeros_length _)
  obtain ⟨xs, hxs, copy_x⟩ := copy_tail (Std.Array.repeat 32#usize 0#u8).to_slice eseed 32#usize (by decide) (zeros_length _)
  simp only [lift, bind_ok, Std.Array.to_slice_mut, uncurry_apply_pair, copy_m, copy_x, mid.xwing.MLKEM_CIPHERTEXT_LEN,
    mid.mlkem.SharedSecret.Insts.CoreConvertAsRefArrayU832.as_ref]
  step with private_from_array_spec h _ as ⟨x, hx⟩
  step with public_key_spec h hb x as ⟨cpk, hcpk⟩
  step with as_bytes_spec h cpk as ⟨ctx, hctx⟩
  step with public_from_array_spec h _ as ⟨peer, hpeer⟩
  step with diffie_hellman_unchecked_spec h hi x peer as ⟨ssx, hssx⟩
  have hm : arr (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) m) = slice (arr eseed) 0 32 :=
    copied _ _ _ 0 (by decide) (by simpa using hm)
  have hek' : arr (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) xs) = slice (arr eseed) 32 32 (by simp) :=
    copied _ _ _ 32 (by decide) (by rw [hxs, List.take_of_length_le (by simp)]; rfl)
  step with hen _ hm ek.mlkem hekm as ⟨ssm, ctm, hr1, hr2⟩
  step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 1120#usize 0#u8) { «end» := 1088#usize }
    (by decide) as ⟨s0, back0, _, hs0, hback0⟩
  step with hr2 as ⟨s, hs⟩
  have hl : s.length = 1088 := by
    have := congrArg List.length hs
    rw [bv_length, Vector.length_toList] at this
    exact this
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0 s (by rw [hs0, hl]) as ⟨s1, hs1⟩
  step with Std.Array.index_mut_SliceIndexRangeFromUsizeSlice (back0 s1) { start := 1088#usize }
    (by decide) as ⟨s2, back2, _, hs2, hback2⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 ctx.to_slice
    (by rw [hs2]; simp [Slice.length, Std.Array.val_to_slice]) as ⟨s3, hs3⟩
  step with combiner_spec h3 ssm ssx ctx ek.pk_x as ⟨ss, hss⟩
  rw [hm] at hr1 hs
  simp only [encapsulateChecked]
  have hctx' : arr ctx = x25519Base (cpuX25519Base o) (slice (arr eseed) 32 32 (by simp)) := by
    apply x25519Base_bytes
    rw [hctx, hcpk, hx, ← numLE_arr, hek']
  have hssx' : arr ssx = x25519 (cpuX25519 o) (slice (arr eseed) 32 32 (by simp)) (slice pk 1184 32) := by
    apply x25519_bytes
    rw [hssx, hx, hpeer, ← numLE_arr, ← numLE_arr, hek', hpkx]
  refine Prod.ext ?_ ?_
  · simp only
    rw [hss, hr1, hssx', hctx', hpkx]
  · apply vec_eq
    simp only [arr_toList, hback2, hback0, hs1, hs3, Std.Array.val_to_slice]
    rw [two_copies _ _ _ 1088 hl (by rw [Std.Array.length_eq, Std.Array.length_eq]; rfl), bv_append, hs,
      append_toList, ← hctx', arr_toList]

/-- The draft's `EncapsulateDerand` of a key that passed the encapsulation key
check is `encapsulateChecked`. -/
theorem encapsulateDerand_of_check (X : ℕ → ℕ → ℕ) (Xb : ℕ → ℕ) (pk : 𝔹 1216) (eseed : 𝔹 64)
    (hc : Encaps.KeyCheck .ML_KEM_768 (slice pk 0 1184) = true) :
    encapsulateDerand X Xb pk eseed = some (encapsulateChecked X Xb pk eseed) := by
  simp [encapsulateDerand, hc]

/-- `encaps` encapsulates the 64 bytes the random source drew as `eseed`; a
failed draw is refused. The draw itself is outside the functional spec. -/
theorem encaps_spec (h : Runs) (h3 : RunsSha3) (hb : CurveIfma o) (hi : CurveIfmaLadder o)
    (EkHolds : MlEncapKey → 𝔹 1184 → Prop) (ek : mid.xwing.EncapKey) (pk : 𝔹 1216)
    (hek : EncapsAs EkHolds ek pk)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hen : ∀ m : mid.mlkem.Message, arr (n := 32#usize) m = slice (toVec 64 out.val (fillLength hfill)) 0 32 →
      EncapsHolds EkHolds (slice pk 0 1184) m) :
    mid.xwing.EncapKey.encaps ek ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ ss ct, res = .Ok (ss, ct) ∧
          (arr (n := 32#usize) ss, arr ct.bytes) = encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (toVec 64 out.val (fillLength hfill))
      | .Err _ => res = .Err .RngFailed ⦄ := by
  have hout : out.length = 64 := getrandom.fill_length hfill
  obtain ⟨e, he⟩ := h.1
  unfold mid.xwing.EncapKey.encaps mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [he, lift, bind_ok, Std.Array.to_slice_mut, uncurry_apply_pair, hfill]
  rcases r with _ | err
  · run_try
    have harr : arr (Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) out) = toVec 64 out.val hout := by
      apply vec_eq; rw [arr_toList, Std.Array.from_slice_val _ _ hout]; simp [toVec]
    step with encaps_internal_spec h h3 hb hi EkHolds ek pk hek _ (by rw [harr]; exact hen) as ⟨p, hp⟩
    obtain ⟨ss, ct⟩ := p
    rw [harr] at hp
    exact ⟨ss, ct, rfl, hp⟩
  · run_try
    simp [mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-! ## Decapsulation -/

/-- ML-KEM-768's `Ciphertext::from_slice` of 1,088 bytes is a ciphertext
holding them. -/
def CiphertextHolds (CtHolds : MlCiphertext → 𝔹 1088 → Prop) : Prop :=
  ∀ (s : Slice U8) (hs : s.length = 1088), mid.mlkem.Ciphertext.from_slice params s ⦃ o =>
    ∃ c, o = some c ∧ CtHolds c (toVec 1088 s.val hs) ⦄

/-- ML-KEM-768's `decaps` of keys holding `(E, D)` and a ciphertext holding
`C` is FIPS 203's `ML-KEM.Decaps_internal(D, C)`, implicit rejection
included. -/
def DecapsHolds (DkHolds : MlDecapKey → MlEncapKey → 𝔹 1184 → 𝔹 2400 → Prop) (CtHolds : MlCiphertext → 𝔹 1088 → Prop) :
    Prop :=
  ∀ dk ek E D c C, DkHolds dk ek E D → CtHolds c C → mid.mlkem.DecapKey.decaps operations dk ek c ⦃ k =>
    arr (n := 32#usize) k = Decaps_internal .ML_KEM_768 D C ⦄

/-- `decaps` of every ciphertext is the draft's `Decapsulate` with the seed
`sk` the key expands, an implicitly rejected ML-KEM half and an X25519 share
of small order included. The combiner takes `ct_X` as transmitted. -/
theorem decaps_spec (h : Runs) (h3 : RunsSha3) (hi : CurveIfmaLadder o)
    (DkHolds : MlDecapKey → MlEncapKey → 𝔹 1184 → 𝔹 2400 → Prop) (CtHolds : MlCiphertext → 𝔹 1088 → Prop)
    (hc : CiphertextHolds CtHolds) (hd : DecapsHolds DkHolds CtHolds) (key : mid.xwing.DecapKey)
    (ek : mid.xwing.EncapKey) (sk : 𝔹 32) (hk : Expands (cpuX25519Base o) DkHolds key ek sk) (c : mid.xwing.Ciphertext) :
    mid.xwing.DecapKey.decaps key ek c ⦃ ss =>
      arr (n := 32#usize) ss = decapsulate (cpuX25519 o) (cpuX25519Base o) (arr c.bytes) sk ⦄ := by
  obtain ⟨e, he⟩ := h.1
  obtain ⟨hdk, hx, hpk⟩ := hk
  obtain ⟨xs, hxs, copy_x⟩ := copy_tail (Std.Array.repeat 32#usize 0#u8).to_slice c.bytes 1088#usize (by decide)
    (by simp [Slice.length, Std.Array.val_to_slice])
  obtain ⟨cm, ecm, hcm, hcml⟩ := returned
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 1088#usize } c.bytes.to_slice
      (by simp [Slice.length, Std.Array.val_to_slice]))
  unfold mid.xwing.DecapKey.decaps mid.xwing.Ciphertext.mlkem
  simp only [he, lift, bind_ok, Std.Array.to_slice_mut, uncurry_apply_pair, mid.xwing.MLKEM_CIPHERTEXT_LEN, copy_x,
    Std.Array.index_SliceIndexRangeToUsizeSlice, ecm,
    mid.mlkem.SharedSecret.Insts.CoreConvertAsRefArrayU832.as_ref]
  step with hc _ hcml as ⟨oc, ct, hoc, hct⟩
  simp only [hoc, core.option.Option.expect, Result.ofOption, bind_ok]
  step with hd _ _ _ _ _ _ hdk hct as ⟨ssm, hssm⟩
  step with public_from_array_spec h _ as ⟨peer, hpeer⟩
  step with diffie_hellman_unchecked_spec h hi key.x peer as ⟨ssx, hssx⟩
  step with combiner_spec h3 ssm ssx _ key.pk_x as ⟨ss, hss⟩
  have hctm : toVec 1088 cm.val hcml = slice (arr c.bytes) 0 1088 := by
    apply vec_eq
    rw [slice_toList, arr_toList, toVec_toList, hcm]
    simp [Std.Array.val_to_slice, bv_take]
  have hctx : arr (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) xs) = slice (arr c.bytes) 1088 32 :=
    copied _ _ _ 1088 (by decide) (by rw [hxs, List.take_of_length_le (by simp)]; rfl)
  rw [hctm] at hssm
  simp only [decapsulate]
  generalize expandDecapsulationKey (cpuX25519Base o) sk = E at hssm hx hpk ⊢
  have hssx' : arr ssx = x25519 (cpuX25519 o) E.skX (slice (arr c.bytes) 1088 32) := by
    apply x25519_bytes
    rw [hssx, hx, hpeer, ← numLE_arr, hctx]
  rw [hss, hssm, hctx, hpk, hssx']

/-! ## `impl Algorithm for XWing`

What `high::kem`'s generic keys call for X-Wing, in the draft's terms. -/

/-- `XWing::generate`: a fresh seed, which the key keeps, and its
`expandDecapsulationKey`; it diverges where ML-KEM-768's key generation
does. -/
theorem xwing_generate (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (DkHolds : MlDecapKey → MlEncapKey → 𝔹 1184 → 𝔹 2400 → Prop) (EkHolds : MlEncapKey → 𝔹 1184 → Prop)
    (hp : PublicHolds DkHolds EkHolds)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    ((∀ u, r = .Ok u → ∀ s : Std.Array U8 64#usize,
        arr s = slice (expanded (toVec 32 out.val (fillLength hfill))) 0 64 → KeygenHolds DkHolds s) →
      inst.generate () ⦃ res =>
        match (generalizing := false) r with
        | .Ok _ => ∃ key ek seed, res = .Ok ((key, ek), seed) ∧ seed.val = out.val ∧
            Expands (cpuX25519Base o) DkHolds key ek (arr seed) ∧
            EncapsAs EkHolds ek (publicKey (cpuX25519Base o) (arr seed))
        | .Err _ => res = .Err .RngFailed ⦄) ∧
    (∀ u, r = .Ok u → (∀ s : Std.Array U8 64#usize,
        arr s = slice (expanded (toVec 32 out.val (fillLength hfill))) 0 64 →
          mid.mlkem.DecapKey.keygen_internal operations s ⦃ _ => False ⦄div) →
      inst.generate () ⦃ _ => False ⦄div) :=
  ⟨generate_spec h h3 hi DkHolds EkHolds hp r out hfill,
    fun u hu hdiv => by subst hu; exact generate_div h h3 u out (fillLength hfill) hfill hdiv⟩

/-- `XWing::from_seed`: the draft's `expandDecapsulationKey`, and
`GenerateKeyPairDerand`'s encapsulation key. -/
theorem xwing_from_seed (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (DkHolds : MlDecapKey → MlEncapKey → 𝔹 1184 → 𝔹 2400 → Prop) (EkHolds : MlEncapKey → 𝔹 1184 → Prop)
    (hp : PublicHolds DkHolds EkHolds) (seed : Std.Array U8 32#usize)
    (hkg : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 → KeygenHolds DkHolds s) :
    inst.from_seed () seed ⦃ r =>
      Expands (cpuX25519Base o) DkHolds r.1 r.2 (arr seed) ∧
        EncapsAs EkHolds r.2 (publicKey (cpuX25519Base o) (arr seed)) ⦄ :=
  from_seed_spec h h3 hi DkHolds EkHolds hp seed hkg

theorem xwing_from_seed_div (h : Runs) (h3 : RunsSha3) (seed : Std.Array U8 32#usize)
    (hdiv : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 →
      mid.mlkem.DecapKey.keygen_internal operations s ⦃ _ => False ⦄div) :
    inst.from_seed () seed ⦃ _ => False ⦄div :=
  from_seed_div h h3 seed hdiv

/-- `XWing::encapsulation_key_bytes`: the 1,216 bytes the key holds. -/
theorem xwing_encapsulation_key_bytes (EkHolds : MlEncapKey → 𝔹 1184 → Prop) (ek : mid.xwing.EncapKey)
    (pk : 𝔹 1216) (hek : EncapsAs EkHolds ek pk) :
    inst.encapsulation_key_bytes () ek ⦃ b => bv b.val = pk.toList ⦄ := by
  change (do let a ← mid.xwing.EncapKey.as_bytes ek; ok a.to_slice) ⦃ _ => _ ⦄
  simp only [mid.xwing.EncapKey.as_bytes, bind_ok, WP.spec_ok, Std.Array.val_to_slice]
  rw [← hek.1, arr_toList]

/-- `XWing::parse_encapsulation_key`: 1,216 bytes whose ML-KEM-768 half
passes FIPS 203's encapsulation key check, any X25519 half. -/
theorem xwing_parse_encapsulation_key (h : Runs) (EkHolds : MlEncapKey → 𝔹 1184 → Prop) (input : Slice U8)
    (hfb : ∀ (_ : input.length = 1216) (b : Std.Array U8 1184#usize),
      b.val = input.val.take 1184 → FromBytesHolds EkHolds b) :
    inst.parse_encapsulation_key () input ⦃ r =>
      if hl : input.length = 1216 then
        match r with
        | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = true ∧
            EncapsAs EkHolds ek (toVec 1216 input.val hl)
        | .Err _ => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = false
      else r = .Err (.KeyRejected .WrongLength) ⦄ :=
  from_bytes_spec h EkHolds input hfb

theorem xwing_parse_encapsulation_key_div (h : Runs) (input : Slice U8) (hl : input.length = 1216)
    (hdiv : ∀ b : Std.Array U8 1184#usize, b.val = input.val.take 1184 →
      mid.mlkem.EncapKey.from_bytes operations b ⦃ _ => False ⦄div) :
    inst.parse_encapsulation_key () input ⦃ _ => False ⦄div :=
  from_bytes_div h input hl hdiv

/-- `XWing::encapsulate`: the draft's `Encapsulate`, `EncapsulateDerand` of
the key and the 64 bytes the random source drew; a failed draw is refused. -/
theorem xwing_encapsulate (h : Runs) (h3 : RunsSha3) (hb : CurveIfma o) (hi : CurveIfmaLadder o)
    (EkHolds : MlEncapKey → 𝔹 1184 → Prop) (ek : mid.xwing.EncapKey) (pk : 𝔹 1216)
    (hek : EncapsAs EkHolds ek pk)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hen : ∀ m : mid.mlkem.Message, arr (n := 32#usize) m = slice (toVec 64 out.val (fillLength hfill)) 0 32 →
      EncapsHolds EkHolds (slice pk 0 1184) m) :
    inst.encapsulate () ek ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ ss ct, res = .Ok (ss, ct) ∧
          (arr (n := 32#usize) ss, arr ct.bytes) = encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (toVec 64 out.val (fillLength hfill))
      | .Err _ => res = .Err .RngFailed ⦄ :=
  encaps_spec h h3 hb hi EkHolds ek pk hek r out hfill hen

/-- `XWing::parse_ciphertext`: any 1,120 bytes, and nothing else. -/
theorem xwing_parse_ciphertext (s : Slice U8) :
    inst.parse_ciphertext () s ⦃ r =>
      if s.length = 1120 then ∃ c, r = some c ∧ c.bytes.val = s.val else r = none ⦄ :=
  ciphertext_from_slice_spec s

/-- `XWing::decapsulate`: the draft's `Decapsulate` of every ciphertext under
the seed the key expands. -/
theorem xwing_decapsulate (h : Runs) (h3 : RunsSha3) (hi : CurveIfmaLadder o)
    (DkHolds : MlDecapKey → MlEncapKey → 𝔹 1184 → 𝔹 2400 → Prop) (CtHolds : MlCiphertext → 𝔹 1088 → Prop)
    (hc : CiphertextHolds CtHolds) (hd : DecapsHolds DkHolds CtHolds) (key : mid.xwing.DecapKey)
    (ek : mid.xwing.EncapKey) (sk : 𝔹 32) (hk : Expands (cpuX25519Base o) DkHolds key ek sk)
    (c : mid.xwing.Ciphertext) :
    inst.decapsulate () key ek c ⦃ ss =>
      arr (n := 32#usize) ss = decapsulate (cpuX25519 o) (cpuX25519Base o) (arr c.bytes) sk ⦄ :=
  decaps_spec h h3 hi DkHolds CtHolds hc hd key ek sk hk c

/-! ## The generic KEM wrappers with X-Wing

These proofs use the same component contracts and include the cached public
key that the generic constructor builds. -/

variable (DkHolds : MlDecapKey → MlEncapKey → 𝔹 1184 → 𝔹 2400 → Prop)
  (EkHolds : MlEncapKey → 𝔹 1184 → Prop)

/-- The wrapper holds the expanded key, its cached public key, and its seed.
Seed presence is independent of the seed's bytes. -/
structure KeyAs (Xb : ℕ → ℕ) (key : DecapsulationKey)
    (seed : Std.Array U8 32#usize) : Prop where
  expanded : Expands Xb DkHolds key.key key.public.key (arr seed)
  cached : EncapsAs EkHolds key.public.key (publicKey Xb (arr seed))
  seed_held : key.seed.held = 1#u64
  seed_bytes : key.seed.bytes = seed

theorem seed_inst : inst.midmlkemFixedArraySelf_SeedU8Inst =
    Array.Insts.RindMidMlkemFixedArray 32#usize core.marker.CopyU8 core.fmt.DebugU8 := rfl

theorem from_parts_spec (Xb : ℕ → ℕ) (pair : mid.xwing.DecapKey × mid.xwing.EncapKey) (seed : Std.Array U8 32#usize)
    (hk : Expands Xb DkHolds pair.1 pair.2 (arr seed)) (hek : EncapsAs EkHolds pair.2 (publicKey Xb (arr seed))) :
    high.kem.DecapsulationKey.from_parts inst pair (some seed) ⦃ k =>
      KeyAs DkHolds EkHolds Xb k seed ⦄ := by
  obtain ⟨key, ek⟩ := pair
  unfold high.kem.DecapsulationKey.from_parts
  simp [core.convert.FromU64Bool, core.convert.num.FromU64Bool.from]
  exact ⟨hk, hek, rfl, rfl⟩

/-- `DecapsulationKey::generate` expands the drawn seed and builds the cached
public key, or returns the random source's failure. -/
theorem generate_api (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (hp : PublicHolds DkHolds EkHolds)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (hkg : ∀ u, r = .Ok u → ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (toVec 32 out.val hout)) 0 64 →
      KeygenHolds DkHolds s) :
    high.kem.DecapsulationKey.generate inst ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ key seed, res = .Ok key ∧ seed.val = out.val ∧
          KeyAs DkHolds EkHolds (cpuX25519Base o) key seed
      | .Err _ => res = .Err .RngFailed ⦄ := by
  unfold high.kem.DecapsulationKey.generate
  step with (xwing_generate h h3 hi DkHolds EkHolds hp r out hfill).1 hkg as ⟨res, hres⟩
  rcases r with _ | err
  · obtain ⟨key, ek, seed, rfl, hbytes, hkey, hek⟩ := hres
    run_try
    refine WP.spec_bind (from_parts_spec DkHolds EkHolds _ (key, ek) seed hkey hek) fun k hk => ?_
    exact (WP.spec_ok _).2 ⟨k, seed, rfl, hbytes, hk⟩
  · subst hres
    run_try
    exact (WP.spec_ok _).2 rfl

theorem generate_api_div (h : Runs) (h3 : RunsSha3)
    (u : Unit) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (.Ok u, out))
    (hdiv : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (toVec 32 out.val hout)) 0 64 →
      mid.mlkem.DecapKey.keygen_internal operations s ⦃ _ => False ⦄div) :
    high.kem.DecapsulationKey.generate inst ⦃ _ => False ⦄div := by
  unfold high.kem.DecapsulationKey.generate
  exact WP.dspec_bind (show inst.generate () ⦃ _ => False ⦄div from generate_div h h3 u out hout hfill hdiv)
    fun _ h => h.elim

/-- `DecapsulationKey::from_seed` accepts every 32-byte seed and holds its
expansion and cached public key. -/
theorem from_seed_api (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (hp : PublicHolds DkHolds EkHolds) (input : Slice U8)
    (hkg : ∀ (seed : Std.Array U8 32#usize), seed.val = input.val →
      ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 → KeygenHolds DkHolds s) :
    high.kem.DecapsulationKey.from_seed inst input ⦃ res =>
      if input.length = 32 then ∃ key seed, res = .Ok key ∧ seed.val = input.val ∧
        KeyAs DkHolds EkHolds (cpuX25519Base o) key seed
      else res = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.kem.DecapsulationKey.from_seed
  by_cases hl : input.length = 32
  · rw [seed_inst, mid.mlkem.array_from_slice]
    simp -proj only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ite_true, bind_ok]
    let seed := Std.Array.make 32#usize input.val hl
    have hbytes : seed.val = input.val := Std.Array.make_val _ _ _
    run_try
    refine WP.spec_bind (xwing_from_seed h h3 hi DkHolds EkHolds hp seed (hkg seed hbytes)) fun p hk => ?_
    refine WP.spec_bind (from_parts_spec DkHolds EkHolds _ p seed hk.1 hk.2) fun k hp => ?_
    exact (WP.spec_ok _).2 ⟨k, seed, rfl, hbytes, hp⟩
  · rw [seed_inst, mid.mlkem.array_from_slice]
    simp -proj only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, bind_ok]
    run_try
    exact (WP.spec_ok _).2 rfl

theorem from_seed_api_div (h : Runs) (h3 : RunsSha3) (input : Slice U8) (hl : input.length = 32)
    (hdiv : ∀ (seed : Std.Array U8 32#usize), seed.val = input.val →
      ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 →
        mid.mlkem.DecapKey.keygen_internal operations s ⦃ _ => False ⦄div) :
    high.kem.DecapsulationKey.from_seed inst input ⦃ _ => False ⦄div := by
  unfold high.kem.DecapsulationKey.from_seed
  rw [seed_inst, mid.mlkem.array_from_slice]
  simp -proj only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, bind_ok]
  let seed := Std.Array.make 32#usize input.val hl
  have hbytes : seed.val = input.val := Std.Array.make_val _ _ _
  run_try
  exact WP.dspec_bind (xwing_from_seed_div h h3 seed (hdiv seed hbytes)) (fun _ h => h.elim)

/-- Seed export returns the exact seed, including an all-zero one. -/
theorem to_seed_api (h : Runs) (held : low.entry.Entry.assert_secret_held = ok ()) (Xb : ℕ → ℕ)
    (key : DecapsulationKey) (seed : Std.Array U8 32#usize)
    (hk : KeyAs DkHolds EkHolds Xb key seed) :
    high.kem.DecapsulationKey.to_seed inst key = ok (some seed) := by
  obtain ⟨e, he⟩ := h.1
  have hc : inst.midmlkemFixedArraySelf_SeedU8Inst.corecloneCloneInst.clone seed = ok seed :=
    mid.mlkem.array_clone _ _ _ (fun _ => rfl) seed
  unfold high.kem.DecapsulationKey.to_seed
  rw [hk.seed_held, hk.seed_bytes, ite_eq_right (by decide), he, bind_ok, held, bind_ok, hc, bind_ok]

/-- The public-key accessor returns the cached key's draft bytes. -/
theorem public_key_api (Xb : ℕ → ℕ)
    (key : DecapsulationKey) (seed : Std.Array U8 32#usize)
    (hk : KeyAs DkHolds EkHolds Xb key seed) :
    (do
      let pk ← high.kem.DecapsulationKey.public_key inst key
      high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref inst pk) ⦃ b =>
        bv b.val = (publicKey Xb (arr seed)).toList ⦄ := by
  simpa -proj only [high.kem.DecapsulationKey.public_key, high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref, bind_ok]
    using xwing_encapsulation_key_bytes EkHolds key.public.key _ hk.cached

/-- The generic constructor performs X-Wing's exact key length and modulus checks. -/
theorem encapsulation_key_new (h : Runs) (input : Slice U8)
    (hfb : ∀ (_ : input.length = 1216) (b : Std.Array U8 1184#usize),
      b.val = input.val.take 1184 → FromBytesHolds EkHolds b) :
    high.kem.EncapsulationKey.new inst input ⦃ r =>
      if hl : input.length = 1216 then
        match (generalizing := false) r with
        | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = true ∧
            EncapsAs EkHolds ek.key (toVec 1216 input.val hl)
        | .Err _ => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = false
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.kem.EncapsulationKey.new
  step with xwing_parse_encapsulation_key h EkHolds input hfb as ⟨r, hr⟩
  by_cases hl : input.length = 1216
  · cases r <;> run_try <;> simpa [hl] using hr
  · simp only [hl, ↓reduceDIte] at hr ⊢
    subst hr
    run_try
    exact (WP.spec_ok _).2 rfl

theorem encapsulation_key_new_div (h : Runs) (input : Slice U8) (hl : input.length = 1216)
    (hdiv : ∀ b : Std.Array U8 1184#usize, b.val = input.val.take 1184 →
      mid.mlkem.EncapKey.from_bytes operations b ⦃ _ => False ⦄div) :
    high.kem.EncapsulationKey.new inst input ⦃ _ => False ⦄div := by
  unfold high.kem.EncapsulationKey.new
  exact WP.dspec_bind (xwing_parse_encapsulation_key_div h input hl hdiv) (fun _ h => h.elim)

/-- The X25519 prefix finishes before ML-KEM samples a received key's matrix. -/
theorem encapsulate_api_div (h : Runs) (hb : CurveIfma o) (hi : CurveIfmaLadder o)
    (ek : EncapsulationKey) (out : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (.Ok (), out))
    (hd : ∀ m, mid.mlkem.EncapKey.encaps_internal operations ek.key.mlkem m ⦃ _ => False ⦄div) :
    high.kem.EncapsulationKey.encapsulate inst ek ⦃ _ => False ⦄div := by
  unfold high.kem.EncapsulationKey.encapsulate
  suffices inst.encapsulate () ek.key ⦃ _ => False ⦄div from
    WP.dspec_bind this (fun _ hf => hf.elim)
  change mid.xwing.EncapKey.encaps ek.key ⦃ _ => False ⦄div
  obtain ⟨e, he⟩ := h.1
  unfold mid.xwing.EncapKey.encaps mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [he, lift, bind_ok, Std.Array.to_slice_mut, uncurry_apply_pair, hfill]
  run_try
  unfold mid.xwing.EncapKey.encaps_internal
  obtain ⟨m, _, copy_m⟩ := copy_head (Std.Array.repeat 32#usize 0#u8).to_slice
    (Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) out) 32#usize (by decide) (zeros_length _)
  obtain ⟨xs, _, copy_x⟩ := copy_tail (Std.Array.repeat 32#usize 0#u8).to_slice
    (Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) out) 32#usize (by decide) (zeros_length _)
  simp only [lift, bind_ok, Std.Array.to_slice_mut, uncurry_apply_pair, copy_m, copy_x]
  step with private_from_array_spec h _ as ⟨x, _⟩
  step with public_key_spec h hb x as ⟨cpk, _⟩
  step with as_bytes_spec h cpk as ⟨_, _⟩
  step with public_from_array_spec h _ as ⟨peer, _⟩
  step with diffie_hellman_unchecked_spec h hi x peer as ⟨_, _⟩
  step with hd _ as ⟨_, hf⟩

theorem encapsulate_api (h : Runs) (h3 : RunsSha3) (hb : CurveIfma o) (hi : CurveIfmaLadder o)
    (ek : EncapsulationKey) (pk : 𝔹 1216) (hek : EncapsAs EkHolds ek.key pk)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hen : ∀ m : mid.mlkem.Message, arr (n := 32#usize) m = slice (toVec 64 out.val hout) 0 32 →
      EncapsHolds EkHolds (slice pk 0 1184) m) :
    high.kem.EncapsulationKey.encapsulate inst ek ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ ct ss, res = .Ok (ct, ss) ∧
          (arr (n := 32#usize) ss, arr ct.bytes) = encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (toVec 64 out.val hout)
      | .Err _ => res = .Err .RngFailed ⦄ := by
  unfold high.kem.EncapsulationKey.encapsulate
  step with xwing_encapsulate h h3 hb hi EkHolds ek.key pk hek r out hfill hen as ⟨res, hres⟩
  rcases r with _ | err
  · obtain ⟨ss, ct, rfl, hss⟩ := hres
    run_try
    exact (WP.spec_ok _).2 ⟨ct, ss, rfl, hss⟩
  · subst hres
    run_try
    exact (WP.spec_ok _).2 rfl

/-- The public constructor accepts exactly 1,120 bytes and keeps them. -/
theorem ciphertext_new (s : Slice U8) : high.kem.Ciphertext.new inst s ⦃ r =>
    if s.length = 1120 then ∃ c, r = .Ok c ∧ c.bytes.val = s.val else r = .Err .WrongLength ⦄ := by
  unfold high.kem.Ciphertext.new
  step with xwing_parse_ciphertext s as ⟨r, hr⟩
  by_cases hl : s.length = 1120
  · simp only [hl, ↓reduceIte] at hr ⊢
    obtain ⟨c, rfl, hc⟩ := hr
    run_try
    simp only [high.kem.Ciphertext.constructor, P.Insts.CoreOpsFunctionFnOnceTupleClause0_CiphertextCiphertext.call_once]
    run_try
    exact (WP.spec_ok _).2 ⟨c, rfl, hc⟩
  · simp only [hl, ↓reduceIte] at hr ⊢
    subst hr
    run_try
    exact (WP.spec_ok _).2 rfl

end XWing

end rind.x86_64
