module
public import Rind.X86_64.MlKemKeygen.Matrix
-- COPY-BEGIN assembly
public import Rind.X86_64.MlKemKeygenRow
-- COPY-END assembly
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.x86_64.mlkem

/-!
# K-PKE's key generation on x86_64

`DecapKey::kpke_keygen` for each parameter set, over `MlKemPoly`'s vector specs,
`MlKemCbd`'s noise, `MlKemSample`'s matrix, and SHA-3's contexts: it is
`K-PKE.KeyGen` (`kpke_keygen_fips`), and the encapsulation key it returns
holds its hash and the decoded form `kpke_encrypt_fips` takes. Like
`decoded_new_spec`, it returns `K-PKE.KeyGen` when `SampleNTT` finishes on
every matrix input (`Halts`), and diverges without failing or panicking
otherwise.
-/

namespace rind.x86_64

namespace MlKemKeygen

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample
open MlKemCbd (cbd cbd2 get3 sample_poly_cbd_spec toVec_toList)
open low.generic.mlkem (MlkemMulCache)
open MlKemTail (u8_bv)

/-! ## FIPS 203's `K-PKE.KeyGen`

`K-PKE.KeyGen` for each set, unrolled to the bytes of its keys, as
`encrypt_eq` unrolls `K-PKE.Encrypt`. -/

open scoped Spec.Notations

/-- `K-PKE.KeyGen`'s `(ρ, σ)`: `G(d ‖ k)`. -/
abbrev kgG (ps : ParameterSet) (d : 𝔹 32) : 𝔹 32 × 𝔹 32 := G (d ‖ #v[((k ps : ℕ) : Byte)])

/-- `K-PKE.KeyGen`'s `ŝ`, polynomial `j`, from `σ`. -/
def kgS (ps : ParameterSet) (σ : 𝔹 32) (j : ℕ) : Polynomial := NTT (SamplePolyCBD (PRF (η₁ ps) σ (j : Byte)))

/-- `K-PKE.KeyGen`'s `t̂`, polynomial `i`, from `ρ` and `σ`: row `i` of `Â`
times `ŝ`, plus `ê`'s polynomial `i`. -/
def kgT (ps : ParameterSet) (ρ σ : 𝔹 32) (i : ℕ) : Polynomial :=
  dot (k ps) (fun j => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])) (kgS ps σ) +
    NTT (SamplePolyCBD (PRF (η₁ ps) σ ((k ps + i : ℕ) : Byte)))

/-- The bytes of `ByteEncode_12` of `n` polynomials. -/
def enc12 (n : ℕ) (F : ℕ → Polynomial) : List Byte :=
  (List.range n).flatMap fun j => (ByteEncode 12 (F j)).toList

-- Keep ByteEncode symbolic while reassociating the flattened lists.
private theorem flatten2 {α : Type} {n : ℕ} (f : α → Vector Byte n) (v : Vector α 2) :
    ((v.map f).flatten).toList =
      (f v[0]).toList ++ (f v[1]).toList := by
  have h := toList2 (v.map f)
  simp only [Vector.toList, Vector.flatten, Array.toList_flatten, Array.toList_map, List.map_map] at h ⊢
  rw [h]
  simp [Vector.getElem_map]

theorem encode12_2 (v : PolyVector q (k .ML_KEM_512)) :
    (PolyVector.ByteEncode 12 v (by omega)).toList =
      (ByteEncode 12 v[0] (by omega)).toList ++ (ByteEncode 12 v[1] (by omega)).toList :=
  flatten2 (fun x => ByteEncode 12 x (by omega)) v

private theorem flatten3 {α : Type} {n : ℕ} (f : α → Vector Byte n) (v : Vector α 3) :
    ((v.map f).flatten).toList =
      (f v[0]).toList ++ (f v[1]).toList ++
        (f v[2]).toList := by
  have h := toList3 (v.map f)
  simp only [Vector.toList, Vector.flatten, Array.toList_flatten, Array.toList_map, List.map_map] at h ⊢
  rw [h]
  simp [Vector.getElem_map]

theorem encode12_3 (v : PolyVector q (k .ML_KEM_768)) :
    (PolyVector.ByteEncode 12 v (by omega)).toList =
      (ByteEncode 12 v[0] (by omega)).toList ++ (ByteEncode 12 v[1] (by omega)).toList ++
        (ByteEncode 12 v[2] (by omega)).toList :=
  flatten3 (fun x => ByteEncode 12 x (by omega)) v

private theorem flatten4 {α : Type} {n : ℕ} (f : α → Vector Byte n) (v : Vector α 4) :
    ((v.map f).flatten).toList =
      (f v[0]).toList ++ (f v[1]).toList ++
        (f v[2]).toList ++ (f v[3]).toList := by
  have h := toList4 (v.map f)
  simp only [Vector.toList, Vector.flatten, Array.toList_flatten, Array.toList_map, List.map_map] at h ⊢
  rw [h]
  simp [Vector.getElem_map]

theorem encode12_4 (v : PolyVector q (k .ML_KEM_1024)) :
    (PolyVector.ByteEncode 12 v (by omega)).toList =
      (ByteEncode 12 v[0] (by omega)).toList ++ (ByteEncode 12 v[1] (by omega)).toList ++
        (ByteEncode 12 v[2] (by omega)).toList ++ (ByteEncode 12 v[3] (by omega)).toList :=
  flatten4 (fun x => ByteEncode 12 x (by omega)) v

/-- `K-PKE.KeyGen`: `ekPKE` is `ByteEncode_12(t̂) ‖ ρ`, and `dkPKE` is
`ByteEncode_12(ŝ)`. -/
theorem keygen_eq (ps : ParameterSet) (d : 𝔹 32) :
    (K_PKE.KeyGen ps d).1.toList = enc12 (k ps) (kgT ps (kgG ps d).1 (kgG ps d).2) ++ (kgG ps d).1.toList ∧
      (K_PKE.KeyGen ps d).2.toList = enc12 (k ps) (kgS ps (kgG ps d).2) := by
  unfold K_PKE.KeyGen
  rcases ps
  · simp only [update_eq, set_eq]
    simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, size512, List.range'_succ,
      List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd]
    simp only [Id.run_pure]
    simp only [Vector.toList_cast, append_eq, Vector.toList_append, encode12_2]
    refine ⟨?_, ?_⟩
    · simp (disch := decide) only [add_getElem, ntt_getElem]
      rw [hmul_eq (kk := k .ML_KEM_512), mulVec2 _ _ 0 (by decide), mulVec2 _ _ 1 (by decide)]
      simp (disch := decide) only [upd_same, upd_ne, Vector.getElem_setIfInBounds, ntt_getElem]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      unfold enc12 kgT kgS
      simp only [flatMap_range2, dot]
      rfl
    · simp (disch := decide) only [ntt_getElem, Vector.getElem_setIfInBounds]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      unfold enc12 kgS
      simp only [flatMap_range2]
      rfl
  · simp only [update_eq, set_eq]
    simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, size768, List.range'_succ,
      List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd]
    simp only [Id.run_pure]
    simp only [Vector.toList_cast, append_eq, Vector.toList_append, encode12_3]
    refine ⟨?_, ?_⟩
    · simp (disch := decide) only [add_getElem, ntt_getElem]
      rw [hmul_eq (kk := k .ML_KEM_768), mulVec3 _ _ 0 (by decide), mulVec3 _ _ 1 (by decide),
        mulVec3 _ _ 2 (by decide)]
      simp (disch := decide) only [upd_same, upd_ne, Vector.getElem_setIfInBounds, ntt_getElem]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      unfold enc12 kgT kgS
      simp only [flatMap_range3, dot]
      rfl
    · simp (disch := decide) only [ntt_getElem, Vector.getElem_setIfInBounds]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      unfold enc12 kgS
      simp only [flatMap_range3]
      rfl
  · simp only [update_eq, set_eq]
    simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, size1024, List.range'_succ,
      List.range'_zero, List.forIn'_cons, List.forIn'_nil, pure_bind, Nat.zero_add, Nat.reduceAdd]
    simp only [Id.run_pure]
    simp only [Vector.toList_cast, append_eq, Vector.toList_append, encode12_4]
    refine ⟨?_, ?_⟩
    · simp (disch := decide) only [add_getElem, ntt_getElem]
      rw [hmul_eq (kk := k .ML_KEM_1024), mulVec4 _ _ 0 (by decide), mulVec4 _ _ 1 (by decide),
        mulVec4 _ _ 2 (by decide), mulVec4 _ _ 3 (by decide)]
      simp (disch := decide) only [upd_same, upd_ne, Vector.getElem_setIfInBounds, ntt_getElem]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      unfold enc12 kgT kgS
      simp only [flatMap_range4, dot]
      rfl
    · simp (disch := decide) only [ntt_getElem, Vector.getElem_setIfInBounds]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      unfold enc12 kgS
      simp only [flatMap_range4]
      rfl

/-! ## SHA-3 as FIPS 203's `H` and `G` -/

theorem sha3_256_congr {n n' : ℕ} (B : 𝔹 n) (C : 𝔹 n') (h : B.toList = C.toList) :
    Spec.SHA3.sha3_256 B = Spec.SHA3.sha3_256 C := by
  have hn : n = n' := by rw [← B.length_toList, ← C.length_toList, h]
  subst hn
  rw [Vector.toList_inj.mp h]

theorem sha3_512_congr {n n' : ℕ} (B : 𝔹 n) (C : 𝔹 n') (h : B.toList = C.toList) :
    Spec.SHA3.sha3_512 B = Spec.SHA3.sha3_512 C := by
  have hn : n = n' := by rw [← B.length_toList, ← C.length_toList, h]
  subst hn
  rw [Vector.toList_inj.mp h]

/-- Bytes that are SHA3-256's of `M` are `H(M)`. -/
theorem h_eq {n : ℕ} (x : List U8) (hl : x.length = 32) (M : 𝔹 n) (hx : bv x = sha3_256 M.toList) :
    toVec 32 x hl = H M := by
  apply Vector.toList_inj.mp
  rw [toVec_toList, hx, sha3_256_eq]
  unfold H
  rw [sha3_256_congr (toB M.toList) M (by simp [toB])]

/-- Bytes that are SHA3-512's of `M` are FIPS 202's. -/
theorem sha512_toVec {n : ℕ} (x : List U8) (hl : x.length = 64) (M : 𝔹 n) (hx : bv x = sha3_512 M.toList) :
    toVec 64 x hl = Spec.SHA3.sha3_512 M := by
  apply Vector.toList_inj.mp
  rw [toVec_toList, hx, sha3_512_eq, sha3_512_congr (toB M.toList) M (by simp [toB])]

/-- The halves of SHA3-512's bytes on `M` are `G(M)`. -/
theorem g_eq {n : ℕ} (x : List U8) (hl : x.length = 64) (M : 𝔹 n) (hx : bv x = sha3_512 M.toList) :
    toVec 32 (sub x 0 32) (sub_length _ _ _ (by omega)) = (G M).1 ∧
      toVec 32 (sub x 32 32) (sub_length _ _ _ (by omega)) = (G M).2 := by
  unfold G
  rw [← sha512_toVec x hl M hx]
  refine ⟨?_, ?_⟩ <;> simp [slice_toVec]

/-! ## `EncapKey::new` -/

/-- `EncapKey::hash` is SHA3-256 of the key's bytes. -/
theorem encap_key_hash_spec (h : RunsSha3) (ps : ParameterSet) {X : Type} (P : Params ps X) (hP : IsSet ps P)
    (bytes : EkBytes ps) :
    mid.mlkem.EncapKey.hash P bytes ⦃ a => bv a.val = sha3_256 (bv bytes.val) ⦄ := by
  unfold mid.mlkem.EncapKey.hash
  simp only [hP.ek.as_ref]
  step with sha3ctx_new_spec 136#usize 32#usize (by decide) (by decide) as ⟨c, hc⟩
  step as ⟨s, hs⟩
  step with sha3ctx_update_spec h (by decide) c [] hc s as ⟨c1, hc1⟩
  apply WP.spec_mono (sha3ctx_finish_spec h (by decide) c1 _ hc1)
  intro a ha
  rw [ha, List.nil_append, hs]
  rfl

/-- `EncapKey::new` keeps the key's bytes and decoded form, and hashes the
bytes with SHA3-256. -/
theorem encap_key_new_spec (h : RunsSha3) (ps : ParameterSet) {X : Type} (P : Params ps X) (hP : IsSet ps P)
    (bytes : EkBytes ps) (d : Decoded ps X) :
    mid.mlkem.EncapKey.new P bytes d ⦃ ek =>
      ek.bytes = bytes ∧ bv ek.h_ek.val = sha3_256 (bv bytes.val) ∧ ek.hashed = true ∧ ek.decoded = some d ⦄ := by
  unfold mid.mlkem.EncapKey.new
  step with encap_key_hash_spec h ps P hP bytes as ⟨a, ha⟩
  exact ha

/-! ## `K-PKE.KeyGen` -/

theorem try_copy_eq {T : Type} (N : Usize) (inst : core.marker.Copy T) (s : Slice T) (h : s.length = N.val) :
    core.array.TryFromArrayCopySlice.try_from N inst s = ok (.Ok (Std.Array.from s.val h)) := by
  unfold core.array.TryFromArrayCopySlice.try_from
  rw [dite_true' h]

theorem flatMap_eq_range {α β : Type} [Inhabited α] (l : List α) (f : α → List β) :
    l.flatMap f = (List.range l.length).flatMap fun j => f l[j]! := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.range_succ_eq_map, List.flatMap_map, ih]

theorem flatMap_range_congr {β : Type} (n : ℕ) (f g : ℕ → List β) (h : ∀ j < n, f j = g j) :
    (List.range n).flatMap f = (List.range n).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

/-- `ByteEncode_12` of `n` polynomials, as the bytes of `n` encoded arrays. -/
theorem bv_flat (n : ℕ) (l : List (Std.Array U8 384#usize)) (h : l.length = n) (F : ℕ → Polynomial)
    (hF : ∀ j < n, toVec (32 * 12) (l[j]!).val (l[j]!).property = ByteEncode 12 (F j)) :
    bv (l.flatMap (·.val)) = enc12 n F := by
  rw [flatMap_eq_range, h]
  unfold enc12
  simp only [bv, List.map_flatMap]
  apply flatMap_range_congr
  intro j hj
  rw [← hF j hj, toVec_toList]
  rfl

/-- The SHA3-512 input of `K-PKE.KeyGen`'s `G`: `d ‖ k`. -/
theorem g_input (ps : ParameterSet) (d : Std.Array U8 32#usize) (x : U8) (hx : x.val = k ps) :
    bv (d.val ++ [x]) = (toVec 32 d.val d.property ‖ #v[((k ps : ℕ) : Byte)]).toList := by
  rw [vappend_toList, toVec_toList]
  simp only [bv, List.map_append, List.map_cons, List.map_nil]
  rw [u8_bv x (k ps) hx]
  rfl

-- COPY-BEGIN assembly
/-! ## The interleaved schedule

On a CPU whose four-way Keccak-f shares a lane with keygen's noise and
public-key hash (`mlkem_keygen_interleaves`), `kpke_keygen` runs
`kpke_keygen_interleaved`, which shares the matrix rows' Keccak-fs with the
noise and with `H(ek)` (`Rind.X86_64.MlKemKeygenRow`), then computes `t̂` a
row at a time. -/

open MlKemKeygenRow

theorem interleaves_ok (h : RunsSha3) : ∃ b, low.mlkem_keygen_interleaves = ok b := by
  obtain ⟨-, -, ⟨t, ht⟩, ⟨u, hu⟩⟩ := h
  unfold low.mlkem_keygen_interleaves
  -- COPY-BEGIN x86_64
  rw [ht, bind_ok]
  split
  swap
  · simp
  -- COPY-END x86_64
  rw [hu, bind_ok]
  exact ⟨_, rfl⟩

theorem kpke_keygen_row_loop_eq : @mid.mlkem.DecapKey.kpke_keygen_row_loop =
    fun it result a => mid.mlkem.CoeffsMNtt.mul_add_loop0_loop0 it a result := by
  funext it result a
  unfold mid.mlkem.DecapKey.kpke_keygen_row_loop mid.mlkem.CoeffsMNtt.mul_add_loop0_loop0
    mid.mlkem.DecapKey.kpke_keygen_row_loop.body mid.mlkem.CoeffsMNtt.mul_add_loop0_loop0.body
  rfl

/-- `kpke_keygen_row`: a row of `t̂`, the matrix's row times `ŝ` plus `ê`'s
polynomial, reduced into `[0, q)`, and its 12-bit encoding. -/
theorem kpke_keygen_row_spec (hv : Simd) {X : Type}
    (P : Params .ML_KEM_768 X) (hP : IsSet .ML_KEM_768 P)
    (row : Std.Array Poly 3#usize) (s : Vec .ML_KEM_768) (sc : Cache .ML_KEM_768)
    (result : Poly) (encoded : Std.Array U8 384#usize) (A S : ℕ → Polynomial) (E : Polynomial)
    (hA : NVHolds (-4096) 4096 3 row.val A) (hs : ∀ j < 3, NCongr (s.val[j]!).val (S j))
    (hc : ∀ j < 3, CacheHolds (sc.val[j]!).val (S j)) (he : NHolds (-23594) 23594 result.val E) :
    mid.mlkem.DecapKey.kpke_keygen_row P row (s, ()) (sc, ()) result encoded ⦃ r =>
      NHolds 0 3328 r.1.val (dot 3 A S + E) ∧
        toVec (32 * 12) r.2.val r.2.property = ByteEncode 12 (dot 3 A S + E) ⦄ := by
  unfold mid.mlkem.DecapKey.kpke_keygen_row
  simp only [zero1_eq, hP.vec.as_ref, hP.cache.as_ref]
  apply spec_bind_ok
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step with basemul_spec hv 3 (by simp [Rank]) _ s1 s2 s3 A S (array_length s1 row (by rw [hs1, Std.Array.val_to_slice])) (array_length s2 s hs2)
    (array_length s3 sc hs3) (by rw [hs1, Std.Array.val_to_slice]; exact hA) (fun j hj p hp => by rw [hs2]; exact hs j hj p hp)
    (by rw [hs3]; exact hc) as ⟨a1, ha1⟩
  step with poly_tomont_spec hv a1 (dot 3 A S) ha1 as ⟨a2, ha2⟩
  rw [kpke_keygen_row_loop_eq, N_eq]
  step with mul_add_inner_spec a2 result (fun p hp => by
      obtain ⟨x1, x2, -⟩ := ha2 p hp
      obtain ⟨y1, y2, -⟩ := he p hp
      constructor <;> omega)
    { start := 0#usize, «end» := 256#usize } rfl rfl as ⟨r1, hr1⟩
  step with poly_reduce_spec hv r1 as ⟨r2, hr2⟩
  simp only [low.ct.into_public, bind_ok]
  have hN : NHolds 0 3328 r2.val (dot 3 A S + E) := fun p hp =>
    ⟨(hr2 p hp).1, (hr2 p hp).2.1, by
      rw [(hr2 p hp).2.2, hr1 p hp, add_get _ _ _ (lay_lt p hp), ← (ha2 p hp).2.2, ← (he p hp).2.2]
      push_cast
      ring⟩
  step with poly_tobytes_spec hv encoded r2 _ hN as ⟨e1, he1⟩
  exact ⟨hN, he1⟩

/-- Three polynomials' arrays, flattened: polynomial `3j + i` is array `j`'s `i`. -/
theorem flat3_get (x y z : Std.Array Poly 3#usize) (i j : ℕ) (hi : i < 3) (hj : j < 3) :
    (x.val ++ y.val ++ z.val)[3 * j + i]! = ([x, y, z][j]!).val[i]! := by
  have hx : x.val.length = 3 := x.property
  have hy : y.val.length = 3 := y.property
  have hz : z.val.length = 3 := z.property
  rcases hxl : x.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨_, _⟩⟩⟩⟩ <;> rw [hxl] at hx <;> simp at hx
  rcases hyl : y.val with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨_, _⟩⟩⟩⟩ <;> rw [hyl] at hy <;> simp at hy
  rcases hzl : z.val with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | ⟨_, _⟩⟩⟩⟩ <;> rw [hzl] at hz <;> simp at hz
  interval_cases j <;> interval_cases i <;> simp [hxl, hyl, hzl]

/-- `kpke_keygen_interleaved` writes `ByteEncode_12(t̂) ‖ ρ` as the
encapsulation key, with its hash and decoded form, and `ByteEncode_12(ŝ)` as
the decryption key, as `kpke_keygen`'s body does. -/
theorem kpke_keygen_interleaved_spec (hv : Simd) (h : RunsSha3) {X : Type}
    (P : Params .ML_KEM_768 X) (hP : IsSet .ML_KEM_768 P)
    (rho sigma : Std.Array U8 32#usize) (ρ σ : 𝔹 32) (hρ : bv rho.val = ρ.toList)
    (hσ : toVec 32 sigma.val sigma.property = σ)
    (hH : ∀ i : ℕ, i < k .ML_KEM_768 → ∀ j : ℕ, j < k .ML_KEM_768 →
      Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.DecapKey.kpke_keygen_interleaved P rho sigma ⦃ r =>
      bv r.1.bytes.val = enc12 (k .ML_KEM_768) (kgT .ML_KEM_768 ρ σ) ++ ρ.toList ∧
        bv r.1.h_ek.val = sha3_256 (bv r.1.bytes.val) ∧ r.1.hashed = true ∧
        (∃ D, r.1.decoded = some D ∧
          DecodedHolds .ML_KEM_768 D (kgT .ML_KEM_768 ρ σ)
            (fun i j => SampleNTT (ρ ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]))) ∧
        bv (r.2.val.flatMap (·.val)) = enc12 (k .ML_KEM_768) (kgS .ML_KEM_768 σ) ⦄ := by
  replace hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList := hH
  have hcbd : ∀ N : ℕ, cbd2 sigma N =
      SamplePolyCBD (η := η₁ .ML_KEM_768) (PRF (η₁ .ML_KEM_768) σ (N : Byte)) := by
    intro N
    unfold cbd2 cbd
    rw [hσ]
    rfl
  have hT (i : ℕ) : dot 3 (fun j : ℕ => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]))
      (fun j => NTT (cbd2 sigma j)) + NTT (cbd2 sigma (3 + i)) = kgT .ML_KEM_768 ρ σ i := by
    unfold kgT kgS
    simp only [hcbd]
  have hSv : (fun j : ℕ => NTT (cbd2 sigma j)) = kgS .ML_KEM_768 σ := by
    funext j
    unfold kgS
    rw [hcbd]
  have hmax9 : 9 ≤ Usize.max := by scalar_tac
  unfold mid.mlkem.DecapKey.kpke_keygen_interleaved
  simp only [zero_eq _ hP.vec, hP.mat.as_mut, hP.vec.as_mut, hP.ek.filled, hP.ek.as_mut, hP.ek.as_ref,
    bind_ok]
  rw [MlKemSample.boxed_eq P hP]
  apply spec_bind_ok
  -- `Â`'s rows, as three arrays of three polynomials.
  step as ⟨s, sback, hsv, hsl, hsback⟩
  step with as_chunks_mut_spec 3#usize s (by decide) as ⟨rows, rest, cback, hrl, hrc, hrest, hcback⟩
  have hrl3 : rows.length = 3 := by
    show rows.val.length = 3
    rw [hrl, hsl]
    rfl
  have hrest0 : rest.val = [] := by
    rw [hrest, hsl]
    simp [hsv]
  -- Row 0 and the noise for `s_0` and `s_1`.
  step as ⟨a1, rb0, ha1, hrb0⟩
  step with keygen_row_noise_spec hv h rho ρ hρ 0#u8 0 rfl (hH 0 (by omega)) sigma _ a1
    as ⟨noise1, a2, hnoise, hrow0⟩
  -- `s_0` and `s_1` from row 0's noise lane, then `s_2` and `e_0` to `e_2`.
  apply spec_bind_ok
  step as ⟨sp, spback, hspv, hspl, hspback⟩
  have hspl' : sp.length = 3 := by rw [hspl]; rfl
  step as ⟨a3, ha3⟩
  step as ⟨a4, ib1, ha4, hib1⟩
  step with sample_cbd2_spec (η := η₂) rfl a3 a4 as ⟨a5, ha5⟩
  rw [MlKemCbd.prf_eq sigma 0 a3.val (by rw [a3.property]; rfl)
    (by rw [ha3, ← getElem!_pos]; exact hnoise 0 (by omega))] at ha5
  step as ⟨a6, ha6⟩
  step with Slice.index_mut_usize_spec (ib1 a5) 1#usize (by rw [hib1, set_length, hspl']; simp)
    as ⟨a7, ib2, ha7, hib2⟩
  step with sample_cbd2_spec (η := η₂) rfl a6 a7 as ⟨a8, ha8⟩
  rw [MlKemCbd.prf_eq sigma 1 a6.val (by rw [a6.property]; rfl)
    (by rw [ha6, ← getElem!_pos]; exact hnoise 1 (by omega))] at ha8
  have hsp2l : (ib2 a8).length = 3 := by rw [hib2, set_length, hib1, set_length, hspl']
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := 2#usize, «end» := 3#usize } (ib2 a8) (by simp) (by simp [hsp2l])
    as ⟨s3, ib3_s, hs3v, hs3l, hib3_s⟩
  have hs3l' : s3.length = 1 := by have := hs3l; simp at this; exact this
  step as ⟨s4, b4, hs4v, hs4l, hb4⟩
  have hs4l' : s4.length = 3 := by rw [hs4l]; rfl
  step as ⟨s5, _, hs5v, _⟩
  have hs5l : s5.length = 0 := by simp [Slice.length, hs5v, Std.Array.empty]
  refine WP.spec_bind (sample_poly_cbd_spec h 2#usize η₂ 2 rfl rfl sigma 2#u8 s3 s4 s5
    (by rw [hs3l', hs4l', hs5l]; decide)) ?_
  rintro ⟨s6_cbd, s7_cbd, _⟩ ⟨hl6_cbd, hl7_cbd, -, hq_cbd⟩
  have hS : VHolds (-2) 2 3 (spback (ib3_s s6_cbd)).val (cbd2 sigma) := by
    have hsp3l : (ib3_s s6_cbd).length = 3 := by rw [hib3_s, Slice.setSlice!_length, hsp2l]
    intro j hj
    rw [hspback _ (by show (ib3_s s6_cbd).length = _; exact hsp3l), hib3_s, Slice.setSlice!_val]
    interval_cases j
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), hib2, hib1]
      simp [hspv]; exact ha5
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), hib2, hib1]
      simp [hspv]; exact ha8
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [show s6_cbd.val.length = s6_cbd.length from rfl, hl6_cbd, hs3l']; omega,
        by rw [show (ib2 a8).val.length = (ib2 a8).length from rfl, hsp2l]; omega⟩, Nat.sub_self]
      have := hq_cbd 0 (by rw [hs3l', hs4l', hs5l]; omega)
      unfold get3 at this
      rw [ite_eq_left (by rw [hl6_cbd, hs3l']; omega)] at this
      exact this
  have hE : VHolds (-2) 2 3 (b4 s7_cbd).val (fun j => cbd2 sigma (3 + j)) := by
    intro j hj
    rw [hb4 s7_cbd (by rw [hl7_cbd, hs4l])]
    have := hq_cbd (1 + j) (by rw [hs3l', hs4l', hs5l]; omega)
    unfold get3 at this
    rw [ite_eq_right (by rw [hl6_cbd, hs3l']; omega),
      ite_eq_left (by rw [hl6_cbd, hl7_cbd, hs3l', hs4l']; omega),
      hl6_cbd, hs3l', Nat.add_sub_cancel_left] at this
    rw [show (2#u8).val + (1 + j) = 3 + j by simp; omega] at this
    exact this
  -- `ŝ`, `ê`, and `ŝ`'s cache.
  refine WP.spec_bind (ntt_spec hv _ hP.vec (spback (ib3_s s6_cbd)) (cbd2 sigma)
    (fun j hj => Holds.mono (hS j hj) (by norm_num) (by norm_num))) ?_
  rintro ⟨sh, ⟨⟩⟩ hsh
  refine WP.spec_bind (ntt_spec hv _ hP.vec (b4 s7_cbd) (fun j => cbd2 sigma (3 + j))
    (fun j hj => Holds.mono (hE j hj) (by norm_num) (by norm_num))) ?_
  rintro ⟨eh, ⟨⟩⟩ heh
  refine WP.spec_bind (mul_cache_spec hv P.VectorInst hP.vec hP.cache sh (fun j => NTT (cbd2 sigma j))
    (fun j hj => (hsh j hj).ncongr)) ?_
  rintro ⟨sc, ⟨⟩⟩ hsc
  -- The encapsulation key's bytes: the encoded rows, then `ρ`.
  step as ⟨s6, b6, hs6v, hs6l, hb6⟩
  have hs6l' : s6.length = 1184 := by rw [hs6l]; rfl
  clear hs6v
  step with core.slice.Slice.split_at_mut.spec s6 1152#usize (by rw [hs6l']; simp)
    as ⟨enc, rbytes, sback2, he1, he2, he3, he4, he5⟩
  have he1' : enc.val.length = 1152 := he1
  step as ⟨t6, b7, ht6v, ht6l, hb7⟩
  have ht6l' : t6.length = 3 := by rw [ht6l]; rfl
  obtain ⟨x0, x1, x2, hx⟩ := list3 t6.val (by rw [ht6v]; exact eh.property)
  have heh' (j : ℕ) (hj : j < 3) : NHolds (-23594) 23594 ([x0, x1, x2][j]!).val (NTT (cbd2 sigma (3 + j))) := by
    rw [← hx, ht6v]
    exact heh j hj
  obtain ⟨r0, r1, r2, hrw⟩ := list3 rows.val hrl3
  have hS' : ∀ j < 3, NCongr (sh.val[j]!).val (NTT (cbd2 sigma j)) := fun j hj => (hsh j hj).ncongr
  -- Row 0 of `t̂`.
  step with Slice.index_usize_spec (rb0 a2) 0#usize (by rw [hrb0, set_length, hrl3]; simp) as ⟨a10, ha10⟩
  have ha10' : a10 = a2 := by rw [ha10]; simp [hrb0]
  step with Slice.index_mut_usize_spec t6 0#usize (by rw [ht6l']; simp) as ⟨a11, ib3, ha11, hib3⟩
  have ha11' : a11 = x0 := by rw [ha11]; simp [hx]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 384#usize } enc
    (by simp [he1]) as ⟨s7, ib4, hs7, hs7l, hib4⟩
  step with MlKemCbd.try_from_mut_spec 384#usize s7 (by simp [hs7l]) as ⟨r7, tb0, hr7, htb0⟩
  subst hr7
  step with MlKemCbd.unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a12, ub0, ha12, hub0⟩
  subst ha12
  step with kpke_keygen_row_spec hv P hP a10 sh sc a11 _
    (fun j => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[((0 : ℕ) : Byte)])) (fun j => NTT (cbd2 sigma j))
    (NTT (cbd2 sigma (3 + 0)))
    (fun j hj => by rw [ha10']; exact (hrow0 j hj).mono (by norm_num) (by norm_num)) hS' hsc
    (by rw [ha11']; exact heh' 0 (by omega)) as ⟨a13, a14, ha13, ha14⟩
  rw [hT 0] at ha13 ha14
  step with sha3ctx_new_spec 136#usize 32#usize (by decide) (by decide) as ⟨hash, hhash⟩
  have henc1 : (ib4 (tb0 (ub0 a14))).val = enc.val.setSlice! 0 a14.val := by
    rw [hib4, hub0, htb0]
  have henc1l : (ib4 (tb0 (ub0 a14))).length = 1152 := by
    show (ib4 _).val.length = _
    rw [henc1, List.length_setSlice!, he1']
  -- `H(ek)` absorbs 272 bytes of row 0 beside row 1's sampling.
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 272#usize }
    (ib4 (tb0 (ub0 a14))) (by simp [henc1l]) as ⟨s9, hs9, hs9l⟩
  have hs9l' : s9.val.length = 272 := hs9l
  step with as_chunks_spec 136#usize s9 (by decide) as ⟨s10, rem10, hs10l, hs10c, hrem10⟩
  have hs10l' : s10.val.length = 2 := by rw [hs10l, hs9l]
  have hs10f : s10.val.flatMap (·.val) = s9.val :=
    chunks_flat s10.val s9.val 2 hs10l' (by rw [hs9l']; rfl) (fun i hi => hs10c i (by omega))
  step with Slice.index_mut_usize_spec (rb0 a2) 1#usize (by rw [hrb0, set_length, hrl3]; simp)
    as ⟨a15, rb1, ha15, hrb1⟩
  step with keygen_row_hash_spec hv h rho ρ hρ 1#u8 1 rfl (hH 1 (by omega)) hash [] hhash (by simp) s10
    (by show s10.val.length ≤ 3; omega) a15 as ⟨hash1, a16, hhash1, hrow1⟩
  -- Row 1 of `t̂`.
  step with Slice.index_usize_spec (rb1 a16) 1#usize (by rw [hrb1, set_length, hrb0, set_length, hrl3]; simp)
    as ⟨a17, ha17⟩
  have ha17' : a17 = a16 := by rw [ha17]; simp [hrb1]
  step with Slice.index_mut_usize_spec (ib3 a13) 1#usize (by rw [hib3, set_length, ht6l']; simp)
    as ⟨a18, ib6, ha18, hib6⟩
  have ha18' : a18 = x1 := by rw [ha18]; simp [hib3, hx]
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := 384#usize, «end» := 768#usize } (ib4 (tb0 (ub0 a14))) (by simp) (by simp [henc1l])
    as ⟨s11, ib7, hs11, hs11l, hib7⟩
  step with MlKemCbd.try_from_mut_spec 384#usize s11 (by simp [hs11l]) as ⟨r11, tb1, hr11, htb1⟩
  subst hr11
  step with MlKemCbd.unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a19, ub1, ha19, hub1⟩
  subst ha19
  step with kpke_keygen_row_spec hv P hP a17 sh sc a18 _
    (fun j => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[((1 : ℕ) : Byte)])) (fun j => NTT (cbd2 sigma j))
    (NTT (cbd2 sigma (3 + 1)))
    (fun j hj => by rw [ha17']; exact (hrow1 j hj).mono (by norm_num) (by norm_num)) hS' hsc
    (by rw [ha18']; exact heh' 1 (by omega)) as ⟨a20, a21, ha20, ha21⟩
  rw [hT 1] at ha20 ha21
  have henc2 : (ib7 (tb1 (ub1 a21))).val = (enc.val.setSlice! 0 a14.val).setSlice! 384 a21.val := by
    rw [hib7, Slice.setSlice!_val, henc1, hub1, htb1]
  have henc2l : (ib7 (tb1 (ub1 a21))).length = 1152 := by
    show (ib7 _).val.length = _
    rw [henc2, List.length_setSlice!, List.length_setSlice!, he1']
  -- `H(ek)` absorbs the next 408 bytes beside row 2's sampling.
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := 272#usize, «end» := 680#usize } (ib7 (tb1 (ub1 a21))) (by simp) (by simp [henc2l])
    as ⟨s13, hs13, hs13l⟩
  have hs13l' : s13.val.length = 408 := by have := hs13l; simp at this; exact this
  step with as_chunks_spec 136#usize s13 (by decide) as ⟨s14, rem14, hs14l, hs14c, hrem14⟩
  have hs14l' : s14.val.length = 3 := by rw [hs14l]; show s13.val.length / 136 = 3; rw [hs13l']
  have hs14f : s14.val.flatMap (·.val) = s13.val :=
    chunks_flat s14.val s13.val 3 hs14l' (by rw [hs13l']; rfl) (fun i hi => hs14c i (by omega))
  step with Slice.index_mut_usize_spec (rb1 a16) 2#usize (by rw [hrb1, set_length, hrb0, set_length, hrl3]; simp)
    as ⟨a22, rb2, ha22, hrb2⟩
  step with keygen_row_hash_spec hv h rho ρ hρ 2#u8 2 rfl (hH 2 (by omega)) hash1 _ hhash1
    (by rw [List.nil_append, hs10f, hs9l']) s14 (by show s14.val.length ≤ 3; omega) a22
    as ⟨hash2, a23, hhash2, hrow2⟩
  -- Row 2 of `t̂`.
  step with Slice.index_usize_spec (rb2 a23) 2#usize
    (by rw [hrb2, set_length, hrb1, set_length, hrb0, set_length, hrl3]; simp) as ⟨a24, ha24⟩
  have ha24' : a24 = a23 := by rw [ha24]; simp [hrb2]
  step with Slice.index_mut_usize_spec (ib6 a20) 2#usize (by rw [hib6, set_length, hib3, set_length, ht6l']; simp)
    as ⟨a25, ib9, ha25, hib9⟩
  have ha25' : a25 = x2 := by rw [ha25]; simp [hib6, hib3, hx]
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := 768#usize }
    (ib7 (tb1 (ub1 a21))) (by simp [henc2l]) as ⟨s15, ib10, hs15, hs15l, hib10⟩
  step with MlKemCbd.try_from_mut_spec 384#usize s15 (by simp [hs15l, henc2l]) as ⟨r15, tb2, hr15, htb2⟩
  subst hr15
  step with MlKemCbd.unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a26, ub2, ha26, hub2⟩
  subst ha26
  step with kpke_keygen_row_spec hv P hP a24 sh sc a25 _
    (fun j => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[((2 : ℕ) : Byte)])) (fun j => NTT (cbd2 sigma j))
    (NTT (cbd2 sigma (3 + 2)))
    (fun j hj => by rw [ha24']; exact (hrow2 j hj).mono (by norm_num) (by norm_num)) hS' hsc
    (by rw [ha25']; exact heh' 2 (by omega)) as ⟨a27, a28, ha27, ha28⟩
  rw [hT 2] at ha27 ha28
  -- `ρ`, then the rest of `H(ek)`.
  step as ⟨s16, hs16⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ rbytes s16
    (by rw [he2, hs6l', hs16]; simp [Slice.length, rho.property]) as ⟨rb16, hrb16⟩
  rw [hrb16]
  obtain ⟨hrw1, hrw2, hrw3⟩ := setSlice!_rows enc.val a14.val a21.val a28.val he1' a14.property a21.property
    a28.property
  have henc3 : (ib10 (tb2 (ub2 a28))).val = a14.val ++ a21.val ++ a28.val := by
    rw [hib10, hub2, htb2, henc2, hrw3]
  have hs16l : s16.length = s6.length - (1152#usize).val := by
    rw [hs6l', hs16]; simp [Slice.length, rho.property]
  obtain ⟨hv5, hl5⟩ := he5 (ib10 (tb2 (ub2 a28))) s16
    (by show (ib10 _).val.length = _; rw [henc3]; simp [a14.property, a21.property, a28.property]) hs16l
  have hbytes : (b6 (sback2 (ib10 (tb2 (ub2 a28)), s16))).val = a14.val ++ a21.val ++ a28.val ++ rho.val := by
    rw [hb6 _ (by rw [hl5, hs6l]), hv5, henc3, hs16, Std.Array.val_to_slice]
  step as ⟨s19, hs19⟩
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 680#usize } s19
    (by show _ ≤ s19.val.length; rw [hs19, hbytes]; simp [a14.property, a21.property, a28.property, rho.property])
    as ⟨s20, hs20, hs20l⟩
  step with sha3ctx_update_spec h (by decide) hash2 _ hhash2 s20 as ⟨hash3, hhash3⟩
  step with sha3ctx_finish_spec h (by decide) hash3 _ hhash3 as ⟨a29, ha29⟩
  -- The transposed matrix and the decryption key.
  have hrows : (rb2 a23).val = [a2, a16, a23] := by simp [hrb2, hrb1, hrb0, hrw]
  have hflat : (cback (rb2 a23, rest)).val = a2.val ++ a16.val ++ a23.val := by
    have hl9 : ((([a2, a16, a23] : List (Std.Array Poly 3#usize)).flatMap (·.val)) ++ ([] : List Poly)).length = 9 := by
      rw [List.append_nil, flat_length]
      rfl
    rw [hcback _ _ (by rw [hrows, hrest0, hl9]; exact hmax9), hrows, hrest0]
    simp
  refine WP.spec_bind (MlKemKeygen.transpose_spec .ML_KEM_768 P.FixedArraySelf_MatrixMlkemPolyInst hP.mat
    (sback (cback (rb2 a23, rest)))) ?_
  intro c hc
  refine WP.spec_bind (nreduce_in_place_spec hv _ hP.vec _ sh (kgS .ML_KEM_768 σ) (fun j hj => by
    rw [← hSv]; exact (hsh j hj).ncongr)) ?_
  rintro ⟨sh1, ⟨⟩⟩ hsh1
  refine WP.spec_bind (to_bytes_spec hv P.VectorInst hP.vec hP.enc sh1 (kgS .ML_KEM_768 σ) hsh1) ?_
  intro dk hdk
  apply (WP.spec_ok _).2
  have hb : bv (a14.val ++ a21.val ++ a28.val ++ rho.val) =
      enc12 (k .ML_KEM_768) (kgT .ML_KEM_768 ρ σ) ++ ρ.toList := by
    simp only [bv_app]
    rw [← hρ]
    unfold enc12
    rw [flatMap_range3]
    rw [← ha14, ← ha21, ← ha28, toVec_toList, toVec_toList, toVec_toList]
  have hm : [] ++ s10.val.flatMap (·.val) ++ s14.val.flatMap (·.val) ++ s20.val =
      a14.val ++ a21.val ++ a28.val ++ rho.val := by
    rw [List.nil_append, hs10f, hs14f, hs9, hs13, hs20, hs19, hbytes, henc1, henc2, hrw2, hrw1]
    exact hash_msg _ _ _ _ _ _ a14.property a21.property
  have ht10 : (b7 (ib9 a27)).val = [a13, a20, a27] := by
    rw [hb7 _ (by rw [hib9, set_length, hib6, set_length, hib3, set_length, ht6l])]
    simp [hib9, hib6, hib3, hx]
  refine ⟨by rw [hbytes]; exact hb, by rw [ha29, hm, hbytes]; rfl, rfl, ⟨_, rfl, ⟨?_, ?_⟩⟩, ?_⟩
  · intro j hj
    replace hj : j < 3 := hj
    simp only
    rw [ht10]
    interval_cases j
    · exact ha13
    · exact ha20
    · exact ha27
  · intro i hi j hj
    replace hi : i < 3 := hi
    replace hj : j < 3 := hj
    simp only
    rw [hc i hi j hj, hsback _ (by show (cback _).val.length = 9; rw [hflat]; simp), hflat,
      flat3_get _ _ _ i j hi hj]
    interval_cases j
    · exact hrow0 i hi
    · exact hrow1 i hi
    · exact hrow2 i hi
  · exact bv_flat 3 _ dk.property _ hdk

/-- `kpke_keygen_interleaved` without a termination hypothesis: it never fails,
and if it returns, `SampleNTT` finishes on every entry of ML-KEM-768's matrix. -/
theorem kpke_keygen_interleaved_dspec (hv : Simd) (h : RunsSha3) {X : Type}
    (P : Params .ML_KEM_768 X) (hP : IsSet .ML_KEM_768 P)
    (rho sigma : Std.Array U8 32#usize) (ρ σ : 𝔹 32) (hρ : bv rho.val = ρ.toList)
    (hσ : toVec 32 sigma.val sigma.property = σ) :
    mid.mlkem.DecapKey.kpke_keygen_interleaved P rho sigma ⦃ _ =>
      ∀ i : ℕ, i < k .ML_KEM_768 → ∀ j : ℕ, j < k .ML_KEM_768 →
        Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList ⦄div := by
  by_cases hH : ∀ i : ℕ, i < k .ML_KEM_768 → ∀ j : ℕ, j < k .ML_KEM_768 →
      Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList
  · exact WP.dspec_mono (WP.spec_dspec _ _ _ (kpke_keygen_interleaved_spec hv h P hP rho sigma ρ σ hρ hσ hH))
      (fun _ _ => hH)
  have hcbd : ∀ N : ℕ, cbd2 sigma N =
      SamplePolyCBD (η := η₁ .ML_KEM_768) (PRF (η₁ .ML_KEM_768) σ (N : Byte)) := by
    intro N; unfold cbd2 cbd; rw [hσ]; rfl
  have hT (i : ℕ) : dot 3 (fun j : ℕ => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]))
      (fun j => NTT (cbd2 sigma j)) + NTT (cbd2 sigma (3 + i)) = kgT .ML_KEM_768 ρ σ i := by
    unfold kgT kgS; simp only [hcbd]
  have hmax9 : 9 ≤ Usize.max := by scalar_tac
  unfold mid.mlkem.DecapKey.kpke_keygen_interleaved
  simp only [zero_eq _ hP.vec, hP.mat.as_mut, hP.vec.as_mut, hP.ek.filled, hP.ek.as_mut, hP.ek.as_ref,
    bind_ok]
  rw [MlKemSample.boxed_eq P hP]
  refine WP.dspec_bind ((WP.dspec_ok _).2 rfl) ?_; rintro _ rfl
  step as ⟨s, sback, hsv, hsl, _⟩
  step with as_chunks_mut_spec 3#usize s (by decide) as ⟨rows, rest, cback, hrl, _, _, _⟩
  have hrl3 : rows.length = 3 := by show rows.val.length = 3; rw [hrl, hsl]; rfl
  step as ⟨a1, rb0, _, hrb0⟩
  step with keygen_row_noise_dspec hv h rho ρ hρ 0#u8 0 rfl sigma _ a1 as ⟨noise1, a2, hH0, hnoise, hrow0⟩
  refine WP.dspec_bind ((WP.dspec_ok _).2 rfl) ?_; rintro _ rfl
  step as ⟨sp, spback, hspv, hspl, hspback⟩
  have hspl' : sp.length = 3 := by rw [hspl]; rfl
  step as ⟨a3, ha3⟩
  step as ⟨a4, ib1, _, hib1⟩
  step with sample_cbd2_spec (η := η₂) rfl a3 a4 as ⟨a5, ha5⟩
  rw [MlKemCbd.prf_eq sigma 0 a3.val (by rw [a3.property]; rfl)
    (by rw [ha3, ← getElem!_pos]; exact hnoise 0 (by omega))] at ha5
  step as ⟨a6, ha6⟩
  step with Slice.index_mut_usize_spec (ib1 a5) 1#usize (by rw [hib1, set_length, hspl']; simp) as ⟨a7, ib2, _, hib2⟩
  step with sample_cbd2_spec (η := η₂) rfl a6 a7 as ⟨a8, ha8⟩
  rw [MlKemCbd.prf_eq sigma 1 a6.val (by rw [a6.property]; rfl)
    (by rw [ha6, ← getElem!_pos]; exact hnoise 1 (by omega))] at ha8
  have hsp2l : (ib2 a8).length = 3 := by rw [hib2, set_length, hib1, set_length, hspl']
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := 2#usize, «end» := 3#usize } (ib2 a8) (by simp) (by simp [hsp2l])
    as ⟨s3, ib3_s, hs3v, hs3l, hib3_s⟩
  have hs3l' : s3.length = 1 := by have := hs3l; simp at this; exact this
  step as ⟨s4, b4, hs4v, hs4l, hb4⟩
  have hs4l' : s4.length = 3 := by rw [hs4l]; rfl
  step as ⟨s5, _, hs5v, _⟩
  have hs5l : s5.length = 0 := by simp [Slice.length, hs5v, Std.Array.empty]
  step with sample_poly_cbd_spec h 2#usize η₂ 2 rfl rfl sigma 2#u8 s3 s4 s5
    (by rw [hs3l', hs4l', hs5l]; decide) as ⟨s6_cbd, s7_cbd, _, hl6_cbd, hl7_cbd, _, hq_cbd⟩
  have hS : VHolds (-2) 2 3 (spback (ib3_s s6_cbd)).val (cbd2 sigma) := by
    have hsp3l : (ib3_s s6_cbd).length = 3 := by rw [hib3_s, Slice.setSlice!_length, hsp2l]
    intro j hj
    rw [hspback _ (by show (ib3_s s6_cbd).length = _; exact hsp3l), hib3_s, Slice.setSlice!_val]
    interval_cases j
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), hib2, hib1]
      simp [hspv]; exact ha5
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), hib2, hib1]
      simp [hspv]; exact ha8
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [show s6_cbd.val.length = s6_cbd.length from rfl, hl6_cbd, hs3l']; omega,
        by rw [show (ib2 a8).val.length = (ib2 a8).length from rfl, hsp2l]; omega⟩, Nat.sub_self]
      have := hq_cbd 0 (by rw [hs3l', hs4l', hs5l]; omega)
      unfold get3 at this
      rw [ite_eq_left (by rw [hl6_cbd, hs3l']; omega)] at this
      exact this
  have hE : VHolds (-2) 2 3 (b4 s7_cbd).val (fun j => cbd2 sigma (3 + j)) := by
    intro j hj
    rw [hb4 s7_cbd (by rw [hl7_cbd, hs4l])]
    have := hq_cbd (1 + j) (by rw [hs3l', hs4l', hs5l]; omega)
    unfold get3 at this
    rw [ite_eq_right (by rw [hl6_cbd, hs3l']; omega),
      ite_eq_left (by rw [hl6_cbd, hl7_cbd, hs3l', hs4l']; omega),
      hl6_cbd, hs3l', Nat.add_sub_cancel_left] at this
    rw [show 2 + (1 + j) = 3 + j by omega] at this
    exact this
  refine WP.dspec_bind (WP.spec_dspec _ _ _ (ntt_spec hv _ hP.vec (spback (ib3_s s6_cbd)) (cbd2 sigma)
    (fun j hj => Holds.mono (hS j hj) (by norm_num) (by norm_num)))) ?_
  rintro ⟨sh, ⟨⟩⟩ hsh
  refine WP.dspec_bind (WP.spec_dspec _ _ _ (ntt_spec hv _ hP.vec (b4 s7_cbd) (fun j => cbd2 sigma (3 + j))
    (fun j hj => Holds.mono (hE j hj) (by norm_num) (by norm_num)))) ?_
  rintro ⟨eh, ⟨⟩⟩ heh
  refine WP.dspec_bind (WP.spec_dspec _ _ _ (mul_cache_spec hv P.VectorInst hP.vec hP.cache sh
    (fun j => NTT (cbd2 sigma j)) (fun j hj => (hsh j hj).ncongr))) ?_
  rintro ⟨sc, ⟨⟩⟩ hsc
  step as ⟨s6, b6, hs6v, hs6l, _⟩
  have hs6l' : s6.length = 1184 := by rw [hs6l]; rfl
  clear hs6v
  step with core.slice.Slice.split_at_mut.spec s6 1152#usize (by rw [hs6l']; simp)
    as ⟨enc, rbytes, sback2, he1, _, _, _, _⟩
  have he1' : enc.val.length = 1152 := he1
  step as ⟨t6, b7, ht6v, ht6l, _⟩
  have ht6l' : t6.length = 3 := by rw [ht6l]; rfl
  obtain ⟨x0, x1, x2, hx⟩ := list3 t6.val (by rw [ht6v]; exact eh.property)
  have heh' (j : ℕ) (hj : j < 3) : NHolds (-23594) 23594 ([x0, x1, x2][j]!).val (NTT (cbd2 sigma (3 + j))) := by
    rw [← hx, ht6v]; exact heh j hj
  have hS' : ∀ j < 3, NCongr (sh.val[j]!).val (NTT (cbd2 sigma j)) := fun j hj => (hsh j hj).ncongr
  -- Row 0 of `t̂`.
  step with Slice.index_usize_spec (rb0 a2) 0#usize (by rw [hrb0, set_length, hrl3]; simp) as ⟨a10, ha10⟩
  have ha10' : a10 = a2 := by rw [ha10]; simp [hrb0]
  step with Slice.index_mut_usize_spec t6 0#usize (by rw [ht6l']; simp) as ⟨a11, ib3, ha11, hib3⟩
  have ha11' : a11 = x0 := by rw [ha11]; simp [hx]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 384#usize } enc
    (by simp [he1]) as ⟨s7, ib4, _, hs7l, hib4⟩
  step with MlKemCbd.try_from_mut_spec 384#usize s7 (by simp [hs7l]) as ⟨r7, tb0, hr7, htb0⟩
  subst hr7
  step with MlKemCbd.unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a12, ub0, ha12, hub0⟩
  subst ha12
  step with kpke_keygen_row_spec hv P hP a10 sh sc a11 _
    (fun j => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[((0 : ℕ) : Byte)])) (fun j => NTT (cbd2 sigma j))
    (NTT (cbd2 sigma (3 + 0)))
    (fun j hj => by rw [ha10']; exact (hrow0 j hj).mono (by norm_num) (by norm_num)) hS' hsc
    (by rw [ha11']; exact heh' 0 (by omega)) as ⟨a13, a14, _, _⟩
  step with sha3ctx_new_spec 136#usize 32#usize (by decide) (by decide) as ⟨hash, hhash⟩
  have henc1 : (ib4 (tb0 (ub0 a14))).val = enc.val.setSlice! 0 a14.val := by rw [hib4, hub0, htb0]
  have henc1l : (ib4 (tb0 (ub0 a14))).length = 1152 := by
    show (ib4 _).val.length = _; rw [henc1, List.length_setSlice!, he1']
  -- Row 1.
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 272#usize }
    (ib4 (tb0 (ub0 a14))) (by simp [henc1l]) as ⟨s9, _, hs9l⟩
  have hs9l' : s9.val.length = 272 := hs9l
  step with as_chunks_spec 136#usize s9 (by decide) as ⟨s10, rem10, hs10l, hs10c, _⟩
  have hs10l' : s10.val.length = 2 := by rw [hs10l, hs9l]
  have hs10f : s10.val.flatMap (·.val) = s9.val :=
    chunks_flat s10.val s9.val 2 hs10l' (by rw [hs9l']; rfl) (fun i hi => hs10c i (by omega))
  step with Slice.index_mut_usize_spec (rb0 a2) 1#usize (by rw [hrb0, set_length, hrl3]; simp) as ⟨a15, rb1, _, hrb1⟩
  step with keygen_row_hash_dspec hv h rho ρ hρ 1#u8 1 rfl hash [] hhash (by simp) s10
    (by show s10.val.length ≤ 3; omega) a15 as ⟨hash1, a16, hH1, hhash1, hrow1⟩
  -- Row 1 of `t̂`.
  step with Slice.index_usize_spec (rb1 a16) 1#usize (by rw [hrb1, set_length, hrb0, set_length, hrl3]; simp)
    as ⟨a17, ha17⟩
  have ha17' : a17 = a16 := by rw [ha17]; simp [hrb1]
  step with Slice.index_mut_usize_spec (ib3 a13) 1#usize (by rw [hib3, set_length, ht6l']; simp) as ⟨a18, ib6, ha18, _⟩
  have ha18' : a18 = x1 := by rw [ha18]; simp [hib3, hx]
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := 384#usize, «end» := 768#usize } (ib4 (tb0 (ub0 a14))) (by simp) (by simp [henc1l])
    as ⟨s11, ib7, _, hs11l, hib7⟩
  step with MlKemCbd.try_from_mut_spec 384#usize s11 (by simp [hs11l]) as ⟨r11, tb1, hr11, htb1⟩
  subst hr11
  step with MlKemCbd.unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a19, ub1, ha19, hub1⟩
  subst ha19
  step with kpke_keygen_row_spec hv P hP a17 sh sc a18 _
    (fun j => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[((1 : ℕ) : Byte)])) (fun j => NTT (cbd2 sigma j))
    (NTT (cbd2 sigma (3 + 1)))
    (fun j hj => by rw [ha17']; exact (hrow1 j hj).mono (by norm_num) (by norm_num)) hS' hsc
    (by rw [ha18']; exact heh' 1 (by omega)) as ⟨a20, a21, _, _⟩
  have henc2 : (ib7 (tb1 (ub1 a21))).val = (enc.val.setSlice! 0 a14.val).setSlice! 384 a21.val := by
    rw [hib7, Slice.setSlice!_val, henc1, hub1, htb1]
  have henc2l : (ib7 (tb1 (ub1 a21))).length = 1152 := by
    show (ib7 _).val.length = _; rw [henc2, List.length_setSlice!, List.length_setSlice!, he1']
  -- Row 2.
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := 272#usize, «end» := 680#usize } (ib7 (tb1 (ub1 a21))) (by simp) (by simp [henc2l])
    as ⟨s13, _, hs13l⟩
  have hs13l' : s13.val.length = 408 := by have := hs13l; simp at this; exact this
  step with as_chunks_spec 136#usize s13 (by decide) as ⟨s14, rem14, hs14l, _, _⟩
  have hs14l' : s14.val.length = 3 := by rw [hs14l]; show s13.val.length / 136 = 3; rw [hs13l']
  step with Slice.index_mut_usize_spec (rb1 a16) 2#usize (by rw [hrb1, set_length, hrb0, set_length, hrl3]; simp)
    as ⟨a22, rb2, _, _⟩
  step with keygen_row_hash_dspec hv h rho ρ hρ 2#u8 2 rfl hash1 _ hhash1
    (by rw [List.nil_append, hs10f, hs9l']) s14 (by show s14.val.length ≤ 3; omega) a22 as ⟨_, _, hH2, _, _⟩
  exact absurd (fun i hi j hj => by
    replace hi : i < 3 := hi
    replace hj : j < 3 := hj
    interval_cases i
    · exact hH0 j hj
    · exact hH1 j hj
    · exact hH2 j hj) hH

-- COPY-END assembly

/-- `kpke_keygen` writes `ByteEncode_12(t̂) ‖ ρ` as the encapsulation key, with
its hash and decoded form, and `ByteEncode_12(ŝ)` as the decryption key. -/
theorem kpke_keygen_spec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (d : Std.Array U8 32#usize)
    (hH : ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts ((kgG ps (toVec 32 d.val d.property)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.DecapKey.kpke_keygen P d ⦃ r =>
      bv r.1.bytes.val =
          enc12 (k ps) (kgT ps (kgG ps (toVec 32 d.val d.property)).1 (kgG ps (toVec 32 d.val d.property)).2) ++
          (kgG ps (toVec 32 d.val d.property)).1.toList ∧
        bv r.1.h_ek.val = sha3_256 (bv r.1.bytes.val) ∧ r.1.hashed = true ∧
        (∃ D, r.1.decoded = some D ∧
          DecodedHolds ps D (kgT ps (kgG ps (toVec 32 d.val d.property)).1 (kgG ps (toVec 32 d.val d.property)).2)
            (fun i j => SampleNTT ((kgG ps (toVec 32 d.val d.property)).1 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]))) ∧
        bv (r.2.val.flatMap (·.val)) = enc12 (k ps) (kgS ps (kgG ps (toVec 32 d.val d.property)).2) ⦄ := by
  unfold mid.mlkem.DecapKey.kpke_keygen
  simp only [hP.K, hP.ETA1, zero_eq _ hP.vec, hP.vec.as_mut, hP.ek.filled, hP.ek.as_mut, hP.enc.as_ref, bind_ok]
  have hkU : (kU ps).val = k ps := kU_val ps
  have hk := k_bounds ps
  have hk4 := kU_le ps
  -- `(ρ, σ) ← G(d ‖ k)`.
  step with sha3ctx_new_spec 72#usize 64#usize (by decide) (by decide) as ⟨g, hg⟩
  step as ⟨s, hs⟩
  step with sha3ctx_update_spec h (by decide) g [] hg s as ⟨g1, hg1⟩
  step as ⟨i1, hi1⟩
  step as ⟨s1, hs1⟩
  step with sha3ctx_update_spec h (by decide) g1 _ hg1 s1 as ⟨g2, hg2⟩
  step with sha3ctx_finish_spec h (by decide) g2 _ hg2 as ⟨g3, hg3⟩
  step as ⟨s2, hs2⟩
  step as ⟨rho, sigma, hrl, hsl, hrv, hsv⟩
  have hg3l : g3.val.length = 64 := g3.property
  have hs2v : s2.val = g3.val := by rw [hs2, Std.Array.val_to_slice]
  have hsl' : sigma.length = 32 := by
    rw [hsl]; show s2.val.length - 32 = 32; rw [hs2v, hg3l]
  rw [try_copy_eq 32#usize _ rho hrl, try_copy_eq 32#usize _ sigma hsl']
  simp only [core.result.Result.unwrap, low.ct.into_public, bind_ok]
  have hi1v : i1.val = k ps := by
    rw [hi1, UScalar.cast_val_eq, hkU]
    exact Nat.mod_eq_of_lt (by simp; omega)
  have hM : bv ([] ++ s.val ++ s1.val) = (toVec 32 d.val d.property ‖ #v[((k ps : ℕ) : Byte)]).toList := by
    rw [List.nil_append, hs, hs1, Std.Array.val_to_slice, Std.Array.val_to_slice]
    exact g_input ps d i1 hi1v
  rw [hM] at hg3
  obtain ⟨hρ, hσ⟩ := g_eq g3.val hg3l _ hg3
  set ρ := (kgG ps (toVec 32 d.val d.property)).1 with hρdef
  set σ := (kgG ps (toVec 32 d.val d.property)).2 with hσdef
  have hrho : bv (Std.Array.from (n := 32#usize) rho.val hrl).val = ρ.toList := by
    rw [Std.Array.from_val, ← hρ, toVec_toList, hrv, hs2v]
    rfl
  have hsig : toVec 32 (Std.Array.from (n := 32#usize) sigma.val hsl').val
      (Std.Array.property _) = σ := by
    rw [← hσ]
    apply toVec_congr
    rw [Std.Array.from_val, hsv, hs2v]
    simp [sub, List.take_of_length_le, hg3l]
  -- COPY-BEGIN assembly
  -- ML-KEM-768 on a CPU whose four-way Keccak-f interleaves runs the interleaved body.
  obtain ⟨b, hb⟩ := interleaves_ok h
  simp only [hb, bind_ok]
  rw [← ite_and]
  by_cases hi : kU ps = 3#usize ∧ b = true
  · rw [ite_eq_left hi]
    obtain ⟨h3, -⟩ := hi
    have hps : ps = .ML_KEM_768 := by
      have h3' := congrArg UScalar.val h3
      rw [kU_val] at h3'
      cases ps <;> first | rfl | exact absurd h3' (by decide)
    subst hps
    exact kpke_keygen_interleaved_spec hv h P hP _ _ ρ σ hrho hsig hH
  rw [ite_eq_right hi]
  -- COPY-END assembly
  -- `Â`.
  rw [MlKemSample.boxed_eq P hP, bind_ok]
  step with sample_spec hv h ps P.FixedArraySelf_MatrixMlkemPolyInst hP.mat
    (Std.Array.repeat (kkU ps) (Std.Array.repeat 256#usize 0#i16), ()) _ ρ hrho hH as ⟨a_hat, ha_hat⟩
  obtain ⟨ahat, ⟨⟩⟩ := a_hat
  -- `s` and `e`.
  set sg := Std.Array.from (n := 32#usize) sigma.val hsl' with hsg
  have hcbd : ∀ N : ℕ, cbd (η₁ ps) sg N = SamplePolyCBD (η := η₁ ps) (PRF (η₁ ps) σ (N : Byte)) := by
    intro N
    unfold cbd
    rw [hsig]
  have h0 : (0#u8).val = 0 := rfl
  have hη := Η.val_le (η₁ ps)
  apply spec_bind_ok
  step as ⟨s4, back, hs4v, hs4l, hback⟩
  step as ⟨s5, back1, hs5v, hs5l, hback1⟩
  step as ⟨s6_none, _, hs6_none_v, _⟩
  have hs6_none_l : s6_none.length = 0 := by simp [Slice.length, hs6_none_v, Std.Array.empty]
  refine WP.spec_bind (sample_poly_cbd_spec h (eta1U ps) (η₁ ps) (η₁ ps).val (eta1U_val ps) rfl sg 0#u8 s4 s5 s6_none
    (by rw [hs4l, hs5l, hs6_none_l, hkU, h0]; omega)) ?_
  rintro ⟨s6, s7, _⟩ ⟨hl6, hl7, -, hq⟩
  have hS : VHolds (-3) 3 (kU ps).val (back s6).val (cbd (η₁ ps) sg) := by
    intro j hj
    rw [hback s6 (by rw [hl6, hs4l])]
    have := hq j (by rw [hs4l, hs5l, hs6_none_l]; omega)
    unfold get3 at this
    rw [ite_eq_left (by rw [hl6, hs4l]; exact hj), h0, Nat.zero_add] at this
    exact Holds.mono this (by omega) (by omega)
  have hE : VHolds (-3) 3 (kU ps).val (back1 s7).val (fun j => cbd (η₁ ps) sg (k ps + j)) := by
    intro j hj
    rw [hback1 s7 (by rw [hl7, hs5l])]
    have := hq (k ps + j) (by rw [hs4l, hs5l, hs6_none_l, hkU]; omega)
    unfold get3 at this
    rw [ite_eq_right (by rw [hl6, hs4l, hkU]; omega),
      ite_eq_left (by rw [hl6, hl7, hs4l, hs5l, hkU]; omega),
      hl6, hs4l, hkU, h0, Nat.zero_add, Nat.add_sub_cancel_left] at this
    exact Holds.mono this (by omega) (by omega)
  -- `ŝ`, `ê`, and `t̂`.
  refine WP.spec_bind (ntt_spec hv _ hP.vec (back s6) (cbd (η₁ ps) sg)
    (fun j hj => Holds.mono (hS j hj) (by norm_num) (by norm_num))) ?_
  rintro ⟨sh, ⟨⟩⟩ hsh
  refine WP.spec_bind (ntt_spec hv _ hP.vec (back1 s7) (fun j => cbd (η₁ ps) sg (k ps + j))
    (fun j hj => Holds.mono (hE j hj) (by norm_num) (by norm_num))) ?_
  rintro ⟨eh, ⟨⟩⟩ heh
  refine WP.spec_bind (mul_add_spec hv ps P.VectorInst hP.vec hP.cache P.FixedArraySelf_MatrixMlkemPolyInst hP.mat
    ahat sh eh (fun i j => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])) (fun j => NTT (cbd (η₁ ps) sg j))
    (fun i => NTT (cbd (η₁ ps) sg (k ps + i)))
    (fun i hi j hj => (ha_hat i hi j hj).mono (by norm_num) (by norm_num))
    (fun j hj => (hsh j (by rw [hkU]; exact hj)).ncongr) (fun j hj => heh j (by rw [hkU]; exact hj))) ?_
  rintro ⟨th, ⟨⟩⟩ hth
  have hT : (fun i : ℕ => dot (k ps) (fun j : ℕ => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]))
      (fun j => NTT (cbd (η₁ ps) sg j)) + NTT (cbd (η₁ ps) sg (k ps + i))) = kgT ps ρ σ := by
    funext i
    unfold kgT kgS
    simp only [hcbd]
  rw [hT] at hth
  have hSv : (fun j : ℕ => NTT (cbd (η₁ ps) sg j)) = kgS ps σ := by
    funext j
    unfold kgS
    rw [hcbd]
  -- The encapsulation key's bytes.
  step as ⟨s8, back2, hs8v, hs8l, hback2⟩
  have hs8l' : s8.length = 384 * k ps + 32 := by rw [hs8l, ekU_val]
  step as ⟨i3, hi3⟩
  have hi3v : i3.val = 384 * k ps := by rw [hi3, hkU, Nat.mul_comm]
  step as ⟨tb, rb, sback, hr1, hr2, hr3, hr4, hr5⟩
  refine WP.spec_bind (to_bytes_spec hv P.VectorInst hP.vec hP.enc th (kgT ps ρ σ)
    (fun j hj => hth j (by rw [← hkU]; exact hj))) ?_
  intro t6 ht6
  step as ⟨s9, hs9⟩
  have hs9l : s9.length = k ps := by rw [array_length s9 t6 hs9, hkU]
  step with as_flattened_spec s9 (by rw [hs9l]; scalar_tac) as ⟨s10, hs10⟩
  have hfl : (t6.val.flatMap (·.val)).length = 384 * k ps := by
    rw [flat_length, t6.property, hkU]
    show (k ps : ℕ) * 384 = _
    omega
  have hs10l : s10.length = 384 * k ps := by show s10.val.length = _; rw [hs10, hs9, hfl]
  step as ⟨tb1, htb1⟩
  step as ⟨s11, hs11⟩
  step as ⟨rb1, hrb1⟩
  · rw [hr2, hs8l', hi3v, hs11]
    show _ = (Std.Array.from (n := 32#usize) rho.val hrl).to_slice.val.length
    rw [Std.Array.val_to_slice, Std.Array.from_val]
    have h32 : rho.val.length = 32 := hrl
    omega
  refine WP.spec_bind (MlKemKeygen.transpose_spec ps P.FixedArraySelf_MatrixMlkemPolyInst hP.mat ahat) ?_
  intro c hc
  step with MlKemKeygen.encap_key_new_spec h ps P hP _ _ as ⟨ek, hek1, hek2, hek3, hek4⟩
  refine WP.spec_bind (nreduce_in_place_spec hv _ hP.vec _ sh (kgS ps σ) (fun j hj => by
    rw [← hSv]; exact (hsh j hj).ncongr)) ?_
  rintro ⟨sh1, ⟨⟩⟩ hsh1
  refine WP.spec_bind (to_bytes_spec hv P.VectorInst hP.vec hP.enc sh1 (kgS ps σ) hsh1) ?_
  intro dk hdk
  apply (WP.spec_ok _).2
  have hbytes : (back2 (sback (tb1, rb1))).val = t6.val.flatMap (·.val) ++ rho.val := by
    have hl1 : tb1.length = i3.val := by rw [htb1, hs10l, hi3v]
    have hl2 : rb1.length = s8.length - i3.val := by
      rw [hrb1, hs8l', hi3v, hs11]
      show (Std.Array.from (n := 32#usize) rho.val hrl).to_slice.val.length = _
      rw [Std.Array.val_to_slice, Std.Array.from_val]
      have h32 : rho.val.length = 32 := hrl
      omega
    obtain ⟨hv, hl⟩ := hr5 tb1 rb1 hl1 hl2
    rw [hback2 _ (by rw [hl, hs8l]), hv, htb1, hrb1, hs10, hs9, hs11, Std.Array.val_to_slice,
      Std.Array.from_val]
  refine ⟨?_, ?_, hek3, ⟨_, hek4, ⟨?_, ?_⟩⟩, ?_⟩
  · rw [hek1, hbytes]
    simp only [bv, List.map_append]
    rw [← bv, ← bv, bv_flat (k ps) _ (by rw [t6.property, hkU]) _ (fun j hj => ht6 j (by rw [hkU]; exact hj)),
      ← hrho, Std.Array.from_val]
  · rw [hek2, hek1]
  · exact hth
  · intro i hi j hj
    simp only
    rw [hc i hi j hj]
    exact ha_hat j hj i hi
  · exact bv_flat (k ps) _ (by rw [dk.property, hkU]) _ (fun j hj => hdk j (by rw [hkU]; exact hj))

/-- `kpke_keygen` without a termination hypothesis: it never fails, and if it
returns, `SampleNTT` finishes on every matrix entry. -/
theorem kpke_keygen_dspec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (d : Std.Array U8 32#usize) :
    mid.mlkem.DecapKey.kpke_keygen P d ⦃ _ =>
      ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts ((kgG ps (toVec 32 d.val d.property)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList ⦄div := by
  by_cases hH : ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
      Halts ((kgG ps (toVec 32 d.val d.property)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList
  · exact WP.dspec_mono (WP.spec_dspec _ _ _ (kpke_keygen_spec hv h ps P hP d hH)) (fun _ _ => hH)
  unfold mid.mlkem.DecapKey.kpke_keygen
  simp only [hP.K, hP.ETA1, zero_eq _ hP.vec, hP.vec.as_mut, hP.ek.filled, hP.ek.as_mut, hP.enc.as_ref, bind_ok]
  have hkU : (kU ps).val = k ps := kU_val ps
  have hk := k_bounds ps
  have hk4 := kU_le ps
  step with sha3ctx_new_spec 72#usize 64#usize (by decide) (by decide) as ⟨g, hg⟩
  step as ⟨s, hs⟩
  step with sha3ctx_update_spec h (by decide) g [] hg s as ⟨g1, hg1⟩
  step as ⟨i1, hi1⟩
  step as ⟨s1, hs1⟩
  step with sha3ctx_update_spec h (by decide) g1 _ hg1 s1 as ⟨g2, hg2⟩
  step with sha3ctx_finish_spec h (by decide) g2 _ hg2 as ⟨g3, hg3⟩
  step as ⟨s2, hs2⟩
  have hg3l : g3.val.length = 64 := g3.property
  have hs2v : s2.val = g3.val := by rw [hs2, Std.Array.val_to_slice]
  step as ⟨rho, sigma, hrl, hsl, hrv, hsv⟩
  have hsl' : sigma.length = 32 := by rw [hsl]; show s2.val.length - 32 = 32; rw [hs2v, hg3l]
  rw [try_copy_eq 32#usize _ rho hrl, try_copy_eq 32#usize _ sigma hsl']
  simp only [core.result.Result.unwrap, low.ct.into_public, bind_ok]
  have hi1v : i1.val = k ps := by
    rw [hi1, UScalar.cast_val_eq, hkU]
    exact Nat.mod_eq_of_lt (by simp; omega)
  have hM : bv ([] ++ s.val ++ s1.val) = (toVec 32 d.val d.property ‖ #v[((k ps : ℕ) : Byte)]).toList := by
    rw [List.nil_append, hs, hs1, Std.Array.val_to_slice, Std.Array.val_to_slice]
    exact g_input ps d i1 hi1v
  rw [hM] at hg3
  obtain ⟨hρ, hσ⟩ := g_eq g3.val hg3l _ hg3
  set ρ := (kgG ps (toVec 32 d.val d.property)).1 with hρdef
  set σ := (kgG ps (toVec 32 d.val d.property)).2 with hσdef
  have hrho : bv (Std.Array.from (n := 32#usize) rho.val hrl).val = ρ.toList := by
    rw [Std.Array.from_val, ← hρ, toVec_toList, hrv, hs2v]; rfl
  have hsig : toVec 32 (Std.Array.from (n := 32#usize) sigma.val hsl').val (Std.Array.property _) = σ := by
    rw [← hσ]
    apply toVec_congr
    rw [Std.Array.from_val, hsv, hs2v]
    simp [sub, List.take_of_length_le, hg3l]
  -- COPY-BEGIN assembly
  obtain ⟨b, hb⟩ := interleaves_ok h
  simp only [hb, bind_ok]
  rw [← ite_and]
  by_cases hi : kU ps = 3#usize ∧ b = true
  · rw [ite_eq_left hi]
    obtain ⟨h3, -⟩ := hi
    have hps : ps = .ML_KEM_768 := by
      have h3' := congrArg UScalar.val h3
      rw [kU_val] at h3'
      cases ps <;> first | rfl | exact absurd h3' (by decide)
    subst hps
    exact kpke_keygen_interleaved_dspec hv h P hP _ _ ρ σ hrho hsig
  rw [ite_eq_right hi]
  -- COPY-END assembly
  rw [MlKemSample.boxed_eq P hP, bind_ok]
  step with sample_dspec hv h ps P.FixedArraySelf_MatrixMlkemPolyInst hP.mat
    (Std.Array.repeat (kkU ps) (Std.Array.repeat 256#usize 0#i16), ()) _ ρ hrho as ⟨_, hH'⟩
  exact absurd hH' hH

/-- `ByteDecode_12` undoes `ByteEncode_12`. -/
theorem byteDecode_byteEncode12 (F : Polynomial) :
    (ByteDecode (d := 12) (ByteEncode 12 F (by omega)) (by omega) : Polynomial) = F := by
  apply Vector.ext
  intro i hi
  rw [← getElem!_pos _ i hi, ← getElem!_pos F i hi, ByteDecode_get _ _ i hi]
  have hb : ∀ j : Fin 12, bit (ByteEncode 12 F (by omega)) (i * 12 + j.val) = (F[i]!).val.testBit j.val := by
    intro j
    rw [ByteEncode_bit (d := 12) F _ _ (by omega), show (i * 12 + j.val) / 12 = i by omega,
      show (i * 12 + j.val) % 12 = j.val by omega]
  simp only [hb]
  have hlt : (F[i]!).val < 3329 := ZMod.val_lt (F[i]!)
  rw [← mod_two_pow_eq_sum, Nat.mod_eq_of_lt (by omega)]
  exact ZMod.natCast_zmod_val (F[i]!)

theorem enc12_length (n : ℕ) (F : ℕ → Polynomial) : (enc12 n F).length = 384 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold enc12 at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    omega

/-- 384 bytes from `384 j` of `ByteEncode_12` of `n` polynomials, then more
bytes, are polynomial `j`'s encoding. -/
theorem enc12_block (n : ℕ) (F : ℕ → Polynomial) (ρ : List Byte) (j : ℕ) (hj : j < n) :
    ((enc12 n F ++ ρ).drop (384 * j)).take 384 = (ByteEncode 12 (F j)).toList := by
  induction n generalizing ρ with
  | zero => omega
  | succ n ih =>
    have he : enc12 (n + 1) F = enc12 n F ++ (ByteEncode 12 (F n)).toList := by
      unfold enc12
      rw [List.range_succ, List.flatMap_append]
      simp
    rw [he, List.append_assoc]
    by_cases hjn : j < n
    · exact ih _ hjn
    · obtain rfl : j = n := by omega
      rw [List.drop_left' (enc12_length _ _), List.take_left' (by simp)]

theorem sub_enc (n : ℕ) (l : List U8) (T : ℕ → Polynomial) (ρ : List Byte) (h : bv l = enc12 n T ++ ρ)
    (j : ℕ) (hj : j < n) : bv (sub l (384 * j) 384) = (ByteEncode 12 (T j)).toList := by
  have hb : bv (sub l (384 * j) 384) = ((bv l).drop (384 * j)).take 384 := by
    simp [bv, sub, List.map_take, List.map_drop]
  rw [hb, h, enc12_block n T ρ j hj]

/-- An encapsulation key's polynomial `j` of `t̂`, as `K-PKE.Encrypt` decodes it,
is `T j` when the key is `ByteEncode_12(t̂) ‖ ρ` of coefficients in `[0, q)`. -/
theorem decode_enc (ps : ParameterSet) (ek : EkBytes ps) (T : ℕ → Polynomial) (ρ : List Byte)
    (h : bv ek.val = enc12 (k ps) T ++ ρ) (j : ℕ) (hj : j < k ps) :
    (PolyVector.ByteDecode (k := k ps) 12 (slice (toVec _ ek.val (ek_length ps ek)) 0 (384 * k ps)))[j]! = T j := by
  have hek := ek_length ps ek
  have hjl := mul_succ_le 384 j (k ps) hj
  have hl : (sub ek.val (384 * j) 384).length = (384#usize).val := sub_length _ _ _ (by omega)
  rw [← decode_t_hat ps ek (Std.Array.from _ hl) j hj (by rw [Std.Array.from_val])]
  unfold decode12
  rw [show toVec (32 * 12) (Std.Array.from (sub ek.val (384 * j) 384) hl).val (Std.Array.property _) =
      ByteEncode 12 (T j) (by omega) from Vector.toList_inj.mp (by rw [toVec_toList, Std.Array.from_val,
        sub_enc _ _ T ρ h j hj])]
  exact byteDecode_byteEncode12 (T j)

/-- The 32 bytes after an encapsulation key's encoded `t̂` are `ρ`. -/
theorem rho_enc (ps : ParameterSet) (ek : EkBytes ps) (T : ℕ → Polynomial) (ρ : 𝔹 32)
    (h : bv ek.val = enc12 (k ps) T ++ ρ.toList) :
    slice (toVec _ ek.val (ek_length ps ek)) (384 * k ps) 32 = ρ := by
  have hek := ek_length ps ek
  rw [slice_toVec]
  apply Vector.toList_inj.mp
  rw [toVec_toList]
  have hb : bv (sub ek.val (384 * k ps) 32) = ((bv ek.val).drop (384 * k ps)).take 32 := by
    simp [bv, sub, List.map_take, List.map_drop]
  rw [hb, h, List.drop_left' (enc12_length _ _), List.take_of_length_le (by simp)]

theorem slice_toList {n : ℕ} (v : 𝔹 n) (off len : ℕ) (h : off + len ≤ n) :
    (slice v off len h).toList = (v.toList.drop off).take len := by
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp [slice, Vector.getElem_toList]

/-- The last 32 bytes of the encryption key `K-PKE.KeyGen` makes are its `ρ`. -/
theorem keygen_rho (ps : ParameterSet) (d : 𝔹 32) :
    slice (K_PKE.KeyGen ps d).1 (384 * k ps) 32 = (kgG ps d).1 := by
  apply Vector.toList_inj.mp
  rw [slice_toList, (keygen_eq ps d).1, List.drop_left' (enc12_length _ _), List.take_of_length_le (by simp)]

/-- The decoded form of the encapsulation key `E`: `t̂`'s polynomials and the
transposed matrix, as `K-PKE.Encrypt` reads them from `E`, which
`kpke_encrypt_fips` takes. -/
abbrev EkDecoded (ps : ParameterSet) {X : Type} (D : Decoded ps X) (E : 𝔹 (384 * k ps + 32)) : Prop :=
  DecodedHolds ps D (fun j => (PolyVector.ByteDecode (k := k ps) 12 (slice E 0 (384 * k ps)))[j]!)
    (fun i j => SampleNTT (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]))

/-- The encapsulation key `ek` holds `E`: its bytes, their hash `H(E)`, and
its decoded form. -/
structure EkHolds (ps : ParameterSet) {X : Type} (ek : EncapKey ps X) (E : 𝔹 (384 * k ps + 32)) : Prop where
  bytes : toVec _ ek.bytes.val (ek_length ps ek.bytes) = E
  h_ek : toVec 32 ek.h_ek.val ek.h_ek.property = H E
  hashed : ek.hashed = true
  decoded : ∃ D, ek.decoded = some D ∧ EkDecoded ps D E

/-- `kpke_keygen` is FIPS 203's `K-PKE.KeyGen`, and the encapsulation key it
returns holds its encoding, exactly when `SampleNTT` finishes on each of the
matrix's inputs, and diverges otherwise without failing or panicking. -/
theorem kpke_keygen_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (d : Std.Array U8 32#usize) :
    ((∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (K_PKE.KeyGen ps (toVec 32 d.val d.property)).1 (384 * k ps) 32 ‖ #v[(j : Byte)] ‖
          #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.kpke_keygen P d ⦃ r =>
        toVec _ r.1.bytes.val (ek_length ps r.1.bytes) = (K_PKE.KeyGen ps (toVec 32 d.val d.property)).1 ∧
          dkPke ps r.2 = (K_PKE.KeyGen ps (toVec 32 d.val d.property)).2 ∧
          EkHolds ps r.1 (toVec _ r.1.bytes.val (ek_length ps r.1.bytes)) ⦄) ∧
    (¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (K_PKE.KeyGen ps (toVec 32 d.val d.property)).1 (384 * k ps) 32 ‖ #v[(j : Byte)] ‖
          #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.kpke_keygen P d ⦃ _ => False ⦄div) := by
  simp only [keygen_rho]
  constructor
  · intro hH
    apply WP.spec_mono (kpke_keygen_spec hv h ps P hP d hH)
    rintro ⟨ek, dk⟩ ⟨hb, hh, hhs, ⟨D, hD, hDT, hDA⟩, hdk⟩
    obtain ⟨heq1, heq2⟩ := keygen_eq ps (toVec 32 d.val d.property)
    refine ⟨Vector.toList_inj.mp (by rw [toVec_toList, hb, heq1]), Vector.toList_inj.mp (by
      unfold dkPke; rw [toVec_toList, hdk, heq2]), rfl, h_eq _ _ _ (by rw [toVec_toList]; exact hh), hhs,
      D, hD, ?_, ?_⟩
    · intro j hj
      simp only
      rw [decode_enc ps ek.bytes _ _ hb j hj]
      exact hDT j hj
    · intro i hi j hj
      simp only
      rw [rho_enc ps ek.bytes _ _ hb]
      exact hDA i hi j hj
  · intro hn
    exact dspec_false_of_not (kpke_keygen_dspec hv h ps P hP d) hn

end MlKemKeygen

end rind.x86_64
