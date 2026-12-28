module
public import Rind.HaclP256
public import Rind.Sha2Lemmas
public import Rind.X86_64.P256Agreement
public import Rind.X86_64.EcdsaPublicKey
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-!
# P-256's encodings, key pairs and ECDH are HACL*'s

`Rind.HaclP256` transliterates HACL*'s `Spec.P256`. Each theorem here says one
of the specs rind's P-256 theorems state is that one, on the lengths HACL*'s
types fix: `x962Coords_eq`, `x962Outcome_ok`, `p256PublicKey_iff`,
`x962Compress_eq`, `decompress_eq`, `sec1Outcome_ok`, `p256Agreement_ok`,
and `sha256E_eq`. An outcome is HACL*'s in which inputs it accepts and what it
gives for them. Which error refuses the rest is rind's own choice.

HACL* has no hybrid encoding, so `sec1Outcome_ok` leaves `x962Hybrid` as it
is. `admin/prove` writes the other targets' proofs from this file by renaming
the target.
-/

namespace rind.x86_64.P256Hacl
open rind.spec.hacl (bytes AffPoint affPointLoad affPointStore pkUncompressedToRaw pkUncompressedFromRaw
  pkCompressedToRaw pkCompressedFromRaw loadPoint validatePublicKey secretToPublic ecdh digestQ)

/-! ## Bytes -/

theorem index_zero (b : List U8) (t : U8) (ht : t ≠ 0#u8) :
    rind.hacl.index (bytes b) 0 = t.bv ↔ b.head? = some t := by
  rcases b with _ | ⟨u, b⟩
  · simp only [rind.hacl.index, bytes, List.map_nil, List.getD_nil, List.head?_nil, reduceCtorEq, iff_false]
    intro h
    exact ht ((UScalar.eq_equiv_bv_eq _ _).mpr h.symm)
  · simp only [rind.hacl.index, bytes, List.map_cons, List.getD_cons_zero, List.head?_cons, Option.some.injEq]
    exact (UScalar.eq_equiv_bv_eq _ _).symm

theorem bytes_injective : Function.Injective bytes :=
  List.map_injective_iff.2 fun x y h => (UScalar.eq_equiv_bv_eq x y).mpr h

/-- `x962Coords` reads the two numbers `aff_point_load` reads of the bytes
after the tag. -/
theorem x962Coords_eq (b : List U8) :
    x962Coords b = (rind.hacl.natFromIntseqBe (rind.hacl.sub (rind.hacl.sub (bytes b) 1 64) 0 32),
      rind.hacl.natFromIntseqBe (rind.hacl.sub (rind.hacl.sub (bytes b) 1 64) 32 32)) := by
  have h1 : rind.hacl.sub (rind.hacl.sub (bytes b) 1 64) 0 32 = bytes (b.slice 1 33) := by
    simp [rind.hacl.sub, rind.hacl.slice, List.slice, List.map_take, List.take_take]
  have h2 : rind.hacl.sub (rind.hacl.sub (bytes b) 1 64) 32 32 = bytes (b.slice 33 65) := by
    simp [rind.hacl.sub, rind.hacl.slice, List.slice, List.map_take, List.map_drop, List.drop_take,
      List.take_take]
  simp only [h1, h2, hacl.natFromIntseqBe_bytes, x962Coords]

/-- The point HACL* loads from a key that starts with a 4. -/
theorem uncompressed_load (b : List U8) :
    (pkUncompressedToRaw (bytes b)).bind affPointLoad =
      if b.head? = some 4#u8 ∧ p256OnCurve (some (x962Coords b)) then some (x962Coords b) else none := by
  rw [hacl.uncompressed_load]
  exact if_congr (and_congr_left' (index_zero b 4#u8 (by decide))) rfl rfl

/-- `pk_uncompressed_from_raw` after `point_store` is X9.62's uncompressed
encoding. -/
theorem uncompressed_store (b : List U8) {P : AffPoint} (h1 : P.1 < 256 ^ 32) (h2 : P.2 < 256 ^ 32) :
    bytes b = pkUncompressedFromRaw (affPointStore P) ↔
      b.length = 65 ∧ b.head? = some 4#u8 ∧ x962Coords b = P := by
  have hl (n : Nat) := rsa.hacl_natToIntseqBe_length 32 n
  constructor
  · intro h
    have hlen := congrArg List.length h
    simp only [bytes, List.length_map, pkUncompressedFromRaw, affPointStore, rind.hacl.create, List.length_append,
      List.length_replicate, hl] at hlen
    refine ⟨by omega, (index_zero b 4#u8 (by decide)).mp ?_, ?_⟩
    · rw [h]; rfl
    · have h64 : rind.hacl.sub (bytes b) 1 64 =
          rind.hacl.natToIntseqBe 32 P.1 ++ rind.hacl.natToIntseqBe 32 P.2 := by
        rw [h]
        simp only [rind.hacl.sub, rind.hacl.slice, pkUncompressedFromRaw, affPointStore, rind.hacl.create,
          List.replicate_one, List.singleton_append, List.drop_succ_cons, List.drop_zero]
        exact List.take_of_length_le (by simp [hl])
      have e1 : rind.hacl.sub (rind.hacl.natToIntseqBe 32 P.1 ++ rind.hacl.natToIntseqBe 32 P.2) 0 32 =
          rind.hacl.natToIntseqBe 32 P.1 := by
        rw [rind.hacl.sub, rind.hacl.slice, List.drop_zero, List.take_append_of_le_length (by simp [hl]),
          List.take_of_length_le (by simp [hl])]
      have e2 : rind.hacl.sub (rind.hacl.natToIntseqBe 32 P.1 ++ rind.hacl.natToIntseqBe 32 P.2) 32 32 =
          rind.hacl.natToIntseqBe 32 P.2 := by
        rw [rind.hacl.sub, rind.hacl.slice, List.drop_append_of_le_length (by simp [hl]),
          List.drop_of_length_le (by simp [hl]), List.nil_append, List.take_of_length_le (by simp [hl])]
      rw [x962Coords_eq, h64, e1, e2, hacl.natFrom_natTo 32 _ h1, hacl.natFrom_natTo 32 _ h2]
  · rintro ⟨hb, h4, rfl⟩
    obtain ⟨t, xy, rfl⟩ : ∃ t xy, b = t :: xy := by
      cases b with
      | nil => simp at hb
      | cons t xy => exact ⟨t, xy, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at h4
    subst h4
    simp only [List.length_cons] at hb
    have e1 : (4#u8 :: xy).slice 1 33 = xy.take 32 := by simp [List.slice]
    have e2 : (4#u8 :: xy).slice 33 65 = xy.drop 32 := by
      simp only [List.slice, List.drop_succ_cons]
      exact List.take_of_length_le (by simp; omega)
    simp only [pkUncompressedFromRaw, affPointStore, x962Coords, e1, e2]
    rw [hacl.natToIntseqBe_beNat _ 32 (by simp; omega), hacl.natToIntseqBe_beNat _ 32 (by simp; omega)]
    simp only [bytes, ← List.map_append, List.take_append_drop]
    rfl

/-! ## Keys -/

/-- `x962Outcome` accepts what HACL*'s `pk_uncompressed_to_raw`, then
`validate_public_key`, does of 65 bytes, with `good` of the key. -/
def Accepts (b : List U8) : Prop :=
  b.length = 65 ∧ ∃ raw, pkUncompressedToRaw (bytes b) = some raw ∧ validatePublicKey raw = true

theorem accepts_iff (b : List U8) :
    Accepts b ↔ b.length = 65 ∧ b.head? = some 4#u8 ∧ p256OnCurve (some (x962Coords b)) := by
  refine and_congr_right fun _ => ?_
  have h := uncompressed_load b
  simp only [validatePublicKey, hacl.loadPoint_isSome]
  cases hr : pkUncompressedToRaw (bytes b) with
  | none =>
    rw [hr, Option.bind_none] at h
    simp only [reduceCtorEq, false_and, exists_false, false_iff]
    intro hc
    rw [ite_eq_left hc] at h
    cases h
  | some raw =>
    rw [hr, Option.bind_some] at h
    simp only [Option.some.injEq, exists_eq_left', h]
    split <;> simp_all

theorem x962Outcome_ok {α : Type} (b : List U8) (good : α → Prop) (a : α) :
    P256.x962Outcome b good (.Ok a) ↔ Accepts b ∧ good a := by
  rw [accepts_iff, P256.x962Outcome]
  cases b.head? with
  | none => simp
  | some t =>
    by_cases h4 : t = 4#u8 <;> by_cases hl : b.length = 65 <;>
      by_cases hc : p256OnCurve (some (x962Coords b)) <;> simp [h4, hl, hc]

theorem x962Outcome_err {α : Type} (b : List U8) (good : α → Prop) :
    (∃ e, P256.x962Outcome b good (.Err e)) ↔ ¬ Accepts b := by
  rw [accepts_iff]
  simp only [P256.x962Outcome]
  cases b.head? with
  | none => simp
  | some t =>
    by_cases h4 : t = 4#u8 <;> by_cases hl : b.length = 65 <;>
      by_cases hc : p256OnCurve (some (x962Coords b)) <;> simp [h4, hl, hc]

/-- A multiple of a point of the curve has coordinates 32 bytes hold. -/
theorem pow_lt {P : P256Point} (hP : p256OnCurve P) {k x y : Nat} (h : p256Pow P k = some (x, y)) :
    p256OnCurve (some (x, y)) ∧ x < 256 ^ 32 ∧ y < 256 ^ 32 := by
  have hc : p256OnCurve (some (x, y)) := by
    obtain ⟨X, rfl⟩ := nist.exists_fromM b256_ne_two.1 b256_ne_two.2 hP
    have hk : p256Pow (nist.fromM X) k = nist.fromM (k • X) := nist.pow_fromM X k
    rw [← h, hk]
    exact nist.onCurve_fromM _
  have hp : p256 < 256 ^ 32 := by simp [p256]
  exact ⟨hc, hc.1.trans hp, hc.2.1.trans hp⟩

/-- `p256PublicKey`: the key `secret_to_public` gives the scalar `sk`, as
`pk_uncompressed_from_raw` encodes it. -/
theorem p256PublicKey_iff (sk b : List U8) (hn : beNat sk < n256) :
    p256PublicKey (beNat sk) b ↔
      ∃ raw, secretToPublic (bytes sk) = some raw ∧ bytes b = pkUncompressedFromRaw raw := by
  rw [hacl.secretToPublic_eq, p256PublicKey]
  by_cases h0 : 0 < beNat sk
  · obtain ⟨x, y, hq⟩ : ∃ x y, p256Pow p256G (beNat sk) = some (x, y) := by
      cases h : p256Pow p256G (beNat sk) with
      | none => exact (p256_order _ p256OnCurve_G (by simp [p256G]) _ h0 hn h).elim
      | some P => exact ⟨P.1, P.2, rfl⟩
    obtain ⟨-, hx, hy⟩ := pow_lt p256OnCurve_G hq
    simp only [h0, hn, and_self, ↓reduceIte, Option.some.injEq, exists_eq_left', hq, Option.getD_some]
    rw [uncompressed_store b hx hy]
    exact and_congr_right fun _ => and_congr_right fun _ => eq_comm
  · have : beNat sk = 0 := by omega
    simp [this, nist.pow]

/-! ## Compressed keys -/

/-- `x962Compress` is `pk_compressed_from_raw` of the bytes after the tag. -/
theorem x962Compress_eq (b : List U8) (hl : b.length = 65) :
    bytes (x962Compress b) = pkCompressedFromRaw (bytes (b.drop 1)) := by
  obtain ⟨t, xy, rfl⟩ : ∃ t xy, b = t :: xy := by
    cases b with
    | nil => simp at hl
    | cons t xy => exact ⟨t, xy, rfl⟩
  simp only [List.length_cons] at hl
  obtain ⟨ys, y, rfl⟩ : ∃ ys y, xy = ys ++ [y] := by
    rcases List.eq_nil_or_concat xy with rfl | ⟨ys, y, rfl⟩
    · simp at hl
    · exact ⟨ys, y, by simp⟩
  simp only [List.length_append, List.length_singleton] at hl
  have hx : rind.hacl.sub (bytes (ys ++ [y])) 0 32 = bytes ((t :: (ys ++ [y])).slice 1 33) := by
    simp [rind.hacl.sub, rind.hacl.slice, List.slice, List.map_take]
  have hy : rind.hacl.natFromIntseqBe (rind.hacl.sub (bytes (ys ++ [y])) 32 32) % 2 = y.bv.toNat % 2 := by
    have : rind.hacl.sub (bytes (ys ++ [y])) 32 32 = bytes (ys.drop 32) ++ [y.bv] := by
      rw [hacl.sub_bytes, List.slice, List.drop_append_of_le_length (by omega),
        List.take_of_length_le (by simp; omega)]
      simp [bytes]
    rw [this, hacl.natFromIntseqBe_snoc]
    omega
  have ht : ∀ v : BitVec 8, (2#8 ||| (v &&& 1#8)) = if v.toNat % 2 = 1 then 3#8 else 2#8 := by decide
  simp only [x962Compress, List.drop_succ_cons, List.drop_zero, pkCompressedFromRaw, hx, hy, beq_iff_eq,
    rind.hacl.create, List.replicate_one, List.singleton_append]
  have hlast : (t :: (ys ++ [y])).getLastD 0#u8 = y := by
    rw [← List.cons_append, List.getLastD_concat]
  rw [hlast]
  refine congrArg₂ List.cons ?_ rfl
  exact ht y.bv

/-- `decompress` is `pk_compressed_to_raw`, then `load_point`, of 33 bytes. -/
theorem decompress_eq (b : List U8) (hl : b.length = 33) :
    P256Decompress.decompress b = (pkCompressedToRaw (bytes b)).bind loadPoint := by
  have hm : loadPoint = fun r => (affPointLoad r).map fun P => P256Decompress.toM (some P) := by
    funext r
    rw [loadPoint]
    cases affPointLoad r <;> rfl
  have hb : (pkCompressedToRaw (bytes b)).bind loadPoint =
      ((pkCompressedToRaw (bytes b)).bind affPointLoad).map fun P => P256Decompress.toM (some P) := by
    rw [hm]
    cases pkCompressedToRaw (bytes b) <;> rfl
  rw [hb, hacl.compressed_load b hl]
  obtain ⟨t, xs, rfl⟩ : ∃ t xs, b = t :: xs := by
    cases b with
    | nil => simp at hl
    | cons t xs => exact ⟨t, xs, rfl⟩
  replace hl : xs.length = 32 := by simpa using hl
  have hs : rind.hacl.natFromIntseqBe (rind.hacl.sub (bytes (t :: xs)) 1 32) = beNat xs := by
    rw [hacl.sub_bytes, hacl.natFromIntseqBe_bytes, List.slice, List.drop_succ_cons, List.drop_zero,
      List.take_of_length_le (by omega)]
  obtain ⟨x, hx⟩ : ∃ x : ZMod p256, x = (beNat xs : ZMod p256) := ⟨_, rfl⟩
  obtain ⟨rhs, hr⟩ : ∃ rhs, rhs = x ^ 3 - 3 * x + b256 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = rhs ^ ((p256 + 1) / 4) := ⟨_, rfl⟩
  have h0 : rind.hacl.index (bytes (t :: xs)) 0 = t.bv := rfl
  have h2 : t.bv = 2 ↔ t.val = 2 := by
    rw [← BitVec.toNat_inj]; rfl
  have h3 : t.bv = 3 ↔ t.val = 3 := by
    rw [← BitVec.toNat_inj]; rfl
  rw [hacl.affPointDecompress_eq _ (hx.trans (by rw [hs])) hr hy, h0, hs]
  rw [P256Decompress.decompress]
  simp only [h2, h3, ← hx, ← hr, ← hy, hl, true_and]
  by_cases hc : (t.val = 2 ∨ t.val = 3) ∧ beNat xs < p256
  · by_cases hq : y ^ 2 = rhs
    · simp only [hc, hq, and_self, ↓reduceIte, Option.map_some]
      rfl
    · simp only [hc, hq, and_self, and_false, ↓reduceIte, Option.map_none]
  · simp only [hc, false_and, ↓reduceIte, Option.map_none]

/-- `pk_compressed_to_raw` takes 33 bytes, and `decompress` refuses others. -/
theorem decompress_length {b : List U8} {X} (h : P256Decompress.decompress b = some X) : b.length = 33 := by
  rcases b with _ | ⟨t, xs⟩
  · simp [P256Decompress.decompress] at h
  · by_contra hl
    rw [P256Decompress.decompress, ite_eq_right (fun hc => hl (by simp [hc.1]))] at h
    cases h

theorem decompress_tag {t : U8} {xs : List U8} {X} (h : P256Decompress.decompress (t :: xs) = some X) :
    t = 2#u8 ∨ t = 3#u8 := by
  by_contra hn
  rw [P256Decompress.decompress, ite_eq_right (fun hc => hn (hc.2.1.imp (fun h => UScalar.eq_of_val_eq h)
    (fun h => UScalar.eq_of_val_eq h)))] at h
  cases h

/-- A point `decompress` gives is finite. -/
theorem decompress_finite {b : List U8} {X} (h : P256Decompress.decompress b = some X) :
    ∃ P, nist.fromM X = some P := by
  rw [decompress_eq b (decompress_length h)] at h
  obtain ⟨raw, -, hX⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨P, -, hP⟩ := hacl.loadPoint_eq_some.mp hX
  exact ⟨P, hP⟩

/-! ## Every encoding -/

/-- The point HACL* loads from `b`, after `pk_uncompressed_to_raw` or
`pk_compressed_to_raw`. A hybrid key, which HACL* has not, is
`x962Hybrid` of itself, and loads as the uncompressed one with its coordinates. -/
def Loads (b : List U8) (P : AffPoint) : Prop :=
  b.length = 65 ∧ (pkUncompressedToRaw (bytes b)).bind affPointLoad = some P ∨
  b.length = 33 ∧ (pkCompressedToRaw (bytes b)).bind affPointLoad = some P ∨
  (1 < b.length ∧ x962Hybrid b = b) ∧ b.length = 65 ∧
    (pkUncompressedToRaw (bytes (4#u8 :: b.tail))).bind affPointLoad = some P

theorem loads_uncompressed (b : List U8) (P : AffPoint) :
    b.length = 65 ∧ (pkUncompressedToRaw (bytes b)).bind affPointLoad = some P ↔
      b.length = 65 ∧ b.head? = some 4#u8 ∧ p256OnCurve (some (x962Coords b)) ∧ x962Coords b = P := by
  rw [uncompressed_load]
  refine and_congr_right fun _ => ?_
  by_cases hc : b.head? = some 4#u8 ∧ p256OnCurve (some (x962Coords b))
  · simp [hc]
  · rw [ite_eq_right hc]
    simp only [reduceCtorEq, false_iff]
    exact fun h => hc ⟨h.1, h.2.1⟩

theorem loads_compressed (b : List U8) (P : AffPoint) :
    b.length = 33 ∧ (pkCompressedToRaw (bytes b)).bind affPointLoad = some P ↔
      ∃ X, P256Decompress.decompress b = some X ∧ nist.fromM X = some P := by
  constructor
  · rintro ⟨hl, h⟩
    rw [decompress_eq b hl]
    cases hr : pkCompressedToRaw (bytes b) with
    | none => rw [hr] at h; cases h
    | some raw =>
      rw [hr, Option.bind_some] at h
      have hs := hacl.loadPoint_isSome raw
      rw [h] at hs
      obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨Q, hQ, hXQ⟩ := hacl.loadPoint_eq_some.mp hX
      rw [h] at hQ
      cases hQ
      exact ⟨X, hX, hXQ⟩
  · rintro ⟨X, hX, hP⟩
    have hl := decompress_length hX
    refine ⟨hl, ?_⟩
    rw [decompress_eq b hl] at hX
    cases hr : pkCompressedToRaw (bytes b) with
    | none => rw [hr] at hX; cases hX
    | some raw =>
      rw [hr, Option.bind_some] at hX
      obtain ⟨Q, hQ, hXQ⟩ := hacl.loadPoint_eq_some.mp hX
      rw [hP] at hXQ
      cases hXQ
      exact hQ

/-- `Loads`, by the tag. -/
theorem loads_cons (t : U8) (rest : List U8) (P : AffPoint) :
    Loads (t :: rest) P ↔
      (t = 4#u8 ∧ Accepts (t :: rest) ∧ x962Coords (t :: rest) = P) ∨
      ((t = 2#u8 ∨ t = 3#u8) ∧ ∃ X, P256Decompress.decompress (t :: rest) = some X ∧ nist.fromM X = some P) ∨
      ((t = 6#u8 ∨ t = 7#u8) ∧ (1 < (t :: rest).length ∧ x962Hybrid (t :: rest) = t :: rest) ∧ Accepts (4#u8 :: rest) ∧
        x962Coords (4#u8 :: rest) = P) := by
  constructor
  · rintro (h | h | ⟨hh, hl, h⟩)
    · obtain ⟨hl, h4, hc, hP⟩ := (loads_uncompressed _ P).mp h
      exact .inl ⟨Option.some.inj h4, (accepts_iff _).mpr ⟨hl, h4, hc⟩, hP⟩
    · obtain ⟨X, hX, hP⟩ := (loads_compressed _ P).mp h
      exact .inr (.inl ⟨decompress_tag hX, X, hX, hP⟩)
    · obtain ⟨hl, h4, hc, hP⟩ := (loads_uncompressed (4#u8 :: rest) P).mp ⟨hl, h⟩
      exact .inr (.inr ⟨((eq_x962Hybrid_iff _ _).mp hh).1, hh, (accepts_iff _).mpr ⟨hl, h4, hc⟩, hP⟩)
  · rintro (⟨-, ha, hP⟩ | ⟨-, h⟩ | ⟨-, hh, ha, hP⟩)
    · obtain ⟨hl, h4, hc⟩ := (accepts_iff _).mp ha
      exact .inl ((loads_uncompressed _ P).mpr ⟨hl, h4, hc, hP⟩)
    · exact .inr (.inl ((loads_compressed _ P).mpr h))
    · obtain ⟨hl, h4, hc⟩ := (accepts_iff _).mp ha
      exact .inr (.inr ⟨hh, (loads_uncompressed _ P).mpr ⟨hl, h4, hc, hP⟩⟩)

/-- `x962Outcome`, for any point that `good` takes. -/
theorem x962Outcome_coords_ok {α : Type} (b : List U8) (good : nist.Point → α → Prop) (a : α) :
    P256.x962Outcome b (good (some (x962Coords b))) (.Ok a) ↔
      ∃ P, (Accepts b ∧ x962Coords b = P) ∧ good (some P) a := by
  simp [x962Outcome_ok]

/-- `sec1Outcome` accepts the keys HACL* loads, with `good` of the point. -/
theorem sec1Outcome_ok {α : Type} (b : List U8) (good : nist.Point → α → Prop) (a : α) :
    P256.sec1Outcome b good (.Ok a) ↔ ∃ P, Loads b P ∧ good (some P) a := by
  rcases b with _ | ⟨t, rest⟩
  · simp [P256.sec1Outcome, Loads]
  simp only [P256.sec1Outcome, loads_cons]
  have h42 : ¬ (4#u8 = 2#u8 ∨ 4#u8 = 3#u8) := by decide
  have h46 : ¬ (4#u8 = 6#u8 ∨ 4#u8 = 7#u8) := by decide
  by_cases h4 : t = 4#u8
  · subst h4
    simp only [↓reduceIte, h42, h46, false_and, or_false, true_and]
    exact x962Outcome_coords_ok _ good a
  by_cases h2 : t = 2#u8 ∨ t = 3#u8
  · have h6 : ¬ (t = 6#u8 ∨ t = 7#u8) := by rcases h2 with rfl | rfl <;> decide
    simp only [h4, h2, h6, ↓reduceIte, false_and, or_false, false_or, true_and]
    cases hd : P256Decompress.decompress (t :: rest) with
    | none => simp
    | some X =>
      obtain ⟨P, hP⟩ := decompress_finite hd
      simp [hP]
  by_cases h6 : t = 6#u8 ∨ t = 7#u8
  · by_cases hh : 1 < (t :: rest).length ∧ x962Hybrid (t :: rest) = t :: rest
    · simp only [h4, h2, h6, hh, ↓reduceIte, false_and, false_or, true_and]
      exact x962Outcome_coords_ok _ good a
    · simp only [h4, h2, h6, hh, ↓reduceIte, false_and, and_false, or_false]; simp
  · simp [h4, h2, h6]

theorem sec1Outcome_err {α : Type} (b : List U8) (good : nist.Point → α → Prop) :
    (∃ e, P256.sec1Outcome b good (.Err e)) ↔ ¬ ∃ P, Loads b P := by
  rcases b with _ | ⟨t, rest⟩
  · simp [P256.sec1Outcome, Loads]
  simp only [P256.sec1Outcome, loads_cons]
  have h42 : ¬ (4#u8 = 2#u8 ∨ 4#u8 = 3#u8) := by decide
  have h46 : ¬ (4#u8 = 6#u8 ∨ 4#u8 = 7#u8) := by decide
  by_cases h4 : t = 4#u8
  · subst h4
    simp only [↓reduceIte, h42, h46, false_and, or_false, true_and, exists_and_left, exists_eq', and_true]
    exact x962Outcome_err _ _
  by_cases h2 : t = 2#u8 ∨ t = 3#u8
  · have h6 : ¬ (t = 6#u8 ∨ t = 7#u8) := by rcases h2 with rfl | rfl <;> decide
    simp only [h4, h2, h6, ↓reduceIte, false_and, or_false, false_or, true_and]
    cases hd : P256Decompress.decompress (t :: rest) with
    | none => simpa using ⟨.BadSignature⟩
    | some X =>
      obtain ⟨P, hP⟩ := decompress_finite hd
      simp [hP]
  by_cases h6 : t = 6#u8 ∨ t = 7#u8
  · by_cases hh : 1 < (t :: rest).length ∧ x962Hybrid (t :: rest) = t :: rest
    · simp only [h4, h2, h6, hh, ↓reduceIte, false_and, false_or, true_and, exists_and_left, exists_eq', and_true]
      exact x962Outcome_err _ _
    · simp only [h4, h2, h6, hh, ↓reduceIte, false_and, and_false, or_false]; simp
  · simp [h4, h2, h6]

/-! ## ECDH -/

/-- `ecdh`, after `pk_uncompressed_to_raw` of the peer's 65 bytes, gives a
point whose first 32 bytes, its x, are `z`. -/
def Shared (sk peer : List U8) (z : List (BitVec 8)) : Prop :=
  peer.length = 65 ∧ ∃ raw shared, pkUncompressedToRaw (bytes peer) = some raw ∧
    ecdh raw (bytes sk) = some shared ∧ z = rind.hacl.sub shared 0 32

theorem shared_iff (sk peer : List U8) (hn : beNat sk < n256) (z : List (BitVec 8)) :
    Shared sk peer z ↔ peer.length = 65 ∧ peer.head? = some 4#u8 ∧ p256OnCurve (some (x962Coords peer)) ∧
      ∃ x y, p256Pow (some (x962Coords peer)) (beNat sk) = some (x, y) ∧
        z = rind.hacl.natToIntseqBe 32 x := by
  refine and_congr_right fun _ => ?_
  have h := uncompressed_load peer
  simp only [hacl.ecdh_eq]
  by_cases hc : peer.head? = some 4#u8 ∧ p256OnCurve (some (x962Coords peer))
  swap
  · rw [ite_eq_right hc] at h
    refine iff_of_false ?_ fun h => hc ⟨h.1, h.2.1⟩
    rintro ⟨raw, shared, hr, he, -⟩
    rw [hr, Option.bind_some] at h
    rw [h] at he
    simp at he
  rw [ite_eq_left hc] at h
  obtain ⟨raw, hr, hP⟩ := Option.bind_eq_some_iff.mp h
  rw [hr]
  have he (shared) : (if 0 < beNat sk ∧ beNat sk < n256 then
      (affPointLoad raw).map fun P => affPointStore ((p256Pow (some P) (beNat sk)).getD (0, 0))
      else none) = some shared ↔ ∃ x y, p256Pow (some (x962Coords peer)) (beNat sk) = some (x, y) ∧
        affPointStore (x, y) = shared := by
    rw [hP, Option.map_some]
    by_cases h0 : 0 < beNat sk
    · rw [ite_eq_left ⟨h0, hn⟩]
      cases hq : p256Pow (some (x962Coords peer)) (beNat sk) with
      | none => exact (p256_order _ hc.2 (by simp) _ h0 hn hq).elim
      | some Q =>
        obtain ⟨x, y⟩ := Q
        rw [Option.getD_some, Option.some.injEq]
        constructor
        · intro h; exact ⟨x, y, rfl, h⟩
        · rintro ⟨x', y', h, h'⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact h'
    · rw [ite_eq_right fun h => h0 h.1, Nat.eq_zero_of_not_pos h0]
      have h0 : p256Pow (some (x962Coords peer)) 0 = none := rfl
      rw [h0]
      constructor
      · intro h; exact (Option.some_ne_none _ h.symm).elim
      · rintro ⟨x, y, h, -⟩; exact (Option.some_ne_none _ h.symm).elim
  have hs (x y : Nat) : rind.hacl.sub (affPointStore (x, y)) 0 32 = rind.hacl.natToIntseqBe 32 x := by
    have hl := rsa.hacl_natToIntseqBe_length 32 x
    rw [affPointStore, rind.hacl.sub, rind.hacl.slice, List.drop_zero, List.take_append_of_le_length (by simp [hl]),
      List.take_of_length_le (by simp [hl])]
  constructor
  · rintro ⟨_, shared, hr', h, rfl⟩
    cases hr'
    obtain ⟨x, y, hq, rfl⟩ := (he shared).mp h
    exact ⟨hc.1, hc.2, x, y, hq, hs x y⟩
  · rintro ⟨-, -, x, y, hq, hz⟩
    have h := (he (affPointStore (x, y))).mpr ⟨x, y, hq, rfl⟩
    exact ⟨raw, affPointStore (x, y), rfl, h, hz.trans (hs x y).symm⟩

/-- 32 bytes are the number `x` as `nat_to_intseq_be` writes it. -/
theorem beNat_eq_iff (s : Std.Array U8 32#usize) {x : Nat} (hx : x < 256 ^ 32) :
    beNat s.val = x ↔ bytes s.val = rind.hacl.natToIntseqBe 32 x := by
  constructor
  · rintro rfl; exact (hacl.natToIntseqBe_beNat _ 32 (by simp)).symm
  · intro h; rw [← hacl.natFromIntseqBe_bytes, h, hacl.natFrom_natTo 32 x hx]

/-- `p256Agreement` on an on-curve point `P` gives the secret `ecdh` does for
any raw encoding `raw` that `affPointLoad` decodes to `P`. -/
theorem p256Agreement_ok (sk : List U8) (hn : beNat sk < n256) (raw : List (BitVec 8))
    (P : AffPoint) (hraw : affPointLoad raw = some P) (r : high.agreement.Secret) :
    p256Agreement (beNat sk) (some P) (.Ok r) ↔
      ∃ s, r = .P256 s ∧ ∃ shared, ecdh raw (bytes sk) = some shared ∧
        bytes s.val = rind.hacl.sub shared 0 32 := by
  have hc : p256OnCurve (some P) := by
    have h := hacl.affPointLoad_eq raw
    rw [hraw] at h
    dsimp only at h
    split_ifs at h with hon
    · cases h; exact hon
  have hs (x y : Nat) : rind.hacl.sub (affPointStore (x, y)) 0 32 = rind.hacl.natToIntseqBe 32 x := by
    have hl := rsa.hacl_natToIntseqBe_length 32 x
    rw [affPointStore, rind.hacl.sub, rind.hacl.slice, List.drop_zero, List.take_append_of_le_length (by simp [hl]),
      List.take_of_length_le (by simp [hl])]
  simp only [p256Agreement, hacl.ecdh_eq, hraw, Option.map_some]
  by_cases h0 : 0 < beNat sk
  · rw [ite_eq_left ⟨h0, hn⟩]
    cases hq : p256Pow (some P) (beNat sk) with
    | none => exact (p256_order _ hc (by simp) _ h0 hn hq).elim
    | some Q =>
      obtain ⟨x, y⟩ := Q
      obtain ⟨hon, hx, -⟩ := pow_lt hc hq
      simp only [hon, ↓reduceIte, core.result.Result.Ok.injEq, Option.getD_some, Option.some.injEq,
        exists_eq_left', hs]
      refine exists_congr fun s => and_congr_right fun _ => ?_
      exact beNat_eq_iff s hx
  · rw [ite_eq_right fun h => h0 h.1, Nat.eq_zero_of_not_pos h0]
    simp [p256Pow, nist.pow]

theorem p256Agreement_err (sk : List U8) (hn : beNat sk < n256) (raw : List (BitVec 8))
    (P : AffPoint) (hraw : affPointLoad raw = some P) :
    (∃ e, p256Agreement (beNat sk) (some P) (.Err e)) ↔ ecdh raw (bytes sk) = none := by
  have hc : p256OnCurve (some P) := by
    have h := hacl.affPointLoad_eq raw
    rw [hraw] at h
    dsimp only at h
    split_ifs at h with hon
    · cases h; exact hon
  simp only [p256Agreement, hacl.ecdh_eq, hraw, Option.map_some]
  by_cases h0 : 0 < beNat sk
  · rw [ite_eq_left ⟨h0, hn⟩]
    cases hq : p256Pow (some P) (beNat sk) with
    | none => exact (p256_order _ hc (by simp) _ h0 hn hq).elim
    | some Q =>
      obtain ⟨x, y⟩ := Q
      obtain ⟨hon, -, -⟩ := pow_lt hc hq
      simp [hon]
  · rw [ite_eq_right fun h => h0 h.1, Nat.eq_zero_of_not_pos h0]
    simp [p256Pow, nist.pow]

/-! ## Digests -/

/-- `digestE` on P-256 is the `m_q` of any hash. -/
theorem digestE_eq (H : List Byte → List Byte) (msg : List U8) :
    digestE H 32 n256 msg = digestQ (H (bv msg)) := by
  rw [digestE, digestQ, hacl.constants_eq.2.1, ← hacl.natFromIntseqBe_bytes]
  congr 2
  simp [bytes, ofBv, rind.hacl.sub, rind.hacl.slice, List.map_take, List.map_map]

/-- `sha256E` is the `m_q` of SHA-256. -/
theorem sha256E_eq (msg : List U8) : sha256E msg = digestQ (sha256.hash (bv msg)) := by
  have hl := sha256_hash_length (bv msg)
  have hb : (ofBv (sha256.hash (bv msg))).map (·.bv) = sha256.hash (bv msg) := by
    simp [ofBv, List.map_map]
  rw [← digestE_eq, sha256E, digestE, List.take_of_length_le (by simp [ofBv, hl]), ← toNat_fromBEBytes, hb]

end rind.x86_64.P256Hacl
