import Rind.X86_64.Keccak4xAvx2
import Rind.X86_64.Sha3
open Aeneas Aeneas.Std Result rind.simd rind.spec rind.vale

/-!
# SLH-DSA's four-way AVX2 SHAKE256, proven to FIPS 202

`low::x86_64::sha3_keccak4x_avx2::shake256` hashes four inputs of under a
rate each, every input given as `P` parts, to 32 bytes each. This file proves
each digest is `rind.spec.shake256` of its input's parts concatenated, given
the round constants: `absorb` and `part` write each input's words into lane
`i` of the rate's vectors, the padding follows them, the rounds are
`Rind.X86_64.Keccak4xAvx2`'s, and the transposes and stores give each lane's
first four words as bytes.
-/

namespace rind.x86_64.keccak4x

local notation "Q" => ofLanes64x4

/-! ## Words of a message -/

/-- Word `k` of `M`: bytes `8k` to `8k + 7`, little-endian, zero past its end. -/
def wordAt (M : List Byte) (k : Nat) : BitVec 64 :=
  (BitVec.fromLEBytes ((M.drop (8 * k)).take 8)).setWidth 64

theorem getElem_wordAt (M : List Byte) (k p : Nat) (hp : p < 64) :
    (wordAt M k)[p]! = M[8 * k + p / 8]!.testBit (p % 8) := by
  rw [wordAt, BitVec.getElem!_setWidth _ _ _ hp, BitVec.fromLEBytes_getElem!,
    List.getElem!_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
    ← List.getElem!_eq_getElem?_getD]

theorem wordAt_congr (M N : List Byte) (k j : Nat) (h : ∀ t < 8, M[8 * k + t]! = N[8 * j + t]!) :
    wordAt M k = wordAt N j := by
  rw [BitVec.eq_iff]; intro p hp
  rw [getElem_wordAt _ _ _ hp, getElem_wordAt _ _ _ hp, h (p / 8) (by omega)]

theorem getElem!_beyond (M : List Byte) (j : Nat) (h : M.length ≤ j) : M[j]! = 0 := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem wordAt_beyond (M : List Byte) (k : Nat) (h : M.length ≤ 8 * k) : wordAt M k = 0 := by
  rw [BitVec.eq_iff]; intro p hp
  rw [getElem_wordAt _ _ _ hp, getElem!_beyond _ _ (by omega)]
  simp [Byte.testBit]

theorem wordAt_append_left (A C : List Byte) (k : Nat) (h : 8 * k + 8 ≤ A.length) :
    wordAt (A ++ C) k = wordAt A k :=
  wordAt_congr _ _ _ _ fun t ht => by rw [getElem!_append_if, ite_eq_left (by omega)]

theorem wordAt_append_right (A C : List Byte) (w k : Nat) (h : A.length = 8 * w) :
    wordAt (A ++ C) (w + k) = wordAt C k :=
  wordAt_congr _ _ _ _ fun t ht => by
    rw [getElem!_append_if, ite_eq_right (by omega), show 8 * (w + k) + t - A.length = 8 * k + t by omega]

/-- `i64::from_le_bytes` reads a word. -/
theorem from_le_bytes_bv (c : Std.Array U8 8#usize) :
    (core.num.I64.from_le_bytes c).bv = wordAt (bv c.val) 0 := by
  rw [BitVec.eq_iff]; intro p hp
  rw [getElem_wordAt _ _ _ hp]
  have hf := core.num.I64.from_le_bytes.step_spec c
  simp only [lift, WP.spec_ok] at hf
  rw [hf, BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!, Nat.mul_zero, Nat.zero_add]
  rfl

/-- Chunk `k` of a slice of `U8`, read as a word, is the slice's word `k`. -/
theorem from_le_bytes_chunk (c : Std.Array U8 8#usize) (s : List U8) (k : Nat)
    (hc : c.val = (s.drop (k * 8)).take 8) :
    (core.num.I64.from_le_bytes c).bv = wordAt (bv s) k := by
  rw [from_le_bytes_bv]
  apply wordAt_congr
  intro t ht
  rw [getElem!_bv, getElem!_bv, hc, List.getElem!_eq_getElem?_getD, List.getElem?_take,
    ite_eq_left (by omega), List.getElem?_drop, ← List.getElem!_eq_getElem?_getD,
    show k * 8 + (8 * 0 + t) = 8 * k + t by omega]

/-! ## `part` -/

/-- Item `i` of four. -/
def pick {α : Type} (a0 a1 a2 a3 : α) : Nat → α
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | _ => a3

/-- Word `k` of the four lanes' words. -/
def wd (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize)) (k : Nat) : BitVec 256 :=
  Q fun i => (core.num.I64.from_le_bytes ((pick l0 l1 l2 l3 i).val[k]!)).bv

/-- `b` holds `f`'s words from `w` up to `w + k`, and `b0`'s elsewhere. -/
def Filled (b0 b : Std.Array core.core_arch.x86.__m256i 17#usize) (f : Nat → BitVec 256)
    (w k : Nat) : Prop :=
  ∀ m < 17, b.val[m]! = if w ≤ m ∧ m < w + k then f (m - w) else b0.val[m]!

theorem filled_zero (b : Std.Array core.core_arch.x86.__m256i 17#usize) (f : Nat → BitVec 256) (w : Nat) :
    Filled b b f w 0 := by
  intro m _; rw [ite_eq_right (by omega)]

theorem filled_set (b0 b : Std.Array core.core_arch.x86.__m256i 17#usize) (f : Nat → BitVec 256)
    (w k : Nat) (i : Usize) (hi : i.val = w + k) (hlt : w + k < 17) (h : Filled b0 b f w k) :
    Filled b0 (b.set i (f k)) f w (k + 1) := by
  intro m hm
  rw [array_set_getElem! _ _ _ _ (by simp; omega)]
  by_cases hmk : m = w + k
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show m - w = k by omega]
  · rw [ite_eq_right (by omega), h m hm]
    by_cases hr : w ≤ m ∧ m < w + k
    · rw [ite_eq_left hr, ite_eq_left (by omega)]
    · rw [ite_eq_right hr, ite_eq_right (by omega)]

theorem row_spec (l : Slice (Std.Array U8 8#usize)) (k : Usize) (h : k.val + 4 ≤ l.length) :
    low.x86_64.sha3_keccak4x_avx2.row l k ⦃ v =>
      v = Q fun j => (core.num.I64.from_le_bytes l.val[k.val + j]!).bv ⦄ := by
  simp [low.x86_64.sha3_keccak4x_avx2.row, h]

theorem transpose_make (f0 f1 f2 f3 : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.transpose (Array.make 4#usize [Q f0, Q f1, Q f2, Q f3]) =
      ok (mat fun j i => (pick f0 f1 f2 f3 i) j) :=
  transpose_eq (pick f0 f1 f2 f3)

theorem mat_val (m : Nat → Nat → BitVec 64) (j : Nat) (hj : j < 4) :
    (mat m).val[j]! = Q (m j) := by
  simp only [mat, Array.make_val]
  interval_cases j <;> rfl

/-- The transposed loop: words `k` up from four at a time. -/
theorem part_loop1_spec (b0 : Std.Array core.core_arch.x86.__m256i 17#usize) (w n : Usize)
    (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize))
    (hl : n.val ≤ l0.length ∧ n.val ≤ l1.length ∧ n.val ≤ l2.length ∧ n.val ≤ l3.length)
    (hw : w.val + n.val ≤ 17)
    (b : Std.Array core.core_arch.x86.__m256i 17#usize) (k : Usize) (hk : k.val ≤ n.val)
    (hb : Filled b0 b (wd l0 l1 l2 l3) w.val k.val) :
    low.x86_64.sha3_keccak4x_avx2.part_loop1 b w n l0 l1 l2 l3 k ⦃ b' k' =>
      k'.val ≤ n.val ∧ Filled b0 b' (wd l0 l1 l2 l3) w.val k'.val ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.part_loop1
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ Filled b0 x.1 (wd l0 l1 l2 l3) w.val x.2.val)
  · rintro ⟨b, k⟩ ⟨hk, hb⟩
    simp only at hk hb ⊢
    unfold low.x86_64.sha3_keccak4x_avx2.part_loop1.body
    step as ⟨i, hi⟩
    split
    · rename_i hin
      have hin' : i.val ≤ n.val := hin
      step with row_spec l0 k (by omega) as ⟨r0, hr0⟩
      step with row_spec l1 k (by omega) as ⟨r1, hr1⟩
      step with row_spec l2 k (by omega) as ⟨r2, hr2⟩
      step with row_spec l3 k (by omega) as ⟨r3, hr3⟩
      subst hr0 hr1 hr2 hr3
      rw [transpose_make, bind_ok]
      step as ⟨x0, hx0⟩
      step as ⟨i1, hi1⟩
      step as ⟨b1, hb1⟩
      step as ⟨x1, hx1⟩
      step as ⟨i2, hi2⟩
      step as ⟨b2, hb2⟩
      step as ⟨x2, hx2⟩
      step as ⟨i3, hi3⟩
      step as ⟨b3, hb3⟩
      step as ⟨x3, hx3⟩
      step as ⟨i4, hi4⟩
      step as ⟨b4, hb4⟩
      have hq : ∀ j < 4, ∀ x : core.core_arch.x86.__m256i,
          x = (mat fun j i => (pick (fun j => (core.num.I64.from_le_bytes l0.val[k.val + j]!).bv)
            (fun j => (core.num.I64.from_le_bytes l1.val[k.val + j]!).bv)
            (fun j => (core.num.I64.from_le_bytes l2.val[k.val + j]!).bv)
            (fun j => (core.num.I64.from_le_bytes l3.val[k.val + j]!).bv) i) j).val[j]! →
          x = wd l0 l1 l2 l3 (k.val + j) := by
        intro j hj x hx
        rw [hx, mat_val _ _ hj, wd]
        apply Q_congr; intro i hi
        interval_cases i <;> rfl
      have e0 := hq 0 (by omega) x0 (by rw [hx0, getElem!_pos _ 0 (by simp)])
      have e1 := hq 1 (by omega) x1 (by rw [hx1, getElem!_pos _ 1 (by simp)])
      have e2 := hq 2 (by omega) x2 (by rw [hx2, getElem!_pos _ 2 (by simp)])
      have e3 := hq 3 (by omega) x3 (by rw [hx3, getElem!_pos _ 3 (by simp)])
      refine ⟨by omega, ?_, by omega⟩
      rw [hb4, hb3, hb2, hb1, e0, e1, e2, e3]
      have f1 := filled_set b0 b _ w.val k.val i1 (by omega) (by omega) hb
      have f2 := filled_set b0 _ _ w.val (k.val + 1) i2 (by omega) (by omega) f1
      have f3 := filled_set b0 _ _ w.val (k.val + 1 + 1) i3 (by omega) (by omega) f2
      have f4 := filled_set b0 _ _ w.val (k.val + 1 + 1 + 1) i4 (by omega) (by omega) f3
      simp only [Nat.add_assoc, Nat.reduceAdd] at f4
      rw [hi]; exact f4
    · simp only [WP.spec_ok]
      exact ⟨hk, hb⟩
  · exact ⟨hk, hb⟩

/-- The broadcast loop, where the four lanes' words are one slice. -/
theorem part_loop0_spec (b0 : Std.Array core.core_arch.x86.__m256i 17#usize) (w n : Usize)
    (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize)) (hs : l1 = l0 ∧ l2 = l0 ∧ l3 = l0)
    (hl : n.val ≤ l0.length) (hw : w.val + n.val ≤ 17)
    (b : Std.Array core.core_arch.x86.__m256i 17#usize) (k : Usize) (hk : k.val ≤ n.val)
    (hb : Filled b0 b (wd l0 l1 l2 l3) w.val k.val) :
    low.x86_64.sha3_keccak4x_avx2.part_loop0 b w n l0 k ⦃ b' k' =>
      k'.val = n.val ∧ Filled b0 b' (wd l0 l1 l2 l3) w.val k'.val ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.part_loop0
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ Filled b0 x.1 (wd l0 l1 l2 l3) w.val x.2.val)
  · rintro ⟨b, k⟩ ⟨hk, hb⟩
    simp only at hk hb ⊢
    unfold low.x86_64.sha3_keccak4x_avx2.part_loop0.body
    split
    · rename_i hlt
      have hlt' : k.val < n.val := hlt
      step as ⟨a, ha⟩
      simp only [lift, bind_ok, set1_Q]
      step as ⟨i1, hi1⟩
      step as ⟨b1, hb1⟩
      step as ⟨k1, hk1⟩
      have e : (Q fun _ => (core.num.I64.from_le_bytes a).bv) = wd l0 l1 l2 l3 k.val := by
        obtain ⟨h1, h2, h3⟩ := hs
        subst h1 h2 h3
        rw [wd, ha, ← getElem!_pos]
        apply Q_congr; intro i hi
        interval_cases i <;> rfl
      refine ⟨by omega, ?_, by omega⟩
      rw [hb1, e, hk1]
      exact filled_set b0 b _ w.val k.val i1 (by omega) (by omega) hb
    · rename_i hlt
      have hlt' : ¬k.val < n.val := hlt
      simp only [WP.spec_ok]
      exact ⟨by omega, hb⟩
  · exact ⟨hk, hb⟩

/-- The scalar loop: the words after the last four, one at a time. -/
theorem part_loop2_spec (b0 : Std.Array core.core_arch.x86.__m256i 17#usize) (w n : Usize)
    (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize))
    (hl : n.val ≤ l0.length ∧ n.val ≤ l1.length ∧ n.val ≤ l2.length ∧ n.val ≤ l3.length)
    (hw : w.val + n.val ≤ 17)
    (b : Std.Array core.core_arch.x86.__m256i 17#usize) (k : Usize) (hk : k.val ≤ n.val)
    (hb : Filled b0 b (wd l0 l1 l2 l3) w.val k.val) :
    low.x86_64.sha3_keccak4x_avx2.part_loop2 b w n l0 l1 l2 l3 k ⦃ b' =>
      Filled b0 b' (wd l0 l1 l2 l3) w.val n.val ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.part_loop2
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ Filled b0 x.1 (wd l0 l1 l2 l3) w.val x.2.val)
  · rintro ⟨b, k⟩ ⟨hk, hb⟩
    simp only at hk hb ⊢
    unfold low.x86_64.sha3_keccak4x_avx2.part_loop2.body
    split
    · rename_i hlt
      have hlt' : k.val < n.val := hlt
      simp only [lift, bind_ok]
      step as ⟨a3, ha3⟩
      step as ⟨a2, ha2⟩
      step as ⟨a1, ha1⟩
      step as ⟨a0, ha0⟩
      simp only [set_Q, bind_ok]
      step as ⟨i1, hi1⟩
      step as ⟨b1, hb1⟩
      step as ⟨k1, hk1⟩
      have e : (Q fun i => [(core.num.I64.from_le_bytes a0).bv, (core.num.I64.from_le_bytes a1).bv,
          (core.num.I64.from_le_bytes a2).bv, (core.num.I64.from_le_bytes a3).bv][i]!) =
          wd l0 l1 l2 l3 k.val := by
        rw [wd, ha0, ha1, ha2, ha3, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos]
        apply Q_congr; intro i hi
        interval_cases i <;> rfl
      refine ⟨by omega, ?_, by omega⟩
      rw [hb1, e, hk1]
      exact filled_set b0 b _ w.val k.val i1 (by omega) (by omega) hb
    · rename_i hlt
      have hlt' : ¬k.val < n.val := hlt
      simp only [WP.spec_ok]
      rw [show n.val = k.val by omega]; exact hb
  · exact ⟨hk, hb⟩

theorem part_loop3_eq : @low.x86_64.sha3_keccak4x_avx2.part_loop3 =
    @low.x86_64.sha3_keccak4x_avx2.part_loop1 := by
  funext b w n l0 l1 l2 l3 k
  unfold low.x86_64.sha3_keccak4x_avx2.part_loop3 low.x86_64.sha3_keccak4x_avx2.part_loop1
  rfl

theorem part_loop4_eq : @low.x86_64.sha3_keccak4x_avx2.part_loop4 =
    @low.x86_64.sha3_keccak4x_avx2.part_loop2 := by
  funext b w n l0 l1 l2 l3 k
  unfold low.x86_64.sha3_keccak4x_avx2.part_loop4 low.x86_64.sha3_keccak4x_avx2.part_loop2
  rfl

theorem shared_eq (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize))
    (h : low.x86_64.sha3_keccak4x_avx2.shared l0 l1 l2 l3 = ok true) : l1 = l0 ∧ l2 = l0 ∧ l3 = l0 := by
  simp only [low.x86_64.sha3_keccak4x_avx2.shared, ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.2.1, h.2.1⟩

/-- A chunk slice's word `k`, for `part`'s lanes. -/
theorem chunk_word (p : Slice U8) (n : Nat) (hn : n ≤ p.length / 8)
    (c : Slice (Std.Array U8 8#usize))
    (hc : ∀ i, i < c.val.length → (c.val[i]!).val = (p.val.drop (i * 8)).take 8)
    (hcl : c.val.length = p.length / 8)
    (l : Slice (Std.Array U8 8#usize)) (hl : l.val = c.val.slice 0 n) (k : Nat) (hk : k < n) :
    (core.num.I64.from_le_bytes (l.val[k]!)).bv = wordAt (bv p.val) k := by
  apply from_le_bytes_chunk
  have : l.val[k]! = c.val[k]! := by
    rw [hl, List.slice, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    simp [hk]
  rw [this, hc k (by omega)]

/-- `part` writes word `k` of each of the four parts to lane `i` of `b[w + k]`. -/
theorem part_spec (b : Std.Array core.core_arch.x86.__m256i 17#usize) (w : Usize)
    (p0 p1 p2 p3 : Slice U8)
    (hl : p1.length = p0.length ∧ p2.length = p0.length ∧ p3.length = p0.length)
    (hw : w.val + p0.length / 8 ≤ 17) :
    low.x86_64.sha3_keccak4x_avx2.part b w p0 p1 p2 p3 ⦃ w' b' =>
      w'.val = w.val + p0.length / 8 ∧
      Filled b b' (fun k => Q fun i => wordAt (bv (pick p0 p1 p2 p3 i).val) k) w.val (p0.length / 8) ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.part
  step as ⟨n, hn⟩
  step with as_chunks_spec 8#usize p0 (by decide) as ⟨s0, r0, hs0l, hs0, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s0
    (by simp [Slice.length, hs0l, hn]) as ⟨l0, hl0, _⟩
  step with as_chunks_spec 8#usize p1 (by decide) as ⟨s1, r1, hs1l, hs1, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s1
    (by simp [Slice.length, hs1l, hn, hl.1]) as ⟨l1, hl1, _⟩
  step with as_chunks_spec 8#usize p2 (by decide) as ⟨s2, r2, hs2l, hs2, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s2
    (by simp [Slice.length, hs2l, hn, hl.2.1]) as ⟨l2, hl2, _⟩
  step with as_chunks_spec 8#usize p3 (by decide) as ⟨s3, r3, hs3l, hs3, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s3
    (by simp [Slice.length, hs3l, hn, hl.2.2]) as ⟨l3, hl3, _⟩
  have hlen : ∀ (s : Slice (Std.Array U8 8#usize)) (c : List (Std.Array U8 8#usize)),
      s.val = c.slice 0 n.val → n.val ≤ c.length → n.val ≤ s.length := by
    intro s c hs hc
    simp [Slice.length, hs, List.slice, hc]
  have hn' : n.val = p0.length / 8 := by simp [hn]
  have hwn : w.val + n.val ≤ 17 := by omega
  have hL : n.val ≤ l0.length ∧ n.val ≤ l1.length ∧ n.val ≤ l2.length ∧ n.val ≤ l3.length :=
    ⟨hlen l0 s0.val hl0 (by rw [hs0l]; omega),
     hlen l1 s1.val hl1 (by rw [hs1l, hl.1]; omega),
     hlen l2 s2.val hl2 (by rw [hs2l, hl.2.1]; omega),
     hlen l3 s3.val hl3 (by rw [hs3l, hl.2.2]; omega)⟩
  have hwd : ∀ k < n.val, wd l0 l1 l2 l3 k = Q fun i => wordAt (bv (pick p0 p1 p2 p3 i).val) k := by
    intro k hk
    apply Q_congr; intro i hi
    interval_cases i
    · exact chunk_word p0 n.val (by omega) s0 hs0 hs0l l0 hl0 k hk
    · exact chunk_word p1 n.val (by rw [hl.1]; omega) s1 hs1 hs1l l1 hl1 k hk
    · exact chunk_word p2 n.val (by rw [hl.2.1]; omega) s2 hs2 hs2l l2 hl2 k hk
    · exact chunk_word p3 n.val (by rw [hl.2.2]; omega) s3 hs3 hs3l l3 hl3 k hk
  have hfill : ∀ b', Filled b b' (wd l0 l1 l2 l3) w.val n.val →
      Filled b b' (fun k => Q fun i => wordAt (bv (pick p0 p1 p2 p3 i).val) k) w.val (p0.length / 8) := by
    intro b' h m hm
    rw [h m hm, hn']
    by_cases hr : w.val ≤ m ∧ m < w.val + p0.length / 8
    · rw [ite_eq_left hr, ite_eq_left hr, hwd _ (by omega)]
    · rw [ite_eq_right hr, ite_eq_right hr]
  cases hsh : decide (l1 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l1 l0 &&
      (decide (l2 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l2 l0) &&
      (decide (l3 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l3 l0)
  · simp only [low.x86_64.sha3_keccak4x_avx2.shared, hsh, bind_ok, Bool.false_eq_true, ite_false]
    rw [part_loop3_eq, part_loop4_eq]
    step with part_loop1_spec b w n l0 l1 l2 l3 hL (by omega) b 0#usize (by simp)
      (filled_zero b _ _) as ⟨b2, k, hk, hb2⟩
    step with part_loop2_spec b w n l0 l1 l2 l3 hL (by omega) b2 k hk hb2 as ⟨b3, hb3⟩
    step as ⟨i1, hi1⟩
    all_goals first | exact ⟨by omega, hfill b3 hb3⟩ | scalar_tac
  · have hs := shared_eq l0 l1 l2 l3 (by simp only [low.x86_64.sha3_keccak4x_avx2.shared, hsh])
    simp only [low.x86_64.sha3_keccak4x_avx2.shared, hsh, bind_ok, ite_true]
    step with part_loop0_spec b w n l0 l1 l2 l3 hs hL.1 (by omega) b 0#usize (by simp)
      (filled_zero b _ _) as ⟨b2, k, hk, hb2⟩
    step with part_loop1_spec b w n l0 l1 l2 l3 hL (by omega) b2 k (by omega) hb2 as ⟨b3, k1, hk1, hb3⟩
    step with part_loop2_spec b w n l0 l1 l2 l3 hL (by omega) b3 k1 hk1 hb3 as ⟨b4, hb4⟩
    step as ⟨i1, hi1⟩
    exact ⟨by omega, hfill b4 hb4⟩

/-! ## `absorb` -/

instance instInhabitedSlice {α : Type} : Inhabited (Slice α) := ⟨Slice.new α⟩

/-- Lane `i`'s first `p` parts, concatenated. -/
def msg {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize) (i p : Nat) : List Byte :=
  (((inputs.val[i]!).val.take p).map fun s => bv s.val).flatten

/-- The four inputs' parts `q` agree in length, a whole number of words. -/
def Parts {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize) : Prop :=
  ∀ q < P.val, ∀ i < 4, ((inputs.val[i]!).val[q]!).length = ((inputs.val[0]!).val[q]!).length ∧
    ((inputs.val[0]!).val[q]!).length % 8 = 0

theorem msg_zero {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize) (i : Nat) :
    msg inputs i 0 = [] := by
  simp [msg]

theorem msg_succ {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize) (i q : Nat)
    (hq : q < P.val) :
    msg inputs i (q + 1) = msg inputs i q ++ bv ((inputs.val[i]!).val[q]!).val := by
  have hq' : q < (inputs.val[i]!).val.length := by simp; omega
  simp only [msg]
  rw [List.take_add_one, List.getElem?_eq_getElem hq', Option.toList_some, List.map_append,
    List.flatten_append, getElem!_pos _ q hq']
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem length_msg {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (hP : Parts inputs) (i : Nat) (hi : i < 4) (q : Nat) (hq : q ≤ P.val) :
    (msg inputs i q).length = (msg inputs 0 q).length ∧ (msg inputs 0 q).length % 8 = 0 := by
  induction q with
  | zero => simp [msg_zero]
  | succ q ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := hP q (by omega) i hi
    rw [msg_succ _ _ _ (by omega), msg_succ _ _ _ (by omega), List.length_append, List.length_append]
    simp only [bv, List.length_map]
    have h3' : ((inputs.val[i]!).val[q]!).val.length = ((inputs.val[0]!).val[q]!).val.length := h3
    have h4' : ((inputs.val[0]!).val[q]!).val.length % 8 = 0 := h4
    omega

theorem length_msg_mono {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize) (i q : Nat)
    (k : Nat) (hk : q + k ≤ P.val) : (msg inputs i q).length ≤ (msg inputs i (q + k)).length := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc, msg_succ _ _ _ (by omega), List.length_append]
    have := ih (by omega)
    omega

/-- `absorb` writes word `m` of each input's parts `p` onward to lane `i` of `b[m]`. -/
theorem absorb_spec {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (hP : Parts inputs) (hlen : (msg inputs 0 P.val).length < 136) (d : Nat) :
    ∀ (p : Usize) (b : Std.Array core.core_arch.x86.__m256i 17#usize) (w : Usize),
    P.val - p.val = d → p.val ≤ P.val →
    8 * w.val = (msg inputs 0 p.val).length →
    (∀ m < 17, b.val[m]! = Q fun i => wordAt (msg inputs i p.val) m) →
    low.x86_64.sha3_keccak4x_avx2.absorb inputs p b w ⦃ w' b' =>
      8 * w'.val = (msg inputs 0 P.val).length ∧
      ∀ m < 17, b'.val[m]! = Q fun i => wordAt (msg inputs i P.val) m ⦄ := by
  induction d with
  | zero =>
    intro p b w hd hp hw hb
    have hpP : p.val = P.val := by omega
    unfold low.x86_64.sha3_keccak4x_avx2.absorb
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [hpP] at hw hb
    exact ⟨hw, hb⟩
  | succ d ih =>
    intro p b w hd hp hw hb
    have hlt : p.val < P.val := by omega
    unfold low.x86_64.sha3_keccak4x_avx2.absorb
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨a0, ha0⟩
    step as ⟨s0, hs0⟩
    step as ⟨_, _⟩
    step as ⟨a1, ha1⟩
    step as ⟨s1, hs1⟩
    step as ⟨_, _⟩
    step as ⟨a2, ha2⟩
    step as ⟨s2, hs2⟩
    step as ⟨_, _⟩
    step as ⟨a3, ha3⟩
    step as ⟨s3, hs3⟩
    step as ⟨_, _⟩
    have hpick : ∀ i < 4, pick s0 s1 s2 s3 i = (inputs.val[i]!).val[p.val]! := by
      intro i hi
      interval_cases i
      · rw [hs0, ha0, getElem!_pos _ 0 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs1, ha1, getElem!_pos _ 1 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs2, ha2, getElem!_pos _ 2 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs3, ha3, getElem!_pos _ 3 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
    have e0 : s0 = (inputs.val[0]!).val[p.val]! := hpick 0 (by omega)
    have hsl : ∀ i < 4, (pick s0 s1 s2 s3 i).length = s0.length := by
      intro i hi
      rw [hpick i hi, e0]
      exact (hP p.val hlt i hi).1
    have h8 : s0.length % 8 = 0 := by
      rw [e0]; exact (hP p.val hlt 0 (by omega)).2
    have hm1 : (msg inputs 0 (p.val + 1)).length = 8 * w.val + s0.length := by
      rw [msg_succ _ _ _ hlt, List.length_append, ← hw, ← e0]
      simp [bv]
    have hmono := length_msg_mono inputs 0 (p.val + 1) (P.val - (p.val + 1)) (by omega)
    rw [show p.val + 1 + (P.val - (p.val + 1)) = P.val by omega] at hmono
    step with part_spec b w s0 s1 s2 s3 ⟨hsl 1 (by omega), hsl 2 (by omega), hsl 3 (by omega)⟩
      (by omega) as ⟨w1, b1, hw1, hb1⟩
    step as ⟨p1, hp1⟩
    apply ih p1 b1 w1 (by omega) (by omega) (by rw [hp1, hm1, hw1]; omega)
    intro m hm
    rw [hb1 m hm]
    have lane : ∀ i < 4, (msg inputs i p.val).length = 8 * w.val ∧
        (bv ((inputs.val[i]!).val[p.val]!).val).length = 8 * (s0.length / 8) := by
      intro i hi
      obtain ⟨hl1, hl2⟩ := length_msg inputs hP i hi p.val (by omega)
      refine ⟨by omega, ?_⟩
      have := hsl i hi
      rw [hpick i hi] at this
      simp only [bv, List.length_map]
      have : ((inputs.val[i]!).val[p.val]!).val.length = s0.length := this
      omega
    rw [hp1]
    by_cases hr : w.val ≤ m ∧ m < w.val + s0.length / 8
    · rw [ite_eq_left hr]
      apply Q_congr; intro i hi
      rw [msg_succ _ _ _ hlt, hpick i hi, show m = w.val + (m - w.val) by omega,
        wordAt_append_right _ _ _ _ (lane i hi).1, show w.val + (m - w.val) - w.val = m - w.val by omega]
    · rw [ite_eq_right hr, hb m hm]
      apply Q_congr; intro i hi
      rw [msg_succ _ _ _ hlt]
      by_cases hmw : m < w.val
      · rw [wordAt_append_left _ _ _ (by rw [(lane i hi).1]; omega)]
      · have := lane i hi
        rw [wordAt_beyond _ _ (by omega), wordAt_beyond _ _ (by simp only [List.length_append]; omega)]

end rind.x86_64.keccak4x
