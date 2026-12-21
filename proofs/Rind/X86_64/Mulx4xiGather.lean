module
public import Rind.X86_64.Mul4xFinal
@[expose] public section

/-! # bn_mulx4x_internal's gather

The routine reads the table's entry `p` without an index that depends on `p`: it compares each of the 32 indices
with `p`, two to a 128-bit mask (`mask`, its lanes `lanes`), and ORs every 16-byte pair of a row's entries, ANDed
with its mask, together (`gsel0` for the first row, whose masks are still in registers, `gsel` for the others);
folding the result's halves leaves entry `p`. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.mulx4xi

/-- The 64-bit halves of a 128-bit value. -/
def lo (v : BitVec 128) : BitVec 64 := v.setWidth 64
def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64

theorem lo_por (a b : BitVec 128) : lo (XBinOp.eval .por a b) = lo a ||| lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, XBinOp.eval, hi]

theorem hi_por (a b : BitVec 128) : hi (XBinOp.eval .por a b) = hi a ||| hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [XBinOp.eval, rind.x86_64.mulx4xi.hi, hi]

theorem lo_pxor (a b : BitVec 128) : lo (XBinOp.eval .pxor a b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, XBinOp.eval, hi]

theorem hi_pxor (a b : BitVec 128) : hi (XBinOp.eval .pxor a b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [XBinOp.eval, rind.x86_64.mulx4xi.hi, hi]

theorem lo_pand (a b : BitVec 128) : lo (XBinOp.eval .pand a b) = lo a &&& lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, XBinOp.eval, hi]

theorem hi_pand (a b : BitVec 128) : hi (XBinOp.eval .pand a b) = hi a &&& hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [XBinOp.eval, rind.x86_64.mulx4xi.hi, hi]

theorem lo_shuf78 (x : BitVec 128) : lo (shufDwords x 78) = hi x := by
  have e : shufDwords x 78 = ofDwords (dword x 2) (dword x 3) (dword x 0) (dword x 1) := rfl
  rw [e]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lo, rind.x86_64.mulx4xi.hi, ofDwords, dword, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  split_ifs <;> first
    | omega
    | (rw [show 32 * 2 + i = 64 + i by omega]; simp; omega)
    | (rw [show 32 * 3 + (i - 32) = 64 + i by omega]; simp; omega)

theorem ones_and (x : BitVec 64) : x &&& 18446744073709551615#64 = x := by
  rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]

theorem and_ones (x : BitVec 64) : 18446744073709551615#64 &&& x = x := by
  rw [BitVec.and_comm, ones_and]

theorem lo_readW (M : Mem) (a : Addr) : lo (M.readW a 128) = M.readW a 64 := readW128_lo M a

theorem hi_readW (M : Mem) (a : Addr) : hi (M.readW a 128) = M.readW (a + 8#64) 64 := readW128_hi M a

/-- A 64-bit lane of the masks: all ones for the power's index `p`. -/
def sm (p j : Nat) : BitVec 64 := if p = j then -1 else 0

/-- The selection from the first row, as the routine's first gather leaves it: `K` the masks, `R` the 16-byte
pairs of entries. -/
def gsel0 (R K : Nat → BitVec 128) : BitVec 64 :=
  let A := XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por
    (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .pand (K 12) (R 12)) (XBinOp.eval .pand (K 14) (R 14)))
      (XBinOp.eval .pand (R 0) (K 0))) (XBinOp.eval .pand (R 2) (K 2))) (XBinOp.eval .pand (R 4) (K 4)))
      (XBinOp.eval .pand (R 6) (K 6))) (XBinOp.eval .pand (R 8) (K 8))) (XBinOp.eval .pand (R 10) (K 10))
  let B := XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por
    (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .pand (K 13) (R 13)) (XBinOp.eval .pand (K 15) (R 15)))
      (XBinOp.eval .pand (R 1) (K 1))) (XBinOp.eval .pand (R 3) (K 3))) (XBinOp.eval .pand (R 5) (K 5)))
      (XBinOp.eval .pand (R 7) (K 7))) (XBinOp.eval .pand (R 9) (K 9))) (XBinOp.eval .pand (R 11) (K 11))
  let X := XBinOp.eval .pxor A B
  (XBinOp.eval .por X (shufDwords X 78)).extractLsb' 0 64

/-- The selection from a later row, as the routine's later gathers leave it. -/
def gsel (R K : Nat → BitVec 128) : BitVec 64 :=
  let A := XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por
    (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .pand (R 0) (K 0)) (XBinOp.eval .pand (R 2) (K 2)))
      (XBinOp.eval .pand (R 4) (K 4))) (XBinOp.eval .pand (R 6) (K 6))) (XBinOp.eval .pand (R 8) (K 8)))
      (XBinOp.eval .pand (R 10) (K 10))) (XBinOp.eval .pand (R 12) (K 12))) (XBinOp.eval .pand (R 14) (K 14))
  let B := XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por
    (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .pand (R 1) (K 1)) (XBinOp.eval .pand (R 3) (K 3)))
      (XBinOp.eval .pand (R 5) (K 5))) (XBinOp.eval .pand (R 7) (K 7))) (XBinOp.eval .pand (R 9) (K 9)))
      (XBinOp.eval .pand (R 11) (K 11))) (XBinOp.eval .pand (R 13) (K 13))) (XBinOp.eval .pand (R 15) (K 15))
  let X := XBinOp.eval .por A B
  (XBinOp.eval .por (shufDwords X 78) X).extractLsb' 0 64

theorem extract_lo (v : BitVec 128) : v.extractLsb' 0 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [lo, hi]

theorem word_pair (M : Mem) (tp : Addr) (j : Nat) : M.readW (wa tp j + 8#64) 64 = M.readW (wa tp (j + 1)) 64 := by
  rw [wa_succ]

/-- The selections pick entry `p` of the row, given masks whose lanes are all ones at `p` alone. -/
theorem gsel_eq (M : Mem) (tp : Addr) (r p : Nat) (hp : p < 32) (K : Nat → BitVec 128)
    (hl : ∀ m < 16, lo (K m) = sm p (2 * m)) (hh : ∀ m < 16, hi (K m) = sm p (2 * m + 1)) :
    gsel (fun m => M.readW (wa tp (r + 2 * m)) 128) K = M.readW (wa tp (r + p)) 64 ∧
      gsel0 (fun m => M.readW (wa tp (r + 2 * m)) 128) K = M.readW (wa tp (r + p)) 64 := by
  simp only [gsel, gsel0, extract_lo, lo_por, lo_pxor, lo_pand, lo_shuf78, hi_por, hi_pxor, hi_pand, lo_readW,
    hi_readW, word_pair, hl _ (by decide : (0 : Nat) < 16), hl _ (by decide : (1 : Nat) < 16),
    hl _ (by decide : (2 : Nat) < 16), hl _ (by decide : (3 : Nat) < 16), hl _ (by decide : (4 : Nat) < 16),
    hl _ (by decide : (5 : Nat) < 16), hl _ (by decide : (6 : Nat) < 16), hl _ (by decide : (7 : Nat) < 16),
    hl _ (by decide : (8 : Nat) < 16), hl _ (by decide : (9 : Nat) < 16), hl _ (by decide : (10 : Nat) < 16),
    hl _ (by decide : (11 : Nat) < 16), hl _ (by decide : (12 : Nat) < 16), hl _ (by decide : (13 : Nat) < 16),
    hl _ (by decide : (14 : Nat) < 16), hl _ (by decide : (15 : Nat) < 16),
    hh _ (by decide : (0 : Nat) < 16), hh _ (by decide : (1 : Nat) < 16),
    hh _ (by decide : (2 : Nat) < 16), hh _ (by decide : (3 : Nat) < 16), hh _ (by decide : (4 : Nat) < 16),
    hh _ (by decide : (5 : Nat) < 16), hh _ (by decide : (6 : Nat) < 16), hh _ (by decide : (7 : Nat) < 16),
    hh _ (by decide : (8 : Nat) < 16), hh _ (by decide : (9 : Nat) < 16), hh _ (by decide : (10 : Nat) < 16),
    hh _ (by decide : (11 : Nat) < 16), hh _ (by decide : (12 : Nat) < 16), hh _ (by decide : (13 : Nat) < 16),
    hh _ (by decide : (14 : Nat) < 16), hh _ (by decide : (15 : Nat) < 16), Nat.reduceMul, Nat.reduceAdd,
    Nat.add_assoc]
  interval_cases p <;> simp [sm, ones_and, and_ones]

/-! ## The masks -/

/-- The gather's masks' lanes: the increments' first vector, then each the last plus their second. -/
def lanes (I0 I1 : BitVec 128) : Nat → BitVec 128
  | 0 => I0
  | m + 1 => XBinOp.eval .paddd I1 (lanes I0 I1 m)

/-- The masks, each lane all ones where it equals the power's. -/
def mask (I0 I1 P : BitVec 128) (m : Nat) : BitVec 128 := XBinOp.eval .pcmpeqd (lanes I0 I1 m) P

theorem dword_ofDwords (d0 d1 d2 d3 : BitVec 32) :
    dword (ofDwords d0 d1 d2 d3) 0 = d0 ∧ dword (ofDwords d0 d1 d2 d3) 1 = d1 ∧
      dword (ofDwords d0 d1 d2 d3) 2 = d2 ∧ dword (ofDwords d0 d1 d2 d3) 3 = d3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi
                               simp only [dword, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi,
                                 decide_true, Bool.true_and]
                               split_ifs <;> first | omega | (congr 1; omega))

/-- The increments, `{0, 0, 1, 1}` and `{2, 2, 2, 2}`. -/
def inc0 : BitVec 128 := ofDwords 0 0 1 1
def inc1 : BitVec 128 := ofDwords 2 2 2 2

theorem lanes_val (m : Nat) (hm : m < 16) :
    lanes inc0 inc1 m = ofDwords (BitVec.ofNat 32 (2 * m)) (BitVec.ofNat 32 (2 * m))
      (BitVec.ofNat 32 (2 * m + 1)) (BitVec.ofNat 32 (2 * m + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [lanes, ih (by omega)]
    obtain ⟨a0, a1, a2, a3⟩ := dword_ofDwords (BitVec.ofNat 32 (2 * m)) (BitVec.ofNat 32 (2 * m))
      (BitVec.ofNat 32 (2 * m + 1)) (BitVec.ofNat 32 (2 * m + 1))
    obtain ⟨b0, b1, b2, b3⟩ := dword_ofDwords (2 : BitVec 32) 2 2 2
    simp only [XBinOp.eval, inc1, a0, a1, a2, a3, b0, b1, b2, b3]
    congr 1 <;> [skip; skip; skip; skip] <;> (apply BitVec.eq_of_toNat_eq; simp; omega)

/-- The power, `w`, in each lane. -/
theorem bcast_dwords (w : BitVec 32) :
    shufDwords (w.setWidth 128) 0 = ofDwords w w w w := by
  have e : dword (w.setWidth 128) 0 = w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [dword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]; omega
  show ofDwords (dword (w.setWidth 128) 0) (dword (w.setWidth 128) 0) (dword (w.setWidth 128) 0)
    (dword (w.setWidth 128) 0) = _
  rw [e]

theorem lo_ofDwords (d0 d1 d2 d3 : BitVec 32) : lo (ofDwords d0 d1 d2 d3) = d1 ++ d0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lo, ofDwords, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

theorem hi_ofDwords (d0 d1 d2 d3 : BitVec 32) : hi (ofDwords d0 d1 d2 d3) = d3 ++ d2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rind.x86_64.mulx4xi.hi, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and]
  split_ifs <;> first | omega | (congr 1; omega)

theorem sel_pair (c : Prop) [Decidable c] :
    (if c then (0xFFFFFFFF : BitVec 32) else 0) ++ (if c then (0xFFFFFFFF : BitVec 32) else 0) =
      if c then (-1 : BitVec 64) else 0 := by
  split_ifs <;> decide

theorem lane_eq (w : BitVec 32) (j : Nat) (hj : j < 32) : (BitVec.ofNat 32 j = w) ↔ j = w.toNat := by
  constructor
  · rintro rfl; simp; omega
  · rintro rfl; simp

/-- Each mask's halves are all ones at the power's index alone. -/
theorem mask_halves (w : BitVec 32) (m : Nat) (hm : m < 16) :
    lo (mask inc0 inc1 (shufDwords (w.setWidth 128) 0) m) = sm w.toNat (2 * m) ∧
      hi (mask inc0 inc1 (shufDwords (w.setWidth 128) 0) m) = sm w.toNat (2 * m + 1) := by
  obtain ⟨a0, a1, a2, a3⟩ := dword_ofDwords (BitVec.ofNat 32 (2 * m)) (BitVec.ofNat 32 (2 * m))
    (BitVec.ofNat 32 (2 * m + 1)) (BitVec.ofNat 32 (2 * m + 1))
  obtain ⟨b0, b1, b2, b3⟩ := dword_ofDwords w w w w
  simp only [mask, lanes_val m hm, bcast_dwords, XBinOp.eval, a0, a1, a2, a3, b0, b1, b2, b3, lo_ofDwords,
    hi_ofDwords, sel_pair, lane_eq w _ (by omega : 2 * m < 32), lane_eq w _ (by omega : 2 * m + 1 < 32), sm]
  constructor <;> (split_ifs <;> first | rfl | omega)

/-! ## Reading 128-bit values -/

theorem eq_lohi {x y : BitVec 128} (h1 : lo x = lo y) (h2 : hi x = hi y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  by_cases h : i < 64
  · have := congrArg (fun v => v.getLsbD i) h1
    simpa [lo, h] using this
  · have := congrArg (fun v => v.getLsbD (i - 64)) h2
    simp only [rind.x86_64.mulx4xi.hi, BitVec.getLsbD_extractLsb'] at this
    simpa [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this

theorem lo_inc0 : lo inc0 = 0 := by rw [inc0, lo_ofDwords]; decide
theorem hi_inc0 : hi inc0 = 0x100000001 := by rw [inc0, hi_ofDwords]; decide
theorem lo_inc1 : lo inc1 = 0x200000002 := by rw [inc1, lo_ofDwords]; decide
theorem hi_inc1 : hi inc1 = 0x200000002 := by rw [inc1, hi_ofDwords]; decide

/-- The increments, read from their words. -/
theorem read_inc (M : Mem) (a : Addr) (h : ∀ i < 4, M.readW (wa a i) 64 =
      [(0 : BitVec 64), 0x100000001, 0x200000002, 0x200000002].getD i 0) :
    M.readW a 128 = inc0 ∧ M.readW (wa a 2) 128 = inc1 := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
  rw [show wa a 0 = a by simp [wa]] at h0
  rw [show wa a 1 = a + 8#64 by simp [wa]] at h1
  rw [show wa a 3 = wa a 2 + 8#64 by simp only [wa]; bv_omega] at h3
  exact ⟨eq_lohi (by rw [lo_readW, h0, lo_inc0]) (by rw [hi_readW, h1, hi_inc0]),
    eq_lohi (by rw [lo_readW, h2, lo_inc1]) (by rw [hi_readW, h3, hi_inc1])⟩

end rind.x86_64.mulx4xi
