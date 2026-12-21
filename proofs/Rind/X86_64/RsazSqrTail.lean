module
public import Rind.X86_64.RsazSqrStoresHigh
public import Rind.X86_64.RsazSqrPrefix
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul (mrow word320 writesRev writesRev_read writesRev_other chain_eq limbs_congr)

namespace rind.x86_64.rsaz_sqr

def tailCode : List Ins := storesLow.code ++ storesHigh.code

def tailLeaks (R : Addr) : List Leak := storesLow.leaks R ++ storesHigh.leaks R

/-- After adding the high half of the square, before the first carry shift. -/
structure TailInput (s : S) (R : Addr) (w hi : Nat → BitVec 64) : Prop where
  rdi : s.vg.gpr .rdi = R + 128#64
  wR : ∀ c, c + 32 ≤ 288 → InRegions s.vg.wr (R + BitVec.ofNat 64 c) 32
  wR0 : InRegions s.vg.wr R 32
  mask : Masked s
  low0 : Holds s .xmm0 w 0
  low1 : Holds s .xmm1 w 1
  low2 : Holds s .xmm2 w 2
  low3 : Holds s .xmm3 w 3
  high0 : Holds s .xmm4 hi 0
  high1 : Holds s .xmm5 hi 1
  high2 : Holds s .xmm6 hi 2
  high3 : Holds s .xmm7 hi 3
  high4 : Holds s .xmm8 hi 4

theorem holds_iff {s : S} {r : XReg} {w : Nat → BitVec 64} {i : Nat} :
    Holds s r w i ↔ s.vg.ymm r = pack w i := by
  constructor
  · intro h
    rw [ymm_eq, h.1, h.2, pack]
  · intro h
    rw [Holds, xmm_lanes, ymmHi_lanes]
    simp only [lanes, h, pack]
    rw [q256_0, q256_1, q256_2, q256_3]
    exact ⟨rfl, rfl⟩

def resultRows (w : Nat → BitVec 64) :=
  [pack w 8, pack w 7, pack w 6, pack w 5, pack w 4, pack w 3, pack w 2, pack w 1, pack w 0]

theorem result_word {M : Mem} {R : Addr} {w : Nat → BitVec 64} (i : Nat) (hi : i < 36) :
    word320 (writesRev M R (resultRows w)) R (8 * i) = w i := by
  rw [word320, ite_eq_left (by omega), writesRev_read _ _ _ (by simp [resultRows]) i (by simpa [resultRows])]
  have row : (resultRows w).reverse.getD (i / 4) 0 = pack w (i / 4) := by
    have : i / 4 < 9 := by omega
    generalize i / 4 = j at *
    interval_cases j <;> rfl
  rw [row, pack]
  have h : i % 4 < 4 := by omega
  generalize he : i % 4 = j at *
  interval_cases j <;> (first | rw [q256_0] | rw [q256_1] | rw [q256_2] | rw [q256_3]) <;> congr 1 <;> omega

/-- Reassemble a vector from its four consecutive words. -/
theorem row_words (s : S) (R : Addr) (i : Nat) (hi : i < 9) :
    mrow s R i = pack (fun j => word320 s.vg.mem R (8*j)) i := by
  rw [mrow, ← extract_append_lanes (s.vg.mem.readW _ 256), readW_lane0, readW_lane1, readW128_words, readW128_words]
  simp only [pack, word320, ite_eq_left (show 8*(4*i+3) < 320 by omega),
    ite_eq_left (show 8*(4*i+2) < 320 by omega), ite_eq_left (show 8*(4*i+1) < 320 by omega),
    ite_eq_left (show 8*(4*i) < 320 by omega), off_off]
  rw [show 8*(4*i+3) = 32*i+16+8 by omega, show 8*(4*i+2) = 32*i+16 by omega,
    show 8*(4*i+1) = 32*i+8 by omega, show 8*(4*i) = 32*i by omega]

structure Stored (s v : S) (R : Addr) (w : Nat → BitVec 64) : Prop where
  words : ∀ i < 36, word320 v.vg.mem R (8*i) = w i
  rows : rows v R
  keep : ∀ y, 288 ≤ (y - R).toNat → v.vg.mem y = s.vg.mem y
  mask : Masked v
  gpr : v.vg.gpr = s.vg.gpr
  rd : v.vg.rd = s.vg.rd
  wr : v.vg.wr = s.vg.wr
  lo : v.lo = s.lo

/-- All 36 normalized limbs reach memory. The next iteration reads the first
row from there and keeps the other eight in the vector registers. -/
theorem tail_ok {s : S} {R : Addr} {w hi : Nat → BitVec 64} (h : TailInput s R w hi) :
    ∃ v, execBlock I tailCode s = some (v, tailLeaks R) ∧ Stored s v R (normalized w hi) := by
  obtain ⟨u, hu, a⟩ := storesLow.run s R w hi h.rdi h.wR h.wR0 h.mask
    h.low0 h.low1 h.low2 h.low3 h.high0
  obtain ⟨v, hv, b⟩ := storesHigh.run u R (receive w hi 16)
    (by rw [a.gpr, h.rdi]) (by rw [a.wr]; exact h.wR) a.mask a.next
    (holds_iff.mpr (a.row5.trans (holds_iff.mp h.high1)))
    (holds_iff.mpr (a.row6.trans (holds_iff.mp h.high2)))
    (holds_iff.mpr (a.row7.trans (holds_iff.mp h.high3)))
    (holds_iff.mpr (a.row8.trans (holds_iff.mp h.high4)))
  have mem : v.vg.mem = writesRev s.vg.mem R (resultRows (normalized w hi)) := by
    rw [b.mem, a.mem, chain_eq]
    rfl
  have words : ∀ i < 36, word320 v.vg.mem R (8*i) = normalized w hi i := by
    rw [mem]; exact result_word
  have data (i : Nat) (hi' : i < 9) : mrow v R i = pack (normalized w hi) i := by
    rw [row_words _ _ _ hi', pack, pack, words _ (by omega), words _ (by omega),
      words _ (by omega), words _ (by omega)]
  refine ⟨v, execBlock_app hu hv, words, ?_, ?_, b.mask, b.gpr.trans a.gpr, b.rd.trans a.rd,
    b.wr.trans a.wr, b.lo.trans a.lo⟩
  · unfold rows
    simp only [b.row1, b.row2, b.row3, holds_iff.mp a.row1, holds_iff.mp a.row2, holds_iff.mp a.row3,
      holds_iff.mp b.row4, holds_iff.mp b.row5, holds_iff.mp b.row6, holds_iff.mp b.row7, holds_iff.mp b.row8]
    repeat' apply And.intro
    all_goals rw [data _ (by decide)]; rfl
  · intro y hy
    rw [mem]; exact writesRev_other _ _ _ _ (by simp [resultRows]) hy

/-- The arithmetic proof reads the destination words actually written by the two groups. -/
theorem Stored.value_eq {s v : S} {R : Addr} {w : Nat → BitVec 64} (h : Stored s v R w) :
    num v R = value w 36 := by
  apply limbs_congr
  intro i hi
  rw [h.words i hi, Nat.mul_div_cancel_left i (by decide : 0 < 8)]

end rind.x86_64.rsaz_sqr
