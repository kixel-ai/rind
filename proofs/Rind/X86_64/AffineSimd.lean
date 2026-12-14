module
public import Rind.X86_64.AffineCalls
@[expose] public section

/-! The two zero tests use the same two shuffles. Only lane zero is
broadcast, so the other lanes of the equality comparison need not agree. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.x86_64.mul4x (wa readW128_lo readW128_hi readW_writeW128_lo readW_writeW128_hi)

abbrev X := BitVec 128
def Words.lo (x : Words) : X := x.b ++ x.a
def Words.hi (x : Words) : X := x.d ++ x.c

theorem read128 (m : Mem) (p : Addr) : m.readW p 128 = m.readW (p+8#64) 64 ++ m.readW p 64 := by
  rw [← readW128_hi, ← readW128_lo]
  generalize m.readW p 128 = x
  bv_decide

theorem load_lo (m : Mem) (p : Addr) : (load m p).lo = m.readW p 128 := (read128 m p).symm
theorem load_hi (m : Mem) (p : Addr) : (load m p).hi = m.readW (wa p 2) 128 := by
  rw [read128]
  simp only [load, Words.hi, wa, BitVec.add_assoc, BitVec.reduceMul, BitVec.reduceAdd]

def save (m : Mem) (p : Addr) (x : Words) := (m.writeW p x.lo).writeW (wa p 2) x.hi

theorem save_keeps (m : Mem) (p : Addr) (x : Words) : Keeps m (save m p x) p 32 := by
  intro y hy
  unfold save wa
  rw [keeps_write _ _ _ y (by bv_omega), keeps_write _ _ _ y (by bv_omega)]

theorem load_save (m : Mem) (p : Addr) (x : Words) : load (save m p x) p = x := by
  have eq : wa p 3 = wa p 2 + 8#64 := by unfold wa; bv_decide
  unfold load save
  rw [eq,readW_writeW128_lo,readW_writeW128_hi,
    mul4x.readW_writeW128_sep _ (wa p 2) _ _ (by unfold wa; constructor <;> bv_omega),
    mul4x.readW_writeW128_sep _ (wa p 2) _ _ (by unfold wa; constructor <;> bv_omega)]
  change Words.mk _ ((_ : Mem).readW (p + 8#64) 64) _ _ = x
  rw [readW_writeW128_lo,readW_writeW128_hi]
  cases x
  simp only [Words.lo, Words.hi, Words.mk.injEq]
  bv_decide

def reduceLanes (a : X) :=
  let b := a ||| shufDwords a 0xb1
  b ||| shufDwords b 0x1e

def broadcast (a : X) := shufDwords (XBinOp.pcmpeqd.eval a 0) 0

def mask (p : Prop) [Decidable p] : X := if p then -1 else 0

theorem zero_mask (a : X) : broadcast (reduceLanes a) = mask (a = 0) := by
  simp only [broadcast, reduceLanes, mask, XBinOp.eval, shufDwords, ofDwords, dword,
    BitVec.reduceExtractLsb', BitVec.reduceToNat, Nat.reduceMul]
  bv_decide

def fold (x : Words) := x.hi ||| x.lo

theorem fold_zero (x : Words) : fold x = 0 ↔ x.val = 0 := by
  have h : fold x = 0 ↔ x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0 := by
    unfold fold Words.lo Words.hi
    bv_decide
  rw [h]
  have e (a : W) : a = 0 ↔ a.toNat = 0 := ⟨fun h => h ▸ rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [Words.val, e]
  omega

theorem pair_zero (x y : Words) : fold y ||| fold x = 0 ↔ (x.val, y.val) = (0,0) := by
  rw [Prod.mk.injEq, ← fold_zero, ← fold_zero]
  bv_decide

def blend (m n a b d : X) := (n &&& a) ||| (~~~n &&& ((m &&& b) ||| (~~~m &&& d)))

theorem blend_mask (p q : Prop) [Decidable p] [Decidable q] (a b d : X) :
    blend (mask p) (mask q) a b d = if q then a else if p then b else d := by
  unfold blend mask
  split_ifs <;> bv_decide

end rind.x86_64.affine
