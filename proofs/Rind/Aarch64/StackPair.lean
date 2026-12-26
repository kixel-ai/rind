module
public import Rind.Aarch64.Asm
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-! Memory lemmas shared by the VPAES and four-way SHA-256 stack proofs. -/
open VG VG.AArch64 rind.aarch64.asm

namespace rind.aarch64.vpaes

def putPair (m : Mem) (p : Addr) (x y : BitVec 64) :=
  (m.write p 8 x).write (p+8) 8 y

def hasPair (m : Mem) (p : Addr) (x y : BitVec 64) :=
  m.read p 8 = x ∧ m.read (p+8) 8 = y

theorem getPair (m : Mem) (p : Addr) (x y : BitVec 64) : hasPair (putPair m p x y) p x y := by
  have h : Mem.Sep p 8 (p+8) 8 := by intro i hi; bv_omega
  rw [hasPair, putPair, Mem.read_write_sep h (by decide), rind.asm.read_write8, rind.asm.read_write8]
  exact ⟨rfl,rfl⟩

theorem putPair_other (m : Mem) (p : Addr) (x y : BitVec 64) (i : Addr) (hi : ¬(i-p).toNat < 16) :
    putPair m p x y i = m i := by
  rw [putPair, Mem.write_apply (by bv_omega), Mem.write_apply (by bv_omega)]

theorem readable_of_write {rs ws : List Region} {p : Addr} {n : Nat} (h : InRegions ws p n) :
    InRegions (rs ++ ws) p n := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, List.mem_append_right _ ht, he⟩

theorem hasPair.keep {m m' : Mem} {p : Addr} {x y : BitVec 64}
    (h : hasPair m p x y) (e : ∀ i, (i-p).toNat < 16 → m' i = m i) : hasPair m' p x y := by
  have eq (q : Addr) (hq : q = p ∨ q = p+8) : m'.read q 8 = m.read q 8 := by
    apply Mem.read_congr
    intro j hj
    apply e
    rcases hq with rfl | rfl <;> bv_omega
  exact ⟨(eq _ (.inl rfl)).trans h.1, (eq _ (.inr rfl)).trans h.2⟩

end rind.aarch64.vpaes
