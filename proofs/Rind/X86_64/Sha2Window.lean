module
public import Rind.X86_64.Sha2NoAvx2
public import Rind.X86_64.Asm
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# SHA-2's scalar message schedule on the stack

At the start of slot j in the pass producing words t+16 to t+31, the
already overwritten slots hold new words. All others hold old words.
Thus the four reads at offsets 1, 14, 9 and 0 need no wrap case in the
round proof. The slot address uses the same byte displacement as the
machine's stack operand.
-/

namespace rind.x86_64.sha2asm

open VG rind.x86_64.asm rind.spec

def atWord (sp : Addr) (n j : Nat) := sp + BitVec.ofNat 64 (n / 8 * j)

def Window {n : Nat} (W : List (BitVec n)) (t j : Nat) (sp : Addr) (mem : Mem) : Prop :=
  ∀ k < 16, mem.readW (atWord sp n k) n = W[t + k + (if k < j then 16 else 0)]!

theorem Window.read {n : Nat} {W : List (BitVec n)} {t j : Nat} {sp : Addr} {mem : Mem}
    (h : Window W t j sp mem) (hj : j < 16) (d : Nat) (hd : d < 16) :
    mem.readW (atWord sp n ((j+d)%16)) n = W[t+j+d]! := by
  rw [h _ (Nat.mod_lt _ (by decide))]
  congr 1
  split <;> omega

theorem Window.write {n : Nat} {W : List (BitVec n)} {t j : Nat} {sp : Addr} {mem : Mem}
    (h : Window W t j sp mem) (hn : n = 32 ∨ n = 64) (hj : j < 16) :
    Window W t (j+1) sp (mem.writeW (atWord sp n j) W[t+j+16]!) := by
  intro k hk
  by_cases hkj : k = j
  · subst k
    rw [ite_eq_left (Nat.lt_succ_self j)]
    rcases hn with rfl | rfl
    · exact Mem.readW_writeW_self32 ..
    · exact Mem.readW_writeW_self64 ..
  have disj : n / 8 ≤ (atWord sp n k - atWord sp n j).toNat ∧
      n / 8 ≤ (atWord sp n j - atWord sp n k).toNat := by
    have cancel (x y : Addr) : sp + x - (sp + y) = x - y := by bv_decide
    rcases hn with rfl | rfl <;>
      simp only [atWord, cancel, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reduceDiv] <;> omega
  rw [readW_writeW_disj _ _ _ _ _ disj, h k hk]
  congr 1
  split_ifs <;> omega

theorem Window.advance {n : Nat} {W : List (BitVec n)} {t : Nat} {sp : Addr} {mem : Mem}
    (h : Window W t 16 sp mem) : Window W (t+16) 0 sp mem := by
  intro k hk
  rw [h k hk, ite_eq_left hk, ite_eq_right (Nat.not_lt_zero k), Nat.add_zero, Nat.add_right_comm]
  rfl

theorem Window.expand256 {M : List (BitVec 32)} {t j : Nat} {sp : Addr} {mem : Mem}
    (h : Window (sha256.schedule M) t j sp mem) (hm : M.length = 16) (hj : j < 16) (ht : t+j < 48) :
    let w := fun d => mem.readW (atWord sp 32 ((j+d)%16)) 32
    sha2asm.expand256 (w 0) (w 1) (w 9) (w 14) = (sha256.schedule M)[t+j+16]! := by
  dsimp only
  rw [h.read hj 0 (by decide), h.read hj 1 (by decide), h.read hj 9 (by decide), h.read hj 14 (by decide)]
  exact schedule256 M hm (t+j) ht

theorem Window.expand512 {M : List (BitVec 64)} {t j : Nat} {sp : Addr} {mem : Mem}
    (h : Window (fips512.schedule M) t j sp mem) (hm : M.length = 16) (hj : j < 16) (ht : t+j < 64) :
    let w := fun d => mem.readW (atWord sp 64 ((j+d)%16)) 64
    sha2asm.expand512 (w 0) (w 1) (w 9) (w 14) = (fips512.schedule M)[t+j+16]! := by
  dsimp only
  rw [h.read hj 0 (by decide), h.read hj 1 (by decide), h.read hj 9 (by decide), h.read hj 14 (by decide)]
  exact schedule512 M hm (t+j) ht

end rind.x86_64.sha2asm
