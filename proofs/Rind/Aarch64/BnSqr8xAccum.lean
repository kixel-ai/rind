module
public import Rind.Aarch64.BnSqr8xValue
@[expose] public section

/-! The square remaining after each row. The next eight scratch words
live in registers, including on the last row where no reload is needed. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

variable {p : Args} {u w : S} {i j r : Nat}

theorem Layout.source (l : Layout p) : (arr (low p) (2*p.k)).Disjoint (arr p.x p.k) := by
  intro x hx
  apply l.sx x
  simp only [arr, Region.Contains] at hx ⊢
  omega

namespace Origin
variable (d : Origin p)

def Source (u : S) := ∀ i < p.k, words u.vg.mem p.x i = p.a d.s i

def LoadedInverse (n : Nat) (u : S) := u.vg.v = d.s.vg.v ∧ others u.vg = others d.s.vg ∧
  Protected p d.s u.vg.mem ∧ u.vg.gpr .x4 = p.w d.s ∧ d.Source u ∧
  inputs u.vg = eight (p.a d.s) 0 ∧ limbsAt u (low p) 8 n = 0

def Working (u : S) := d.Stored u ∧ d.Source u

def Sum (r z : Nat) :=
  2*z + squares (p.a d.s) r + 2^(64*(2*r)) * (val (high (p.a d.s) r) (p.k-r))^2 =
    (val (p.a d.s) p.k)^2

def Pending (r : Nat) (u : S) :=
  d.Working u ∧ inputs u.vg = eight (p.a d.s) r ∧
  (if r = 0 then u.vg.gpr .x19 else words u.vg.mem (low p) 0) = 0 ∧
  d.Sum r (limbsAt u (low p) 0 (2*r) + 2^(64*(2*r)) *
    (acc8 u.vg + 2^512 * limbsAt u (low p) (2*r+8) (p.k-(r+8))))

/-- The within-block products are done. The product with the remaining
suffix must still be added to the scratch words above the new prefix. -/
def Cross (r : Nat) (u : S) :=
  d.Working u ∧ u.vg.gpr .x6 = words u.vg.mem p.x r ∧ words u.vg.mem (low p) 0 = 0 ∧
  d.Sum (r+8) (limbsAt u (low p) 0 (2*r+8) + 2^(64*(2*r+8)) *
    (diagonalHigh u.vg + limbsAt u (low p) (2*r+8) (p.k-(r+8)) +
      val (high (p.a d.s) (r+8)) (p.k-(r+8)) * val (high (p.a d.s) r) 8))

def Complete (r : Nat) (u : S) :=
  d.Working u ∧ words u.vg.mem (low p) 0 = 0 ∧
  d.Sum (r+8) (limbsAt u (low p) 0 (r+p.k) + 2^(64*(r+p.k)) * acc8 u.vg)

def Next (r : Nat) (u : S) := d.Complete r u ∧ inputs u.vg = eight (p.a d.s) (r+8)

variable {d : Origin p}

theorem Source.advance (h : d.Source u) (wr : Writes p i j u.vg.mem w.vg.mem) : d.Source w :=
  fun _ hi => (wr.read d.layout.source hi).trans (h _ hi)

theorem Working.advance (h : d.Working u) (wr : Writes p i j u.vg.mem w.vg.mem)
    (hj : j ≤ 2*p.k) (vec : w.vg.v = u.vg.v) (oth : others w.vg = others u.vg) : d.Working w := by
  obtain ⟨⟨v,o,k,key⟩,src⟩ := h
  exact ⟨⟨vec.trans v, oth.trans o, k.advance wr hj, (wr.slot _ (by omega) (by omega)).trans key⟩,
    src.advance wr⟩

theorem LoadedInverse.extend (h : d.LoadedInverse i u)
    (wr : Writes p (8+i) (8+i+8) u.vg.mem w.vg.mem) (hi : 8+i+8 ≤ 2*p.k)
    (zero : limbsAt w (low p) (8+i) 8 = 0)
    (vec : w.vg.v = u.vg.v) (oth : others w.vg = others u.vg)
    (key : w.vg.gpr .x4 = u.vg.gpr .x4) (xs : inputs w.vg = inputs u.vg) :
    d.LoadedInverse (i+8) w := by
  obtain ⟨v,o,k,inv,src,inp,z⟩ := h
  refine ⟨vec.trans v,oth.trans o,k.advance wr hi,key.trans inv,src.advance wr,xs.trans inp,?_⟩
  have prev : limbsAt w (low p) 8 i = limbsAt u (low p) 8 i :=
    val_congr fun _ _ => wr.slot _ (by omega) (by omega)
  rw [limbsAt_add,prev,z,zero,Nat.mul_zero]

theorem Pending.diagonal (h : d.Pending r u) (hr : r+8 ≤ p.k)
    (wr : Writes p (2*r) (2*r+8) u.vg.mem w.vg.mem)
    (vec : w.vg.v = u.vg.v) (oth : others w.vg = others u.vg)
    (first : w.vg.gpr .x6 = u.vg.gpr .x6)
    (lowWord : words w.vg.mem (low p) (2*r) = u.vg.gpr .x19)
    (out : ∃ a b c e f g l m, limbsAt w (low p) (2*r) 8 = oct a b c e f g l m ∧
      triangular (inputs u.vg) (incoming u.vg) =
        [a,b,c,e,f,g,l,m,w.vg.gpr .x19,w.vg.gpr .x20,w.vg.gpr .x21,w.vg.gpr .x22,
          w.vg.gpr .x23,w.vg.gpr .x24,w.vg.gpr .x25,0]) : d.Cross r w := by
  obtain ⟨keep,xs,z,sum⟩ := h
  have saved := keep.advance wr (by omega) vec oth
  refine ⟨saved, ?_, ?_, ?_⟩
  · rw [first,saved.2 r (by omega)]
    exact congrArg (fun l => l.headD 0) xs
  · split at z
    · subst r; exact lowWord.trans z
    · exact (wr.slot _ (by omega) (by omega)).trans z
  obtain ⟨a,b,c,e,f,g,l,m,put,eq⟩ := out
  have block := triangle_value _ _ _ _ a b c e f g l m xs eq
  rw [← put] at block
  have pre : limbsAt w (low p) 0 (2*r) = limbsAt u (low p) 0 (2*r) :=
    val_congr fun _ _ => wr.slot _ (by omega) (by omega)
  have tail : limbsAt w (low p) (2*r+8) (p.k-(r+8)) = limbsAt u (low p) (2*r+8) (p.k-(r+8)) :=
    val_congr fun _ _ => wr.slot _ (by omega) (by omega)
  have splitX : val (high (p.a d.s) r) (p.k-r) = val (high (p.a d.s) r) 8 +
      2^512 * val (high (p.a d.s) (r+8)) (p.k-(r+8)) := by
    change limbsAt d.s p.x r _ = _
    rw [show p.k-r = 8+(p.k-(r+8)) by omega, limbsAt_add]
    rfl
  unfold Sum at sum ⊢
  rw [splitX] at sum
  rw [limbsAt_add, Nat.zero_add, pre, tail, show 2*(r+8) = 2*r+16 by omega,
    pow_word, pow_word]
  linear_combination sum + block

theorem Cross.row (h : d.Cross r u) (hr : r+16 ≤ p.k)
    (prod : Row p p.x p.x r (r+8) p.k (diagonalHigh u.vg) u w) : d.Complete r w := by
  obtain ⟨keep,_,z,sum⟩ := h
  have wr := prod.writes
  have eq := prod.eq (.inr d.layout.source) d.layout.source
  have src (i n : Nat) (hi : i+n ≤ p.k) :
      limbsAt u p.x i n = val (high (p.a d.s) i) n :=
    val_congr fun _ _ => keep.2 _ (by omega)
  rw [src _ _ (by omega), src _ _ (by omega), show r+(r+8) = 2*r+8 by omega] at eq
  have pre : limbsAt w (low p) 0 (2*r+8) = limbsAt u (low p) 0 (2*r+8) :=
    val_congr fun _ _ => wr.slot _ (by omega) (by omega)
  refine ⟨keep.advance wr (by omega) prod.regs.vec prod.regs.oth,
    (wr.slot _ (by omega) (by omega)).trans z, ?_⟩
  rw [show r+p.k = 2*r+8+(p.k-(r+8)) by omega, limbsAt_add, Nat.zero_add, pre,
    pow_word (2*r+8), Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, eq]
  exact sum

theorem Next.last (h : d.Next r u) (last : r+16 = p.k) : d.Pending (r+8) u := by
  obtain ⟨⟨keep,z,sum⟩,xs⟩ := h
  refine ⟨keep,xs,by simpa using z,?_⟩
  rw [show p.k-(r+8+8) = 0 by omega, show 2*(r+8) = r+p.k by omega,
    show limbsAt u (low p) (r+p.k+8) 0 = 0 from rfl,Nat.mul_zero,Nat.add_zero]
  exact sum

theorem Next.reload (h : d.Next r u) (hr : r+24 ≤ p.k)
    (wr : Writes p (r+p.k) (r+p.k+8) u.vg.mem w.vg.mem)
    (vec : w.vg.v = u.vg.v) (oth : others w.vg = others u.vg)
    (xs : inputs w.vg = inputs u.vg) (out : limbsAt w (low p) (r+p.k) 8 = acc8 u.vg)
    (load : acc8 w.vg = limbsAt w (low p) (2*r+16) 8) : d.Pending (r+8) w := by
  obtain ⟨⟨keep,z,sum⟩,inp⟩ := h
  refine ⟨keep.advance wr (by omega) vec oth, xs.trans inp, ?_, ?_⟩
  · rw [ite_eq_right (by omega)]
    exact (wr.slot _ (by omega) (by omega)).trans z
  have pre : limbsAt w (low p) 0 (r+p.k) = limbsAt u (low p) 0 (r+p.k) :=
    val_congr fun _ _ => wr.slot _ (by omega) (by omega)
  have all := limbsAt_add w (low p) 0 (r+p.k) 8
  rw [Nat.zero_add,pre,out] at all
  rw [← all] at sum
  rw [show r+p.k+8 = 2*(r+8)+(8+(p.k-(r+8+8))) by omega, limbsAt_add, Nat.zero_add,
    limbsAt_add w (low p) (2*(r+8)) 8, show 2*(r+8) = 2*r+16 by omega] at sum
  rw [load,show 2*(r+8) = 2*r+16 by omega]
  exact sum

end Origin
end rind.aarch64.bn.sqr
