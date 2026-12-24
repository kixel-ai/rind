module
public import Rind.Aarch64.BnMontHead
public import Rind.Aarch64.BnMontTail
@[expose] public section

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {p : Args} {s u : S} {i j : Nat} {t : Digits}

def Iter (p : Args) (s : S) (i : Nat) (u : S) :=
  1 ≤ i ∧ ∃ t, Outer p s i t u ∧ Result (p.a s) (p.b s) (p.n s) t p.k i

def passTrace (p : Args) (i : Nat) : List Leak :=
  let j := p.k-2
  outerTrace p i ++ traces (rowTrace p i) 0 j ++
    [.addr (ptr p.tp (j+1)), .addr (ptr p.tp j), .addr (ptr p.tp j + 8), .branch (decide (i+1 < p.k))]

theorem pass_step (v : Valid p s) (hi : i < p.k) (h : Iter p s i u) :
    ∃ u', Walk .outer u (atLoop .outer .subHead (i+1) p.k) u' (passTrace p i) ∧ Iter p s (i+1) u' := by
  obtain ⟨hpos, t, ho, res⟩ := h
  have hn : i ≠ 0 := by omega
  have := v.small
  obtain ⟨a, ha, pa⟩ := outer_head v hn hi ho
  obtain ⟨b, hb, pb⟩ := walk_loop .inner .innerEnd (Pipe p s i (p.pass s i t)) (rowTrace p i)
    (p.k-2) (fun _ _ hj hh => inner_step v hn hj hh) 0 (Nat.zero_le _) pa
  obtain ⟨c, hc, pc⟩ := inner_end v hn hi (by omega) pb
  exact ⟨c, Walk.trans (ha.trans hb) hc, by omega, _, pc, Result.next (p := p.pass s i t) res
    (by omega) (low_inv _ _ _ (by omega) v.inverse) rfl⟩

def mulTrace (p : Args) : List Leak :=
  let j := p.k-2
  headTrace p ++ traces (rowTrace p 0) 0 j ++ [.addr (ptr p.tp j), .addr (ptr p.tp j + 8)] ++
    traces (passTrace p) 1 (p.k-1)

theorem mul_run (v : Valid p s) (h : Prepared p s u) :
    ∃ u', Walk .firstHead u .subHead u' (mulTrace p) ∧ Iter p s p.k u' := by
  have := v.small
  obtain ⟨a, ha, pa⟩ := first_head v h
  obtain ⟨b, hb, pb⟩ := walk_loop .first .firstEnd (Pipe p s 0 (p.pass s 0 (fun _ => 0))) (rowTrace p 0)
    (p.k-2) (fun _ _ hj hh => first_step v hj hh) 0 (Nat.zero_le _) pa
  obtain ⟨c, hc, pc⟩ := first_end v (by omega) pb
  have base : Result (p.a s) (p.b s) (p.n s) (fun _ => 0) p.k 0 := by
    have hz (k : Nat) : val (fun _ => 0) k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [val, gsum] at ih ⊢; exact ih
    exact ⟨0, by decide, by rw [hz, show val (p.b s) 0 = 0 from rfl]; simp⟩
  have start : Iter p s 1 c := ⟨by decide, _, pc, Result.next (p := p.pass s 0 (fun _ => 0)) base
    (by omega) (low_inv _ _ _ (by omega) v.inverse) rfl⟩
  obtain ⟨d, hd, pd⟩ := walk_loop .outer .subHead (Iter p s) (passTrace p) p.k
    (fun _ _ hi hh => pass_step v hi hh) 1 (by omega) start
  rw [show atLoop .outer .subHead 1 p.k = .outer from ite_eq_left v.small] at hd
  exact ⟨d, Walk.trans (Walk.trans (ha.trans hb) hc) hd, pd⟩

end rind.aarch64.bn
