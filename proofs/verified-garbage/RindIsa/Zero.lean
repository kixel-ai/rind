module
public import VerifiedGarbage.TCB.Code
@[expose] public section

/-! One loop invariant for both ISAs. The sole writable region is the
original range. Even a transient store outside it would fault in VG. -/

namespace Rind.Zero
open VG

def wipe (m : Mem) (p : Addr) (n : Nat) : Mem :=
  fun a => if (a - p).toNat < n then 0 else m a

theorem extend (m : Mem) (p : Addr) (j w : Nat) (h : j + w < 2^64) :
    (wipe m p j).write (p + BitVec.ofNat 64 j) w (0#(8*w)) = wipe m p (j+w) := by
  funext a
  have e : a - (p + BitVec.ofNat 64 j) = (a - p) - BitVec.ofNat 64 j :=
    (BitVec.sub_sub _ _ _).symm
  simp only [Mem.write, wipe, e, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2^64 by omega), BitVec.extractLsb'_zero]
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

structure View (M : ISA) where
  ptr : M.State → Addr
  len : M.State → Addr
  mem : M.State → Mem
  wr : M.State → List Region
  -- The caller can keep self here across the first field drop.
  saved : M.State → Addr
  zero : M.State → Prop

variable {M : ISA}

structure Phase (M : ISA) where
  width : Nat
  test : Prog M
  skip : M.Cond
  step : Prog M
  again : M.Cond

def Phase.body (b : Phase M) : Prog M := .seq b.step b.test

def Phase.prog (b : Phase M) : Prog M :=
  .seq b.test (.ite b.skip (.block []) (.loop b.body b.again))

structure Same (v : View M) (s t : M.State) : Prop where
  ptr : v.ptr t = v.ptr s
  len : v.len t = v.len s
  mem : v.mem t = v.mem s
  wr : v.wr t = v.wr s
  saved : v.saved t = v.saved s
  zero : v.zero t

structure Correct (v : View M) (b : Phase M) : Prop where
  pos : 0 < b.width
  test : ∀ s, v.zero s → ∃ t, Exec M b.test s [] t ∧ Same v s t ∧
    M.eval b.skip t = some (decide ((v.len s).toNat < b.width)) ∧
    M.eval b.again t = some (decide (b.width ≤ (v.len s).toNat))
  step : ∀ s, v.zero s → InRegions (v.wr s) (v.ptr s) b.width →
    ∃ t, Exec M b.step s [.addr (v.ptr s)] t ∧
      v.ptr t = v.ptr s + BitVec.ofNat 64 b.width ∧
      v.len t = v.len s - BitVec.ofNat 64 b.width ∧
      v.mem t = (v.mem s).write (v.ptr s) b.width 0 ∧ v.wr t = v.wr s ∧
      v.saved t = v.saved s ∧ v.zero t

structure Inv (v : View M) (p saved : Addr) (n : Nat) (m : Mem) (j : Nat) (s : M.State) : Prop where
  bound : j ≤ n
  ptr : v.ptr s = p + BitVec.ofNat 64 j
  len : (v.len s).toNat = n - j
  mem : v.mem s = wipe m p j
  wr : v.wr s = [⟨p,n⟩]
  keep : v.saved s = saved
  zero : v.zero s

variable {v : View M} {p saved : Addr} {n : Nat} {m : Mem} {j : Nat} {s t : M.State} {b : Phase M}

theorem Inv.same (h : Inv v p saved n m j s) (e : Same v s t) : Inv v p saved n m j t :=
  ⟨h.bound, e.ptr.trans h.ptr, by rw [e.len, h.len], e.mem.trans h.mem, e.wr.trans h.wr,
    e.saved.trans h.keep, e.zero⟩

theorem runLoop {j : Nat} {s : M.State} (c : Correct v b) (hn : n < 2^64) (h : Inv v p saved n m j s)
    (enough : j + b.width ≤ n) :
    ∃ k u tr, Exec M (.loop b.body b.again) s tr u ∧ Inv v p saved n m k u ∧ n - k < b.width := by
  have hj : j < 2^64 := by omega
  have access : InRegions (v.wr s) (v.ptr s) b.width := by
    rw [h.wr, h.ptr]
    exact ⟨_, .head _, by simp [Region.Contains]; omega⟩
  obtain ⟨u, eu, hp, hl, hm, hw, hs, hz⟩ := c.step s h.zero access
  have hu : Inv v p saved n m (j+b.width) u := by
    refine ⟨enough, ?_, ?_, ?_, hw.trans h.wr, hs.trans h.keep, hz⟩
    · rw [hp, h.ptr, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [hl, BitVec.toNat_sub_of_le, h.len, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show b.width < 2^64 by omega)]
      · omega
      · rw [BitVec.le_def, h.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b.width < 2^64 by omega)]
        omega
    · rw [hm, h.ptr, h.mem]
      exact extend m p j b.width (by omega)
  obtain ⟨t, et, e, _, again⟩ := c.test u hz
  rw [hu.len] at again
  by_cases more : b.width ≤ n - (j+b.width)
  · have := c.pos
    obtain ⟨k, r, tr, er, hr, small⟩ := runLoop c hn (hu.same e) (by omega)
    exact ⟨k, r, _, .loopNext (.seq eu et) (by simpa [more] using again) er, hr, small⟩
  · exact ⟨_, t, _, .loopExit (.seq eu et) (by simpa [more] using again), hu.same e, by omega⟩
termination_by n - j
decreasing_by have := c.pos; omega

theorem runPhase (c : Correct v b) (hn : n < 2^64) (h : Inv v p saved n m j s) :
    ∃ k u tr, Exec M b.prog s tr u ∧ Inv v p saved n m k u ∧ n - k < b.width := by
  obtain ⟨t, et, e, skip, _⟩ := c.test s h.zero
  rw [h.len] at skip
  by_cases short : n - j < b.width
  · exact ⟨_, t, _, .seq et (.iteT (by simpa [short] using skip) (.block rfl)), h.same e, short⟩
  · obtain ⟨k, u, tr, eu, hu, small⟩ := runLoop c hn (h.same e) (by have := c.pos; omega)
    exact ⟨k, u, _, .seq et (.iteF (by simpa [short] using skip) eu), hu, small⟩

def program (init : Prog M) (wide word byte : Phase M) (finish : Prog M) : Prog M :=
  .seq init (.seq wide.prog (.seq word.prog (.seq byte.prog finish)))

def Clears (v : View M) (prog : Prog M) : Prop :=
  ∀ s, v.wr s = [⟨v.ptr s, (v.len s).toNat⟩] →
    ∃ t tr, Exec M prog s tr t ∧ v.mem t = wipe (v.mem s) (v.ptr s) (v.len s).toNat ∧
      v.saved t = v.saved s

theorem clears {init finish : Prog M} {wide word byte : Phase M}
    (start : ∀ s, ∃ t, Exec M init s [] t ∧ Same v s t)
    (cw : Correct v wide) (cd : Correct v word) (cb : Correct v byte) (one : byte.width = 1)
    (stop : ∀ s, ∃ t, Exec M finish s [] t ∧ v.mem t = v.mem s ∧ v.saved t = v.saved s) :
    Clears v (program init wide word byte finish) := by
  intro s wr
  have hn := (v.len s).isLt
  obtain ⟨u, eu, e⟩ := start s
  have hi : Inv v (v.ptr s) (v.saved s) (v.len s).toNat (v.mem s) 0 u :=
    ⟨by omega, by simp [e.ptr], by simp [e.len], by funext a; simp [e.mem, wipe], e.wr.trans wr, e.saved, e.zero⟩
  obtain ⟨_, a, _, ea, ha, _⟩ := runPhase cw hn hi
  obtain ⟨_, b, _, eb, hb, _⟩ := runPhase cd hn ha
  obtain ⟨k, c, _, ec, hc, last⟩ := runPhase cb hn hb
  obtain ⟨d, ed, hd, hs⟩ := stop c
  have eq : k = (v.len s).toNat := by have := hc.bound; omega
  exact ⟨d, _, .seq eu (.seq ea (.seq eb (.seq ec ed))), by rw [hd, hc.mem, eq], hs.trans hc.keep⟩

end Rind.Zero
