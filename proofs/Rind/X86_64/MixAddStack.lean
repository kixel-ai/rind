module
public import Rind.X86_64.MixAddRun
@[expose] public section

/-! The stack depth is measured from the entry RSP. Each push owns its
eight bytes until the matching pop. Releasing any part of the stack may
replace its contents with unknown bytes. -/

namespace rind.x86_64.mixAdd
open VG VG.X86_64 Rind.X86_64.MixAdd

def size (w : Bool) := scratchSize w + 48
def cursor (s : S) (d : Nat) := s.vg.gpr .rsp - BitVec.ofNat 64 d
def available (w : Bool) (s : S) (d : Nat) : Region := ⟨cursor s (size w), size w - d⟩
def reserve (w : Bool) (s : S) := available w s 0

structure Pre (w : Bool) (s : S) : Prop where
  rd : s.vg.rd = [input₁ w s, input₂ w s]
  wr : s.vg.wr = [⟨s.vg.gpr .rsp, 0⟩, output w s]
  room : s.lo.toNat + size w ≤ (s.vg.gpr .rsp).toNat
  sep₁ : (reserve w s).Disjoint (input₁ w s)
  sep₂ : (reserve w s).Disjoint (input₂ w s)
  sep₃ : (reserve w s).Disjoint (output w s)

def preserved (s : S) :=
  (s.vg.xmm, s.vg.ymmHi, s.vg.zmmHi, s.vg.ymmH, s.vg.zmmHiH, s.vg.mxcsr, s.vg.syms, s.lo, s.k)

structure Level (w : Bool) (s : S) (d : Nat) (u : S) : Prop where
  sp : u.vg.gpr .rsp = cursor s d
  wr : u.vg.wr = [⟨cursor s d, d⟩, output w s]
  rd : u.vg.rd = s.vg.rd
  rest : preserved u = preserved s

structure Enter (w : Bool) (s : S) (d : Nat) (u : S) : Prop extends Level w s d u where
  regs : ∀ r, r ≠ .rsp → u.vg.gpr r = s.vg.gpr r
  mem : Frame [reserve w s] s.vg.mem u.vg.mem

structure Exit (w : Bool) (f : Field) (s : S) (d : Nat) (rs : List Reg) (u v : S)
    : Prop extends Level w s d v where
  regs : ∀ r ∈ rs, v.vg.gpr r = s.vg.gpr r
  mem : Frame [available w s d, output w s] u.vg.mem v.vg.mem
  seen : Seen w f (observe s s (left w)) (observe s s (right w)) (observe s v (result w))

variable {w : Bool} {s u v : S} {d e : Nat} {f : Field} {rs : List Reg}

theorem Pre.enter (hs : Pre w s) : Enter w s 0 s := by
  exact ⟨⟨by simp [cursor], by simpa [cursor] using hs.wr, rfl, rfl⟩, fun _ _ => rfl, Frame.refl _ _⟩

theorem Pre.depth (hs : Pre w s) (hd : d ≤ size w) :
    (cursor s d).toNat + d = (s.vg.gpr .rsp).toNat ∧ s.lo.toNat ≤ (cursor s d).toNat := by
  have h := hs.room
  have lt := (s.vg.gpr .rsp).isLt
  rw [cursor, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d < 2^64 by omega)]
  have e : 2^64 - d + (s.vg.gpr .rsp).toNat = (s.vg.gpr .rsp).toNat - d + 2^64 := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Level.lo (h : Level w s d u) : u.lo = s.lo := by
  have hh := h.rest
  simp only [preserved, Prod.mk.injEq] at hh
  exact hh.2.2.2.2.2.2.2.1

def grow (w : Bool) (s u : S) (e : Nat) : S :=
  {u with vg := {u.vg.setReg .rsp (cursor s e) with wr := [⟨cursor s e, e⟩, output w s]}}

def shrink (w : Bool) (s u : S) (d e : Nat) : S :=
  {u with vg := {u.vg.setReg .rsp (cursor s d) with
    wr := [⟨cursor s d, d⟩, output w s],
    mem := lose u.vg.mem (cursor s e) (e-d) u.vg.unknowns,
    unknowns := fun i => u.vg.unknowns (i + 2 * ((e-d+7)/8))}}

theorem move_down (hs : Pre w s) (hu : Level w s d u) (h : d ≤ e) (he : e ≤ size w) :
    Rind.X86_64.moveSp u (cursor s e) = some (grow w s u e) := by
  obtain ⟨hd, -⟩ := hs.depth (Nat.le_trans h he)
  obtain ⟨he', hlo⟩ := hs.depth he
  have le : (cursor s e).toNat ≤ (cursor s d).toNat := by omega
  simp only [Rind.X86_64.moveSp, Rind.X86_64.claimed, hu.wr, hu.sp, hu.lo, ↓reduceIte,
    Option.bind_some, hlo, le, and_self, List.tail_cons, grow,
    show d + ((cursor s d).toNat - (cursor s e).toNat) = e by omega]

theorem move_up (hs : Pre w s) (hu : Level w s e u) (h : d < e) (he : e ≤ size w) :
    Rind.X86_64.moveSp u (cursor s d) = some (shrink w s u d e) := by
  obtain ⟨hd, -⟩ := hs.depth (Nat.le_trans (Nat.le_of_lt h) he)
  obtain ⟨he', -⟩ := hs.depth he
  have lt : (cursor s e).toNat < (cursor s d).toNat := by omega
  have ne : ¬ (cursor s d).toNat ≤ (cursor s e).toNat := by omega
  simp only [Rind.X86_64.moveSp, Rind.X86_64.claimed, hu.wr, hu.sp, ↓reduceIte, Option.bind_some,
    ne, and_false, lt, show (cursor s d).toNat - (cursor s e).toNat = e-d by omega,
    Nat.sub_le, and_self, List.tail_cons, shrink, show e - (e-d) = d by omega]

theorem inside_available (h : d ≤ e) (he : e ≤ size w) :
    (available w s d).Contains (cursor s e) (e-d) :=
  Offset.contains_below _ he (by omega) (by cases w <;> decide)

theorem shrink_frame (h : d ≤ e) (he : e ≤ size w) :
    Frame [available w s d] u.vg.mem (shrink w s u d e).vg.mem := by
  intro x hx
  have hn : ¬ (x - cursor s e).toNat < e-d :=
    fun hh => hx _ (List.mem_cons_self ..) ((inside_available h he).byte hh)
  simp only [shrink, lose, hn, ↓reduceIte]

theorem narrower (h : d ≤ e) : Region.Sub (available w s e) (available w s d) :=
  Region.sub_prefix (by omega)

theorem Exit.widen (h : Exit w f s e rs u v) (hd : d ≤ e) :
    Frame [available w s d, output w s] u.vg.mem v.vg.mem := by
  apply h.mem.sub
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨_, List.mem_cons_self .., narrower hd⟩
  · exact ⟨_, List.mem_cons_of_mem _ hr, fun _ h => h⟩

theorem left_output (hs : Pre w s) (h : Frame [available w s d] u.vg.mem v.vg.mem) :
    observe s v (result w) = observe s u (result w) := by
  apply List.map_congr_left
  intro p hp
  have hc : (result w).all (fun q => fits w q && decide (q.base = .rdi)) := by cases w <;> decide +kernel
  obtain ⟨hf, hr⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc p hp)
  apply h.readW (inOut hf (of_decide_eq_true hr) s) _ (by decide)
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact hs.sep₃.symm.sub_right (narrower (Nat.zero_le _))

end rind.x86_64.mixAdd
