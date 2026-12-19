module

public import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Proof.Framework.AArch64.Depth
public import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Mem

/-!
# Code does not read memory it may not access (AArch64)

Every load and store of the model faults outside the regions the state
permits (`State.load`, `State.store`), and a frame takes its bytes from just
below the stack pointer. So the bytes of a set `X` that no region holds, and
that the stack the code's frames use does not reach (`Unreached`), cannot change
what the code does: run from the same state with other bytes in `X`, it
leaves the same trace and the same state, but those bytes (`Exec.unreached`).

`NoResidue.unreached` uses this to apply a function's `NoResidue` to two runs that
also differ in such bytes, as a caller's do in the buffers of its own that it
does not pass on to the function it calls.
-/

@[expose] public section

namespace VG.AArch64

/-- `s` with the memory `m`. -/
def State.withMem (s : State) (m : Mem) : State := { s with mem := m }

@[simp] theorem State.withMem_mem (s : State) (m : Mem) : (s.withMem m).mem = m := rfl
@[simp] theorem State.withMem_gpr (s : State) (m : Mem) : (s.withMem m).gpr = s.gpr := rfl
@[simp] theorem State.withMem_sp (s : State) (m : Mem) : (s.withMem m).sp = s.sp := rfl
@[simp] theorem State.withMem_rd (s : State) (m : Mem) : (s.withMem m).rd = s.rd := rfl
@[simp] theorem State.withMem_wr (s : State) (m : Mem) : (s.withMem m).wr = s.wr := rfl
@[simp] theorem State.withMem_self (s : State) : s.withMem s.mem = s := rfl

/-- Two memories agree but on the bytes of `X`. -/
def AgreeOff (X : Addr → Prop) (m₁ m₂ : Mem) : Prop := ∀ x, ¬ X x → m₁ x = m₂ x

/-- No byte of `X` is in a region `s` permits, nor in the `D` bytes below its
stack pointer, which are all there is to take its frames from. -/
structure Unreached (X : Addr → Prop) (D : Nat) (s : State) : Prop where
  regions : ∀ r ∈ s.rd ++ s.wr, ∀ x, r.Contains x 1 → ¬ X x
  room : D ≤ s.sp.toNat
  stack : ∀ x, (below s.sp D).Contains x 1 → ¬ X x

section
variable {X : Addr → Prop}

theorem AgreeOff.write {m₁ m₂ : Mem} (h : AgreeOff X m₁ m₂) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    AgreeOff X (m₁.write a n v) (m₂.write a n v) := fun x hx => by
  simp only [Mem.write]; split
  · rfl
  · exact h x hx

theorem AgreeOff.lose {m₁ m₂ : Mem} (h : AgreeOff X m₁ m₂) (a : Addr) (n : Nat) (u : Nat → BitVec 64) :
    AgreeOff X (VG.AArch64.lose m₁ a n u) (VG.AArch64.lose m₂ a n u) := fun x hx => by
  simp only [VG.AArch64.lose]; split
  · split
    · exact h x hx
    · rfl
  · exact h x hx

/-- A read within a region of `s` reads no byte of `X`. -/
theorem read_unreached {D : Nat} {s : State} (hA : Unreached X D s) {m : Mem} (hm : AgreeOff X s.mem m)
    {a : Addr} {n : Nat} (hi : InRegions (s.rd ++ s.wr) a n) : s.mem.read a n = m.read a n := by
  obtain ⟨r, hr, hc⟩ := hi
  refine Mem.read_congr fun i hi' => hm _ (hA.regions r hr _ (hc.byte ?_))
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi'

theorem load_unreached {D : Nat} {s : State} (hA : Unreached X D s) {m : Mem} (hm : AgreeOff X s.mem m)
    {a : Addr} {n : Nat} {v : BitVec (8 * n)} (h : s.load a n = some v) : (s.withMem m).load a n = some v := by
  simp only [State.load] at h ⊢
  split at h <;> [rename_i hi; cases h]
  simp only [State.withMem_rd, State.withMem_wr, hi, ite_true, State.withMem_mem, ← read_unreached hA hm hi]
  exact h

theorem store_unreached {s s' : State} {m : Mem} (hm : AgreeOff X s.mem m) {a : Addr} {n : Nat}
    {v : BitVec (8 * n)} (h : s.store a n v = some s') :
    (s.withMem m).store a n v = some (s'.withMem (m.write a n v)) ∧ AgreeOff X s'.mem (m.write a n v) := by
  simp only [State.store] at h ⊢
  split at h <;> [rename_i hi; cases h]
  cases h
  exact ⟨by simp only [State.withMem_wr, hi, ite_true]; rfl, hm.write a n v⟩

theorem holds_withMem (c : CondCode) (s : State) (m : Mem) : c.holds (s.withMem m) = c.holds s := by
  cases c <;> rfl

/-- An instruction run with other bytes in `X` gives the same state, but
those bytes. -/
theorem exec_unreached {D : Nat} {s s' : State} (hA : Unreached X D s) {m : Mem} (hm : AgreeOff X s.mem m)
    {i : Instr} (h : exec i s = some s') :
    ∃ m', exec i (s.withMem m) = some (s'.withMem m') ∧ AgreeOff X s'.mem m' := by
  cases i with
  | ldr sz t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    exact ⟨m, ⟨a, ha, v, load_unreached hA hm hv, rfl⟩, hm⟩
  | ldrb t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    exact ⟨m, ⟨a, ha, v, load_unreached hA hm hv, rfl⟩, hm⟩
  | ldrq t n off =>
    simp only [exec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    exact ⟨m, ⟨a, ha, v, load_unreached hA hm hv, rfl⟩, hm⟩
  | str sz t n off =>
    simp only [exec, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, hs⟩ := h
    obtain ⟨e, h'⟩ := store_unreached hm hs
    exact ⟨_, ⟨a, ha, e⟩, h'⟩
  | strb t n off =>
    simp only [exec, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, hs⟩ := h
    obtain ⟨e, h'⟩ := store_unreached hm hs
    exact ⟨_, ⟨a, ha, e⟩, h'⟩
  | strq t n off =>
    simp only [exec, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, hs⟩ := h
    obtain ⟨e, h'⟩ := store_unreached hm hs
    exact ⟨_, ⟨a, ha, e⟩, h'⟩
  | strSp t off =>
    simp only [exec] at h ⊢
    split at h <;> [rename_i ho; cases h]
    obtain ⟨e, h'⟩ := store_unreached hm h
    exact ⟨_, by simp only [ho, and_self, ite_true]; exact e, h'⟩
  | ldrSp t off =>
    simp only [exec] at h ⊢
    split at h <;> [rename_i ho; cases h]
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨m, by simp only [ho, and_self, ite_true, State.withMem_sp, load_unreached hA hm hv, Option.map_some]; rfl, hm⟩
  | ldp t1 t2 n off | ldpq t1 t2 n off =>
    obtain ⟨hh, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := h
    exact ⟨m, by simp only [exec, hh, ne_eq, not_false_eq_true, and_self, ite_true, State.withMem_gpr,
      load_unreached hA hm hv₁, load_unreached hA hm hv₂, Option.bind_some, Option.map_some]; rfl, hm⟩
  | stp t1 t2 n off | stpq t1 t2 n off =>
    obtain ⟨hh, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    obtain ⟨e₁, a₁⟩ := store_unreached hm h₁
    obtain ⟨e₂, a₂⟩ := store_unreached a₁ h₂
    refine ⟨_, ?_, a₂⟩
    simp only [exec, hh, and_self, ite_true, Option.bind_eq_some_iff, State.withMem_gpr]
    exact ⟨_, e₁, e₂⟩
  | vop op =>
    simp only [exec, Option.map_eq_some_iff] at h ⊢
    obtain ⟨⟨d, x⟩, he, rfl⟩ := h
    exact ⟨m, ⟨(d, x), he, rfl⟩, hm⟩
  | ccmp sz n imm nzcv cond =>
    simp only [exec] at h ⊢
    split at h <;> [rename_i hh; cases h]
    simp only [hh, and_self, ite_true, Option.some.injEq, holds_withMem] at h ⊢; subst h
    refine ⟨m, by split <;> rfl, ?_⟩
    split <;> exact hm
  | ldrqTbl t n off name ws =>
    simp only [exec] at h ⊢
    split at h <;> [rename_i hk; cases h]
    cases h
    have e₂ : (s.withMem m).syms = s.syms := rfl
    exact ⟨m, by simp only [State.withMem_gpr, e₂, ite_eq_left hk]; rfl, hm⟩
  | push _ | pop _ | alloc _ | free _ | blr _ => simp only [exec, reduceCtorEq] at h
  | logicRor _ _ _ _ _ _ | bicRor _ _ _ _ _ | extr _ _ _ _ _ | addSp _ _ | addImm _ _ _ _
  | subImm _ _ _ _ | ror _ _ _ _ | lsr _ _ _ _ | lsl _ _ _ _ | movz _ _ _ _ | movn _ _ _ _ | movk _ _ _ _
  | umov _ _ _ _ | ldrTbl _ _ _ _ _ _ =>
    obtain ⟨hh, h⟩ := Option.ite_none_right_eq_some.mp h; obtain rfl := Option.some.inj h
    exact ⟨m, ite_eq_left hh, hm⟩
  | _ => obtain rfl := Option.some.inj h; exact ⟨m, rfl, hm⟩

theorem addrs_withMem (i : Instr) (s : State) (m : Mem) : addrs i (s.withMem m) = addrs i s := by
  cases i <;> rfl

theorem eval_withMem (c : Cond) (s : State) (m : Mem) : eval c (s.withMem m) = eval c s := by
  cases c <;> rfl

/-- The stack a frame of `b` bytes leaves its body is below the frame. -/
theorem below_body' (sp : Addr) (n b : Nat) :
    Region.Sub (below (sp - BitVec.ofNat 64 b) n) (below sp (n + b)) := by
  intro x hx
  simp only [Region.Contains] at hx ⊢
  rw [show x - (sp - BitVec.ofNat 64 (n + b)) = x - (sp - BitVec.ofNat 64 b - BitVec.ofNat 64 n) by
    rw [BitVec.sub_sub sp, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 n)]]
  omega_using [hx]

theorem Unreached.withRegions {D : Nat} {s s' : State} (h : Unreached X D s) (hr : s'.rd = s.rd) (hw : s'.wr = s.wr)
    (hs : s'.sp = s.sp) : Unreached X D s' :=
  ⟨by rw [hr, hw]; exact h.regions, by rw [hs]; exact h.room, by rw [hs]; exact h.stack⟩

/-- Opening a frame, with other bytes in `X`; the frame's bytes are not in
`X`, and those its body may use are below them. -/
theorem push_unreached {D : Nat} {s s₁ : State} {i : Instr} (hA : Unreached X D s) (hd : 16 * i.frameUnits ≤ D)
    {m : Mem} (hm : AgreeOff X s.mem m) (h : push i s = some s₁) :
    ∃ m₁, push i (s.withMem m) = some (s₁.withMem m₁) ∧ AgreeOff X s₁.mem m₁ ∧
      Unreached X (D - 16 * i.frameUnits) s₁ := by
  have hlt : D < 2 ^ 64 := Nat.lt_of_le_of_lt hA.room s.sp.isLt
  cases i with
  | alloc bytes =>
    simp only [push] at h ⊢
    split at h <;> [rename_i hc; cases h]
    cases h
    have hb : 16 * Instr.frameUnits (.alloc bytes) = bytes := by
      simp only [Instr.frameUnits]; omega_using [hc]
    rw [hb] at hd ⊢
    refine ⟨m, by simp only [State.withMem_sp, hc, and_self, ite_true]; rfl, hm, ⟨?_, ?_, ?_⟩⟩
    · intro r hr x hx
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with hr | rfl | hr
      · exact hA.regions r (List.mem_append_left _ hr) x hx
      · refine hA.stack x (below_sub hd hlt x ?_)
        exact hx
      · exact hA.regions r (List.mem_append_right _ hr) x hx
    · change D - bytes ≤ (s.sp - BitVec.ofNat 64 bytes).toNat
      have hb64 : (BitVec.ofNat 64 bytes).toNat = bytes :=
        by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc.2.2.2 s.sp.isLt)
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb64]; exact hc.2.2.2), hb64]
      omega_using [hA.room, hd]
    · intro x hx
      refine hA.stack x ?_
      have := below_body' s.sp (D - bytes) bytes x hx
      rwa [Nat.sub_add_cancel hd] at this
  | push r =>
    simp only [push] at h ⊢
    split at h <;> [rename_i hc; cases h]
    cases h
    have hb : 16 * Instr.frameUnits (.push r) = 16 := rfl
    rw [hb] at hd ⊢
    refine ⟨m.write (s.sp - 16) 8 (s.gpr r), by simp only [State.withMem_sp, hc, ite_true]; rfl,
      hm.write _ _ _, ⟨?_, ?_, ?_⟩⟩
    · intro q hq x hx
      simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact hA.regions q (List.mem_append_left _ hq) x hx
      · exact hA.stack x (below_sub hd hlt x hx)
      · exact hA.regions q (List.mem_append_right _ hq) x hx
    · change D - 16 ≤ (s.sp - 16).toNat
      have h16 : (16 : Addr).toNat = 16 := rfl
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h16]; exact hc), h16]
      omega_using [hA.room, hd]
    · intro x hx
      refine hA.stack x ?_
      have := below_body' s.sp (D - 16) 16 x hx
      rwa [Nat.sub_add_cancel hd] at this
  | _ => simp only [push, reduceCtorEq] at h

/-- Closing a frame, with other bytes in `X`. -/
theorem pop_unreached {D : Nat} {j : Instr} {s₁ s₂ s' : State} (hA : Unreached X D s₂) {m₁ m₂ : Mem}
    (hm : AgreeOff X s₂.mem m₂) (h : pop j s₁ s₂ = some s') :
    ∃ m', pop j (s₁.withMem m₁) (s₂.withMem m₂) = some (s'.withMem m') ∧ AgreeOff X s'.mem m' := by
  cases j with
  | free bytes =>
    simp only [pop] at h ⊢
    split at h <;> [rename_i hc; cases h]
    cases h
    exact ⟨_, by simp only [State.withMem_sp, State.withMem_wr, hc, and_self, ite_true]; rfl, hm.lose _ _ _⟩
  | pop r =>
    simp only [pop] at h ⊢
    split at h <;> [rename_i hc; cases h]
    cases h
    have hread : s₂.mem.read s₂.sp 8 = m₂.read s₂.sp 8 := by
      refine read_unreached hA hm ⟨⟨s₁.sp, 16⟩, ?_, ?_⟩
      · rw [hc.2.1]
        exact List.mem_append_right _ (List.mem_of_mem_head? hc.2.2)
      · rw [hc.1]; simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_using []
    rw [hc.1] at hread
    refine ⟨_, ?_, hm.lose _ _ _⟩
    simp only [State.withMem_sp, State.withMem_wr, hc, and_self, ite_true, State.withMem_mem, ← hread]
    rfl
  | _ => simp only [pop, reduceCtorEq] at h

theorem execBlock_unreached {D : Nat} {is : List Instr} {s s' : State} {t : List Leak}
    (h : VG.execBlock isa is s = some (s', t)) (hA : Unreached X D s) {m : Mem} (hm : AgreeOff X s.mem m) :
    ∃ m', VG.execBlock isa is (s.withMem m) = some (s'.withMem m', t) ∧ AgreeOff X s'.mem m' := by
  induction is generalizing s t m with
  | nil =>
    simp only [VG.execBlock, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨m, rfl, hm⟩
  | cons i is ih =>
    simp only [VG.execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h, he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      obtain ⟨m₁, e₁, a₁⟩ := exec_unreached hA hm he
      have r := exec_regions he
      have hA₁ := hA.withRegions r.1 r.2.1 (exec_sp he)
      obtain ⟨m₂, e₂, a₂⟩ := ih h hA₁ a₁
      refine ⟨m₂, ?_, a₂⟩
      simp only [VG.execBlock, isa, e₁, e₂, Option.map_some, addrs_withMem]

theorem call_withMem {s s₁ : State} (h : isa.call s = some s₁) (m : Mem) :
    isa.call (s.withMem m) = some (s₁.withMem m) ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr ∧ s₁.sp = s.sp ∧ s₁.mem = s.mem := by
  simp only [isa, call, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ret_withMem {s₁ s₂ s' : State} (h : isa.ret s₁ s₂ = some s') (m₁ m₂ : Mem) :
    isa.ret (s₁.withMem m₁) (s₂.withMem m₂) = some (s'.withMem m₂) ∧ s' = s₂ := by
  simp only [isa, ret] at h
  obtain ⟨hx, h'⟩ := Option.ite_none_right_eq_some.mp h
  cases h'
  exact ⟨Option.ite_none_right_eq_some.mpr ⟨hx, rfl⟩, rfl⟩

theorem icall_withMem (i : Instr) (s : State) (m : Mem) : isa.icall i (s.withMem m) = isa.icall i s := by
  cases i <;> rfl

/-- Code run with other bytes in `X`, which no region holds and its frames
do not reach (`Unreached`), runs the same, leaving those bytes as they were. -/
theorem Exec.unreached {c : Prog isa} {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    ∀ {D : Nat}, 16 * c.aarch64Depth ≤ D → Unreached X D s → ∀ {m : Mem}, AgreeOff X s.mem m →
      ∃ m', Exec isa c (s.withMem m) t (s'.withMem m') ∧ AgreeOff X s'.mem m' := by
  induction h with
  | block hb =>
    intro D _ hA m hm
    obtain ⟨m', e, a⟩ := execBlock_unreached hb hA hm
    exact ⟨m', .block e, a⟩
  | seq h₁ _ ih₁ ih₂ =>
    intro D hd hA m hm
    simp only [Code.aarch64Depth, ← Nat.mul_max_mul_left, Nat.max_le] at hd
    obtain ⟨m₁, e₁, a₁⟩ := ih₁ hd.1 hA hm
    have r := Exec.rdwr h₁
    obtain ⟨m₂, e₂, a₂⟩ := ih₂ hd.2 (hA.withRegions r.1 r.2.1 r.2.2) a₁
    exact ⟨m₂, .seq e₁ e₂, a₂⟩
  | iteT hc _ ih =>
    intro D hd hA m hm
    simp only [Code.aarch64Depth, ← Nat.mul_max_mul_left, Nat.max_le] at hd
    obtain ⟨m', e, a⟩ := ih hd.1 hA hm
    exact ⟨m', .iteT ((eval_withMem _ _ _).trans hc) e, a⟩
  | iteF hc _ ih =>
    intro D hd hA m hm
    simp only [Code.aarch64Depth, ← Nat.mul_max_mul_left, Nat.max_le] at hd
    obtain ⟨m', e, a⟩ := ih hd.2 hA hm
    exact ⟨m', .iteF ((eval_withMem _ _ _).trans hc) e, a⟩
  | loopExit _ hc ih =>
    intro D hd hA m hm
    obtain ⟨m', e, a⟩ := ih hd hA hm
    exact ⟨m', .loopExit e ((eval_withMem _ _ _).trans hc), a⟩
  | loopNext h₁ hc _ ih₁ ih₂ =>
    intro D hd hA m hm
    obtain ⟨m₁, e₁, a₁⟩ := ih₁ hd hA hm
    have r := Exec.rdwr h₁
    obtain ⟨m₂, e₂, a₂⟩ := ih₂ hd (hA.withRegions r.1 r.2.1 r.2.2) a₁
    exact ⟨m₂, .loopNext e₁ ((eval_withMem _ _ _).trans hc) e₂, a₂⟩
  | @call name _ _ _ _ _ _ hc hb hr ih =>
    intro D hd hA m hm
    obtain ⟨ec, r1, r2, r3, r4⟩ := call_withMem hc m
    obtain ⟨m', e, a⟩ := ih hd (hA.withRegions r1 r2 r3) (r4 ▸ hm)
    obtain ⟨er, rfl⟩ := ret_withMem hr m m'
    have ex := Exec.call (M := isa) (name := name) ec e er
    exact ⟨m', ex, a⟩
  | frame hp hb hq ih =>
    intro D hd hA m hm
    simp only [Code.aarch64Depth, Nat.mul_add] at hd
    obtain ⟨m₁, e₁, a₁, hA₁⟩ := push_unreached hA (by omega_using [hd]) hm hp
    obtain ⟨m₂, e₂, a₂⟩ := ih (by omega_using [hd]) hA₁ a₁
    have r := Exec.rdwr hb
    obtain ⟨m', e', a'⟩ := pop_unreached (m₁ := m₁) (hA₁.withRegions r.1 r.2.1 r.2.2) a₂ hq
    refine ⟨m', ?_, a'⟩
    have ex := Exec.frame (M := isa) (i := _) (j := _) e₁ e₂ e'
    simpa only [isa, addrs_withMem] using ex
  | @icall i _ _ next s _ _ _ _ hi hc hb hr ih =>
    intro D hd hA m hm
    simp only [Code.aarch64Depth, ← Nat.mul_max_mul_left, Nat.max_le] at hd
    obtain ⟨ec, r1, r2, r3, r4⟩ := call_withMem hc m
    obtain ⟨m', e, a⟩ := ih hd.1 (hA.withRegions r1 r2 r3) (r4 ▸ hm)
    obtain ⟨er, rfl⟩ := ret_withMem hr m m'
    have ex := Exec.icall (M := isa) (next := next) ((icall_withMem _ _ m).trans hi) ec e er
    have e₁ : isa.addrs i (s.withMem m) = isa.addrs i s := addrs_withMem _ _ _
    rw [e₁] at ex
    exact ⟨m', ex, a⟩
  | icallNext hi hn _ ih =>
    intro D hd hA m hm
    obtain ⟨m', e, a⟩ := ih (Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.le_max_right _ _)) hd) hA hm
    exact ⟨m', .icallNext ((icall_withMem _ _ m).trans hi) hn e, a⟩


/-- `m₂` with the bytes of `X` taken from `m₁`. -/
noncomputable def mergeOn (X : Addr → Prop) (m₁ m₂ : Mem) : Mem :=
  open Classical in fun x => if X x then m₁ x else m₂ x

theorem agreeOff_mergeOn (X : Addr → Prop) (m₁ m₂ : Mem) : AgreeOff X m₂ (mergeOn X m₁ m₂) := fun x hx => by
  simp only [mergeOn, hx, ite_false]

/-- A function without secret residue, run from two states that may also
differ in bytes of `X`, which no region of the second holds and its frames
do not reach: the second run, with the bytes of `X` the first's, is a run
the contract covers (`h₂`, `hp`, `ho`), so the two leave states that agree
outside the buffers but, in the second, the bytes of `X`. -/
theorem NoResidue.unreached {X : Addr → Prop} {c : Prog isa} {k : Contract isa} {rb D : Nat}
    (hr : NoResidue c k rb) (hd : 16 * c.aarch64Depth ≤ D)
    {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak}
    (h₁ : k.pre s₁) (h₂ : k.pre (s₂.withMem (mergeOn X s₁.mem s₂.mem)))
    (hp : k.pub s₁ (s₂.withMem (mergeOn X s₁.mem s₂.mem)))
    (ho : Outside 0 s₁ (s₂.withMem (mergeOn X s₁.mem s₂.mem))) (hu : s₁.unknowns = s₂.unknowns)
    (hA : Unreached X D s₂) (e₁ : Exec isa c s₁ t₁ s₁') (e₂ : Exec isa c s₂ t₂ s₂') :
    ∃ m', AgreeOff X s₂'.mem m' ∧ Outside rb s₁' (s₂'.withMem m') := by
  obtain ⟨m', e, a⟩ := Exec.unreached e₂ hd hA (agreeOff_mergeOn X s₁.mem s₂.mem)
  exact ⟨m', a, hr _ _ _ _ _ _ h₁ h₂ hp ho hu e₁ e⟩

end

end VG.AArch64
