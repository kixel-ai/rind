module
public import Rind.X86_64.AffineLayout
public import RindIsa.X86_64.Affine
@[expose] public section

/-! A public address trace for aws-lc's mixed addition. Keep only pointers
that are still affine offsets from the entry registers or POLY. In particular
MOVQ can save the output pointer across the calls in the low half of XMM0.
Any use as an address after a data-dependent write fails the computation. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine
abbrev I := Rind.X86_64.isa

abbrev Ins := Rind.X86_64.Instr

/-- Both System V registers for the accumulator are public even when equal. -/
def Public (s t : S) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧
  s.vg.gpr .rdx = t.vg.gpr .rdx ∧ s.vg.gpr .rsp = t.vg.gpr .rsp ∧
  s.vg.syms polyName = t.vg.syms polyName

namespace Trace

inductive Loc where
  | reg (r : Reg)
  | low (x : XReg)
  | poly
  deriving DecidableEq

def val (g : VG.X86_64.State) : Loc → Addr
  | .reg r => g.gpr r
  | .low x => (g.xmm x).extractLsb' 0 64
  | .poly => g.syms polyName

/-- Operand registers that receive new pointers, or lose their old ones. -/
inductive Change where
  | keep
  | kill (l : Loc)
  | pair (hi lo : Reg)
  | copy (dst src : Loc) (disp : Addr)

def Fits (g t : VG.X86_64.State) : Change → Prop
  | .keep => ∀ l, val t l = val g l
  | .kill d => ∀ l, l ≠ d → val t l = val g l
  | .pair h l => ∀ k, k ≠ .reg h → k ≠ .reg l → val t k = val g k
  | .copy d a v => val t d = val g a + v ∧ ∀ l, l ≠ d → val t l = val g l

abbrev Access := Rind.X86_64.Mem
abbrev Effect := Change × List Access

def read : Src → List Access
  | .mem m => [.op m]
  | _ => []

def vgEffect : VG.X86_64.Instr → Option Effect
  | .mov d (.reg r) => some (.copy (.reg d) (.reg r) 0, [])
  | .mov d src | .alu _ d src | .alu32 _ d src | .adcx d src | .adox d src | .cmov _ d src =>
    some (.kill (.reg d), read src)
  | .shift _ d _ | .shiftx _ d _ _ => some (.kill (.reg d), [])
  | .store m _ | .movdquStore m _ => some (.keep, [.op m])
  | .mul _ => some (.pair .rdx .rax, [])
  | .mulx h l src => some (.pair h l, read src)
  | .movdquLoad d m => some (.kill (.low d), [.op m])
  | .xop (.bin _ d _) | .xop (.pshufd d _ _) => some (.kill (.low d), [])
  | .xop (.movq d r) => some (.copy (.low d) (.reg r) 0, [])
  | .movqR d r => some (.copy (.reg d) (.low r) 0, [])
  | _ => none

def lea (d : Reg) (m : MemOp) : Option Effect :=
  if m.index = none then some (.copy (.reg d) (.reg m.base) (BitVec.ofInt 64 m.disp), []) else none

def push : Effect :=
  (.copy (.reg .rsp) (.reg .rsp) (-8), [.op { base := .rsp, disp := -8 }])

def pop : Effect :=
  (.copy (.reg .rsp) (.reg .rsp) 8, [.op { base := .rsp }])

def effect : Ins → Option Effect
  | .vg i => vgEffect i
  | .lea d m => lea d m
  | .leaRsp m => lea .rsp m
  | .push _ => some push
  | .aluRsp .sub v => some (.copy (.reg .rsp) (.reg .rsp) (-(v.signExtend 64)), [])
  | .movSym d m => some (.kill (.reg d), [.sym m])
  | .mulMem m => some (.pair .rdx .rax, [.op m])
  | .bt .. => some (.keep, [])
  | .movdqaStore m _ => some (.keep, [.op m])
  | .movdqaLoad d m => some (.kill (.low d), [.op m])
  | .xload _ d m => some (.kill (.low d), [m])
  | _ => none

private theorem read_eq (g : VG.X86_64.State) (r : Src) :
    srcAddrs g r = (read r).map (Rind.X86_64.Mem.ea g) := by cases r <;> rfl

private theorem kills (g : VG.X86_64.State) (r : Reg) (v : Addr) :
    Fits g (g.setReg r v) (.kill (.reg r)) := by
  intro l h
  cases l <;> simp_all [val, VG.X86_64.State.setReg]

private theorem xkills (g : VG.X86_64.State) (r : XReg) (v : BitVec 128) :
    Fits g (g.setXmm r v) (.kill (.low r)) := by
  intro l h
  cases l <;> simp_all [val, VG.X86_64.State.setXmm]

private theorem pair (g : VG.X86_64.State) (h l : Reg) (v w : Addr) :
    Fits g ((g.setReg l v).setReg h w) (.pair h l) := by
  intro k h1 h2
  cases k <;> simp_all [val, VG.X86_64.State.setReg]

set_option maxHeartbeats 3000000 in
private theorem vg_sound {i : VG.X86_64.Instr} {e : Effect} {g t : VG.X86_64.State}
    (he : vgEffect i = some e) (h : VG.X86_64.exec i g = some t) :
    VG.X86_64.addrs i g = e.2.map (Rind.X86_64.Mem.ea g) ∧ Fits g t e.1 := by
  cases i <;> try solve | cases he
  case' xop op => cases op
  case' mov _ src | mulx _ _ src | adcx _ src | adox _ src | cmov _ _ src => cases src
  case' alu op _ _ | alu32 op _ _ | shift op _ _ => cases op
  all_goals simp only [vgEffect, reduceCtorEq, Option.some.injEq] at he
  all_goals subst e
  all_goals
    refine ⟨by first | rfl | exact read_eq _ _, ?_⟩
    simp only [VG.X86_64.exec, execAlu, execAlu32, execCmov, execAdcx, execAdox, execMulx,
      execShift, execShiftx, VG.X86_64.State.store64, VG.X86_64.State.store128,
      Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at h
    repeat' first | obtain ⟨_, _, h⟩ := h | split at h
    all_goals try cases h
  all_goals try simp only [execMul, XOp.exec, VG.X86_64.State.setReg32]
  all_goals first
    | exact kills _ _ _
    | exact xkills _ _ _
    | exact pair _ _ _ _ _
    | exact fun _ => rfl
    | exact fun _ _ => rfl
    | split <;> first | exact kills _ _ _ | exact fun _ _ => rfl
    | (intro l hn; cases l <;> simp_all [val, arithFlags, VG.X86_64.State.setFlags, VG.X86_64.State.setReg])
    | exact ⟨by simp_all [val, VG.X86_64.State.setReg, readSrc], kills _ _ _⟩
    | exact ⟨by
        simp [val, VG.X86_64.State.setXmm]
        exact BitVec.extractLsb'_append_eq_right (a := 0#64), xkills _ _ _⟩

private theorem stack {s t : S} {v : Addr} (h : Rind.X86_64.moveSp s v = some t) :
    t.vg.gpr .rsp = v ∧ ∀ l, l ≠ .reg .rsp → val t.vg l = val s.vg l := by
  simp only [Rind.X86_64.moveSp, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h
    exact ⟨by simp [VG.X86_64.State.setReg], by
      intro l hl; cases l <;> simp_all [val, VG.X86_64.State.setReg]⟩
  · split at h <;> cases h
    exact ⟨by simp [VG.X86_64.State.setReg], by
      intro l hl; cases l <;> simp_all [val, VG.X86_64.State.setReg]⟩

private theorem pushed {s u t : S} {g : VG.X86_64.State} {v : Addr}
    (h : Rind.X86_64.moveSp s (s.vg.gpr .rsp - 8) = some u)
    (hw : u.vg.store64 (u.vg.gpr .rsp) v = some g) (hs : ∀ l, val t.vg l = val g l) :
    Fits s.vg t.vg push.1 := by
  obtain ⟨h1, h2⟩ := stack h
  simp only [VG.X86_64.State.store64] at hw
  split at hw <;> cases hw
  constructor
  · rw [hs]; exact h1.trans (BitVec.sub_eq_add_neg ..)
  · intro l hl
    rw [hs]
    cases l <;> exact h2 _ hl

private theorem call_sound {s t : S} (h : Rind.X86_64.call s = some t) :
    Fits s.vg t.vg push.1 := by
  simp only [Rind.X86_64.call, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨u, h, g, hw, rfl⟩ := h
  exact pushed h hw (by intro l; cases l <;> rfl)

private theorem ret_sound {s u t : S} (h : Rind.X86_64.ret s u = some t) :
    Fits u.vg t.vg pop.1 := by
  unfold Rind.X86_64.ret at h
  split at h
  · exact stack h
  · cases h

private theorem sound {i : Ins} {e : Effect} {s t : S}
    (he : effect i = some e) (h : Rind.X86_64.exec i s = some t) :
    Rind.X86_64.addrs i s = e.2.map (Rind.X86_64.Mem.ea s.vg) ∧ Fits s.vg t.vg e.1 := by
  cases i <;> try solve | cases he
  case vg i =>
    simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at h
    obtain ⟨_, hex, rfl⟩ := h
    exact vg_sound he hex
  case push =>
    cases he
    simp only [Rind.X86_64.exec] at h
    split at h
    · cases h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, h, g, hw, rfl⟩ := h
    exact ⟨by simp [Rind.X86_64.addrs, push, Rind.X86_64.Mem.ea, VG.X86_64.State.ea,
      BitVec.sub_eq_add_neg], pushed h hw (fun _ => rfl)⟩
  case lea d m =>
    simp only [effect, lea] at he
    split at he <;> try contradiction
    rename_i hi
    cases he
    simp only [Rind.X86_64.exec] at h
    split at h <;> cases h
    exact ⟨rfl, by simp [val, VG.X86_64.State.setReg, VG.X86_64.State.ea, hi], kills _ _ _⟩
  case leaRsp m =>
    simp only [effect, lea] at he
    split at he <;> try contradiction
    rename_i hi
    cases he
    obtain ⟨h1, h2⟩ := stack (v := s.vg.ea m) h
    exact ⟨rfl, by simpa [val, VG.X86_64.State.ea, hi] using h1, h2⟩
  case movdqaStore =>
    cases he
    simp only [Rind.X86_64.exec] at h
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff, VG.X86_64.State.store128] at h
    obtain ⟨_, hw, rfl⟩ := h
    split at hw <;> cases hw
    exact ⟨rfl, by intro l; cases l <;> rfl⟩
  case aluRsp op v =>
    cases op <;> cases he
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu, readSrc, Option.bind_some,
      or_true, true_or, ↓reduceIte] at h
    obtain ⟨h1, h2⟩ := stack h
    refine ⟨rfl, ?_, ?_⟩
    · simpa [val, VG.X86_64.State.setReg, BitVec.sub_eq_add_neg] using h1
    · intro l hl; cases l <;> exact h2 _ hl
  all_goals
    cases he
    refine ⟨rfl, ?_⟩
    simp only [Rind.X86_64.exec] at h
    try split at h
    all_goals simp only [Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
    all_goals repeat' first | obtain ⟨_, _, h⟩ := h | split at h | cases h
  all_goals first
    | exact kills _ _ _
    | exact xkills _ _ _
    | exact fun _ => rfl
    | (intro l h1 h2; cases l <;> simp_all [val, execMul, VG.X86_64.State.setReg, VG.X86_64.State.setFlags])

/-- Every address is an offset from one of these five public observations. -/
inductive Base | out | jac | aff | stack | table

abbrev Pointer := Base × Addr
abbrev Env := Loc → Option Pointer

def entry : Env
  | .reg .rdi => some (.out, 0)
  | .reg .rsi => some (.jac, 0)
  | .reg .rdx => some (.aff, 0)
  | .reg .rsp => some (.stack, 0)
  | .poly => some (.table, 0)
  | _ => none

def bases (s : S) : Base → Addr
  | .out => s.vg.gpr .rdi
  | .jac => s.vg.gpr .rsi
  | .aff => s.vg.gpr .rdx
  | .stack => s.vg.gpr .rsp
  | .table => s.vg.syms polyName

def eval (b : Base → Addr) (p : Pointer) := b p.1 + p.2

def Holds (b : Base → Addr) (g : VG.X86_64.State) (a : Env) : Prop :=
  ∀ l p, a l = some p → val g l = eval b p

private theorem initial (s : S) : Holds (bases s) s.vg entry := by
  intro l p h
  cases l
  case reg r => cases r <;> cases h <;> simp [val, eval, bases]
  case low => cases h
  case poly => cases h; simp [val, eval, bases]

def offset (p : Pointer) (v : Addr) : Pointer := (p.1, p.2 + v)

def update (a : Env) : Change → Env
  | .keep => a
  | .kill d => fun l => if l = d then none else a l
  | .pair h k => fun l => if l = .reg h ∨ l = .reg k then none else a l
  | .copy d src v => fun l => if l = d then (a src).map (offset · v) else a l

private theorem updated {b : Base → Addr} {g t : VG.X86_64.State} {a : Env} {c : Change}
    (ha : Holds b g a) (hc : Fits g t c) : Holds b t (update a c) := by
  intro l p h
  cases c with
  | keep => exact (hc l).trans (ha _ _ h)
  | kill d =>
    simp only [update] at h
    split at h
    · cases h
    · exact (hc l ‹_›).trans (ha _ _ h)
  | pair u v =>
    simp only [update] at h
    split at h
    · cases h
    · rename_i hn
      exact (hc l (fun h => hn (.inl h)) (fun h => hn (.inr h))).trans (ha _ _ h)
  | copy d src v =>
    obtain ⟨hd, hk⟩ := hc
    simp only [update] at h
    split at h
    · subst l
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [hd, ha _ _ hq]
      exact BitVec.add_assoc ..
    · exact (hk l ‹_›).trans (ha _ _ h)

def resolve (a : Env) : Access → Option Pointer
  | .op m => if m.index = none then (a (.reg m.base)).map (offset · (BitVec.ofInt 64 m.disp)) else none
  | .sym m => if m.name = polyName then (a .poly).map (offset · (BitVec.ofInt 64 m.disp)) else none

private theorem resolved {b : Base → Addr} {g : VG.X86_64.State} {a : Env} {m : Access} {p : Pointer}
    (ha : Holds b g a) (h : resolve a m = some p) : m.ea g = eval b p := by
  cases m <;> simp only [resolve] at h <;> split at h <;> try contradiction
  · rename_i hi
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Rind.X86_64.Mem.ea, VG.X86_64.State.ea, hi]
    exact (congrArg (· + _) (ha _ _ hq)).trans (BitVec.add_assoc ..)
  · rename_i hi
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Rind.X86_64.Mem.ea, hi]
    exact (congrArg (· + _) (ha _ _ hq)).trans (BitVec.add_assoc ..)

/-- Compute the address trace in execution order, rejecting any unknown base. -/
abbrev Run := Env → Option (Env × List Pointer)

def step (e : Effect) : Run := fun a => do
  let reads ← e.2.mapM (resolve a)
  return (update a e.1, reads)

def thenRun (f g : Run) : Run := fun a => do
  let (a', t) ← f a
  let (a'', u) ← g a'
  return (a'', t ++ u)

def block : List Ins → Run
  | [] => fun a => some (a, [])
  | i :: is => thenRun (fun a => (effect i).bind fun e => step e a) (block is)

def run : Prog I → Run
  | .block is => block is
  | .seq x y => thenRun (run x) (run y)
  | .call _ body => thenRun (thenRun (step push) (run body)) (step pop)
  | _ => fun _ => none

def Sound (f : Run) (s t : S) (xs : List Leak) : Prop :=
  ∀ {b a a' ps}, Holds b s.vg a → f a = some (a', ps) →
    Holds b t.vg a' ∧ xs = ps.map (fun p => Leak.addr (eval b p))

private theorem step_sound {s t : S} {e : Effect} {xs : List Addr}
    (hx : xs = e.2.map (Rind.X86_64.Mem.ea s.vg)) (hf : Fits s.vg t.vg e.1) :
    Sound (step e) s t (xs.map .addr) := by
  intro b a a' ps ha hr
  simp only [step, bind, Option.bind, pure, Pure.pure] at hr
  cases hm : e.2.mapM (resolve a) with
  | none => rw [hm] at hr; cases hr
  | some qs =>
    rw [hm] at hr
    cases hr
    refine ⟨updated ha hf, ?_⟩
    rw [hx]
    generalize e.2 = ms at hm ⊢
    induction ms generalizing ps with
    | nil => cases hm; rfl
    | cons m ms ih =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
      obtain ⟨p, hp, rs, hs, rfl⟩ := hm
      simp only [List.map_cons, resolved ha hp, ih hs]

private theorem seq_sound {f g : Run} {s t u : S} {xs ys : List Leak}
    (hf : Sound f s t xs) (hg : Sound g t u ys) : Sound (thenRun f g) s u (xs ++ ys) := by
  intro b a a' ps ha hr
  simp only [thenRun, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
  obtain ⟨⟨a₁, p⟩, e₁, ⟨a₂, q⟩, e₂, h⟩ := hr
  cases h
  obtain ⟨h₁, rfl⟩ := hf ha e₁
  obtain ⟨h₂, rfl⟩ := hg h₁ e₂
  exact ⟨h₂, (List.map_append ..).symm⟩

private theorem block_sound {is : List Ins} {s t : S} {xs : List Leak}
    (h : execBlock I is s = some (t, xs)) : Sound (block is) s t xs := by
  induction is generalizing s xs with
  | nil =>
    cases h
    intro b a a' ps ha hr
    cases hr
    exact ⟨ha, rfl⟩
  | cons i is ih =>
    rw [execBlock] at h
    cases hi : I.exec i s with
    | none => rw [hi] at h; cases h
    | some u =>
      rw [hi] at h
      obtain ⟨⟨v, ys⟩, hrest, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      refine seq_sound ?_ (ih hrest)
      cases he : effect i with
      | none =>
        intro b a a' ps ha hr
        cases hr
      | some e =>
        obtain ⟨hm, hf⟩ := sound he hi
        exact step_sound (s := s) (t := u) hm hf

private theorem run_sound {c : Prog I} {s t : S} {xs : List Leak} (h : Exec I c s xs t) :
    Sound (run c) s t xs := by
  induction h with
  | block h => exact block_sound h
  | seq _ _ h₁ h₂ => exact seq_sound h₁ h₂
  | call h _ hr ih =>
    refine seq_sound (seq_sound (step_sound ?_ (call_sound h)) ih) (step_sound ?_ (ret_sound hr))
    · simp [push, Rind.X86_64.Mem.ea, VG.X86_64.State.ea, BitVec.sub_eq_add_neg]
    · simp [pop, Rind.X86_64.Mem.ea, VG.X86_64.State.ea]
  | _ => intro b a a' ps ha hr; cases hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked (adx : Bool) : (run (prog adx) entry).isSome = true := by
  cases adx <;> decide +kernel

/-- The actual sequence of addresses as offsets from the five public inputs. -/
def addresses (adx : Bool) : List Pointer :=
  ((run (prog adx) entry).get (checked adx)).2

theorem trace {adx : Bool} {s t : S} {xs : List Leak} (h : Exec I (prog adx) s xs t) :
    xs = (addresses adx).map (fun p => Leak.addr (eval (bases s) p)) :=
  (run_sound h (initial s) (Option.some_get (checked adx)).symm).2

end Trace

/-- All terminating executions agree on the trace, for arbitrary input bytes. -/
theorem constant_time (adx : Bool) (Pre : S → Prop) : ConstantTime I Pre Public (prog adx) := by
  intro s t _ _ _ _ _ _ hp hs ht
  have hb : Trace.bases s = Trace.bases t := by
    obtain ⟨ho, hj, ha, hr, hp⟩ := hp
    funext b
    cases b <;> assumption
  rw [Trace.trace hs, Trace.trace ht, hb]

end rind.x86_64.affine

/-- info: 'rind.x86_64.affine.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.affine.constant_time
