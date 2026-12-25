module
public import Rind.X86_64.Sha2ScalarPass
public import Rind.X86_64.Sha2Trace
@[expose] public section

/-! # Scalar SHA-2, from input loads to the feed-forward boundary -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

/-- A terminating inner loop, indexed by its public number of back edges. -/
inductive Passes (body : List Ins) : Nat → S → List Leak → S → Prop where
  | last {s u t} : execBlock I body s = some (u,t) → I.eval (.vg .ne) u = some false →
      Passes body 0 s (t ++ [.branch false]) u
  | more {n s a u t ts} : execBlock I body s = some (a,t) → I.eval (.vg .ne) a = some true →
      Passes body n a ts u → Passes body (n+1) s (t ++ .branch true :: ts) u

theorem Passes.exec {body : List Ins} {n s t u} (h : Passes body n s t u) :
    Exec I (.loop (.block body) (.vg .ne)) s t u := by
  induction h with
  | last he hc => exact .loopExit (.block he) hc
  | more he hc _ ih => exact .loopNext (.block he) hc ih

theorem Passes.trace {p : Path} {body : List Ins} {n s t u s' t' u'}
    (h : Passes body n s t u) (h' : Passes body n s' t' u')
    (ha : taint.Agree [p.name] pointers s s') (hp : Preserves p body pointers pointers) :
    t = t' ∧ taint.Agree [p.name] pointers u u' := by
  induction h generalizing s' t' u' with
  | last he _ =>
    cases h' with
    | last he' _ =>
      obtain ⟨rfl, hb⟩ := hp ha he he'
      exact ⟨rfl, hb⟩
  | more he _ _ ih =>
    cases h' with
    | more he' _ ht =>
      obtain ⟨rfl, hb⟩ := hp ha he he'
      obtain ⟨rfl, hc⟩ := ih ht hb
      exact ⟨rfl, hc⟩

namespace Scalar

variable {n : Nat} {a : Scalar n} {base : Addr} {M H : Block n} {s : S}

theorem sixteen (d : Data a base M s) {b : Nat} (hb : b ≤ a.count)
    (h : Inv a base M H b 0 s) (j : Nat) (hj : j ≤ 16) :
    ∃ u, Runs ((List.range j).flatMap (scalarRound a.path (decide (b = 0)))) s u ∧
      Inv a base M H b j u ∧ context u = context s ∧
      VG.Frame [region (s.vg.gpr .rsp) n] s.vg.mem u.vg.mem := by
  induction j with
  | zero => exact ⟨s, runs_nil.mpr rfl, h, rfl, VG.Frame.refl _ _⟩
  | succ j ih =>
    obtain ⟨v, ev, hv, cv, fv⟩ := ih (by omega)
    obtain ⟨u, eu, hu, cu, fu⟩ := round_run (d.keep cv fv) ⟨j, by omega⟩ hb hv
    rw [show v.vg.gpr .rsp = s.vg.gpr .rsp from congrArg Prod.fst cv] at fu
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ⟨u, ev.append eu, hu, cu.trans cv, fv.trans fu⟩

def beginBlock (a : Scalar n) : List Ins :=
  [mov a.path .rdi (.reg .rbx), .leaSym .rbp ⟨a.path.name, 0⟩, alu a.path .xor .rdi (.reg .rcx)]

theorem begin_run (a : Scalar n) (M : Block n) (s : S) :
    ∃ v, Runs a.beginBlock s v ∧
      Inv a (s.vg.syms a.path.name) M (working n s 0) 0 0 v ∧
      context v = context s ∧ v.vg.mem = s.vg.mem := by
  cases a <;> apply runs_of_eq
  all_goals
    first
    | rw [execBlock_acc]
      simp only [beginBlock, path, mov, alu, reduceCtorEq, ↓reduceIte, execAcc_cons, execAcc_nil,
        Rind.X86_64.exec, VG.X86_64.exec, readSrc, readSrc32, execAlu, execAlu32,
        Option.map_some, Option.bind_some]
      rfl
    | refine ⟨⟨rfl, ?_, ?_, fun _ h => (Nat.not_lt_zero _ h).elim⟩, rfl, rfl⟩
      · simp only [scratch, word, State.setReg32, gpr_setReg, gpr_arithFlags,
          show tmp 0 = .rdi from rfl, show r 0 1 = .rbx from rfl, show r 0 2 = .rcx from rfl,
          reduceCtorEq, ↓reduceIte, low_extend, BitVec.setWidth_eq]
      · rfl

theorem head_run (d : Data a (s.vg.syms a.path.name) M s) :
    ∃ u, Runs (scalarHead a.path) s u ∧
      Inv a (s.vg.syms a.path.name) M (working n s 0) 1 0 u ∧
      context u = context s ∧ VG.Frame [region (s.vg.gpr .rsp) n] s.vg.mem u.vg.mem := by
  obtain ⟨v, ev, hv, cv, mv⟩ := begin_run a M s
  obtain ⟨u, eu, hu, cu, fu⟩ := sixteen (d.keep cv (by rw [mv]; exact VG.Frame.refl _ _))
    (Nat.zero_le _) hv 16 le_rfl
  rw [mv, show v.vg.gpr .rsp = s.vg.gpr .rsp from congrArg Prod.fst cv] at fu
  have align : Runs [.jmpAlign 16] u u := runs_cons.mpr ⟨_, rfl, runs_nil.mpr rfl⟩
  exact ⟨u, (ev.append eu).append align, hu.advance, cu.trans cv, fu⟩

theorem more (a : Scalar n) (i : Nat) (hi : i < a.count) :
    ((a.k (32+16*i)).extractLsb' (n-8) 8 != 0) = decide (i+1 < a.count) := by
  cases a
  · exact more256 ⟨i, hi⟩
  · exact more512 ⟨i, hi⟩

theorem body_run (d : Data a base M s) {i : Nat} (hi : i < a.count)
    (h : Inv a base M H (i+1) 0 s) :
    ∃ u, Runs (scalarBody a.path) s u ∧ Inv a base M H (i+2) 0 u ∧
      context u = context s ∧ VG.Frame [region (s.vg.gpr .rsp) n] s.vg.mem u.vg.mem ∧
      I.eval (.vg .ne) u = some (decide (i+1 < a.count)) := by
  obtain ⟨v, ev, hv, cv, fv⟩ := sixteen d hi h 16 le_rfl
  have next := hv.advance
  have data := d.keep cv fv
  have bytes : a.path.bytes = n/8 := by cases a <;> rfl
  have addr : v.vg.ea (m .rbp (a.path.bytes-1)) = sentinel base n i := by
    simp only [State.ea, m, bytes, next.keyptr, BitVec.ofInt_natCast, Nat.add_zero]; rfl
  let byte := (a.k (32+16*i)).extractLsb' (n-8) 8
  let u : S := { v with vg := arithFlags v.vg byte false false }
  have test : Runs [.cmpByteZero (m .rbp (a.path.bytes-1))] v u := by
    rw [runs_cons]
    refine ⟨u, ?_, runs_nil.mpr rfl⟩
    simp only [Rind.X86_64.exec, addr, State.load8, data.test i hi, ↓reduceIte, Option.map_some,
      data.byte _ (VG.Frame.refl _ _) i hi]; rfl
  exact ⟨u, ev.append test, ⟨next.work, next.xor, next.keyptr, next.ring⟩,
    cv, fv, congrArg some (a.more i hi)⟩

theorem loop_run (rem : Nat) {i : Nat} (hi : i+rem+1 = a.count)
    (d : Data a base M s) (h : Inv a base M H (i+1) 0 s) :
    ∃ t u, Passes (scalarBody a.path) rem s t u ∧
      Inv a base M H (a.count+1) 0 u ∧ context u = context s ∧
      VG.Frame [region (s.vg.gpr .rsp) n] s.vg.mem u.vg.mem := by
  induction rem generalizing i s with
  | zero =>
    obtain ⟨u, ⟨_, he⟩, hu, cu, fu, z⟩ := body_run d (by omega) h
    rw [decide_eq_false (by omega)] at z
    rw [show i+2 = a.count+1 by omega] at hu
    exact ⟨_, u, .last he z, hu, cu, fu⟩
  | succ rem ih =>
    obtain ⟨v, ⟨_, he⟩, hv, cv, fv, z⟩ := body_run d (by omega) h
    rw [decide_eq_true (by omega)] at z
    obtain ⟨_, u, hu, inv, cu, fu⟩ := ih (i := i+1) (by omega) (d.keep cv fv) hv
    rw [show v.vg.gpr .rsp = s.vg.gpr .rsp from congrArg Prod.fst cv] at fu
    exact ⟨_, u, .more he z hu, inv, cu.trans cv, fv.trans fu⟩

def program (a : Scalar n) : Prog I :=
  .seq (.block (scalarHead a.path)) (.loop (.block (scalarBody a.path)) (.vg .ne))

theorem rounds_run (d : Data a (s.vg.syms a.path.name) M s) :
    ∃ t u, Exec I a.program s t u ∧
      entering n u 0 = a.work M (working n s 0) (16*(a.count+1)) ∧ context u = context s ∧
      VG.Frame [region (s.vg.gpr .rsp) n] s.vg.mem u.vg.mem := by
  obtain ⟨v, ⟨_, ev⟩, hv, cv, fv⟩ := head_run d
  obtain ⟨_, u, hu, inv, cu, fu⟩ := loop_run (a.count-1) (i := 0) (by cases a <;> decide)
    (d.keep cv fv) hv
  rw [show v.vg.gpr .rsp = s.vg.gpr .rsp from congrArg Prod.fst cv] at fu
  exact ⟨_, u, .seq (.block ev) hu.exec, inv.work, cu.trans cv, fv.trans fu⟩

theorem trace {s' u u' : S} {t t' : List Leak} {M' : Block n}
    (d : Data a (s.vg.syms a.path.name) M s) (d' : Data a (s'.vg.syms a.path.name) M' s')
    (ha : taint.Agree [a.path.name] input s s')
    (he : Exec I a.program s t u) (he' : Exec I a.program s' t' u') :
    t = t' ∧ taint.Agree [a.path.name] pointers u u' := by
  obtain ⟨v, ⟨_, ev⟩, hv, cv, fv⟩ := head_run d
  obtain ⟨v', ⟨_, ev'⟩, hv', cv', fv'⟩ := head_run d'
  have pos : 0 + (a.count-1) + 1 = a.count := by cases a <;> decide
  obtain ⟨_, _, e, _⟩ := loop_run _ pos (d.keep cv fv) hv
  obtain ⟨_, _, e', _⟩ := loop_run _ pos (d'.keep cv' fv') hv'
  obtain ⟨eh, hb⟩ := head_trace _ ha ev ev'
  obtain ⟨et, hc⟩ := e.trace e' hb (pass_trace _)
  obtain ⟨rfl, rfl⟩ := exec_det he (.seq (.block ev) e.exec)
  obtain ⟨rfl, rfl⟩ := exec_det he' (.seq (.block ev') e'.exec)
  exact ⟨by rw [eh, et], hc⟩

end Scalar
end rind.x86_64.sha2asm
