module
public import Rind.Aarch64.VpaesCore
public import Rind.Aarch64.VpaesCt
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

/-! AAPCS64 permits a veneer to change x16, x17 and NZCV, and BL
overwrites x30. Keep these changes explicit between the two calls. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def jump (s : S) : S := { s with vg := (VG.AArch64.call s.vg).getD s.vg }

theorem called {s u : S} {t : List Leak} {p : Prog I} (callee : String)
    (e : Exec I p (jump s) t u) (lr : u.vg.gpr .x30 = (jump s).vg.gpr .x30) :
    Exec I (.call callee p) s t u := by
  have r : I.ret (jump s) u = some u := by simp [I, Rind.AArch64.isa, VG.AArch64.ret, lr]
  have g : I.call s = some (jump s) := rfl
  simpa [I, Rind.AArch64.isa] using Exec.call («name» := callee) g e r

def callRegs : List Reg := [.x8,.x9,.x10,.x11,.x16,.x17,.x30]

structure CallFrame (s u : S) : Prop where
  gpr : ∀ r ∉ callRegs, u.vg.gpr r = s.vg.gpr r
  sp : u.vg.sp = s.vg.sp
  fp : u.x29 = s.x29
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  syms : u.vg.syms = s.vg.syms
  mem : u.vg.mem = s.vg.mem

variable {s u : S} {n : Nat} {keys : Nat → Quad32} {dec : Bool}

theorem callFrame {gs : List Reg} {vs : List VReg} (f : Frame (jump s) u vs gs)
    (hg : ∀ r ∈ gs, r ∈ callRegs) (hm : u.vg.mem = (jump s).vg.mem) : CallFrame s u := by
  refine ⟨?_, f.sp, f.x29, f.rd, f.wr, f.syms, hm⟩
  intro r hr
  rw [f.gpr r (fun h => hr (hg r h))]
  simp only [callRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [jump, VG.AArch64.call, hr]

theorem CallFrame.constants (f : CallFrame s u) (h : Constants s) : Constants u := by
  constructor <;> simp only [f.rd, f.wr, f.syms, f.mem]
  · exact h.readable
  · exact h.row

theorem CallFrame.schedule (f : CallFrame s u) (h : Schedule s n keys) : Schedule u n keys := by
  refine ⟨h.size, ?_, ?_, ?_⟩ <;> simp only [f.rd, f.wr, f.gpr .x2 (by decide), f.mem]
  · exact h.region
  · exact h.rounds
  · exact h.key

def preheatCode (dec : Bool) := if dec then decryptPreheat else encryptPreheat

def preheatTrace (dec : Bool) (a : Addr) :=
  let rows := if dec then [12,13,22,23,24,25,26,27,28,29,30,31,32,33] else [12,13,14,15,16,17,18,19,20,21]
  rows.map fun i => Leak.addr (a + BitVec.ofNat 64 (16*i))

theorem preheat_run (dec : Bool) (callee : String) (h : Constants s) :
    ∃ u, Exec I (.call callee (.block (preheatCode dec))) s (preheatTrace dec (s.vg.syms consts)) u ∧
      CallFrame s u ∧
      Preheated dec u ∧ ∀ r : VReg, r.index < 17 → u.vg.v r = s.vg.v r := by
  have h' : Constants (jump s) := ⟨h.readable, h.row⟩
  cases dec
  · obtain ⟨u, e, a, m, f⟩ := encryptPreheat_correct (jump s) h'
    refine ⟨u, called callee (.block e) (f.gpr .x30 (by decide)), callFrame f (by decide) m, a, ?_⟩
    intro r hr
    exact f.v r (by cases r <;> first | decide | contradiction)
  · obtain ⟨u, e, a, m, f⟩ := decryptPreheat_correct (jump s) h'
    refine ⟨u, called callee (.block e) (f.gpr .x30 (by decide)), callFrame f (by decide) m, a, ?_⟩
    intro r hr
    exact f.v r (by cases r <;> first | decide | contradiction)

theorem core_call (pair : Bool) (callee : String) (alg : Algorithm) (ks : List Quad32)
    (h : CorePre dec s (nr alg - 1) (expanded dec alg ks)) :
    ∃ t u, Exec I (.call callee (coreCode dec pair)) s t u ∧
      u.vg.v .v0 = aes dec alg ks (s.vg.v (input pair)) ∧
      (pair → u.vg.v .v1 = aes dec alg ks (s.vg.v .v15)) ∧ CallFrame s u ∧
      Preheated dec u ∧ ∀ r ∉ scratch pair, u.vg.v r = s.vg.v r := by
  have tabs : Preheated dec (jump s) := by
    have ht := h.tables
    cases dec <;> simp only [Preheated, Bool.false_eq_true, ↓reduceIte] at ht ⊢
    all_goals cases ht; constructor <;> assumption
  have p : CorePre dec (jump s) (nr alg - 1) (expanded dec alg ks) :=
    ⟨⟨h.constants.readable, h.constants.row⟩, h.aligned, tabs,
     ⟨h.schedule.size, h.schedule.region, h.schedule.rounds, h.schedule.key⟩⟩
  obtain ⟨_, v, e, out, hi, f⟩ := cores_correct dec pair alg ks p
  exact ⟨_, v, called callee e (f.frame.gpr .x30 (by decide)), out, hi,
    callFrame f.frame (by decide) f.mem, f.tables tabs, f.frame.v⟩

def direction (dec : Bool) := if dec then "decrypt" else "encrypt"
def baseName (dec : Bool) := "rind_low::low::aarch64::vpaes_armv8::vpaes_" ++ direction dec

theorem two_calls (dec : Bool) (alg : Algorithm) (ks : List Quad32) (ht : Constants s)
    (ha : (s.vg.syms consts).toNat % 128 = 0)
    (hk : Schedule s (nr alg - 1) (expanded dec alg ks)) :
    ∃ t u, Exec I (.seq (.call (baseName dec ++ "_preheat") (.block (preheatCode dec)))
      (.call (baseName dec ++ "_core") (coreCode dec false))) s t u ∧
      u.vg.v .v0 = aes dec alg ks (s.vg.v .v7) ∧ CallFrame s u ∧
      ∀ r ∈ preservedV, u.vg.v r = s.vg.v r := by
  obtain ⟨a, ea, fa, tables, va⟩ := preheat_run dec (baseName dec ++ "_preheat") ht
  have pre : CorePre dec a (nr alg - 1) (expanded dec alg ks) :=
    ⟨fa.constants ht, by rw [fa.syms, ha], tables, fa.schedule hk⟩
  obtain ⟨_, b, eb, out, _, fb, _, vb⟩ := core_call false (baseName dec ++ "_core") alg ks pre
  refine ⟨_, b, .seq ea eb, out.trans (congrArg _ (va .v7 (by decide))), ⟨?_, fb.sp.trans fa.sp,
    fb.fp.trans fa.fp, fb.rd.trans fa.rd, fb.wr.trans fa.wr, fb.syms.trans fa.syms, fb.mem.trans fa.mem⟩, ?_⟩
  · exact fun r hr => (fb.gpr r hr).trans (fa.gpr r hr)
  · intro r hr
    exact (vb r (by cases r <;> first | decide | contradiction)).trans
      (va r (by cases r <;> first | decide | contradiction))

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.two_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.two_calls
