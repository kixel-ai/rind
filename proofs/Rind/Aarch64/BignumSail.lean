module
public import Rind.Aarch64.RindPlacement
public import Rind.Aarch64.RindSail
public import Rind.Aarch64.SailRun
public import Rind.Aarch64.BignumEqCt
public import Rind.Aarch64.BignumCmpLtCt
public import Rind.Aarch64.BignumMuxCt
public import Rind.Aarch64.BignumModAddCt
public import Rind.Aarch64.BignumModSubCt
public import Rind.Aarch64.BignumDemontCt
public import Rind.Aarch64.BignumMontmulCt
public import Rind.Aarch64.BignumModinvCt
import all ArmPilot.Scope

/-! The eight inline bignum blocks end before RET. Their taint proofs
compare successful executions. The Sail runs reach the byte immediately
after the printed block with the model's final registers and memory. -/

@[expose] public section
namespace ArmPilot.Routine.Bignum
open VG Rind.AArch64 rind.aarch64 rind.aarch64.taint

def Contract (c : Prog isa) (start : Taint) : Prop :=
  ∀ {im : Image} {s u : State} {a b : Machine} {s' u' t t'}, LoadedCode im (inlineObject c) a.pc →
    b.pc = a.pc → Agree [] start s u → Exec isa c s t s' → Exec isa c u t' u' →
    RindRelated s a → RindRelated u b → s.vg.syms = im.symbols → u.vg.syms = im.symbols →
    ∃ ws pcs data x y, Rind.AArch64.layout c 0 = some (ws, []) ∧
      im.Runs a pcs x ∧ im.Runs b pcs y ∧ RindRelated s' x ∧ RindRelated u' y ∧
      x.pc = wordPc a.pc ws.length ∧ y.pc = x.pc ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data

private theorem compose {c : Prog isa} {start : Taint}
    (ct : ConstantTime isa (fun _ => True) (Agree [] start) c)
    (ok : supportedCode c && callFree c)
    (place : ∀ {im p}, LoadedCode im (inlineObject c) p →
      ∃ ws, Rind.AArch64.layout c 0 = some (ws, []) ∧ Layout im c p (wordPc p ws.length)) :
    Contract c start := by
  intro im s u a b s' u' t t' loaded pc pub e f rel rel' sym sym'
  have direct : LoadedCode im.direct (inlineObject c) a.pc := ⟨loaded.plain, loaded.address⟩
  obtain ⟨ws, enc, lay⟩ := place direct
  simp only [Bool.and_eq_true] at ok
  obtain ⟨_, _, _, _, left, right, rx, ry, px, py, tx, ty⟩ :=
    (lay.lifted ok.1 ok.2).constant ct trivial trivial pub e f rel rel' sym sym' rfl pc
  exact ⟨ws, _, _, _, _, enc, left.run, right.run, rx, ry, px, py.trans px.symm, tx, ty⟩

def fits (c : Prog isa) : Bool :=
  match Rind.AArch64.layout c 0 with
  | some (ws, []) => decide (placeAt (inlineObject c) c 0 = some ws.length)
  | _ => false

private theorem standard {c : Prog isa} {start : Taint}
    (ct : ConstantTime isa (fun _ => True) (Agree [] start) c)
    (ok : supportedCode c && callFree c) (checked : fits c) : Contract c start := by
  apply compose ct ok
  intro im p h
  unfold fits at checked
  split at checked
  · next ws obj => exact ⟨ws, obj, h.place (of_decide_eq_true checked)⟩
  · contradiction

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem eq : Contract BignumEq.prog bignumEq.start := by
  apply compose bignumEq.constant_time (by decide +kernel)
  intro im p h
  refine ⟨_, rfl, ?_⟩
  change Layout im BignumEq.prog (wordPc p 0) (wordPc p 23)
  unfold BignumEq.prog
  refine .seq (h.place (j := 2) (by decide +kernel)) (.seq ?_ (h.place (i := 14) (by decide +kernel)))
  exact .branch (h.test _ 2 13 (by decide) (by decide +kernel))
    (.enterNe (h.test _ 13 9 (by decide) (by decide +kernel))
      (h.place (i := 9) (j := 13) (by decide +kernel)))
    (.exit (h.place (i := 3) (j := 8) (by decide +kernel))
      (h.edge 8 14 (by decide) (by decide +kernel)))

theorem cmpLt : Contract BignumCmpLt.prog bignumCmpLt.start :=
  standard bignumCmpLt.constant_time (by decide +kernel) (by decide +kernel)

theorem mux : Contract BignumMux.prog bignumMux.start :=
  standard bignumMux.constant_time (by decide +kernel) (by decide +kernel)

theorem modAdd : Contract BignumModAdd.prog bignumModAdd.start :=
  standard bignumModAdd.constant_time (by decide +kernel) (by decide +kernel)

theorem modSub : Contract BignumModSub.prog bignumModSub.start :=
  standard bignumModSub.constant_time (by decide +kernel) (by decide +kernel)

theorem demont : Contract BignumDemont.prog bignumDemont.start :=
  standard bignumDemont.constant_time (by decide +kernel) (by decide +kernel)

theorem montmul : Contract BignumMontmul.prog bignumMontmul.start :=
  standard bignumMontmul.constant_time (by decide +kernel) (by decide +kernel)

theorem modinv : Contract BignumModinv.prog bignumModinv.start :=
  standard bignumModinv.constant_time (by decide +kernel) (by decide +kernel)

end ArmPilot.Routine.Bignum
