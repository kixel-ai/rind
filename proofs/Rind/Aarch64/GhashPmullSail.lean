module
import all ArmPilot.Scope
public import Rind.Aarch64.RindRoutines
public import Rind.Aarch64.GhashPmullAsm

/-! # The PMULL GHASH from the linked entry through RET -/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64 rind.aarch64.ghashPmull rind.aarch64.taint

variable {im : Image} {p : Addr}

/-- Some key and blocks meet the kernel's precondition. -/
def GhashPmullPre (s : State) : Prop := ∃ H xs, Pre s H xs

private theorem init_preservesX30 : PreservesX30 GhashPmull.init InitPre := by
  intro s t u pre run
  obtain ⟨_, _, correct, post⟩ := init_correct s pre
  rw [(run.det correct).2]
  exact post.2.gpr .x30 (by decide)

private theorem ghash_preservesX30 : PreservesX30 GhashPmull.prog GhashPmullPre := by
  intro s t u ⟨H, xs, pre⟩ run
  obtain ⟨_, _, correct, post⟩ := gcm_ghash_pmull_correct s H xs pre
  rw [(run.det correct).2]
  exact post.2.gpr .x30 (by decide)

/-- Key setup, for any key. -/
theorem ghashPmullInit (h : LoadedCode im GhashPmull.init p) :
    ReturnedConstant im GhashPmull.init p InitPre (Agree [] ⟨3, false⟩) :=
  (proven_loaded (x := proven[31]) (Pre := InitPre) (List.getElem_mem _) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h init_preservesX30).constant
    fun s₁ s₂ t₁ t₂ s₁' s₂' _ _ pub e e' =>
      init_constant_time s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial pub e e'

/-- GHASH, for any key, hash and blocks. -/
theorem ghashPmull (h : LoadedCode im GhashPmull.prog p) :
    ReturnedConstant im GhashPmull.prog p GhashPmullPre (Agree [] ⟨0xf, false⟩) :=
  (proven_loaded (x := proven[32]) (Pre := GhashPmullPre) (List.getElem_mem _) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h ghash_preservesX30).constant
    fun s₁ s₂ t₁ t₂ s₁' s₂' _ _ pub e e' =>
      constant_time s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial pub e e'

/-- Two setups with the same pointers each return their own key's table,
fetching the same instructions and touching the same addresses. -/
theorem ghashPmullInitSail {a b : Machine} {s u : State} (h : LoadedCode im GhashPmull.init a.pc)
    (pc : b.pc = a.pc) (pre : InitPre s) (other : InitPre u) (pub : Agree [] ⟨3, false⟩ s u)
    (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired im.Runs a b (InitPost s) (InitPost u) := by
  obtain ⟨_, v, run, post⟩ := init_correct s pre
  obtain ⟨_, w, run', post'⟩ := init_correct u other
  obtain ⟨pcs, data, x, y, path, path', rv, rw, lr, lr', log, log'⟩ :=
    ghashPmullInit (im := im.direct) ⟨h.plain, h.address⟩ pre other pub run run' rel rel' sym sym' rfl pc
  exact ⟨pcs, data, x, y, v, w, path.run, path'.run, rv, rw, post, post', lr, lr', log, log'⟩

/-- Two calls with the same pointers and block count each return their own
key's GHASH, fetching the same instructions and touching the same addresses,
including for no blocks. -/
theorem ghashPmullSail {H H' : BitVec 128} {xs xs' : List (BitVec 128)} {a b : Machine} {s u : State}
    (h : LoadedCode im GhashPmull.prog a.pc) (pc : b.pc = a.pc) (pre : Pre s H xs) (other : Pre u H' xs')
    (pub : Agree [] ⟨0xf, false⟩ s u) (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired im.Runs a b (Post s · H xs) (Post u · H' xs') := by
  obtain ⟨_, v, run, post⟩ := gcm_ghash_pmull_correct s H xs pre
  obtain ⟨_, w, run', post'⟩ := gcm_ghash_pmull_correct u H' xs' other
  obtain ⟨pcs, data, x, y, path, path', rv, rw, lr, lr', log, log'⟩ :=
    ghashPmull (im := im.direct) ⟨h.plain, h.address⟩ ⟨H, xs, pre⟩ ⟨H', xs', other⟩ pub run run' rel rel'
      sym sym' rfl pc
  exact ⟨pcs, data, x, y, v, w, path.run, path'.run, rv, rw, post, post', lr, lr', log, log'⟩

end ArmPilot.Routine
