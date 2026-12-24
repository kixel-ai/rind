module
public import Rind.Aarch64.ModelCall
public import Rind.Aarch64.Asm
public import Rind.Aarch64.SailCall
public import Rind.Aarch64.SailWitness
@[expose] public section

/-! A proof's own register frame gives the call's, and its Sail contract a
routine's constant time. -/

open VG VG.AArch64 ArmPilot ArmPilot.Routine rind.abi
open rind.aarch64.asm (S I)
namespace rind.aarch64.model

variable {α : Type} [Layout α] (d : CallDesc α)

variable {d} in
/-- The code may change every register its proof says it does. -/
theorem Frame.of {s u : S} {vs : List VReg} {gs : List Reg} (h : asm.Frame s u vs gs) (hg : ∀ r ∈ gs, r ∈ d.clobbers)
    (hv : ∀ r ∈ vs, r ∈ d.vectors) (low : ∀ r ∈ preservedV, r ∉ vs)
    (mem : Outside (d.owned s.vg.gpr s.vg.sp) s.vg.mem u.vg.mem) : Frame d s u where
  gpr r hr := h.gpr r fun m => hr (hg r m)
  v r hr := h.v r fun m => hr (hv r m)
  low r hr := by rw [h.v r (low r hr)]
  rest := Prod.ext h.sp (Prod.ext h.x29 (congrArg Prod.fst h.others))
  mem := mem

variable {d} in
/-- As `Frame.of`, for a function whose proof states AAPCS64's own obligations. -/
theorem Frame.of_abi {s u : S} (clobbers : d.clobbers = volatile) (vectors : d.vectors = volatileV)
    (h : abiPreserved s.vg u.vg) (x29 : u.x29 = s.x29) (dit : u.vg.dit = s.vg.dit)
    (mem : Outside (d.owned s.vg.gpr s.vg.sp) s.vg.mem u.vg.mem) : Frame d s u where
  gpr r hr := h.1 r (by rw [clobbers] at hr; revert hr; cases r <;> decide)
  v r hr := absurd (by rw [vectors]; cases r <;> decide) hr
  low := h.2.2
  rest := Prod.ext h.2.1 (Prod.ext x29 dit)
  mem := mem

/-- The two runs may differ in what `Pre` quantifies, such as a key. -/
theorem _root_.ArmPilot.Routine.SailContract.constant_time {code : Prog I} {Pub : S → S → Prop} {β : Type}
    {Pre : β → S → Prop} {Post : β → S → S → Prop} (h : SailContract code Pub Pre Post) :
    SailCT code (fun s => ∃ x, Pre x s) Pub := by
  intro im a b s u loaded pc ⟨x, pre⟩ ⟨y, pre'⟩ pub rel rel' sym sym'
  obtain ⟨pcs, data, x, y, _, _, run, run', _, _, _, _, link, link', log, log'⟩ :=
    h.2 loaded pc pre pre' pub rel rel' sym sym'
  exact ⟨pcs, data, x, y, run, run', link.trans (rel.gpr .x30), link'.trans (rel'.gpr .x30), log.trace, log'.trace⟩

end rind.aarch64.model
