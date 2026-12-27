module
-- `#check_spec_boundary` reads the Sail lift's `bv_decide` certificates in these modules.
import all ArmPilot.Frame
import all ArmPilot.Link
import all ArmPilot.Tables
import Rind.Aarch64.Aapcs64Possible
import all Rind.Aarch64.Abi.RsaMont
import all Rind.Aarch64.Abi.VgRsa
import all Rind.Aarch64.BnMul4xMont
import all Rind.Aarch64.BnMulMont
import all Rind.Aarch64.BnMulMontJoin
import Rind.Aarch64.Boundary
import all Rind.Aarch64.VgWitness
import Rind.Aarch64.VgCallSail
import Cosim.ProgsAArch64
import VgOwned.Artifacts.Rsa.AArch64
import Rind.Aarch64.RsaMontBridge
import Rind.Aarch64.RsaPrecompute
import Rind.Aarch64.VgRelease
import Rind.Leakage

theorem rind.aarch64.rsamont_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.RsaMontLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _

namespace rind.aarch64
open VG aapcs64
theorem bn.bn_mul_mont_constant_time : release.mont.bn_mul_mont.ConstantTime
    (fun s => ∃ rd wr, DispatchPre (seen ⟨s.image.model, s.cpu⟩ rd wr)) Public :=
  words_constant_time (Pre := fun s => ∃ rd wr, DispatchPre (seen s rd wr)) bn_mul_mont_sail.2 montCall.released
end rind.aarch64

namespace rind.aarch64.vgTiming
open VG VG.AArch64 ArmPilot ArmPilot.Routine rind.vg.aarch64 aapcs64 leakage

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

def rsaSource : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines "vg_rsa_public_precompute" :=
  rind.vg.ofVerified rind.vg.aarch64.vg_rsa_public_precompute.artifact.verified.verified rfl

theorem rsaSource_sail : ArmPilot.Routine.OnSail rsaSource :=
  ArmPilot.Routine.onSail _
    (ArmPilot.Routine.Linked.artifactInputs rind.vg.aarch64.vg_rsa_public_precompute.artifact rfl)
    (ArmPilot.Routine.vgReady.placeable rsa_ready rfl)

/-- A state that a contract allows describes the machine. -/
def Described (prog : Prog isa) (stack : Nat) (Pre : State → Prop) (s : Running) : Prop :=
  ∃ a, Related a s.cpu ∧ a.syms = s.image.symbols ∧ a.sp.toNat % 16 = 0 ∧ Tabled (vgTables prog) stack a ∧ Pre a

/-- The machines hold the same values in these registers, in `sp` and in DIT. -/
def Public (rs : List (Fin 31)) (a b : Machine) : Prop := aapcs64.Public rs a b ∧ a.dit = b.dit

theorem gpr {rs : List (Fin 31)} {a b : Machine} {s u : State} (h : Public rs a b) (rel : Related s a)
    (rel' : Related u b) {r : Reg} (listed : rs.any (·.val == r.index) = true := by decide) : s.gpr r = u.gpr r := by
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp listed
  rw [← rel.gpr, ← rel'.gpr, ← eq_of_beq eq]
  exact h.1.1 q hq

/-- What VG proves a program leaks is what the release words do. -/
theorem released {name' : String} {src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name'}
    (sail : OnSail src) {code : Code} {prog : Prog isa} {stack : Nat} {K : Inputs isa}
    {PubM : Machine → Machine → Prop} (printed : Cosim.Progs.aarch64Routines.lookup name' = some prog)
    (words : Released code prog) (ready : vgReady prog stack) (contract : K = ⟨src.contract.pre, src.contract.pub⟩)
    (pub : ∀ {s u a b}, Related s a → Related u b → s.syms = u.syms → PubM a b → K.pub s u)
    (small : stack < 2 ^ 64 := by decide) (fn : code.inline = false := by rfl) :
    code.ConstantTime (Described prog stack K.pre) PubM := by
  obtain rfl : src.code = prog := Option.some.inj (src.printed.symm.trans printed)
  subst contract
  simp only [vgReady, Bool.and_eq_true, decide_eq_true_eq] at ready
  have deep := ready.1.2
  rintro im a b loaded pc ⟨s, rel, syms, align, tabled, pre⟩ ⟨u, rel', syms', align', tabled', pre'⟩ same
  have valid {s : State} (syms : s.syms = im.symbols) (align : s.sp.toNat % 16 = 0)
      (tabled : Tabled (vgTables src.code) stack s) :
      Linked.Valid im.model (fun f ws => (f, ws) ∈ vgTables src.code) s src.code.aarch64Depth :=
    ⟨syms, align, by omega, fun m f _ _ mem => tabled.immutable deep small f mem⟩
  obtain ⟨pcs, data, x, y, run, run', log, log', link, link'⟩ := (sail (words.loaded loaded)).2 pre pre'
    (pub rel rel' (syms.trans syms'.symm) same) rel rel' (valid syms align tabled) (valid syms' align' tabled') rfl pc
  refine ⟨pcs, data, x, y, ⟨.of_model run, ?_⟩, ⟨.of_model run', ?_⟩, log, log'⟩ <;> rw [Code.exit, fn]
  exacts [link, link']

/-- Without a slice of slices, a signature has no descriptors. -/
theorem descs_nil {n : Nat} {ps : List (String × Param)} (h : ps.all fun p => !p.2 matches .slices ..) (v) :
    Sig.descs n ps v = [] := by
  fun_induction Sig.descs n ps v <;> first
    | rfl
    | rename_i ih; exact ih (List.all_eq_true.mpr fun p hp => List.all_eq_true.mp h p (.tail _ hp))
    | exact absurd (List.all_eq_true.mp h _ (.head _)) nofun

/-- The first `n` registers hold the public arguments of a routine that lets `f` leak besides. -/
theorem inputs_pub {stack n : Nat} {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {w : Bool} {rs : List (Fin 31)}
    (args : abi.args ((sig.words 64).map (·.bits 64)) = some fun s => (argRegs.take n).map s.gpr)
    (regs : (argRegs.take n).all fun r => rs.any (·.val == r.index)) (plain : sig.params.all fun p => !p.2 matches .slices ..)
    {s u : State} {a b : Machine} (rel : Related s a) (rel' : Related u b) (same : Public rs a b)
    (leaks : ∀ f, leak = some f → Curry.apply (sig.words 64) f ((argRegs.take n).map (a.x ·.index)) a.mem =
      Curry.apply (sig.words 64) f ((argRegs.take n).map (b.x ·.index)) b.mem) :
    (inputs abi stack sig pre leak w).pub s u := by
  have eq : (argRegs.take n).map s.gpr = (argRegs.take n).map u.gpr := by
    exact List.map_congr_left fun r hr => gpr same rel rel' (List.all_eq_true.mp regs r hr)
  have api : abi.pub s u := ⟨rel.sp.symm.trans (same.1.2.trans rel'.sp), rel.dit.symm.trans (same.2.trans rel'.dit)⟩
  simp only [inputs, Sig.contract]
  rw [show abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = _ from args]
  refine ⟨?_, fun i _ => congrArg (fun v : List (BitVec 64) => (v.getD i 0).setWidth _) eq, fun r hr => ?_⟩
  · cases leak with
    | none => exact api
    | some f =>
      refine ⟨api, ?_⟩
      have same := leaks f rfl
      rwa [rel.mem, rel'.mem, show (fun r : Reg => a.x r.index) = s.gpr from funext rel.gpr,
        show (fun r : Reg => b.x r.index) = u.gpr from funext rel'.gpr] at same
  · rw [descs_nil plain] at hr
    cases hr

/-- `Public`, for a routine that also lets `f` of the entry leak. -/
def Leaks {α : Type} (f : Machine → α) (rs : List (Fin 31)) (a b : Machine) : Prop := Public rs a b ∧ f a = f b

theorem rsa : release.vg.vg_rsa_public_precompute.ConstantTime
    (Described VG.Impl.Rsa.AArch64.Fn.publicPrecompute 0 (rsaPublicPrecomputeInputs abi).pre)
    (Leaks (fun a => memoryBytes a.mem (a.x 2) (a.x 3).toNat) [0, 1, 2, 3, 4, 5]) :=
  released rsaSource_sail rfl rsa_released rsa_ready rfl fun rel rel' _ same =>
    inputs_pub (n := 6) rfl rfl rfl rel rel' same.1 fun _ h => by
      cases h
      exact congrArg (List.map BitVec.toNat) same.2

end rind.aarch64.vgTiming

#check_spec_boundary rind.aarch64.aapcs64_call.vgrsa using rind.aarch64.VgRsaLinked.possible
  timed [rind.aarch64.vgTiming.rsa]
#check_spec_boundary rind.aarch64.aapcs64_call.rsamont using rind.aarch64.rsamont_possible
  timed [rind.aarch64.bn.bn_mul_mont_constant_time]
#check_spec_boundary rind.aarch64.bn.bn_mul4x_mont_correct
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_correct
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_sail
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_generic_correct
