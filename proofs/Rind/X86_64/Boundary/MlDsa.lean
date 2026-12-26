module
import all Rind.X86_64.Abi.MlDsa
import Rind.X86_64.Boundary
import all Rind.X86_64.MlDsaPointAsm
import Rind.X86_64.SysVProof

theorem rind.x86_64.mldsa_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.MlDsaLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- The ML-DSA products' timing depends on their four pointers alone.
namespace rind.x86_64.point
open VG
def pointers (s t : asm.S) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧
    s.vg.gpr .rdx = t.vg.gpr .rdx ∧ s.vg.gpr .rcx = t.vg.gpr .rcx
theorem l1_constant_time : ConstantTime asm.I (Pre 1) pointers
    (registered_program% "rind::low::x86_64::mldsa_pointwise::mldsa_pointwise") := mldsa_pointwise_correct.2.1
theorem l4_constant_time : ConstantTime asm.I (Pre 4) pointers
    (registered_program% "rind::low::x86_64::mldsa_pointwise_acc_l4::mldsa_pointwise_acc_l4") :=
  mldsa_pointwise_acc_l4_correct.2.1
theorem l5_constant_time : ConstantTime asm.I (Pre 5) pointers
    (registered_program% "rind::low::x86_64::mldsa_pointwise_acc_l5::mldsa_pointwise_acc_l5") :=
  mldsa_pointwise_acc_l5_correct.2.1
theorem l7_constant_time : ConstantTime asm.I (Pre 7) pointers
    (registered_program% "rind::low::x86_64::mldsa_pointwise_acc_l7::mldsa_pointwise_acc_l7") :=
  mldsa_pointwise_acc_l7_correct.2.1
end rind.x86_64.point

#check_spec_boundary rind.x86_64.sysv_x86_64_call.mldsa using rind.x86_64.mldsa_possible
  timed [rind.x86_64.point.l1_constant_time, rind.x86_64.point.l4_constant_time, rind.x86_64.point.l5_constant_time,
    rind.x86_64.point.l7_constant_time]

-- An axiom pin alone cannot detect extra constructors hidden in its type.
-- Check a binding from each of the three former tables.
open rind.x86_64 in
run_cmd do
  let deps ← Lean.Elab.Command.liftCoreM <| rind.checkSpecBoundary ``sysv_x86_64_call.mldsa {}
  for other in [``compare16Call, ``chacha20_init_call, ``ssse3.invocation] do
    if deps.contains other then throwError "ML-DSA depends on unrelated binding {other}"
