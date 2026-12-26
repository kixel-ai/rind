module
import all Rind.X86_64.Abi.VgHmac
import Rind.X86_64.Boundary
import Rind.X86_64.SysVProof

-- Any memory the HMAC routines leave holds two states.
theorem rind.x86_64.hmac_returns {α} {c : rind.abi.Call VG.X86_64.isa α} :
    rind.x86_64.VgHmacLinked c → ∀ s u, ∃ r, c.output s u r := by
  have state (m p) : ∃ r : rind.x86_64.HmacState, rind.memoryBytes m p 192 = rind.abi.bytes r :=
    (rind.abi.Fixed.onto _ (by simp [rind.memoryBytes])).imp fun _ => Eq.symm
  rintro ⟨⟩ s u <;>
    exact ⟨(_, _), (state u.mem (s.gpr .rdi)).choose_spec, (state u.mem (s.gpr .rsi)).choose_spec⟩

#check_spec_boundary rind.x86_64.sysv_x86_64_call.vghmac
