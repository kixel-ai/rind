module
import all Rind.X86_64.Abi.ChaCha20
import all Rind.X86_64.Abi.VgChaCha20
import Rind.X86_64.Boundary
import all Rind.X86_64.ChaCha20Ssse3
import all Rind.X86_64.ChaCha20Ssse3Proof
import Rind.X86_64.SysVProof

open Rind.X86_64.ChaCha20Ssse3 (Label Run)

instance : rind.abi.Represents Run := ⟨fun _ _ => True⟩

theorem rind.x86_64.chacha20_possible {α}
    {c : rind.abi.Invocation rind.x86_64.asm.S (List VG.Leak) α (Option Label) Run} :
    rind.x86_64.ChaCha20Linked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- The routine's jumps are not structured, so its trace is that of a walk of its graph from its first label.
def rind.x86_64.chacha20ssse3.Timed (code : Option Label) (Pre : asm.S → Prop) (Pub : asm.S → asm.S → Prop) : Prop :=
  code = some .start ∧ Rind.X86_64.ChaCha20Ssse3.GraphCT Pre Pub
instance : rind.abi.CallModel @rind.x86_64.sysv.CallDesc.callBy @rind.x86_64.chacha20ssse3.Timed 0 := ⟨⟩

-- Its timing depends on its pointers, the length, both tables' addresses and RSP.
theorem rind.x86_64.chacha20ssse3.timed :
    Timed (registered_program% "rind::low::x86_64::chacha20::chacha20_ctr32_ssse3_4x") Pre Pub :=
  ⟨rfl, chacha20_ctr32_ssse3_4x_correct.2.1⟩

#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20 using rind.x86_64.chacha20_possible
  timed [rind.x86_64.chacha20ssse3.timed]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20
#check_spec_boundary rind.x86_64.chacha20ssse3.constant_time
#check_spec_boundary rind.x86_64.chacha20ssse3.chacha20_ctr32_ssse3_4x_correct
