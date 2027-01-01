module
import all Rind.X86_64.Boundary.ChaCha20
import all Rind.X86_64.Boundary.ChaCha20Poly1305
import all Rind.X86_64.Boundary.MixAdd
import all Rind.X86_64.Boundary.Sha512
public import Rind.CallBoundary
public import Rind.X86_64.Abi.MixAdd
public import Rind.X86_64.Abi.Sha512
public import Rind.X86_64.Registry
public import RindIsa.Proven.X86_64.Keccak
public import Rind.X86_64.Kraken.Calls
@[expose] public section

/-! `#check_spec_boundary` holds a rule over Kraken's machine to the same witness as any other. -/

open rind.x86_64
namespace rind.x86_64.boundary

/-- error: rind.x86_64.sysv_x86_64_call.sha512 needs a theorem that every call it covers is `rind.abi.Possible`, named after `using` -/
#guard_msgs in
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha512
  timed [rind.x86_64.sha2asm.sha512_nohw_timed]

/-- error: sha512NohwCall has no constant-time theorem -/
#guard_msgs in
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha512 using rind.x86_64.sha512_possible

-- Kraken's entry state alone does not show that a result exists.
theorem entryOnly {α} [rind.abi.Layout α] {c : kraken.Call α} : Sha512Linked c → c.code = c.code := fun _ => rfl
/--
error: rind.x86_64.boundary.entryOnly shows
  ∀ {α : Type} [inst : abi.Layout α] {c : kraken.Call α}, Sha512Linked c → c.code = c.code
not that every call is possible,
  ∀ {α : Type} [inst : abi.Layout α] {c : kraken.Call α}, Sha512Linked c → kraken.Possible c
-/
#guard_msgs in
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha512 using entryOnly
  timed [rind.x86_64.sha2asm.sha512_nohw_timed]

-- A rule in another shape would escape the check, so it is refused.
def Unfolded : Prop := ∀ {α} [rind.abi.Layout α] {c : kraken.Call α}, Sha512Linked c →
  Aeneas.Std.WP.spec c.rust fun _ => True
/-- error: rind.x86_64.boundary.Unfolded assumes something of a call other than `Linked c → Sound c` -/
#guard_msgs in
#check_spec_boundary Unfolded

-- A rule for a block with memory is held to all of it too.
/-- error: rind.x86_64.sysv_x86_64_call.mixadd needs a theorem that every call it covers is `rind.abi.Possible`, named after `using` -/
#guard_msgs in
#check_spec_boundary rind.x86_64.sysv_x86_64_call.mixadd
  timed [rind.x86_64.mixAdd.p256_timed, rind.x86_64.mixAdd.p256_alt_timed,
    rind.x86_64.mixAdd.p384_timed, rind.x86_64.mixAdd.p384_alt_timed]
/-- error: p384_altCall has no constant-time theorem -/
#guard_msgs in
#check_spec_boundary rind.x86_64.sysv_x86_64_call.mixadd using rind.x86_64.mixadd_possible
  timed [rind.x86_64.mixAdd.p256_timed, rind.x86_64.mixAdd.p256_alt_timed, rind.x86_64.mixAdd.p384_timed]
def UnfoldedBlock : Prop := ∀ {α} [rind.abi.Layout α] {c : kraken.MemoryBlock α}, MixAddLinked c →
  Aeneas.Std.WP.spec c.rust fun _ => True
/-- error: rind.x86_64.boundary.UnfoldedBlock assumes something of a call other than `Linked c → Sound c` -/
#guard_msgs in
#check_spec_boundary UnfoldedBlock

-- A call whose jumps are not structured, and one that also returns a number, need their timing theorem too.
/-- error: ssse3Call has no constant-time theorem -/
#guard_msgs in
#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20 using rind.x86_64.chacha20_possible
/-- error: sealAvx2Call has no constant-time theorem -/
#guard_msgs in
#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20poly1305 using rind.x86_64.chacha20poly1305_possible
  timed [rind.x86_64.chacha20poly1305asm.seal_sse_timed]

-- A description names a program only as the registry holds it.
/-- error: no byte-checked program registered for rind::low::nothing -/
#guard_msgs in
example := registered_program% "rind::low::nothing"
/-- error: rind::low::x86_64::sha3_keccak_lanes::permute8 is not a registered function with statics -/
#guard_msgs in
example := registered_statics% "rind::low::x86_64::sha3_keccak_lanes::permute8"

end rind.x86_64.boundary
