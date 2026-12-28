module
import all Rind.X86_64.Boundary.Sha512
public import Rind.CallBoundary
public import Rind.X86_64.Abi.Sha512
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

end rind.x86_64.boundary
