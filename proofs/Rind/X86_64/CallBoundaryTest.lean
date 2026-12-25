module
public import Rind.CallBoundary
public import Rind.X86_64.Abi
public import Rind.X86_64.Kraken.Blocks
@[expose] public section

/-! `#check_spec_boundary` holds a rule over Kraken's machine to the same witness as any other. -/

open rind.x86_64
namespace rind.x86_64.boundary

/-- error: rind.x86_64.sysv_x86_64_call.sha512 needs a theorem that every call it covers is `rind.abi.Possible`, named after `using` -/
#guard_msgs in
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha512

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

-- A rule in another shape would escape the check, so it is refused.
def Unfolded : Prop := ∀ {α} [rind.abi.Layout α] {c : kraken.Call α}, Sha512Linked c →
  Aeneas.Std.WP.spec c.rust fun _ => True
/-- error: rind.x86_64.boundary.Unfolded assumes something of a call other than `Linked c → Sound c` -/
#guard_msgs in
#check_spec_boundary Unfolded

/-- error: rind.x86_64.sysv_x86_64_call.sha256shaext needs a theorem that every call it covers is `rind.abi.Possible`, named after `using` -/
#guard_msgs in
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha256shaext

-- Nor does a block's.
theorem blockEntryOnly {α} [rind.abi.Layout α] {c : kraken.Block α} : Sha256ShaextLinked c → c.code = c.code := fun _ => rfl
/--
error: rind.x86_64.boundary.blockEntryOnly shows
  ∀ {α : Type} [inst : abi.Layout α] {c : kraken.Block α}, Sha256ShaextLinked c → c.code = c.code
not that every call is possible,
  ∀ {α : Type} [inst : abi.Layout α] {c : kraken.Block α}, Sha256ShaextLinked c → c.Possible
-/
#guard_msgs in
#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha256shaext using blockEntryOnly

-- A block's own rule in another shape is refused too.
def UnfoldedBlock : Prop := ∀ {α} [rind.abi.Layout α] {c : kraken.Block α}, Sha256ShaextLinked c →
  Aeneas.Std.WP.spec c.rust fun _ => True
/-- error: rind.x86_64.boundary.UnfoldedBlock assumes something of a call other than `Linked c → Sound c` -/
#guard_msgs in
#check_spec_boundary UnfoldedBlock

-- Rust gives no block its stack pointer to change, so no description lists it.
open rind.abi in
/--
error: could not synthesize default value for field 'keeps_rsp' of 'rind.x86_64.kraken.BlockDesc' using tactics
---
error: unsolved goals
⊢ False
-/
#guard_msgs in
example : kraken.BlockDesc Unit := { args := [], clobbers := [.rsp], vectors := [], onto := fun _ _ => ⟨(), rfl⟩ }
open rind.abi in
example : kraken.BlockDesc Unit := { args := [], clobbers := [.rax], vectors := [], onto := fun _ _ => ⟨(), rfl⟩ }

end rind.x86_64.boundary
