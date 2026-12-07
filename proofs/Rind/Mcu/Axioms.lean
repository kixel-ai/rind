module
import all Rind.FunsExternal
import all Rind.Mcu.FunsExternal
public import Rind.Mcu.ChaChaWitnesses
public import Rind.Mcu.HashWitnesses
public import Rind.Mcu.Sha512
public import Rind.Mcu.HmacApi
public import Rind.Mcu.ChaCha20
@[expose] public section
open rind.mcu

set_option rind.requireWitness true

/-!
The axioms the SHA-512 family's theorems on 32-bit microcontrollers rest on:
Lean's own, and nothing else. The rolled SHA-512 block function is proven
here; `RunsSha512`, a hypothesis of the SHA-512 family's theorems, states only
its entry checks. A change here is a change to the trust base.
-/

/-- info: rind.mcu.witness.digest witnesses rind.mcu.sha512_family_digest; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha512_family_digest using witness.digest

/-- info: 'rind.mcu.sha512_family_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: rind.mcu.witness.digestContext witnesses rind.mcu.sha512_family_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha512_family_context using witness.digestContext

/-- info: 'rind.mcu.sha512_family_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_family_context

/-- info: rind.mcu.witness.sign witnesses rind.mcu.sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sign_spec using witness.sign

/-- info: 'rind.mcu.sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sign_spec

/-- info: rind.mcu.witness.verify witnesses rind.mcu.verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness verify_spec using witness.verify

/-- info: 'rind.mcu.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_spec

/-- info: rind.mcu.witness.withKey witnesses rind.mcu.context_with_key_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness context_with_key_spec using witness.withKey

/-- info: 'rind.mcu.context_with_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: rind.mcu.witness.update witnesses rind.mcu.context_update_spec'; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness context_update_spec' using witness.update

/-- info: 'rind.mcu.context_update_spec'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: rind.mcu.witness.finish witnesses rind.mcu.context_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness context_sign_spec using witness.finish

/-- info: 'rind.mcu.context_sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: rind.mcu.witness.chachaKey witnesses rind.mcu.chacha20_new; outside facts: [] -/
#guard_msgs in
#check_witness chacha20_new using witness.chachaKey

/-- info: 'rind.mcu.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: rind.mcu.witness.mask witnesses rind.mcu.chacha20_mask; outside facts: [∃ e,
   low.entry.Entry.new_secret = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness chacha20_mask using witness.mask

/-- info: 'rind.mcu.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask
