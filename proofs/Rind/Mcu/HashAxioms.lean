module
public import Rind.Mcu.Hmac
public import Rind.Mcu.DigestApi
import Rind.Mcu.WitnessMarks
import all Rind.FunsExternal
import all Rind.Mcu.FunsExternal
import Rind.Mcu.HashWitnesses
@[expose] public section
set_option rind.requireWitness true
open rind.mcu

/-!
The axioms the SHA-1, SHA-256, HMAC, and digest API theorems rest on, on
32-bit microcontrollers: Lean's own, and nothing
else. SHA-1's and SHA-256's block functions are proven, and `Sha1Blocks` and
`Sha256Blocks`, hypotheses of each theorem, state only their entry checks.
`Axioms` pins
the theorems over every HMAC algorithm, which take SHA-512's too. A change
here is a change to the trust base.
-/

/-- info: rind.mcu.witness.sha256Hash witnesses rind.mcu.sha256_hash; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha256_hash using witness.sha256Hash

/-- info: 'rind.mcu.sha256_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha256_hash

/-- info: rind.mcu.witness.sha1Hash witnesses rind.mcu.sha1_hash; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha1_hash using witness.sha1Hash

/-- info: 'rind.mcu.sha1_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha1_hash

/-- info: rind.mcu.witness.sha1Digest witnesses rind.mcu.sha1_digest_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha1_digest_spec using witness.sha1Digest

/-- info: 'rind.mcu.sha1_digest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha1_digest_spec

/-- info: rind.mcu.witness.sha1Context witnesses rind.mcu.sha1_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha1_context using witness.sha1Context

/-- info: 'rind.mcu.sha1_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha1_context

/-- info: rind.mcu.witness.sha256Sign witnesses rind.mcu.hmac_sha256_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness hmac_sha256_sign using witness.sha256Sign

/-- info: 'rind.mcu.hmac_sha256_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_sha256_sign

/-- info: rind.mcu.witness.sha1Sign witnesses rind.mcu.hmac_sha1_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness hmac_sha1_sign using witness.sha1Sign

/-- info: 'rind.mcu.hmac_sha1_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_sha1_sign

/-- info: rind.mcu.witness.hmacStart witnesses rind.mcu.hmac_start_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness hmac_start_spec using witness.hmacStart

/-- info: 'rind.mcu.hmac_start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_start_spec

/-- info: rind.mcu.witness.hmacUpdate witnesses rind.mcu.hmac_update_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness hmac_update_spec using witness.hmacUpdate

/-- info: 'rind.mcu.hmac_update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_update_spec

/-- info: rind.mcu.witness.hmacFinish witnesses rind.mcu.hmac_finish_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness hmac_finish_spec using witness.hmacFinish

/-- info: 'rind.mcu.hmac_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_finish_spec

/-- info: rind.mcu.witness.digest256 witnesses rind.mcu.digest_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness digest_spec using witness.digest256

/-- info: 'rind.mcu.digest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digest_spec

/-- info: rind.mcu.witness.digestNew witnesses rind.mcu.digest_ctx_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness digest_ctx_new_spec using witness.digestNew

/-- info: 'rind.mcu.digest_ctx_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digest_ctx_new_spec

/-- info: rind.mcu.witness.digestUpdate witnesses rind.mcu.digest_ctx_update_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness digest_ctx_update_spec using witness.digestUpdate

/-- info: 'rind.mcu.digest_ctx_update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digest_ctx_update_spec

/-- info: rind.mcu.witness.digestFinish witnesses rind.mcu.digest_ctx_finish_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness digest_ctx_finish_spec using witness.digestFinish

/-- info: 'rind.mcu.digest_ctx_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digest_ctx_finish_spec
