module
public import Rind.Portable.Hmac
public import Rind.Portable.DigestApi
import Rind.Portable.WitnessMarks
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal
import Rind.Portable.HashWitnesses
@[expose] public section
set_option rind.requireWitness true
open rind.portable

/-!
The axioms the SHA-1, SHA-256, HMAC, and digest API theorems rest on: Lean's
own, and nothing else. SHA-1's and SHA-256's block functions are proven, and
`Sha1Blocks` and `Sha256Blocks`, hypotheses of each theorem, state only their
entry checks. `Axioms` pins
the theorems over every HMAC algorithm, which take SHA-512's too. A change
here is a change to the trust base.
-/

/-- info: rind.portable.witness.sha256Hash witnesses rind.portable.sha256_hash; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha256_hash using witness.sha256Hash

/-- info: 'rind.portable.sha256_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha256_hash

/-- info: rind.portable.witness.sha1Hash witnesses rind.portable.sha1_hash; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha1_hash using witness.sha1Hash

/-- info: 'rind.portable.sha1_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha1_hash

/-- info: rind.portable.witness.sha1Digest witnesses rind.portable.sha1_digest_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha1_digest_spec using witness.sha1Digest

/-- info: 'rind.portable.sha1_digest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha1_digest_spec

/-- info: rind.portable.witness.sha1Context witnesses rind.portable.sha1_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness sha1_context using witness.sha1Context

/-- info: 'rind.portable.sha1_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha1_context

/-- info: rind.portable.witness.sha256Sign witnesses rind.portable.hmac_sha256_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness hmac_sha256_sign using witness.sha256Sign

/-- info: 'rind.portable.hmac_sha256_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_sha256_sign

/-- info: rind.portable.witness.sha1Sign witnesses rind.portable.hmac_sha1_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness hmac_sha1_sign using witness.sha1Sign

/-- info: 'rind.portable.hmac_sha1_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_sha1_sign

/-- info: rind.portable.witness.hmacStart witnesses rind.portable.hmac_start_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness hmac_start_spec using witness.hmacStart

/-- info: 'rind.portable.hmac_start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_start_spec

/-- info: rind.portable.witness.hmacUpdate witnesses rind.portable.hmac_update_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness hmac_update_spec using witness.hmacUpdate

/-- info: 'rind.portable.hmac_update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_update_spec

/-- info: rind.portable.witness.hmacFinish witnesses rind.portable.hmac_finish_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness hmac_finish_spec using witness.hmacFinish

/-- info: 'rind.portable.hmac_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_finish_spec

/-- info: rind.portable.witness.digest256 witnesses rind.portable.digest_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness digest_spec using witness.digest256

/-- info: 'rind.portable.digest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digest_spec

/-- info: rind.portable.witness.digestNew witnesses rind.portable.digest_ctx_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness digest_ctx_new_spec using witness.digestNew

/-- info: 'rind.portable.digest_ctx_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digest_ctx_new_spec

/-- info: rind.portable.witness.digestUpdate witnesses rind.portable.digest_ctx_update_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness digest_ctx_update_spec using witness.digestUpdate

/-- info: 'rind.portable.digest_ctx_update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digest_ctx_update_spec

/-- info: rind.portable.witness.digestFinish witnesses rind.portable.digest_ctx_finish_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness digest_ctx_finish_spec using witness.digestFinish

/-- info: 'rind.portable.digest_ctx_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digest_ctx_finish_spec
