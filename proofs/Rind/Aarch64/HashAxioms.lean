module
public import Rind.Aarch64.Hmac
public import Rind.Aarch64.DigestApi
import Rind.HypothesisWitness
import all Rind.FunsExternal
import all Rind.Aarch64.FunsExternal
import Rind.Aarch64.HashWitnesses
import Rind.Aarch64.Sha256Witnesses
@[expose] public section
set_option rind.requireWitness true
open rind.aarch64

/-!
The axioms the SHA-1, SHA-256, HMAC, and digest API theorems rest on, beyond
Lean's own. SHA-1's block function's contract is `Sha1Blocks`, a hypothesis of
each theorem. SHA-256's is `Sha256Blocks`, which assumes the CPU and entry
checks return. Both SHA-256 wrapper axioms come from the assembly proofs
through `admin/prove lean`. `Axioms` pins the theorems over every
HMAC algorithm, which rest on SHA-512's too. A change here is a change to the
trust base. `admin/prove` copies the files beside it from x86_64's, but not
this one, since each target's SHA-256 theorems rest on axioms of its own.
-/

/-- info: rind.aarch64.witness.sha256Hash witnesses rind.aarch64.sha256_hash; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha256_hash using witness.sha256Hash

/-- info: 'rind.aarch64.sha256_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms sha256_hash

/-- info: rind.aarch64.witness.sha1Hash witnesses rind.aarch64.sha1_hash; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ low.aarch64.sha1.sha1_compress_blocks = witness.sha1Model] -/
#guard_msgs in
#check_witness sha1_hash using witness.sha1Hash

/-- info: 'rind.aarch64.sha1_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha1_hash

/-- info: rind.aarch64.witness.sha256Sign witnesses rind.aarch64.hmac_sha256_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness hmac_sha256_sign using witness.sha256Sign

/-- info: 'rind.aarch64.hmac_sha256_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms hmac_sha256_sign

/-- info: rind.aarch64.witness.sha1Sign witnesses rind.aarch64.hmac_sha1_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ low.aarch64.sha1.sha1_compress_blocks = witness.sha1Model] -/
#guard_msgs in
#check_witness hmac_sha1_sign using witness.sha1Sign

/-- info: 'rind.aarch64.hmac_sha1_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_sha1_sign

/-- info: rind.aarch64.witness.hmacStart witnesses rind.aarch64.hmac_start_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok
           t]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness hmac_start_spec using witness.hmacStart with [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated]

/-- info: 'rind.aarch64.hmac_start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_start_spec

/-- info: rind.aarch64.witness.hmacUpdate witnesses rind.aarch64.hmac_update_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok
           t]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness hmac_update_spec using witness.hmacUpdate with [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated]

/-- info: 'rind.aarch64.hmac_update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_update_spec

/-- info: rind.aarch64.witness.hmacFinish witnesses rind.aarch64.hmac_finish_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok
           t]; additional axioms: [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#check_witness hmac_finish_spec using witness.hmacFinish with [rind.aarch64.sha256_block_data_order_hw_spec_generated,
 rind.aarch64.sha256_block_data_order_nohw_spec_generated]

/-- info: 'rind.aarch64.hmac_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_finish_spec

/-- info: rind.aarch64.witness.digest256 witnesses rind.aarch64.digest_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness digest_spec using witness.digest256

/-- info: 'rind.aarch64.digest_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms digest_spec

/-- info: rind.aarch64.witness.digestNew witnesses rind.aarch64.digest_ctx_new_spec; outside facts: [] -/
#guard_msgs in
#check_witness digest_ctx_new_spec using witness.digestNew

/-- info: 'rind.aarch64.digest_ctx_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digest_ctx_new_spec

/-- info: rind.aarch64.witness.digestUpdate witnesses rind.aarch64.digest_ctx_update_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness digest_ctx_update_spec using witness.digestUpdate

/-- info: 'rind.aarch64.digest_ctx_update_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms digest_ctx_update_spec

/-- info: rind.aarch64.witness.digestFinish witnesses rind.aarch64.digest_ctx_finish_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness digest_ctx_finish_spec using witness.digestFinish

/-- info: 'rind.aarch64.digest_ctx_finish_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms digest_ctx_finish_spec

