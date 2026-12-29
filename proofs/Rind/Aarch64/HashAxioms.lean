module
import Rind.BvWitness
-- `#bv_axioms` reads the Sail lift's and SHA-1 routine proofs' `bv_decide` certificates in these modules.
import all ArmPilot.Bignum
import all ArmPilot.Branch
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
import all ArmPilot.Data
import all ArmPilot.DataWords
import all ArmPilot.Encode
import all ArmPilot.FallbackWords
import all ArmPilot.Group
import all ArmPilot.GroupWords
import all ArmPilot.ImmediateWords
import all ArmPilot.Lanes
import all ArmPilot.Link
import all ArmPilot.Masks
import all ArmPilot.Mix
import all ArmPilot.MixedWords
import all ArmPilot.MontWords
import all ArmPilot.PairWords
import all ArmPilot.Permute
import all ArmPilot.Rust
import all ArmPilot.Sha
import all ArmPilot.Shift
import all ArmPilot.Simd
import all ArmPilot.Symbol
import all ArmPilot.Transfer
import all ArmPilot.TransferWords
import all ArmPilot.Vector
import all ArmPilot.VectorWords
import all Rind.Aarch64.Sha1HwBlock
import all Rind.Aarch64.Sha1HwRoutine
import all Rind.Aarch64.Sha1HwVector
import all Rind.Aarch64.Sha1NohwContract
import all Rind.Aarch64.Sha1NohwEarly
import all Rind.Aarch64.Sha1NohwInput
import all Rind.Aarch64.Sha1NohwMemory
import all Rind.Aarch64.Sha1NohwRounds
import all Rind.Aarch64.Sha1NohwSteps
public import Rind.Aarch64.Hmac
public import Rind.Aarch64.DigestApi
import Rind.Aarch64.WitnessMarks
import all Rind.FunsExternal
import all Rind.Aarch64.FunsExternal
import all Rind.Aarch64.Hash.FunsExternal
import Rind.Aarch64.HashWitnesses
import Rind.Aarch64.Sha256Witnesses
public section
set_option rind.requireWitness true
open rind.aarch64

/-!
The axioms the SHA-1, SHA-256, HMAC, and digest API theorems rest on, beyond
Lean's own. `Sha256Blocks`, which SHA-1 shares, assumes the CPU and entry
checks return. Each hash's routines share one ABI rule, `aapcs64_call.sha1` or
`aapcs64_call.sha256`, which reads their runs on Arm's Sail model. `Axioms`
pins the theorems over every HMAC algorithm, which rest on SHA-512's too. A
change here is a change to the trust base. `admin/prove` copies the files
beside it from x86_64's, but not this one, since each target's SHA-256 theorems
rest on axioms of its own.
-/

/-- info: rind.aarch64.witness.sha256Hash witnesses rind.aarch64.sha256_hash; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha256_hash using witness.sha256Hash

#bv_axioms sha256_hash aapcs64_call.sha256

/-- info: rind.aarch64.witness.sha1Hash witnesses rind.aarch64.sha1_hash; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha1_hash using witness.sha1Hash

#bv_axioms sha1_hash aapcs64_call.sha1

/-- info: rind.aarch64.witness.sha1Digest witnesses rind.aarch64.sha1_digest_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha1_digest_spec using witness.sha1Digest

#bv_axioms sha1_digest_spec aapcs64_call.sha1

/-- info: rind.aarch64.witness.sha1Context witnesses rind.aarch64.sha1_context; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness sha1_context using witness.sha1Context

#bv_axioms sha1_context aapcs64_call.sha1

/-- info: rind.aarch64.witness.sha256Sign witnesses rind.aarch64.hmac_sha256_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness hmac_sha256_sign using witness.sha256Sign

#bv_axioms hmac_sha256_sign aapcs64_call.sha256

/-- info: rind.aarch64.witness.sha1Sign witnesses rind.aarch64.hmac_sha1_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness hmac_sha1_sign using witness.sha1Sign

#bv_axioms hmac_sha1_sign aapcs64_call.sha1

/-- info: rind.aarch64.witness.hmacStart witnesses rind.aarch64.hmac_start_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.sha256] and bv_decide's -/
#guard_msgs in
#bv_witness hmac_start_spec using witness.hmacStart with [rind.aarch64.aapcs64_call.sha256]

/-- info: 'rind.aarch64.hmac_start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_start_spec

/-- info: rind.aarch64.witness.hmacUpdate witnesses rind.aarch64.hmac_update_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.sha256] and bv_decide's -/
#guard_msgs in
#bv_witness hmac_update_spec using witness.hmacUpdate with [rind.aarch64.aapcs64_call.sha256]

/-- info: 'rind.aarch64.hmac_update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_update_spec

/-- info: rind.aarch64.witness.hmacFinish witnesses rind.aarch64.hmac_finish_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t,
       low.aarch64.cpu.HaveCryptoExt.check =
         Aeneas.Std.Result.ok t]; additional axioms: [rind.aarch64.aapcs64_call.sha256] and bv_decide's -/
#guard_msgs in
#bv_witness hmac_finish_spec using witness.hmacFinish with [rind.aarch64.aapcs64_call.sha256]

/-- info: 'rind.aarch64.hmac_finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hmac_finish_spec

/-- info: rind.aarch64.witness.digest256 witnesses rind.aarch64.digest_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness digest_spec using witness.digest256

#bv_axioms digest_spec aapcs64_call.sha256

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

#bv_axioms digest_ctx_update_spec aapcs64_call.sha256

/-- info: rind.aarch64.witness.digestFinish witnesses rind.aarch64.digest_ctx_finish_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ t, low.aarch64.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness digest_ctx_finish_spec using witness.digestFinish

#bv_axioms digest_ctx_finish_spec aapcs64_call.sha256

