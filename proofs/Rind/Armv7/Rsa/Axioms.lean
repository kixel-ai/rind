module
public import Rind.Armv7.Rsa
import Rind.HypothesisWitness
import all Rind.FunsExternal
import all Rind.Armv7.FunsExternal
import Rind.Armv7.RsaWitnesses
import Rind.Armv7.RsaSignWitnesses
public import Rind.Armv7.DigestWitnesses
@[expose] public section
set_option rind.requireWitness true
open rind.armv7

namespace rind.armv7.witness
open Aeneas Aeneas.Std Result rind.spec rind.armv7.rsa

theorem reduceLimb : hypotheses_of% mont.reduce_limb_spec :=
  ⟨(Array.repeat 2#usize 0#u64).to_slice, (Array.make 2#usize [1#u64, 0#u64]).to_slice,
    4294967295#u32, rfl, by decide, by decide, by decide, by decide, trivial⟩

theorem mont (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) : hypotheses_of% mont_products :=
  ⟨hc, 16, by decide, trivial⟩

private theorem loaded (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    ∃ pk : high.signature.rsa.PublicKey, ∃ N E, KeyLoaded pk.key N E := by
  obtain ⟨_, _, n, e, pk, hpk, _⟩ := rsaComponents h held
  exact ⟨pk, _, _, (rsa_signature_from_components_spec h held n e pk hpk).1⟩

private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice

theorem pkcs1 (h : Runs) (hc : HashChecks) : hypotheses_of% verify_pkcs1_sha256_spec := by
  obtain ⟨pk, _, _, hk⟩ := loaded h hc.2.1
  exact ⟨h, sha256Blocks hc.1 hc.2.1 hc.2.2.1 hc.2.2.2, pk.key, hk.1,
    hk.1.products hc.2.2.2, empty, empty, by decide, by decide, trivial⟩

theorem pss (h : Runs) (hc : HashChecks) : hypotheses_of% verify_pss_sha256_spec := by
  obtain ⟨pk, _, _, hk⟩ := loaded h hc.2.1
  exact ⟨h, sha256Blocks hc.1 hc.2.1 hc.2.2.1 hc.2.2.2, pk.key, hk.1,
    hk.1.products hc.2.2.2, none, empty, empty, by decide, by decide, trivial⟩

theorem pkcs1Long (h : Runs) (hs : RunsSha512) : hypotheses_of% verify_pkcs1_sha512_spec := by
  obtain ⟨pk, _, _, hk⟩ := loaded h hs.2.1
  exact ⟨h, hs, pk.key, hk.1, hk.1.products hs.2.2, empty, empty, by decide, by decide, trivial⟩

theorem pssLong (h : Runs) (hs : RunsSha512) : hypotheses_of% verify_pss_sha512_spec := by
  obtain ⟨pk, _, _, hk⟩ := loaded h hs.2.1
  exact ⟨h, hs, pk.key, hk.1, hk.1.products hs.2.2, none, empty, empty, by decide, by decide, trivial⟩

theorem rsaVerify (h : Runs) (hc : HashChecks) : hypotheses_of% pkcs1_sha256_verify := by
  obtain ⟨pk, n, e, hk⟩ := loaded h hc.2.1
  exact ⟨h, sha256Blocks hc.1 hc.2.1 hc.2.2.1 hc.2.2.2, pk, n, e, hk,
    empty, empty, by decide, by decide, trivial⟩

theorem rsaVerifyLong (h : Runs) (hs : RunsSha512) : hypotheses_of% rsa_pkcs1_sha384_verify_spec := by
  obtain ⟨pk, n, e, hk⟩ := loaded h hs.2.1
  have hm := hk.1.products hs.2.2
  rw [hk.2.2.2] at hm
  exact ⟨h, hs, pk, n, e, hk, hm, empty, empty, by decide, by decide, trivial⟩

theorem rsaVerifyLongSafe (h : Runs) (hs : RunsSha512) : hypotheses_of% rsa_sha512_verify_panic_free := by
  obtain ⟨pk, n, e, hk⟩ := loaded h hs.2.1
  exact ⟨h, hs, pk, n, e, hk, empty, empty, by decide, by decide, trivial⟩

end rind.armv7.witness

/-- info: rind.armv7.witness.reduceLimb witnesses rind.armv7.mont.reduce_limb_spec; outside facts: [] -/
#guard_msgs in
#check_witness mont.reduce_limb_spec using witness.reduceLimb

/-- info: 'rind.armv7.mont.reduce_limb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mont.reduce_limb_spec

/-- info: rind.armv7.witness.mont witnesses rind.armv7.mont_products; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness mont_products using witness.mont

/-- info: 'rind.armv7.mont_products' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mul_neon_spec_generated,
 mul_nohw_spec_generated] -/
#guard_msgs in
#print axioms mont_products

/-- info: rind.armv7.witness.rsaLoad witnesses rind.armv7.rsa_signature_from_pkcs1_load_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_pkcs1_load_spec using witness.rsaLoad

/-- info: 'rind.armv7.rsa_signature_from_pkcs1_load_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_pkcs1_load_spec

/-- info: rind.armv7.witness.rsaLoad witnesses rind.armv7.rsa_signature_from_pkcs1_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_signature_from_pkcs1_panic_free using witness.rsaLoad

/-- info: 'rind.armv7.rsa_signature_from_pkcs1_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_signature_from_pkcs1_panic_free

/-- info: rind.armv7.witness.rsaLoad witnesses rind.armv7.rsa_signature_from_spki_load_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_spki_load_spec using witness.rsaLoad

/-- info: 'rind.armv7.rsa_signature_from_spki_load_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_spki_load_spec

/-- info: rind.armv7.witness.rsaLoad witnesses rind.armv7.rsa_signature_from_spki_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_signature_from_spki_panic_free using witness.rsaLoad

/-- info: 'rind.armv7.rsa_signature_from_spki_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_signature_from_spki_panic_free

/-- info: rind.armv7.witness.rsaComponents witnesses rind.armv7.rsa_signature_from_components_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness rsa_signature_from_components_spec using witness.rsaComponents

/-- info: 'rind.armv7.rsa_signature_from_components_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rsa_signature_from_components_spec

/-- info: rind.armv7.witness.rsaComponentsSafe witnesses rind.armv7.rsa_signature_from_components_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_signature_from_components_panic_free using witness.rsaComponentsSafe

/-- info: 'rind.armv7.rsa_signature_from_components_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_signature_from_components_panic_free

/-- info: rind.armv7.witness.pkcs1 witnesses rind.armv7.verify_pkcs1_sha1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.arm.cpu.HaveNeon.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness verify_pkcs1_sha1_spec using witness.pkcs1 with [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated]

/-- info: 'rind.armv7.verify_pkcs1_sha1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms verify_pkcs1_sha1_spec

/-- info: rind.armv7.witness.pkcs1 witnesses rind.armv7.verify_pkcs1_sha256_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.arm.cpu.HaveNeon.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness verify_pkcs1_sha256_spec using witness.pkcs1 with [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated]

/-- info: 'rind.armv7.verify_pkcs1_sha256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms verify_pkcs1_sha256_spec

/-- info: rind.armv7.witness.pkcs1Long witnesses rind.armv7.verify_pkcs1_sha384_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o,
       low.arm.cpu.HaveNeon.check =
         Aeneas.Std.Result.ok o]; additional axioms: [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness verify_pkcs1_sha384_spec using witness.pkcs1Long with [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated]

/-- info: 'rind.armv7.verify_pkcs1_sha384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms verify_pkcs1_sha384_spec

/-- info: rind.armv7.witness.pkcs1Long witnesses rind.armv7.verify_pkcs1_sha512_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o,
       low.arm.cpu.HaveNeon.check =
         Aeneas.Std.Result.ok o]; additional axioms: [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness verify_pkcs1_sha512_spec using witness.pkcs1Long with [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated]

/-- info: 'rind.armv7.verify_pkcs1_sha512_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms verify_pkcs1_sha512_spec

/-- info: rind.armv7.witness.pss witnesses rind.armv7.verify_pss_sha256_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t,
         low.arm.cpu.HaveNeon.check =
           Aeneas.Std.Result.ok t]; additional axioms: [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness verify_pss_sha256_spec using witness.pss with [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated]

/-- info: 'rind.armv7.verify_pss_sha256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms verify_pss_sha256_spec

/-- info: rind.armv7.witness.pssLong witnesses rind.armv7.verify_pss_sha384_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o,
       low.arm.cpu.HaveNeon.check =
         Aeneas.Std.Result.ok o]; additional axioms: [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness verify_pss_sha384_spec using witness.pssLong with [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated]

/-- info: 'rind.armv7.verify_pss_sha384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms verify_pss_sha384_spec

/-- info: rind.armv7.witness.pssLong witnesses rind.armv7.verify_pss_sha512_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o,
       low.arm.cpu.HaveNeon.check =
         Aeneas.Std.Result.ok o]; additional axioms: [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness verify_pss_sha512_spec using witness.pssLong with [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated]

/-- info: 'rind.armv7.verify_pss_sha512_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms verify_pss_sha512_spec

/-- info: rind.armv7.witness.rsaVerify witnesses rind.armv7.pkcs1_sha256_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness pkcs1_sha256_verify using witness.rsaVerify

/-- info: 'rind.armv7.pkcs1_sha256_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mul_neon_spec_generated,
 mul_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms pkcs1_sha256_verify

/-- info: rind.armv7.witness.rsaVerify witnesses rind.armv7.pss_sha256_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness pss_sha256_verify using witness.rsaVerify

/-- info: 'rind.armv7.pss_sha256_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mul_neon_spec_generated,
 mul_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms pss_sha256_verify

/-- info: rind.armv7.witness.rsaVerify witnesses rind.armv7.rsa_sha256_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_sha256_verify_panic_free using witness.rsaVerify

/-- info: 'rind.armv7.rsa_sha256_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mul_neon_spec_generated,
 mul_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#print axioms rsa_sha256_verify_panic_free

/-- info: rind.armv7.witness.rsaVerifyLong witnesses rind.armv7.rsa_pkcs1_sha384_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o,
       low.arm.cpu.HaveNeon.check =
         Aeneas.Std.Result.ok o]; additional axioms: [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_pkcs1_sha384_verify_spec using witness.rsaVerifyLong with [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated]

/-- info: 'rind.armv7.rsa_pkcs1_sha384_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha384_verify_spec

/-- info: rind.armv7.witness.rsaVerifyLong witnesses rind.armv7.rsa_pkcs1_sha512_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o,
       low.arm.cpu.HaveNeon.check =
         Aeneas.Std.Result.ok o]; additional axioms: [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_pkcs1_sha512_verify_spec using witness.rsaVerifyLong with [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated]

/-- info: 'rind.armv7.rsa_pkcs1_sha512_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_pkcs1_sha512_verify_spec

/-- info: rind.armv7.witness.rsaVerifyLong witnesses rind.armv7.rsa_pss_sha384_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o,
       low.arm.cpu.HaveNeon.check =
         Aeneas.Std.Result.ok o]; additional axioms: [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_pss_sha384_verify_spec using witness.rsaVerifyLong with [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated]

/-- info: 'rind.armv7.rsa_pss_sha384_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_pss_sha384_verify_spec

/-- info: rind.armv7.witness.rsaVerifyLong witnesses rind.armv7.rsa_pss_sha512_verify_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o,
       low.arm.cpu.HaveNeon.check =
         Aeneas.Std.Result.ok o]; additional axioms: [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated] -/
#guard_msgs (whitespace := lax) in
#check_witness rsa_pss_sha512_verify_spec using witness.rsaVerifyLong with [rind.armv7.mul_neon_spec_generated, rind.armv7.mul_nohw_spec_generated]

/-- info: 'rind.armv7.rsa_pss_sha512_verify_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_pss_sha512_verify_spec

/-- info: rind.armv7.witness.rsaVerify witnesses rind.armv7.rsa_sha256_any_salt_1024_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa_sha256_any_salt_1024_verify_panic_free using witness.rsaVerify

/-- info: 'rind.armv7.rsa_sha256_any_salt_1024_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mul_neon_spec_generated,
 mul_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_sha256_any_salt_1024_verify_panic_free

/-- info: rind.armv7.witness.rsaVerify witnesses rind.armv7.rsa_sha1_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa_sha1_verify_panic_free using witness.rsaVerify

/-- info: 'rind.armv7.rsa_sha1_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mul_neon_spec_generated,
 mul_nohw_spec_generated,
 sha1_block_data_order_hw_spec_generated,
 sha1_block_data_order_neon_spec_generated,
 sha1_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_sha1_verify_panic_free

/-- info: rind.armv7.witness.rsaVerifyLongSafe witnesses rind.armv7.rsa_sha512_verify_panic_free; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rsa_sha512_verify_panic_free using witness.rsaVerifyLongSafe

/-- info: 'rind.armv7.rsa_sha512_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ct_compare_16_spec_generated,
 ct_compare_bytes_spec_generated,
 mul_neon_spec_generated,
 mul_nohw_spec_generated,
 sha512_block_data_order_neon_spec_generated,
 sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_sha512_verify_panic_free

/-! ## Private-key operations -/

/-- info: rind.armv7.witness.privateOp witnesses rind.armv7.private_op_spec; outside facts: [∃ t,
   low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness private_op_spec using witness.privateOp

/-- info: 'rind.armv7.private_op_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mul_neon_spec_generated,
 mul_nohw_spec_generated] -/
#guard_msgs in
#print axioms private_op_spec

/-- info: rind.armv7.witness.sign2048 witnesses rind.armv7.rsa2048_pkcs1_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa2048_pkcs1_sha256_sign_spec using witness.sign2048

/-- info: 'rind.armv7.rsa2048_pkcs1_sha256_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mul_neon_spec_generated,
 mul_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa2048_pkcs1_sha256_sign_spec

/-- info: rind.armv7.witness.signPss2048 witnesses rind.armv7.rsa2048_pss_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness rsa2048_pss_sha256_sign_spec using witness.signPss2048

/-- info: 'rind.armv7.rsa2048_pss_sha256_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mul_neon_spec_generated,
 mul_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa2048_pss_sha256_sign_spec

/-- info: rind.armv7.witness.sign4096 witnesses rind.armv7.rsa4096_pkcs1_sha256_sign_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa4096_pkcs1_sha256_sign_spec using witness.sign4096

/-- info: 'rind.armv7.rsa4096_pkcs1_sha256_sign_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mul_neon_spec_generated,
 mul_nohw_spec_generated,
 sha256_block_data_order_hw_spec_generated,
 sha256_block_data_order_neon_spec_generated,
 sha256_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa4096_pkcs1_sha256_sign_spec

/-- info: rind.armv7.witness.privateNew witnesses rind.armv7.rsa_private_key_new_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa_private_key_new_spec using witness.privateNew

/-- info: 'rind.armv7.rsa_private_key_new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mul_neon_spec_generated,
 mul_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_private_key_new_spec

/-- info: rind.armv7.witness.loadKey witnesses rind.armv7.rsa_key_pair_from_pkcs1_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs1_spec using witness.loadKey

/-- info: 'rind.armv7.rsa_key_pair_from_pkcs1_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mul_neon_spec_generated,
 mul_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs1_spec

/-- info: rind.armv7.witness.loadKey witnesses rind.armv7.rsa_key_pair_from_pkcs8_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ t, low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rsa_key_pair_from_pkcs8_spec using witness.loadKey

/-- info: 'rind.armv7.rsa_key_pair_from_pkcs8_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 mul_neon_spec_generated,
 mul_nohw_spec_generated] -/
#guard_msgs in
#print axioms rsa_key_pair_from_pkcs8_spec
