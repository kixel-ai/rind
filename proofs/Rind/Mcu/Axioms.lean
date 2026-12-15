module
import all Rind.FunsExternal
import all Rind.Mcu.FunsExternal
import Rind.BvAxioms
-- Inspect the private bv_decide declarations behind the exported proofs.
import all Rind.Mcu.Poly1305Block
import all Rind.Mcu.Poly1305Tag
import all Rind.Mcu.Poly1305Words
public import Rind.Mcu.ChaChaWitnesses
public import Rind.Mcu.HashWitnesses
public import Rind.Mcu.PolyWitnesses
public import Rind.Mcu.Md5
public import Rind.Mcu.Sha512
public import Rind.Mcu.HmacApi
public import Rind.Mcu.ChaCha20Poly1305Api
public import Rind.Mcu.PanicFree
public import Rind.Mcu.Edwards.Ed25519Witnesses
@[expose] public section
set_option rind.requireWitness true
open rind.mcu

/-!
The axioms the SHA-512 family's theorems on 32-bit microcontrollers rest on:
Lean's own, and nothing else. The rolled SHA-512 block function is proven
here; `RunsSha512`, a hypothesis of the SHA-512 family's theorems, states only
its entry checks.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
Ed25519 also uses BAIF's RustAx.subtle contract. The Edwards families pin
all six signature API theorems for each limb width this target runs.
A change here is a change to the trust base.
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

/-- info: rind.mcu.witness.hChaCha witnesses rind.mcu.chacha.hchacha20_spec; outside facts: [] -/
#guard_msgs in
#check_witness chacha.hchacha20_spec using witness.hChaCha

/-- info: 'rind.mcu.chacha.hchacha20_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha.hchacha20_spec

/-- info: rind.mcu.witness.cipher witnesses rind.mcu.chacha.cipher_spec; outside facts: [] -/
#guard_msgs in
#check_witness chacha.cipher_spec using witness.cipher

/-- info: 'rind.mcu.chacha.cipher_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha.cipher_spec

/-- info: rind.mcu.witness.absorb witnesses rind.mcu.poly.absorb; outside facts: [] -/
#guard_msgs in
#check_witness poly.absorb using witness.absorb

/-- info: 'rind.mcu.poly.absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.absorb

/-- info: rind.mcu.witness.split witnesses rind.mcu.poly.split_spec; outside facts: [] -/
#guard_msgs in
#check_witness poly.split_spec using witness.split

/-- info: 'rind.mcu.poly.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.split_spec

/-- info: rind.mcu.witness.carry witnesses rind.mcu.poly.carry_spec; outside facts: [] -/
#guard_msgs in
#check_witness poly.carry_spec using witness.carry

/-- info: 'rind.mcu.poly.carry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.carry_spec

/-- info: rind.mcu.witness.normalize witnesses rind.mcu.poly.normalize; outside facts: [] -/
#guard_msgs in
#check_witness poly.normalize using witness.normalize

/-- info: 'rind.mcu.poly.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.normalize

/-!
The Poly1305 word identities use `bv_decide`. As in `Rind.Armv7.Axioms`,
allow the compiled LRAT checker's certificates and Lean's own axioms.
The opaque alignment choice has no specification axiom. Both loads must
give the same answer.
-/

#bv_axioms poly.mac_spec
#bv_axioms chacha20poly1305.seal_spec
#bv_axioms chacha20poly1305.open_spec
#bv_axioms chacha20poly1305.encrypt_spec
#bv_axioms chacha20poly1305.decrypt_spec
#bv_axioms chacha20poly1305.xencrypt_spec
#bv_axioms chacha20poly1305.xdecrypt_spec
#bv_axioms chacha20poly1305.chacha20_poly1305_new
#bv_axioms chacha20poly1305.chacha20_poly1305_seal
#bv_axioms chacha20poly1305.chacha20_poly1305_seal_append_tag
#bv_axioms chacha20poly1305.chacha20_poly1305_open_separate_tag
#bv_axioms chacha20poly1305.chacha20_poly1305_open
#bv_axioms chacha20poly1305.randomized_nonce_key_new
#bv_axioms chacha20poly1305.randomized_nonce_key_seal_append_tag
#bv_axioms chacha20poly1305.randomized_nonce_key_seal_append_tag_vec
#bv_axioms chacha20poly1305.randomized_nonce_key_open
#bv_axioms chacha20_poly1305_open_panic_free
#bv_axioms chacha20_poly1305_open_separate_tag_panic_free
#bv_axioms randomized_nonce_key_open_panic_free

/-- info: rind.mcu.witness.md5Digest witnesses rind.mcu.md5_digest_api_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_digest_api_spec using witness.md5Digest

/-- info: 'rind.mcu.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: rind.mcu.witness.md5Context witnesses rind.mcu.md5_context_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness md5_context_spec using witness.md5Context

/-- info: 'rind.mcu.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec

section
open rind.mcu.edwards

/-- info: rind.mcu.edwards.witness.ed25519Generate witnesses rind.mcu.edwards.ed25519_generate; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs in
#check_witness ed25519_generate using edwards.witness.ed25519Generate

/-- info: 'rind.mcu.edwards.ed25519_generate' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_generate

/-- info: rind.mcu.edwards.witness.ed25519Load witnesses rind.mcu.edwards.ed25519_from_seed_and_public_key; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_from_seed_and_public_key using edwards.witness.ed25519Load

/-- info: 'rind.mcu.edwards.ed25519_from_seed_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_from_seed_and_public_key

/-- info: rind.mcu.edwards.witness.ed25519Sign witnesses rind.mcu.edwards.ed25519_sign; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_sign using edwards.witness.ed25519Sign

/-- info: 'rind.mcu.edwards.ed25519_sign' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_sign

/-- info: rind.mcu.edwards.witness.ed25519Public witnesses rind.mcu.edwards.ed25519_key_pair_public_key; outside facts: []; additional axioms: [RustAx.subtle] -/
#guard_msgs in
#check_witness ed25519_key_pair_public_key using edwards.witness.ed25519Public
  with [RustAx.subtle]

/-- info: 'rind.mcu.edwards.ed25519_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ed25519_key_pair_public_key

/-- info: rind.mcu.edwards.witness.ed25519Verify witnesses rind.mcu.edwards.ed25519_key_pair_verify; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_key_pair_verify using edwards.witness.ed25519Verify

/-- info: 'rind.mcu.edwards.ed25519_key_pair_verify' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_key_pair_verify

/-- info: rind.mcu.edwards.witness.ed25519Parse witnesses rind.mcu.edwards.ed25519_public_key_new; outside facts: [(∃ e,
     low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧ low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs in
#check_witness ed25519_public_key_new using edwards.witness.ed25519Parse

/-- info: 'rind.mcu.edwards.ed25519_public_key_new' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms ed25519_public_key_new

end
