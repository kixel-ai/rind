module
import Rind.Armv7.RsaSignWitnesses
import Rind.Armv7.RsaWitnesses
import Rind.Armv7.WitnessMarks
import all Rind.Armv7.FunsExternal
import all Rind.FunsExternal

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
  obtain ⟨_, _, der, pk, hpk, _⟩ := rsaFromPkcs1 h held
  obtain ⟨_, _, _, hk, _⟩ := rsa_signature_from_pkcs1_spec h held der pk hpk
  exact ⟨pk, _, _, hk⟩

private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice

theorem pkcs1 (h : Runs) (hc : HashChecks) : hypotheses_of% verify_pkcs1_sha256_spec := by
  obtain ⟨pk, _, _, hk⟩ := loaded h hc.2.1
  exact ⟨h, sha256Blocks hc.1 hc.2.1 hc.2.2.1 hc.2.2.2, pk.key, hk.1,
    empty, empty, by decide, by decide, trivial⟩

theorem pss (h : Runs) (hc : HashChecks) : hypotheses_of% verify_pss_sha256_spec := by
  obtain ⟨pk, _, _, hk⟩ := loaded h hc.2.1
  exact ⟨h, sha256Blocks hc.1 hc.2.1 hc.2.2.1 hc.2.2.2, pk.key, hk.1,
    none, empty, empty, by decide, by decide, trivial⟩

theorem pkcs1Long (h : Runs) (hs : RunsSha512) : hypotheses_of% verify_pkcs1_sha512_spec := by
  obtain ⟨pk, _, _, hk⟩ := loaded h hs.2.1
  exact ⟨h, hs, pk.key, hk.1, empty, empty, by decide, by decide, trivial⟩

theorem pssLong (h : Runs) (hs : RunsSha512) : hypotheses_of% verify_pss_sha512_spec := by
  obtain ⟨pk, _, _, hk⟩ := loaded h hs.2.1
  exact ⟨h, hs, pk.key, hk.1, none, empty, empty, by decide, by decide, trivial⟩

theorem rsaVerify (h : Runs) (hc : HashChecks) : hypotheses_of% pkcs1_sha256_verify := by
  obtain ⟨pk, n, e, hk⟩ := loaded h hc.2.1
  exact ⟨h, sha256Blocks hc.1 hc.2.1 hc.2.2.1 hc.2.2.2, pk, n, e, hk,
    empty, empty, by decide, by decide, trivial⟩

theorem rsaVerifyLong (h : Runs) (hs : RunsSha512) : hypotheses_of% rsa_pkcs1_sha384_verify_spec := by
  obtain ⟨pk, n, e, hk⟩ := loaded h hs.2.1
  exact ⟨h, hs, pk, n, e, hk, empty, empty, by decide, by decide, trivial⟩

theorem rsaVerifyLongSafe (h : Runs) (hs : RunsSha512) : hypotheses_of% rsa_sha512_verify_panic_free := by
  obtain ⟨pk, n, e, hk⟩ := loaded h hs.2.1
  exact ⟨h, hs, pk, n, e, hk, empty, empty, by decide, by decide, trivial⟩

end rind.armv7.witness

#check_witness rind.armv7.mont.reduce_limb_spec using rind.armv7.witness.reduceLimb
#check_witness rind.armv7.mont_products using rind.armv7.witness.mont
#check_witness rind.armv7.rsa_signature_from_pkcs1_load_spec using rind.armv7.witness.rsaLoad
#check_witness rind.armv7.rsa_signature_from_pkcs1_panic_free using rind.armv7.witness.rsaLoad
#check_witness rind.armv7.rsa_signature_from_spki_load_spec using rind.armv7.witness.rsaLoad
#check_witness rind.armv7.rsa_signature_from_spki_panic_free using rind.armv7.witness.rsaLoad
#check_witness rind.armv7.rsa_signature_from_components_spec using rind.armv7.witness.rsaComponents
#check_witness rind.armv7.rsa_signature_from_components_panic_free using rind.armv7.witness.rsaComponentsSafe
#check_witness rind.armv7.verify_pkcs1_sha1_spec using rind.armv7.witness.pkcs1
#check_witness rind.armv7.verify_pkcs1_sha256_spec using rind.armv7.witness.pkcs1
#check_witness rind.armv7.verify_pkcs1_sha384_spec using rind.armv7.witness.pkcs1Long
#check_witness rind.armv7.verify_pkcs1_sha512_spec using rind.armv7.witness.pkcs1Long
#check_witness rind.armv7.verify_pss_sha256_spec using rind.armv7.witness.pss
#check_witness rind.armv7.verify_pss_sha384_spec using rind.armv7.witness.pssLong
#check_witness rind.armv7.verify_pss_sha512_spec using rind.armv7.witness.pssLong
#check_witness rind.armv7.pkcs1_sha256_verify using rind.armv7.witness.rsaVerify
#check_witness rind.armv7.pss_sha256_verify using rind.armv7.witness.rsaVerify
#check_witness rind.armv7.rsa_sha256_verify_panic_free using rind.armv7.witness.rsaVerify
#check_witness rind.armv7.rsa_pkcs1_sha384_verify_spec using rind.armv7.witness.rsaVerifyLong
#check_witness rind.armv7.rsa_pkcs1_sha512_verify_spec using rind.armv7.witness.rsaVerifyLong
#check_witness rind.armv7.rsa_pss_sha384_verify_spec using rind.armv7.witness.rsaVerifyLong
#check_witness rind.armv7.rsa_pss_sha512_verify_spec using rind.armv7.witness.rsaVerifyLong
#check_witness rind.armv7.rsa_sha256_any_salt_1024_verify_panic_free using rind.armv7.witness.rsaVerify
#check_witness rind.armv7.rsa_sha1_verify_panic_free using rind.armv7.witness.rsaVerify
#check_witness rind.armv7.rsa_sha512_verify_panic_free using rind.armv7.witness.rsaVerifyLongSafe
#check_witness rind.armv7.private_op_spec using rind.armv7.witness.privateOp
#check_witness rind.armv7.rsa2048_pkcs1_sha256_sign_spec using rind.armv7.witness.sign2048
#check_witness rind.armv7.rsa2048_pss_sha256_sign_spec using rind.armv7.witness.signPss2048
#check_witness rind.armv7.rsa_pss_with_sign_spec using rind.armv7.witness.signPssWith with [
  sha256_block_data_order_hw_spec_generated, sha256_block_data_order_neon_spec_generated,
  sha256_block_data_order_nohw_spec_generated]
#check_witness rind.armv7.rsa4096_pkcs1_sha256_sign_spec using rind.armv7.witness.sign4096
#check_witness rind.armv7.rsa_private_key_new_spec using rind.armv7.witness.privateNew
#check_witness rind.armv7.rsa_key_pair_from_pkcs1_spec using rind.armv7.witness.loadKey
#check_witness rind.armv7.rsa_key_pair_from_pkcs8_spec using rind.armv7.witness.loadKey
