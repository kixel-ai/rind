module
import Rind.X86_64.Ed25519Witnesses
import Rind.X86_64.PanicFree
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.Curve25519.AssemblyExternal
import all Rind.X86_64.FunsExternal
import all Rind.X86_64.Hash.FunsExternal

open rind.x86_64

open Aeneas Aeneas.Std in
theorem rind.x86_64.witness.ed25519GenerateIfma (h : Runs) (hc : ∃ t, CurveIfma (some t))
    (hf : getrandom.Returns 32#usize) : hypotheses_of% ed25519_generate_ifma := by
  obtain ⟨t, ht⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, t, ht, r, out, hr, trivial⟩

#check_witness rind.x86_64.ed25519_sign using rind.x86_64.witness.edSign
#check_witness rind.x86_64.ed25519_key_pair_public_key using rind.x86_64.witness.edPublic
#check_witness rind.x86_64.ed25519_key_pair_verify using rind.x86_64.witness.edVerify
#check_witness rind.x86_64.ed25519_public_key_new using rind.x86_64.witness.ed25519Parse
#check_witness rind.x86_64.ed25519_spki_panic_free using rind.x86_64.witness.ed25519Parse
#check_witness rind.x86_64.ed25519_generate_ifma using rind.x86_64.witness.ed25519GenerateIfma
#check_witness rind.x86_64.ed25519_from_seed_and_public_key_ifma using rind.x86_64.witness.ed25519LoadIfma
#check_witness rind.x86_64.ed25519_pkcs8_ifma_panic_free using rind.x86_64.witness.ed25519Pkcs8Ifma
#check_witness rind.x86_64.ed25519_sign_ifma using rind.x86_64.witness.edSignIfma
#check_witness rind.x86_64.ed25519_key_pair_public_key_ifma using rind.x86_64.witness.edPublicIfma
#check_witness rind.x86_64.ed25519_key_pair_verify_ifma using rind.x86_64.witness.edVerifyIfma
#check_witness rind.x86_64.ed25519_public_key_new_ifma using rind.x86_64.witness.ed25519ParseIfma
#check_witness rind.x86_64.ed25519_spki_ifma_panic_free using rind.x86_64.witness.ed25519ParseIfma
#check_witness rind.x86_64.ed25519_public_key_new_avx_ifma using rind.x86_64.witness.ed25519ParseAvxIfma
#check_witness rind.x86_64.ed25519_spki_avx_ifma_panic_free using rind.x86_64.witness.ed25519ParseAvxIfma
#check_witness rind.x86_64.ed25519_verify_panic_free using rind.x86_64.witness.ed25519Parse
#check_witness rind.x86_64.ed25519_verify_ifma_panic_free using rind.x86_64.witness.ed25519ParseIfma
#check_witness rind.x86_64.ed25519_verify_avx_ifma_panic_free using rind.x86_64.witness.ed25519ParseAvxIfma
