module
-- These pins need VG's audits, so they are apart from the other boundaries,
-- which the weekly independent kernel still checks.
import all Rind.X86_64.Abi.VgChaCha20
import all Rind.X86_64.Abi.VgChaCha20Poly1305
import all Rind.X86_64.Abi.VgHmac
import all Rind.X86_64.Abi.VgMlKem
import all Rind.X86_64.Abi.VgP256
import all Rind.X86_64.Abi.VgP384
import all Rind.X86_64.Abi.VgPoly1305
import Rind.X86_64.Boundary
import Rind.X86_64.SysVProof
import all Rind.X86_64.VgChaCha20Ct
import all Rind.X86_64.VgChaCha20Poly1305Ct
import all Rind.X86_64.VgHmacCt
import all Rind.X86_64.VgMlKem768Ct
import all Rind.X86_64.VgP256Ct
import all Rind.X86_64.VgP384Ct
import all Rind.X86_64.VgPoly1305Ct

namespace rind.x86_64
variable {α : Type} {c : abi.Call VG.X86_64.isa α}

private theorem possible (h : (∃ s, c.entry s) ∧ ∀ s u, ∃ r, c.output s u r) : abi.Possible c :=
  h.imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

theorem vgchacha20_possible : VgChaCha20Linked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgchacha20poly1305_possible : VgChaCha20Poly1305Linked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg7_possible
theorem vghmac_possible : VgHmacLinked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgmlkem_possible : VgMlKemLinked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgp256_possible : VgP256Linked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgp384_possible : VgP384Linked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible
theorem vgpoly1305_possible : VgPoly1305Linked c → abi.Possible c := by
  rintro ⟨⟩ <;> exact possible sysv.vg_possible

-- The constant-time theorems, of the programs that the calls name.
namespace vgTiming
open VG rind.leakage

theorem chacha20Init : ConstantTime X86_64.isa (chacha20InitContract X86_64.abi 0).pre
    (chacha20InitContract X86_64.abi 0).pub chacha20_init_code := vg_chacha20_init_ct
theorem chacha20ApplyAvx2 : ConstantTime X86_64.isa (chacha20ApplyContract X86_64.abi 24).pre
    (chacha20ApplyContract X86_64.abi 24).pub chacha20_apply_avx2_code := vg_chacha20_apply_avx2_ct
theorem chacha20ApplyAvx512 : ConstantTime X86_64.isa (chacha20ApplyContract X86_64.abi 24).pre
    (chacha20ApplyContract X86_64.abi 24).pub chacha20_apply_avx512vl_code := vg_chacha20_apply_avx512vl_ct
theorem sealIfma : ConstantTime X86_64.isa (sealContract X86_64.abi 1768).pre
    (sealContract X86_64.abi 1768).pub seal_ifma_code := vg_chacha20_poly1305_seal_ifma_ct
theorem openIfma : ConstantTime X86_64.isa (openZeroContract X86_64.abi 1784).pre
    (openZeroContract X86_64.abi 1784).pub open_ifma_code := vg_chacha20_poly1305_open_ifma_ct
theorem hmacSha384 : ConstantTime X86_64.isa hmacInitInputs.pre hmacInitInputs.pub
    vg_hmac_sha384_init_avx512_code := vg_hmac_sha384_init_avx512_ct
theorem hmacSha512 : ConstantTime X86_64.isa hmacInitInputs.pre hmacInitInputs.pub
    vg_hmac_sha512_init_avx512_code := vg_hmac_sha512_init_avx512_ct
theorem poly1305Ifma : ConstantTime X86_64.isa (poly1305UpdateContract X86_64.abi 160).pre
    (poly1305UpdateContract X86_64.abi 160).pub poly1305_update_ifma_code := vg_poly1305_update_ifma_ct
theorem poly1305Avx2 : ConstantTime X86_64.isa (poly1305UpdateContract X86_64.abi 160).pre
    (poly1305UpdateContract X86_64.abi 160).pub poly1305_update_avx2_code := vg_poly1305_update_avx2_ct
theorem mlkemCheck : ConstantTime X86_64.isa (checkEkContract X86_64.abi).pre
    (checkEkContract X86_64.abi).pub vg_mlkem768_check_ek_code := vg_mlkem768_check_ek_ct
theorem mlkemCheckAvx2 : ConstantTime X86_64.isa (checkEkContract X86_64.abi).pre
    (checkEkContract X86_64.abi).pub vg_mlkem768_check_ek_avx2_code := vg_mlkem768_check_ek_avx2_ct
theorem mlkemEncaps : ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre
    (encapsContract X86_64.abi 56).pub vg_mlkem768_encaps_code := vg_mlkem768_encaps_ct
theorem mlkemEncapsAvx : ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre
    (encapsContract X86_64.abi 56).pub vg_mlkem768_encaps_avx_code := vg_mlkem768_encaps_avx_ct
theorem mlkemEncapsAvx2 : ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre
    (encapsContract X86_64.abi 56).pub vg_mlkem768_encaps_avx2_code := vg_mlkem768_encaps_avx2_ct
theorem mlkemEncapsAvx512 : ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre
    (encapsContract X86_64.abi 56).pub vg_mlkem768_encaps_avx512_code := vg_mlkem768_encaps_avx512_ct
theorem mlkemEncapsH : ConstantTime X86_64.isa (encapsHContract X86_64.abi 56).pre
    (encapsHContract X86_64.abi 56).pub vg_mlkem768_encaps_h_avx512_code := vg_mlkem768_encaps_h_avx512_ct
theorem mlkemKeygen : ConstantTime X86_64.isa (keyGenContract X86_64.abi 56).pre
    (keyGenContract X86_64.abi 56).pub vg_mlkem768_keygen_avx512_code := vg_mlkem768_keygen_avx512_ct
theorem mlkemDecaps : ConstantTime X86_64.isa (decapsContract X86_64.abi 56).pre
    (decapsContract X86_64.abi 56).pub vg_mlkem768_decaps_avx512_code := vg_mlkem768_decaps_avx512_ct
theorem p256PublicKey : ConstantTime X86_64.isa (publicKeyContract 32 (X86_64.abi.withConsts vg_p256_comb_consts) 16).pre
    (publicKeyContract 32 (X86_64.abi.withConsts vg_p256_comb_consts) 16).pub vg_p256_public_key_code := vg_ec_p256_public_key_adx_ct
theorem p256EcdhAdx : ConstantTime X86_64.isa (exchangeContract X86_64.abi 8).pre
    (exchangeContract X86_64.abi 8).pub vg_p256_ecdh_adx_code := vg_ecdh_p256_adx_ct
theorem p256EcdhIfma : ConstantTime X86_64.isa (exchangeContract X86_64.abi 16).pre
    (exchangeContract X86_64.abi 16).pub vg_p256_ecdh_ifma_code := vg_ecdh_p256_ifma_ct
theorem p256VerifyAdx : ConstantTime X86_64.isa (verifyHashContract 32 (X86_64.abi.withConsts vg_p256v_comb_consts) 112).pre
    (verifyHashContract 32 (X86_64.abi.withConsts vg_p256v_comb_consts) 112).pub vg_p256_verify_adx_code := vg_ecdsa_p256_verify_adx_ct
theorem p256VerifyIfma : ConstantTime X86_64.isa (verifyHashContract 32 (X86_64.abi.withConsts vg_p256v_comb_consts) 112).pre
    (verifyHashContract 32 (X86_64.abi.withConsts vg_p256v_comb_consts) 112).pub vg_p256_verify_ifma_code := vg_ecdsa_p256_verify_ifma_ct
theorem p384PublicKey : ConstantTime X86_64.isa (publicKeyContract 48 (X86_64.abi.withConsts vg_p384_comb_consts) 16).pre
    (publicKeyContract 48 (X86_64.abi.withConsts vg_p384_comb_consts) 16).pub vg_p384_public_key_code := vg_ec_p384_public_key_ct
theorem p384PublicKeyAvx2 : ConstantTime X86_64.isa (publicKeyContract 48 (X86_64.abi.withConsts vg_p384_comb_consts) 16).pre
    (publicKeyContract 48 (X86_64.abi.withConsts vg_p384_comb_consts) 16).pub vg_p384_public_key_avx2_code := vg_ec_p384_public_key_avx2_ct
theorem p384Verify : ConstantTime X86_64.isa (verifyHashContract 48 (X86_64.abi.withConsts vg_p384v_comb_consts) 120).pre
    (verifyHashContract 48 (X86_64.abi.withConsts vg_p384v_comb_consts) 120).pub vg_p384_verify_code := vg_ecdsa_p384_verify_avx2_ct
end vgTiming
end rind.x86_64

#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20 using rind.x86_64.vgchacha20_possible
  timed [rind.x86_64.vgTiming.chacha20Init, rind.x86_64.vgTiming.chacha20ApplyAvx2, rind.x86_64.vgTiming.chacha20ApplyAvx512]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20poly1305 using rind.x86_64.vgchacha20poly1305_possible
  timed [rind.x86_64.vgTiming.sealIfma, rind.x86_64.vgTiming.openIfma]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vghmac using rind.x86_64.vghmac_possible
  timed [rind.x86_64.vgTiming.hmacSha384, rind.x86_64.vgTiming.hmacSha512]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgpoly1305 using rind.x86_64.vgpoly1305_possible
  timed [rind.x86_64.vgTiming.poly1305Ifma, rind.x86_64.vgTiming.poly1305Avx2]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgmlkem using rind.x86_64.vgmlkem_possible
  timed [rind.x86_64.vgTiming.mlkemCheck, rind.x86_64.vgTiming.mlkemCheckAvx2, rind.x86_64.vgTiming.mlkemEncaps,
    rind.x86_64.vgTiming.mlkemEncapsAvx, rind.x86_64.vgTiming.mlkemEncapsAvx2, rind.x86_64.vgTiming.mlkemEncapsAvx512,
    rind.x86_64.vgTiming.mlkemEncapsH, rind.x86_64.vgTiming.mlkemKeygen, rind.x86_64.vgTiming.mlkemDecaps]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgp256 using rind.x86_64.vgp256_possible
  timed [rind.x86_64.vgTiming.p256PublicKey, rind.x86_64.vgTiming.p256EcdhAdx, rind.x86_64.vgTiming.p256EcdhIfma,
    rind.x86_64.vgTiming.p256VerifyAdx, rind.x86_64.vgTiming.p256VerifyIfma]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgp384 using rind.x86_64.vgp384_possible
  timed [rind.x86_64.vgTiming.p384PublicKey, rind.x86_64.vgTiming.p384PublicKeyAvx2, rind.x86_64.vgTiming.p384Verify]
