module
-- These pins need VG's audits, so they are apart from the other boundaries,
-- which the weekly independent kernel still checks.
import all Rind.X86_64.Abi.VgChaCha20
import all Rind.X86_64.Abi.VgChaCha20Poly1305
import all Rind.X86_64.Abi.VgHmac
import all Rind.X86_64.Abi.VgPoly1305
import Rind.X86_64.Boundary
import Rind.X86_64.SysVProof
import all Rind.X86_64.VgChaCha20Ct
import all Rind.X86_64.VgChaCha20Poly1305Ct
import all Rind.X86_64.VgHmacCt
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
