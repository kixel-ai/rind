module
import all Rind.X86_64.Abi.ChaCha20Poly1305
import all Rind.X86_64.Abi.VgChaCha20Poly1305
import all Rind.X86_64.Abi.VgPoly1305
import Rind.X86_64.Boundary
import all Rind.X86_64.ChaCha20Poly1305Asm
import all Rind.X86_64.ChaCha20Poly1305Correct
import all Rind.X86_64.PolyHashAdProof
import Rind.X86_64.SysVProof

theorem rind.x86_64.chacha20poly1305_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.ChaCha20Poly1305Linked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;>
    exact (rind.x86_64.sysv.u128_possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- The one pass's timing depends on its pointers, both lengths, the constants' address and RSP.
namespace rind.x86_64.chacha20poly1305asm
open VG
theorem seal_avx2_timed : ConstantTime asm.I Entry.Pre Pub
    (registered_program% "rind::low::x86_64::chacha20poly1305::seal_avx2") := seal_avx2_correct.2.1
theorem open_avx2_timed : ConstantTime asm.I Entry.Pre Pub
    (registered_program% "rind::low::x86_64::chacha20poly1305::open_avx2") := open_avx2_correct.2.1
theorem seal_sse_timed : ConstantTime asm.I Entry.Pre Pub
    (registered_program% "rind::low::x86_64::chacha20poly1305::seal_sse") := seal_sse_correct.2.1
theorem open_sse_timed : ConstantTime asm.I Entry.Pre Pub
    (registered_program% "rind::low::x86_64::chacha20poly1305::open_sse") := open_sse_correct.2.1
end rind.x86_64.chacha20poly1305asm

#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20poly1305 using rind.x86_64.chacha20poly1305_possible
  timed [rind.x86_64.chacha20poly1305asm.seal_avx2_timed, rind.x86_64.chacha20poly1305asm.open_avx2_timed,
    rind.x86_64.chacha20poly1305asm.seal_sse_timed, rind.x86_64.chacha20poly1305asm.open_sse_timed]
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20poly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgpoly1305
#check_spec_boundary rind.x86_64.chacha20poly1305asm.seal_avx2_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.open_avx2_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.seal_sse_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.open_sse_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.Entry.correct
#check_spec_boundary rind.x86_64.polyhashad.poly_hash_ad_internal_correct
