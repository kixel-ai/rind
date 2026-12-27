module
import all Rind.X86_64.Abi.ChaCha20Poly1305
import all Rind.X86_64.Abi.VgChaCha20Poly1305
import all Rind.X86_64.Abi.VgPoly1305
import Rind.X86_64.Boundary
import all Rind.X86_64.ChaCha20Poly1305Asm
import all Rind.X86_64.ChaCha20Poly1305Correct
import all Rind.X86_64.PolyHashAdProof
import Rind.X86_64.SysVProof

#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20poly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20poly1305
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgpoly1305
#check_spec_boundary rind.x86_64.chacha20poly1305asm.seal_avx2_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.open_avx2_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.seal_sse_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.open_sse_constant_time
#check_spec_boundary rind.x86_64.chacha20poly1305asm.Entry.correct
#check_spec_boundary rind.x86_64.polyhashad.poly_hash_ad_internal_correct
