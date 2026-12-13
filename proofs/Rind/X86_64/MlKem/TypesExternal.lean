module
public import Rind.X86_64.Types
@[expose] public section
set_option linter.dupNamespace false

/-! The types the x86_64 ML-KEM translation, `Rind.X86_64.MlKem.Funs`, leaves
opaque: the SHA-3 sponges, the entry guard, and ASN.1's error come from the
target's translation above; the ML-KEM-specific CPU feature and
pyca/verified-garbage ML-KEM-768 tokens live here. -/

namespace rind.x86_64

/-- The tokens proving pyca/verified-garbage's ML-KEM-768 encapsulation, and
its key generation and decapsulation, run here. -/
opaque low.x86_64.mlkem768_vg.Encaps : Type
opaque low.x86_64.mlkem768_vg.KeyPair : Type

/-- The token proving the CPU has AVX-512 F, BW, VL, VBMI, and VBMI2, with
what `HaveAvx2` proves: what the eight-way ML-KEM sampler needs. -/
opaque low.x86_64.cpu.HaveAvx512ForMlKem : Type

end rind.x86_64
