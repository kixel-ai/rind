module
public import Rind.X86_64.ChaCha20Cipher
public import Rind.Poly1305Drivers
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec.poly1305.simd
namespace rind.x86_64.poly_simd
open rind.x86_64.chacha20

/-- The Avx2 variant stores the successful feature check. The token carries
no data needed by the arithmetic. See the Rust in Poly1305Drivers. -/
def choose : Result (Option Layout) := do
  let token ← low.x86_64.cpu.HaveAvx2.check
  ok (token.map fun _ => .avx2)

theorem choose_spec (h : RunsCipher) : ∃ o, choose = ok o := by
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := h
  simp [choose,hc]

end rind.x86_64.poly_simd
