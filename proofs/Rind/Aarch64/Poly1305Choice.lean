module
public import Rind.Aarch64.VgChaCha20
public import Rind.Poly1305Drivers
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec.poly1305.simd
namespace rind.aarch64.poly_simd

/-- NEON is a compile-time requirement. See the Rust in Poly1305Drivers. -/
def choose : Result (Option Layout) := ok (some .neon)

theorem choose_spec (_h : RunsCipher) : ∃ o, choose = ok o := ⟨_,rfl⟩

end rind.aarch64.poly_simd
