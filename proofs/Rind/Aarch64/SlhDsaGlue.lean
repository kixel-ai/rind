module
public import Rind.Aarch64.SlhDsa.Kernels
public import Rind.Aarch64.SlhDsaShake
public import Rind.Aarch64.Sha
public import Rind.Aarch64.ShaBlocks
@[expose] public section

-- BEGIN aarch64
/-! The translated SHAKE256 dispatch declines both batch widths off
x86_64. `SlhDsaGlueSpec` proves the translated eight-way SHA-256 finish,
four lanes at a time with the SHA-256 instructions. -/

-- END aarch64
open Aeneas Aeneas.Std Result rind.spec rind.aarch64.slhdsa

namespace rind.aarch64.SlhDsaGlue

open SlhDsaShake

/-! ## The SHAKE256 kernels -/

/-- Four-lane dispatch, which `batch4` calls. -/
abbrev keccak4x {P : Usize} : KernelFn 4#usize P :=
  low.generic.keccak4x.sha3_keccak4x_shake256

/-- Eight-lane dispatch, which `batch8` calls. -/
abbrev keccak8x {P : Usize} : KernelFn 8#usize P :=
  low.generic.keccak4x.sha3_keccak8x_shake256

theorem keccak4x_kernel (_h : RunsSha3) {P : Usize} : SlhDsaShake.Kernel (keccak4x (P := P)) := by
  intro full out _ _
  simp [keccak4x, low.generic.keccak4x.sha3_keccak4x_shake256]

theorem keccak8x_kernel (_h : RunsSha3) {P : Usize} : SlhDsaShake.Kernel (keccak8x (P := P)) := by
  intro full out _ _
  simp [keccak8x, low.generic.keccak4x.sha3_keccak8x_shake256]

/-- `sha3_keccak8x_available` returns, so SLH-DSA picks its lanes. -/
theorem keccak8x_available_ok (_h : RunsSha3) :
    ∃ b, low.generic.keccak4x.sha3_keccak8x_available = ok b :=
  ⟨false, by unfold low.generic.keccak4x.sha3_keccak8x_available; rfl⟩

end rind.aarch64.SlhDsaGlue
