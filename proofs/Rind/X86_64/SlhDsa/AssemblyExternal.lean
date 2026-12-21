module
public import Rind.X86_64.KeccakTranspose
public import Rind.X86_64.Funs
public import Rind.X86_64.SlhDsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.slhdsa
set_option linter.dupNamespace false

namespace rind.x86_64

/-! The four- and eight-way SHAKE256 kernels share the unaligned store.
The four-way transpose runs the registered assembly with the operands
below. `admin/prove` checks both quotes. The four-way rounds' block touches
memory, so `admin/assembly-wrapper-bindings` generates its contract.

```rust
pub(super) fn store(out: &mut [u8; 32], v: __m256i) {
    // SAFETY: `out` is 32 bytes, the width of one `__m256i`.
    unsafe { _mm256_storeu_si256(out.as_mut_ptr().cast(), v) }
}

fn transpose(v: &mut [__m256i; 4]) {
    let [mut a, mut b, mut c, mut d] = *v;
    // SAFETY: AVX2 is enabled, and the block only operates on the declared registers.
    unsafe {
        core::arch::asm!(
            "vpunpcklqdq ymm4, ymm0, ymm1",
            "vpunpckhqdq ymm5, ymm0, ymm1",
            "vpunpcklqdq ymm6, ymm2, ymm3",
            "vpunpckhqdq ymm7, ymm2, ymm3",
            "vperm2i128 ymm0, ymm4, ymm6, 0x20",
            "vperm2i128 ymm1, ymm5, ymm7, 0x20",
            "vperm2i128 ymm2, ymm4, ymm6, 0x31",
            "vperm2i128 ymm3, ymm5, ymm7, 0x31",
            inout("ymm0") a,
            inout("ymm1") b,
            inout("ymm2") c,
            inout("ymm3") d,
            out("ymm4") _,
            out("ymm5") _,
            out("ymm6") _,
            out("ymm7") _,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    *v = [a, b, c, d];
}

```
-/

/-- Read YMM0 through YMM3 after executing the register-only block. -/
def low.x86_64.sha3_keccak4x_avx2.transpose (v : Array core.core_arch.x86.__m256i 4#usize) :
    Result (Array core.core_arch.x86.__m256i 4#usize) :=
  ok (Array.make 4#usize (keccak4x.regs (keccak4x.run (keccak4x.input v.val))) (by simp [keccak4x.regs]))

/-- The eight-way SHA-256 compression's assembly, which `Sha256x8Binding` states. -/
opaque low.x86_64.sha256x8.compress :
  Array (Array U32 8#usize) 8#usize → Array (Array U8 64#usize) 8#usize → Array U32 520#usize →
    Result (Array (Array U32 8#usize) 8#usize)

/-- The 24 rounds' assembly, which `KeccakPermuteBinding` states. -/
opaque low.x86_64.sha3_keccak4x_avx2.permute :
  Array core.core_arch.x86.__m256i 25#usize → Array U64 104#usize →
    Result (Array core.core_arch.x86.__m256i 25#usize)

/-- `store`: the vector's 32 bytes, least significant first. -/
def low.x86_64.sha3_keccak4x_avx2.store (out : Array Std.U8 32#usize) (v : core.core_arch.x86.__m256i) :
    Result (Array Std.U8 32#usize) :=
  ok (Array.make 32#usize ((List.range 32).map fun i => (⟨v.extractLsb' (8 * i) 8⟩ : Std.U8))
    (by simp))

end rind.x86_64
