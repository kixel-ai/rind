module
public import Rind.X86_64.Types
public import Rind.X86_64.KeccakLanesExternal

-- quote: rind/src/low/x86_64/cpu.rs|impl HaveFp16ForVgHmac {

@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64

opaque low.x86_64.sha3_keccak_f1600.sha3_keccak_f1600
  : Array Std.U64 25#usize → Array Std.U64 24#usize → Result (Array Std.U64 25#usize)

opaque low.x86_64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600
  : Array (Array Std.U64 25#usize) 4#usize → Array Std.U64 24#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array (Array Std.U64 25#usize) 4#usize)

/-! OpenSSL's and aws-lc's SHA-512 routines, behind their Rust wrappers. -/

opaque low.x86_64.sha512.compress_avx2
  :
  low.x86_64.cpu.HaveAvx2 → Array Std.U64 8#usize → Slice Std.U8 → Result
    (Array Std.U64 8#usize)

opaque low.x86_64.sha512.compress_avx
  :
  low.x86_64.cpu.HaveAvx → Array Std.U64 8#usize → Slice Std.U8 → Result
    (Array Std.U64 8#usize)

opaque low.x86_64.sha512.compress_nohw
  : Array Std.U64 8#usize → Slice Std.U8 → Result (Array Std.U64 8#usize)

/-! HMAC-SHA-384's and HMAC-SHA-512's key setup. The two raw calls are opaque,
and `Rind.X86_64.VgHmac` quotes them. The CPU check returns one of two options,
which no proof tells apart. `admin/prove` fails unless this quote is still that
Rust:

```rust
impl HaveFp16ForVgHmac {
    pub(crate) fn check() -> Option<Self> {
        #[cfg(test)]
        if FORCE_VG_CONTRACTS.get() {
            return Some(Self(()));
        }
        has(AVX | AVX2 | BMI1 | BMI2 | AVX512F | AVX512VL | AVX512FP16).then_some(Self(()))
    }
}

```
-/

/-- VG's streaming state in 64-byte rows: the hash value, then a buffer. -/
abbrev HmacState := Array (Array Std.U64 8#usize) 3#usize

opaque low.x86_64.hmac_vg.init384 : low.x86_64.cpu.HaveFp16ForVgHmac → HmacState → HmacState →
  Slice Std.U8 → Result (HmacState × HmacState)
opaque low.x86_64.hmac_vg.init512 : low.x86_64.cpu.HaveFp16ForVgHmac → HmacState → HmacState →
  Slice Std.U8 → Result (HmacState × HmacState)

opaque hmacVgCpu : Option low.x86_64.cpu.HaveFp16ForVgHmac

/-- The check gives a token exactly when the features are available. -/
def low.x86_64.cpu.HaveFp16ForVgHmac.check : Result (Option low.x86_64.cpu.HaveFp16ForVgHmac) :=
  ok hmacVgCpu

opaque low.x86_64.sha512.path : Result low.x86_64.sha512.Path

/-- The SHA-1 and SHA-256 routines the CPU runs, each picked once. -/
opaque low.x86_64.sha1_mux.path : Result low.x86_64.sha1_mux.Path

opaque low.x86_64.sha256_mux.path : Result low.x86_64.sha256_mux.Path

/-! SHA-1 and SHA-256's block and finishing functions. `Rind.X86_64.ShaBlocks` states SHA-1's
contracts as hypotheses, except `compress_nohw`'s, which `Rind.X86_64.Sha1Bridge` proves of its
assembly, and `Rind.X86_64.Sha256Shaext` SHA-256's as axioms restating their HOL Light proofs.
`finish_padded` is `sha256_finish_shaext`'s `asm!` block, below its padding. -/

opaque low.x86_64.sha1.sha1_compress_blocks_shaext
  : Array Std.U32 5#usize → Slice Std.U8 → low.x86_64.cpu.HaveSha256 →
    Result (Array Std.U32 5#usize)

opaque low.x86_64.sha1.sha1_compress_blocks_avx2
  : Array Std.U32 5#usize → Slice Std.U8 → low.x86_64.cpu.HaveAvx2 →
    Result (Array Std.U32 5#usize)

opaque low.x86_64.sha1.compress_nohw
  : Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

opaque low.x86_64.sha1.sha1_compress_padded_shaext
  : Array Std.U32 5#usize → Slice Std.U8 → Array Std.U8 8#usize → low.x86_64.cpu.HaveSha256 →
    Result (Array Std.U32 5#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_shaext
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveSha256 →
    Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.finish_padded
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.sha256.Padded → low.x86_64.cpu.HaveSha256 →
    Result (Array Std.U8 32#usize)

opaque low.x86_64.sha256.compress_avx
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveAvx → Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_avx2
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveAvx2 → Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.compress_ssse3
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveSsse3 →
    Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.compress_nohw
  : Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

end rind.x86_64
