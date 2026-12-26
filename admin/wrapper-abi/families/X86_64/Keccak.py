# The AVX2 rounds align RSP to 32 bytes, then reserve 800.
inline = [("SlhDsa.AssemblyExternal", "keccakPermute", "sha3_keccak4x_avx2::permute", 32 + 800),
          *(("KeccakLanesExternal", name, f"sha3_keccak_lanes::{name}", 0)
            for name in ("permute4", "permute8", "absorb8", "digests4", "digests8", "interleave", "deinterleave"))]
