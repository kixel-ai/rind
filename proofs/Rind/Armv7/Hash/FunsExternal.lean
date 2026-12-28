module
public import Rind.Armv7.Types
public section
open Aeneas Aeneas.Std Result

namespace rind.armv7

/-! aws-lc's `sha1-armv4-large` routines, behind their Rust wrappers, which
`Rind.Armv7.Sha1Entry` states. -/

opaque low.arm.sha_armv4.sha1_compress_hw
  : low.arm.cpu.HaveCryptoExt → Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

opaque low.arm.sha_armv4.sha1_compress_neon
  : low.arm.cpu.HaveNeon → Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

opaque low.arm.sha_armv4.sha1_compress_nohw
  : Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

/-! aws-lc's SHA-256 routines, behind their Rust wrappers, which
`Rind.Armv7.Sha256Entry` states. -/

opaque low.arm.sha_armv4.sha256_compress_hw
  : low.arm.cpu.HaveCryptoExt → Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

opaque low.arm.sha_armv4.sha256_compress_neon
  : low.arm.cpu.HaveNeon → Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

opaque low.arm.sha_armv4.sha256_compress_nohw
  : Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

/-! aws-lc's `sha512-armv4` routines, behind their Rust wrappers, which
`Rind.Armv7.Sha512Entry` states. -/

opaque low.arm.sha_armv4.compress_neon
  : low.arm.cpu.HaveNeon → Array Std.U64 8#usize → Slice Std.U8 → Result (Array Std.U64 8#usize)

opaque low.arm.sha_armv4.compress_nohw
  : Array Std.U64 8#usize → Slice Std.U8 → Result (Array Std.U64 8#usize)

/-! Keccak-f on interleaved words or native lanes. -/

opaque low.arm.keccak1600_armv4.permute_interleaved :
  Array (Array U32 2#usize) 25#usize → Result (Array (Array U32 2#usize) 25#usize)

opaque low.arm.keccak1600_armv4.permute_neon :
  low.arm.cpu.HaveNeon → Array U64 25#usize → Result (Array U64 25#usize)

end rind.armv7
