module
public import Rind.Aarch64.AesOps.Types
public import Rind.Aarch64.NeonModel
public import Rind.GhashSpec
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64

open rind.simd

open core.core_arch.arm_shared.neon.generated core.core_arch.aarch64.neon.generated

local notation "V" => core.core_arch.arm_shared.neon.uint64x2_t

def low.aarch64.ghash.zero : Result V := ok 0

def low.aarch64.ghash.vmull_p64_fix (a b : V) : Result V := do
  let a ← vgetq_lane_u64 0#i32 a
  let b ← vgetq_lane_u64 0#i32 b
  let p ← vmull_p64 a b
  ok p.bv

def low.aarch64.ghash.vmull_high_p64_fix (a b : V) : Result V := do
  let a ← vgetq_lane_u64 1#i32 a
  let b ← vgetq_lane_u64 1#i32 b
  let p ← vmull_p64 a b
  ok p.bv

def low.aarch64.ghash.reverse (block : core.core_arch.arm_shared.neon.uint8x16_t) : Result V := do
  let r ← vrev64q_u8 block
  let r ← vreinterpretq_u64_u8 r
  vextq_u64 1#i32 r r

def low.aarch64.ghash.reduce (lo mi hi : V) : Result V := do
  let mi ← veorq_u64 mi lo
  let mi ← veorq_u64 mi hi
  let ls ← vextq_u64 1#i32 lo lo
  let poly : V := 0xc2000000_00000000_c2000000_00000000#128
  let lo ← low.aarch64.ghash.vmull_p64_fix poly lo
  let mi ← veorq_u64 mi ls
  let mi ← veorq_u64 mi lo
  let ms ← vextq_u64 1#i32 mi mi
  let mi ← low.aarch64.ghash.vmull_p64_fix poly mi
  let hi ← veorq_u64 hi ms
  veorq_u64 hi mi

def low.aarch64.ghash.mul_step (lo mi hi x hs m : V) : Result (V × V × V) := do
  let xs ← vextq_u64 1#i32 x x
  let tlo ← low.aarch64.ghash.vmull_high_p64_fix xs hs
  let lo ← veorq_u64 tlo lo
  let xx ← veorq_u64 xs x
  let thi ← low.aarch64.ghash.vmull_p64_fix xs hs
  let hi ← veorq_u64 thi hi
  let tmi ← low.aarch64.ghash.vmull_p64_fix xx m
  let mi ← veorq_u64 tmi mi
  ok (lo, mi, hi)

def low.aarch64.ghash.word (htable : List V) (m : Nat) : Std.U64 :=
  ⟨lane64 htable[m / 2]! (m % 2)⟩

end rind.aarch64
