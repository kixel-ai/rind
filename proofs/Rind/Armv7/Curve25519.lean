module
public import Rind.Armv7.X25519Bytes
public import Rind.Armv7.Dalek
public import Rind.Armv7.Generated.HolLight
public import Rind.Armv7.CtEqual
@[expose] public section
open rind.armv7.curve25519
open Aeneas Aeneas.Std Result rind.spec

/-!
# X25519's dispatch on armv7

`low::arm::curve25519` runs X25519's shared secret on BoringSSL's NEON ladder,
`x25519_NEON`, where the CPU has NEON and on curve25519-dalek otherwise, and
its public key on dalek on every CPU. `proofs/hol-light/armv7/x25519_neon.ml`
proves the ladder on s2n-bignum's AArch32 model of the bytes rind's build
emits. `NeonCheck o`, that the NEON check returned `o`, takes the place
of x86_64's IFMA check in `Rind.Armv7.X25519`. Both exchange paths and the
public-key path compute `rind.spec.rfcx25519`; BAIF's ladder is related to it
by `dalekX25519_eq_rfcx25519`.

The generated axiom checks the Rust call against the ladder theorem's
machine premises: the three buffers are 32 bytes each and do not wrap the
address space, the output is clear of the code, the return address is an A32
or T32 `bx` target, the AAPCS keeps sp 4-aligned, and the 832 bytes below sp
that the routine's frame may use neither wrap the address space nor overlap
the code or the buffers. HOL Light's separate
`X25519_NEON_SUBROUTINE_SAFE` proves the ladder's secret-independent
branch and memory-access trace on the AArch32 model.
-/

namespace rind.armv7

variable {o : Option low.arm.cpu.HaveNeon}

/-- rind runs on this CPU: its entry guards' checks pass. Neither reads an input. -/
def Runs : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ ∃ e, low.entry.Entry.new_public = ok e

/-- The NEON check returned `o`: a token where X25519's shared secret runs
BoringSSL's NEON ladder, and `none` where it runs curve25519-dalek. The check
reads no input. -/
def NeonCheck (o : Option low.arm.cpu.HaveNeon) : Prop :=
  low.arm.cpu.HaveNeon.check = ok o

/-- RFC 7748's X25519, common to both dispatch paths. -/
def cpuX25519 (_ : Option low.arm.cpu.HaveNeon) : Nat → Nat → Nat := rfcx25519

/-- X25519 of a scalar and the base point, 9, on every CPU. -/
def cpuX25519Base (_ : Option low.arm.cpu.HaveNeon) (k : Nat) : Nat := rfcx25519 k 9

/-- `X25519_NEON_SUBROUTINE_CORRECT`: `ladder_neon` passes the routine the
scalar's and the point's 32 bytes, which it reads as their little-endian
numbers, and returns the 32 bytes it writes, the little-endian bytes of
`rfcx25519` of those numbers. -/
@[step]
theorem ladder_neon_spec (neon : low.arm.cpu.HaveNeon) (scalar point : Std.Array U8 32#usize) :
    low.arm.curve25519.ladder_neon neon scalar point ⦃ r =>
      leNat r.val = rfcx25519 (leNat scalar.val) (leNat point.val) ⦄ :=
  ladder_neon_spec_generated neon scalar point

@[step]
theorem new_secret_spec (h : Runs) : low.entry.Entry.new_secret ⦃ _ => True ⦄ := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  simp [he]

@[step]
theorem new_public_spec (h : Runs) : low.entry.Entry.new_public ⦃ _ => True ⦄ := by
  obtain ⟨-, ⟨e, he⟩⟩ := h
  simp [he]

/-- `to_bytes` is `mid::util::u64x4_to_little_endian`, whose code it copies. -/
theorem to_bytes_eq (w : Std.Array U64 4#usize) :
    low.portable.curve25519.to_bytes w = mid.util.u64x4_to_little_endian w := by
  unfold low.portable.curve25519.to_bytes mid.util.u64x4_to_little_endian
    low.portable.curve25519.to_bytes_loop mid.util.u64x4_to_little_endian_loop
    low.portable.curve25519.to_bytes_loop.body mid.util.u64x4_to_little_endian_loop.body
  rfl

/-- `from_bytes` is `mid::util::little_endian_to_u64x4`, whose code it copies. -/
theorem from_bytes_eq (b : Std.Array U8 32#usize) :
    low.portable.curve25519.from_bytes b = mid.util.little_endian_to_u64x4 b := by
  unfold low.portable.curve25519.from_bytes mid.util.little_endian_to_u64x4
    low.portable.curve25519.from_bytes_loop mid.util.little_endian_to_u64x4_loop
    low.portable.curve25519.from_bytes_loop.body mid.util.little_endian_to_u64x4_loop.body
  rfl

@[step]
theorem portable_to_bytes_spec (w : Std.Array U64 4#usize) :
    low.portable.curve25519.to_bytes w ⦃ b => leNat b.val = wordsNat w.val ⦄ := by
  rw [to_bytes_eq]
  exact u64x4_to_le_spec w

@[step]
theorem portable_from_bytes_spec (b : Std.Array U8 32#usize) :
    low.portable.curve25519.from_bytes b ⦃ w => wordsNat w.val = leNat b.val ⦄ := by
  rw [from_bytes_eq]
  exact le_to_u64x4_spec b

/-- dalek's ladder, on the 32 little-endian bytes of the words. -/
theorem portable_x25519_spec (res scalar point : Std.Array U64 4#usize) :
    low.portable.curve25519.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) (wordsNat point.val) ⦄ := by
  unfold low.portable.curve25519.curve25519_x25519
  step as ⟨u, hu⟩
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  step as ⟨r, hr⟩
  rw [hr, ← hk, ← hu, ← dalekX25519_eq_rfcx25519]
  exact dalekX25519_eq k u m hm

/-- The base point's multiple, which runs on dalek on every CPU. -/
@[step]
theorem curve25519_x25519base_spec (_hi : NeonCheck o) (res scalar : Std.Array U64 4#usize) :
    low.portable.curve25519.curve25519_x25519base res scalar ⦃ r =>
      wordsNat r.val = cpuX25519Base o (wordsNat scalar.val) ⦄ := by
  unfold low.portable.curve25519.curve25519_x25519base
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  step as ⟨r, hr⟩
  rw [hr, cpuX25519Base, ← hk, ← dalekX25519_eq_rfcx25519]
  exact dalekX25519_base_eq k m hm

/-- The dispatch runs the NEON ladder on a CPU with NEON, on the 32
little-endian bytes of the words, and dalek on one without. -/
@[step]
theorem curve25519_x25519_spec (hi : NeonCheck o) (res scalar point : Std.Array U64 4#usize) :
    low.arm.curve25519.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = cpuX25519 o (wordsNat scalar.val) (wordsNat point.val) ⦄ := by
  unfold NeonCheck at hi
  unfold low.arm.curve25519.curve25519_x25519
  rcases o with _ | neon <;> simp only [hi, bind_ok]
  · exact portable_x25519_spec res scalar point
  · step as ⟨k, hk⟩
    step as ⟨u, hu⟩
    step as ⟨m, hm⟩
    step as ⟨r, hr⟩
    rw [hr, hm, hk, hu, cpuX25519]

end rind.armv7
