module

public import VerifiedGarbage.TCB.X86_64.Isa
public import VerifiedGarbage.Impl.MlKem.X86_64.Vec

/-!
# ML-DSA on x86-64: packing and unpacking `d`-bit fields

The encodings of FIPS 204 §7.1 (`SimpleBitPack`, `BitPack`, `BitUnpack`, and
`SimpleBitUnpack` in `t₁ · 2ᵈ`) write each coefficient as a `d`-bit
little-endian field. The code handles each width `d` (a public argument, or
fixed) with the same loops, parametrized by `d`: a group of `c`
coefficients is `nb` bytes (`d · c = 8 · nb`), and a loop runs over the
`256 / c` groups with `rcx` counting down. Within a group, the fields stream
through the accumulator `r10`, in a schedule that depends only on `d`:

* `packBody ld d c nb` (coefficients at `rdi`, bytes to `r8`): the value of
  coefficient `j` (`ld j`, into `rax`, at most `d` bits) is added to `r10`
  above the `d·j mod 8` bits `r10` holds (shifted left by rotating it right:
  its top bits are zero), and then each byte it completes, the low byte of
  `r10`, is stored and shifted out.
* `unpackBody fin d c nb` (bytes at `rdi`, coefficients to `rsi`): field
  `j` is loaded with one load of `w` bytes (4, or 2 in a group of fewer than
  4 bytes) at the byte `o` it starts in, or at the last `w` bytes of the
  group if those would run past its end, so that no load leaves the group;
  shifted right by its offset `d·j - 8·o` and masked to `d` bits (into
  `rax`), `fin j` turns it into the coefficient and stores it.

* `packVec vld d` (for `d ≤ 13`, the same pointers): eight coefficients are
  `d` bytes. `vld k` puts the values of four into the doublewords of `xmm0`,
  and `packQuad` makes one number of at most 52 bits of them: a shift of each
  quadword joins two values, and one of a general register the two pairs.
  The two numbers of the group are joined in `r10` (and `rax`, where they
  are more than 8 bytes) and stored.

In `packBody`, `r10` never holds more than `d + 7` bits. Every address and branch depends
only on the pointers and `d`.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Pack

open VG.X86_64
open VG.Impl.MlKem.X86_64 (xb xmov)

/-- `[b + d]`. -/
def at_ (b : Reg) (d : Nat) : MemOp := { base := b, disp := d }

/-- `q = 8380417`, as an immediate. -/
def qImm : BitVec 32 := 8380417

/-- `r10 ← r10 + rax · 2^sh`, for `rax < 2^(64 - sh)`. -/
def shiftAdd (sh : Nat) : List Instr :=
  (if sh = 0 then [] else [.shift .ror .rax (64 - sh)]) ++ ([.alu .add .r10 (.reg .rax)] : List Instr)

/-! ## Packing -/

/-- Byte `t` of the group, the low byte of `r10`, to `[r8 + t]`. -/
def packByte (t : Nat) : List Instr := [.store8 (at_ .r8 t) .r10, .shift .shr .r10 8]

/-- Coefficient `j` of the group: its value (`ld j`) into `r10`, then the
bytes it completes. -/
def packCoef (ld : Nat → List Instr) (d j : Nat) : List Instr :=
  ld j ++ shiftAdd (d * j % 8) ++
    (List.range (d * (j + 1) / 8 - d * j / 8)).flatMap fun u => packByte (d * j / 8 + u)

def packBody (ld : Nat → List Instr) (d c nb : Nat) : List Instr :=
  ([.mov32 .r10 (.imm 0)] : List Instr) ++ (List.range c).flatMap (packCoef ld d) ++
    ([.alu .add .rdi (.imm (BitVec.ofNat 32 (4 * c))), .alu .add .r8 (.imm (BitVec.ofNat 32 nb)),
      .alu .sub .rcx (.imm 1)] : List Instr)

/-! ### Four values at a time -/

/-- The number whose base-`2ᵈ` digits are the doublewords of `xmm0`, into
`r`. Uses `xmm1` and `r11`. -/
def packQuad (d : Nat) (r : Reg) : List Instr :=
  [xmov .xmm1 .xmm0, .xop (.shift .psrlq .xmm1 (BitVec.ofNat 8 (32 - d))), xb .por .xmm0 .xmm1, .movqR r .xmm0,
    xb .punpckhqdq .xmm0 .xmm0, .movqR .r11 .xmm0, .mov32 r (.reg r), .mov32 .r11 (.reg .r11),
    .shift .shl .r11 (2 * d), .alu .add r (.reg .r11)]

/-- The low `n` bytes of `r`, for `2 ≤ n ≤ 6`, to `[r8 + t]`. -/
def packStore (r : Reg) (t : Nat) : Nat → List Instr
  | 2 => [.store16 (at_ .r8 t) r]
  | 3 => [.store16 (at_ .r8 t) r, .shift .shr r 16, .store8 (at_ .r8 (t + 2)) r]
  | 4 => [.store32 (at_ .r8 t) r]
  | 5 => [.store32 (at_ .r8 t) r, .shift .shr r 32, .store8 (at_ .r8 (t + 4)) r]
  | _ => [.store32 (at_ .r8 t) r, .shift .shr r 32, .store16 (at_ .r8 (t + 4)) r]

/-- The `d` bytes of `r10 + 2⁴ᵈ · rax`, to `[r8]`. Uses `r11`. -/
def packJoin (d : Nat) : List Instr :=
  if d ≤ 8 then [.shift .shl .rax (4 * d), .alu .add .r10 (.reg .rax)] ++ packStore .r10 0 d
  else [.mov .r11 (.reg .rax), .shift .shl .r11 (4 * d), .alu .add .r10 (.reg .r11), .store (at_ .r8 0) .r10,
    .shift .shr .rax (64 - 4 * d)] ++ packStore .rax 8 (d - 8)

def packVec (vld : Nat → List Instr) (d : Nat) : List Instr :=
  vld 0 ++ packQuad d .r10 ++ vld 1 ++ packQuad d .rax ++ packJoin d ++
    ([.alu .add .rdi (.imm 32), .alu .add .r8 (.imm (BitVec.ofNat 32 d)), .alu .sub .rcx (.imm 1)] : List Instr)

/-- All the groups of eight, after `pre`. -/
def packVecLoop (pre : List Instr) (vld : Nat → List Instr) (d : Nat) : Prog isa :=
  .seq (.block (pre ++ ([.mov32 .rcx (.imm 32)] : List Instr))) (.loop (.block (packVec vld d)) .ne)

/-- All the groups. -/
def packLoop (ld : Nat → List Instr) (d c nb : Nat) : Prog isa :=
  .seq (.block [.mov32 .rcx (.imm (BitVec.ofNat 32 (256 / c)))]) (.loop (.block (packBody ld d c nb)) .ne)

/-! ## Unpacking -/

/-- The bytes of the load of a field in a group of `nb` bytes. -/
def ldW (nb : Nat) : Nat := if 4 ≤ nb then 4 else 2

/-- The byte of the group the load of field `j` starts at: the one the field
starts in, unless the load would then run past the group's end. -/
def ldOff (d nb j : Nat) : Nat := min (d * j / 8) (nb - ldW nb)

/-- Field `j` of the group into `rax`. -/
def ldField (d nb j : Nat) : List Instr :=
  (if 4 ≤ nb then [.mov32 .rax (.mem (at_ .rdi (ldOff d nb j)))] else [.movzx16 .rax (at_ .rdi (ldOff d nb j))]) ++
    ((if d * j - 8 * ldOff d nb j = 0 then [] else [.shift32 .shr .rax (d * j - 8 * ldOff d nb j)]) ++
      ([.alu32 .and .rax (.imm (BitVec.ofNat 32 (2 ^ d - 1)))] : List Instr))

/-- Field `j` of the group: its value into `rax`, and `fin j`. -/
def unpackCoef (fin : Nat → List Instr) (d nb j : Nat) : List Instr := ldField d nb j ++ fin j

def unpackBody (fin : Nat → List Instr) (d c nb : Nat) : List Instr :=
  (List.range c).flatMap (unpackCoef fin d nb) ++
    ([.alu .add .rdi (.imm (BitVec.ofNat 32 nb)), .alu .add .rsi (.imm (BitVec.ofNat 32 (4 * c))),
      .alu .sub .rcx (.imm 1)] : List Instr)

/-- All the groups. -/
def unpackLoop (fin : Nat → List Instr) (d c nb : Nat) : Prog isa :=
  .seq (.block [.mov32 .rcx (.imm (BitVec.ofNat 32 (256 / c)))]) (.loop (.block (unpackBody fin d c nb)) .ne)

end VG.Impl.MlDsa.X86_64.Pack
