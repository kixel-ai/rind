module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Stream

/-!
# ML-DSA on x86-64: `vg_mldsa_hint_bit_pack` and `vg_mldsa_hint_bit_unpack`

They compute Algorithms 20 and 21 (the spec's `hintBitPack` and
`hintBitUnpack`). They may leak the hint, and branch and index memory on it;
each first zeroes its output, whose contents are then a function of the hint
alone.

* `hintBitPack(h = rdi, hlen = rsi, omega = edx, y = rcx, len = r8)`: zeroes
  the `len` bytes of `y`; then, with the index in `rax`, for each of the `k`
  polynomials, 16 coefficients at a time (`rdi` walking the words, `rsi`
  counting those left down), stores the positions of those that are not 0 to
  `y[index]`, with a branch only where a group has more than one. A group with
  none also stores a byte at the index, which may be the first of the counts'
  (`y[ω]`), so the counts are kept in `r9` and written last.
* `hintBitUnpack(y = rdi, len = rsi, omega = edx, h = rcx, hlen = r8)`:
  zeroes the `hlen` words of `h`; then, with the index in `rax`, for each of
  the `k` polynomials (`r10` counting down; `r9` pointing at `y[ω + i]`, and
  `rcx` at polynomial `i` of `h`), checks the bound `y[ω + i]` (in `r11`)
  against the index and `ω`, and sets the coefficients `y[index]` of the
  polynomial up to it (in `rsi`), each but the first after checking that it
  is greater than the previous one (in `r8`); then checks that the bytes
  from the index up to `ω` are zero. A failed check sets the index to 256
  (more than `ω`, and than any byte), which ends the loop it is in and skips
  the rest; the return value is 1 if the index is at most `ω`, 0 otherwise.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Pack

open VG.X86_64

/-- `[b + i + d]`. -/
def atIdx (b i : Reg) (scale : Nat := 1) (d : Int := 0) : MemOp := { base := b, index := some i, scale, disp := d }

/-! ## `vg_mldsa_hint_bit_pack` -/

/-- Zero the `len` bytes of `y` (48 to 96): `rdx` is then `y + len - 48`,
and the index `rax` 0. -/
def hbpZero : Prog isa :=
  .block [.mov .rdx (.reg .rcx), .alu .add .rdx (.reg .r8), .alu .sub .rdx (.imm 48), .mov32 .rax (.imm 0),
    .xop (.movq .xmm0 .rax), .movdquStore (at_ .rcx 0) .xmm0, .movdquStore (at_ .rcx 16) .xmm0, .movdquStore (at_ .rcx 32) .xmm0,
    .movdquStore (at_ .rdx 0) .xmm0, .movdquStore (at_ .rdx 16) .xmm0, .movdquStore (at_ .rdx 32) .xmm0]

/-- The constants of `hbpMask`: 0, and the words `0x1001` and `0x00FF`. The
counts `r9` are 0. -/
def hbpConsts : List Instr :=
  [.xop (.movq .xmm0 .rax), .movImm64 .r8 0x1001100110011001, .xop (.movq .xmm4 .r8),
    .xop (.bin .punpcklqdq .xmm4 .xmm4), .movImm64 .r8 0x00FF00FF00FF00FF, .xop (.movq .xmm5 .r8),
    .xop (.bin .punpcklqdq .xmm5 .xmm5), .mov32 .r9 (.imm 0)]

/-- Which of the 16 coefficients at `rdi` are not 0: bit `4 c` of `r10`, for
coefficient `c`. -/
def hbpMask : List Instr :=
  [.movdquLoad .xmm1 (at_ .rdi 0), .movdquLoad .xmm2 (at_ .rdi 16), .movdquLoad .xmm3 (at_ .rdi 32),
    .xop (.bin .pcmpeqd .xmm1 .xmm0), .xop (.bin .pcmpeqd .xmm2 .xmm0), .xop (.bin .pcmpeqd .xmm3 .xmm0),
    .xop (.bin .packssdw .xmm1 .xmm2), .movdquLoad .xmm2 (at_ .rdi 48), .xop (.bin .pcmpeqd .xmm2 .xmm0),
    .xop (.bin .packssdw .xmm3 .xmm2), .xop (.bin .packsswb .xmm1 .xmm3), .xop (.bin .pandn .xmm1 .xmm4),
    .xop (.bin .movdqa .xmm2 .xmm1), .xop (.shift .psrlw .xmm2 8), .xop (.bin .por .xmm1 .xmm2),
    .xop (.bin .pand .xmm1 .xmm5), .xop (.bin .packsswb .xmm1 .xmm1), .movqR .r10 .xmm1]

/-- The lowest coefficient `c` in `r10`: `y[index] ← j + c` (its low byte is
`c - rsi`'s), the index is incremented, and `c` leaves `r10`. If there is
none, it stores a byte that is written again later. -/
def hbpPos : List Instr :=
  [.mov .r11 (.reg .r10), .alu .sub .r11 (.imm 1), .alu .and .r11 (.reg .r10), .alu .xor .r10 (.reg .r11),
    .movImm64 .r8 0x0123456789ABCDEF, .imul .r8 .r10, .shift .shr .r8 60, .alu .sub .r8 (.reg .rsi),
    .store8 (atIdx .rcx .rax) .r8, .alu .cmp .r10 (.imm 1), .alu .sbb .rax (.imm (-1)), .mov .r10 (.reg .r11),
    .alu .cmp .r10 (.imm 0)]

/-- The 16 coefficients at `rdi`. -/
def hbpGroup : Prog isa :=
  .seq (.block hbpMask) (.seq (.loop (.block hbpPos) .ne)
    (.block [.alu .add .rdi (.imm 64), .alu .sub .rsi (.imm 16), .mov32 .r8 (.reg .rsi), .alu32 .and .r8 (.imm 255)]))

/-- Polynomial `i`: its coefficients, then the index as the next byte of the
counts `r9`. -/
def hbpPoly : Prog isa :=
  .seq (.loop hbpGroup .ne) (.block [.alu .or .r9 (.reg .rax), .shift .ror .r9 8, .alu .cmp .rsi (.imm 0)])

/-- The byte at the index, which is past the last position, is 0 again, and
the counts are the last `k` bytes of `y`. -/
def hbpEnd : List Instr :=
  [.mov32 .r8 (.imm 0), .store8 (atIdx .rcx .rax) .r8, .alu .or .r9 (.mem (at_ .rdx 40)), .store (at_ .rdx 40) .r9]

def hintBitPack : Prog isa :=
  .seq hbpZero (.seq (.seq (.block hbpConsts) (.loop hbpPoly .ne)) (.block hbpEnd))

/-! ## `vg_mldsa_hint_bit_unpack` -/

/-- The `64 r10` bytes from `r9` zeroed, with `xmm0` = 0. -/
def zeroBlocks : Prog isa :=
  .loop (.block [.movdquStore (at_ .r9 0) .xmm0, .movdquStore (at_ .r9 16) .xmm0, .movdquStore (at_ .r9 32) .xmm0,
    .movdquStore (at_ .r9 48) .xmm0, .alu .add .r9 (.imm 64), .alu .sub .r10 (.imm 1)]) .ne

/-- Zero the `hlen` words of `h`, 16 at a time; `rax` is then 0. -/
def hbuZero : Prog isa :=
  .seq (.block [.mov32 .rdx (.reg .rdx), .mov32 .rax (.imm 0), .mov .r9 (.reg .rcx), .mov .r10 (.reg .r8),
      .shift .shr .r10 4, .xop (.bin .pxor .xmm0 .xmm0)]) zeroBlocks

/-- A failed check: the index becomes 256. -/
def hbuFail : Prog isa := .block [.mov32 .rax (.imm 256)]

/-- Set coefficient `y[index]` (in `rsi`) of the polynomial at `rcx`, and
increment the index. -/
def hbuSet : List Instr :=
  [.mov32 .r8 (.imm 1), .store32 (atIdx .rcx .rsi 4) .r8, .alu .add .rax (.imm 1)]

/-- A coefficient after the first: `y[index - 1] < y[index]`, or fail. -/
def hbuNext : Prog isa :=
  .seq (.block [.movzx8 .r8 (atIdx .rdi .rax 1 (-1)), .movzx8 .rsi (atIdx .rdi .rax), .alu .cmp .r8 (.reg .rsi)])
    (.seq (.ite .b (.block hbuSet) hbuFail) (.block [.alu .cmp .rax (.reg .r11)]))

/-- The coefficients of the polynomial, while the index is less than the
bound `r11`: the first, then the others. -/
def hbuCoefs : Prog isa :=
  .seq (.block [.alu .cmp .rax (.reg .r11)])
    (.ite .b
      (.seq (.block (([.movzx8 .rsi (atIdx .rdi .rax)] : List Instr) ++ hbuSet ++ ([.alu .cmp .rax (.reg .r11)] : List Instr)))
        (.ite .b (.loop hbuNext .b) (.block [])))
      (.block []))

/-- Polynomial `i`, unless a check failed: the bound `y[ω + i]`, checked, and
the coefficients up to it. -/
def hbuPoly : Prog isa :=
  .seq (.block [.alu .cmp .rdx (.reg .rax)])
    (.ite .ae
      (.seq (.block [.movzx8 .r11 (at_ .r9 0), .alu .cmp .r11 (.reg .rax)])
        (.ite .b hbuFail (.seq (.block [.alu .cmp .rdx (.reg .r11)]) (.ite .b hbuFail hbuCoefs))))
      (.block []))

/-- The `k = len - ω` polynomials, from `r9 = y + ω`. -/
def hbuMain : Prog isa :=
  .seq (.block [.mov .r9 (.reg .rdi), .alu .add .r9 (.reg .rdx), .mov .r10 (.reg .rsi), .alu .sub .r10 (.reg .rdx)])
    (.loop (.seq hbuPoly (.block [.alu .add .r9 (.imm 1), .alu .add .rcx (.imm 1024), .alu .sub .r10 (.imm 1)])) .ne)

/-- The bytes from the index up to `ω` are zero, or fail. -/
def hbuTrail : Prog isa :=
  .seq (.block [.alu .cmp .rax (.reg .rdx)])
    (.ite .b
      (.loop (.seq (.block [.movzx8 .r8 (atIdx .rdi .rax), .alu32 .cmp .r8 (.imm 0)])
        (.seq (.ite .ne hbuFail (.block [.alu .add .rax (.imm 1)])) (.block [.alu .cmp .rax (.reg .rdx)]))) .b)
      (.block []))

/-- `eax ← 1` if the index is at most `ω`, 0 otherwise. -/
def hbuRet : List Instr := [.alu .cmp .rdx (.reg .rax), .mov32 .rax (.imm 1), .alu32 .sbb .rax (.imm 0)]

def hintBitUnpack : Prog isa := .seq hbuZero (.seq hbuMain (.seq hbuTrail (.block hbuRet)))

end VG.Impl.MlDsa.X86_64.Pack
