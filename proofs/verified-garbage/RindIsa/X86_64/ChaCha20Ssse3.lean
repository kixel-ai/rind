-- Copyright 2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-! The final partial-block loop of aws-lc's four-way SSSE3 ChaCha20. -/

namespace Rind.X86_64.ChaCha20Ssse3

open VG VG.X86_64

/-- XOR the next input and keystream bytes, store their XOR, and advance. -/
def tailStep : List Instr :=
  [.vg (.movzx8 .rax { base := .rsi, index := some .r10 }),
   .vg (.movzx8 .rcx { base := .rsp, index := some .r10 }),
   .lea .r10 { base := .r10, disp := 1 },
   .vg (.alu32 .xor .rax (.reg .rcx)),
   .vg (.store8 { base := .rdi, index := some .r10, disp := -1 } .rax),
   .dec .rdx]

/-- The loop at `.Lchacha_oop_tail4x`, up to the stack restoration. -/
def tail : Prog isa := .loop (.block tailStep) (.vg .ne)

-- The Linux assembly from the tail label through JNZ, before restoring RSP.
example : layout tail 0 = some
  ([0x42, 0x0f, 0xb6, 0x04, 0x16, 0x42, 0x0f, 0xb6, 0x0c, 0x14,
    0x4d, 0x8d, 0x52, 0x01, 0x31, 0xc8, 0x42, 0x88, 0x44, 0x17, 0xff,
    0x48, 0xff, 0xca, 0x75, 0xe6], []) := by decide +kernel

end Rind.X86_64.ChaCha20Ssse3
