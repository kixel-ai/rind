-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.AArch64
@[expose] public section

/-! s2n-bignum's `bignum_modinv.S` as a structured inline block. -/

namespace Rind.AArch64.BignumModinv
open VG

/-- The initial copy of the inputs into the working buffers. -/
def copyLoop : Prog isa :=
  .seq (.block [.movZero .x10])
    (.loop (.block [
      .ldrRegShl .x11 .x2 .x10, .ldrRegShl .x12 .x3 .x10,
      .strRegShl .x11 .x21 .x10, .strRegShl .x12 .x22 .x10,
      .strRegShl .x12 .x4 .x10, .strZeroRegShl .x1 .x10,
      .vg (.addImm .x .x10 .x10 1), .cmpReg .x10 .x0
    ]) (.flags .lo))

/-- Selects the upper and lower proxies for the inner loop. -/
def topLoop : Prog isa :=
  .seq (.block [.movZero .x13, .movZero .x15, .movZero .x14, .movZero .x16,
    .movZero .x19, .movZero .x10])
    (.loop (.block [
      .ldrRegShl .x11 .x21 .x10, .ldrRegShl .x12 .x22 .x10,
      .vg (.logic .orr .x .x17 .x11 .x12), .cmpZr .x17,
      .vg (.logic .and .x .x17 .x19 .x13), .vg (.cselc .x .x15 .x17 .x15 .ne),
      .vg (.logic .and .x .x17 .x19 .x14), .vg (.cselc .x .x16 .x17 .x16 .ne),
      .vg (.cselc .x .x13 .x11 .x13 .ne), .vg (.cselc .x .x14 .x12 .x14 .ne),
      .csetmNe .x19, .vg (.addImm .x .x10 .x10 1), .cmpReg .x10 .x5
    ]) (.flags .lo))

/-- One fixed 58-step binary-GCD update. -/
def innerLoop : Prog isa :=
  .seq (.block [.vg (.movz .x .x6 1 0), .movZero .x7, .movZero .x8,
    .vg (.movz .x .x9 1 0), .vg (.movz .x .x10 58 0),
    .tstBit .x15 0])
    (.loop (.block [
      .cselZr .x11 .x14 .ne, .cselZr .x12 .x16 .ne,
      .cselZr .x17 .x8 .ne, .cselZr .x19 .x9 .ne,
      .ccmpReg .x13 .x14 2 .ne,
      .vg (.sub .x .x11 .x13 .x11), .vg (.sub .x .x12 .x15 .x12),
      .vg (.cselc .x .x14 .x14 .x13 .hs), .vg (.csneg .x .x11 .x11 .x11 .hs),
      .vg (.cselc .x .x16 .x16 .x15 .hs), .vg (.csneg .x .x15 .x12 .x12 .hs),
      .vg (.cselc .x .x8 .x8 .x6 .hs), .vg (.cselc .x .x9 .x9 .x7 .hs),
      .tstBit .x12 1,
      .vg (.add .x .x6 .x6 .x17), .vg (.add .x .x7 .x7 .x19),
      .vg (.lsr .x .x13 .x11 1), .vg (.lsr .x .x15 .x15 1),
      .vg (.add .x .x8 .x8 .x8), .vg (.add .x .x9 .x9 .x9),
      .vg (.subImm .x .x10 .x10 1)
    ]) (.vg (.nonzero .x .x10)))

/-- Updates the congruence buffers and shifts by six bits. -/
def congruenceLoop : Prog isa :=
  .seq (.block [.movZero .x13, .movZero .x14, .movZero .x17, .movZero .x19,
    .movZero .x10])
    (.loop (.block [
      .ldrRegShl .x11 .x4 .x10, .ldrRegShl .x12 .x1 .x10,
      .vg (.mul .x .x15 .x6 .x11), .vg (.mul .x .x16 .x7 .x12),
      .vg (.adds .x .x15 .x15 .x13), .vg (.umulh .x13 .x6 .x11), .adcZr .x13 .x13,
      .vg (.adds .x .x15 .x15 .x16), .vg (.extr .x .x17 .x15 .x17 58),
      .strRegShl .x17 .x4 .x10, .movReg .x17 .x15,
      .vg (.umulh .x15 .x7 .x12), .vg (.adc .x .x13 .x13 .x15),
      .vg (.mul .x .x15 .x8 .x11), .vg (.mul .x .x16 .x9 .x12),
      .vg (.adds .x .x15 .x15 .x14), .vg (.umulh .x14 .x8 .x11), .adcZr .x14 .x14,
      .vg (.adds .x .x15 .x15 .x16), .vg (.extr .x .x19 .x15 .x19 58),
      .strRegShl .x19 .x1 .x10, .movReg .x19 .x15,
      .vg (.umulh .x15 .x9 .x12), .vg (.adc .x .x14 .x14 .x15),
      .vg (.addImm .x .x10 .x10 1), .cmpReg .x10 .x0
    ]) (.flags .lo))

/-- One Montgomery reduction and its conditional correction. -/
def montLoop (buf hi : VG.AArch64.Reg) : Prog isa :=
  .seq (.block [
    .vg (.ldr .x .x11 buf 0), .vg (.mul .x .x17 .x11 .x20),
    .vg (.ldr .x .x12 .x3 0), .vg (.mul .x .x15 .x17 .x12),
    .vg (.umulh .x16 .x17 .x12), .vg (.adds .x .x11 .x11 .x15),
    .vg (.movz .x .x10 1 0),
    .vg (.subImm .x .x11 .x0 1)
  ])
  (.seq (.ite (.vg (.zero .x .x11)) (.block [])
    (.loop (.block [
      .ldrRegShl .x11 .x3 .x10, .ldrRegShl .x12 buf .x10,
      .vg (.mul .x .x15 .x17 .x11), .vg (.adcs .x .x12 .x12 .x16),
      .vg (.umulh .x16 .x17 .x11), .adcZr .x16 .x16,
      .vg (.adds .x .x12 .x12 .x15), .vg (.subImm .x .x15 .x10 1),
      .strRegShl .x12 buf .x15, .vg (.addImm .x .x10 .x10 1),
      .vg (.sub .x .x11 .x10 .x0)
    ]) (.vg (.nonzero .x .x11))))
    (.block [.vg (.adcs .x .x16 .x16 hi), .adcZero hi,
      .vg (.subImm .x .x15 .x10 1), .strRegShl .x16 buf .x15]))

/-- Conditionally subtracts the modulus from one buffer. -/
def correction (buf hi : VG.AArch64.Reg) : Prog isa :=
  .seq (.block [.subsZeros .x10])
    (.seq (.loop (.block [
      .ldrRegShl .x11 buf .x10, .ldrRegShl .x12 .x3 .x10,
      .sbcsCmp .x11 .x12, .vg (.addImm .x .x10 .x10 1),
      .vg (.sub .x .x11 .x10 .x0)
    ]) (.vg (.nonzero .x .x11)))
      (.seq (.block [.sbcsFlags hi, .csetmCs hi, .subsZeros .x10])
        (.loop (.block [
          .ldrRegShl .x11 buf .x10, .ldrRegShl .x12 .x3 .x10,
          .vg (.logic .and .x .x12 .x12 hi), .vg (.sbcs .x .x11 .x11 .x12),
          .strRegShl .x11 buf .x10, .vg (.addImm .x .x10 .x10 1),
          .vg (.sub .x .x11 .x10 .x0)
        ]) (.vg (.nonzero .x .x11)))))

/-- Computes the cross products for the next outer iteration. -/
def crossLoop : Prog isa :=
  .seq (.block [.movZero .x13, .movZero .x14, .movZero .x17, .movZero .x19,
    .movZero .x10])
    (.loop (.block [
      .ldrRegShl .x11 .x21 .x10, .ldrRegShl .x12 .x22 .x10,
      .vg (.mul .x .x15 .x6 .x11), .vg (.mul .x .x16 .x7 .x12),
      .vg (.adds .x .x15 .x15 .x13), .vg (.umulh .x13 .x6 .x11), .adcZr .x13 .x13,
      .vg (.subs .x .x15 .x15 .x16), .strRegShl .x15 .x21 .x10,
      .vg (.umulh .x15 .x7 .x12), .vg (.sub .x .x17 .x15 .x17),
      .vg (.sbcs .x .x13 .x13 .x17), .csetmCc .x17,
      .vg (.mul .x .x15 .x8 .x11), .vg (.mul .x .x16 .x9 .x12),
      .vg (.adds .x .x15 .x15 .x14), .vg (.umulh .x14 .x8 .x11), .adcZr .x14 .x14,
      .vg (.subs .x .x15 .x15 .x16), .strRegShl .x15 .x22 .x10,
      .vg (.umulh .x15 .x9 .x12), .vg (.sub .x .x19 .x15 .x19),
      .vg (.sbcs .x .x14 .x14 .x19), .csetmCc .x19,
      .vg (.addImm .x .x10 .x10 1), .cmpReg .x10 .x5
    ]) (.flags .lo))

/-- Negates and shifts one signed cross-product result by 58 bits. -/
def negShiftLoop (buf sign : VG.AArch64.Reg) : Prog isa :=
  .loop (.block [
    .vg (.addImm .x .x11 .x10 8), .ldrReg .x12 (.reg buf) .x11,
    .vg (.extr .x .x15 .x12 .x15 58), .vg (.logic .eor .x .x15 .x15 sign),
    .adcsZr .x15 .x15, .strReg .x15 buf .x10, .movReg .x15 .x12,
    .vg (.addImm .x .x10 .x10 8), .vg (.subImm .x .x6 .x6 1)
  ]) (.vg (.nonzero .x .x6))

def negShift (buf hi sign : VG.AArch64.Reg) : Prog isa :=
  .seq (.block [.addsFlags sign sign, .vg (.ldr .x .x15 buf 0),
    .movZero .x10, .vg (.subImm .x .x6 .x5 1)])
    (.seq (.ite (.vg (.zero .x .x6)) (.block []) (negShiftLoop buf sign))
      (.block [
        .vg (.extr .x .x15 hi .x15 58), .vg (.logic .eor .x .x15 .x15 sign),
        .adcsZr .x15 .x15, .strReg .x15 buf .x10
      ]))

/-- Conditionally negates a buffer modulo the modulus. -/
def flipLoop (buf sign : VG.AArch64.Reg) : Prog isa :=
  .seq (.block [.movZero .x10, .addsFlags sign sign])
    (.loop (.block [
      .ldrRegShl .x11 .x3 .x10, .ldrRegShl .x12 buf .x10,
      .vg (.logic .and .x .x11 .x11 sign), .vg (.logic .eor .x .x12 .x12 sign),
      .vg (.adcs .x .x11 .x11 .x12), .strRegShl .x11 buf .x10,
      .vg (.addImm .x .x10 .x10 1), .vg (.sub .x .x11 .x10 .x0)
    ]) (.vg (.nonzero .x .x11)))

/-- The reduction, cross update and sign correction after the inner loop. -/
def postLoop : Prog isa :=
  let tail := .seq (flipLoop .x1 .x19) (.block [.subsImm .x2 .x2 58])
  let tail := .seq (.block [.mvnReg .x19 .x19]) tail
  let tail := .seq (flipLoop .x4 .x17) tail
  let tail := .seq (negShift .x22 .x14 .x19) tail
  let tail := .seq (negShift .x21 .x13 .x17) tail
  let tail := .seq crossLoop tail
  let tail := .seq (correction .x1 .x14) tail
  let tail := .seq (montLoop .x1 .x14) tail
  let tail := .seq (correction .x4 .x13) tail
  let tail := .seq (montLoop .x4 .x13) tail
  .seq congruenceLoop (.seq (.block [
    .vg (.extr .x .x13 .x13 .x17 58), .vg (.extr .x .x14 .x14 .x19 58)
  ]) tail)

/-- One outer-loop iteration. -/
def outerBody : Prog isa :=
  .seq (.block [
    .vg (.addImm .x .x10 .x2 63), .vg (.lsr .x .x5 .x10 6),
    .cmpReg .x5 .x0, .vg (.cselc .x .x5 .x0 .x5 .hs)
  ])
    (.seq topLoop (.seq (.block [
      .vg (.logic .orr .x .x11 .x13 .x14), .vg (.clz .x .x12 .x11),
      Rind.AArch64.Instr.negs .x17 .x12, .lslv .x13 .x13 .x12,
      .cselZr .x15 .x15 .ne, .lslv .x14 .x14 .x12,
      .cselZr .x16 .x16 .ne, .lsrv .x15 .x15 .x17,
      .lsrv .x16 .x16 .x17, .vg (.logic .orr .x .x13 .x13 .x15),
      .vg (.logic .orr .x .x14 .x14 .x16),
      .vg (.ldr .x .x15 .x21 0), .vg (.ldr .x .x16 .x22 0)
    ])
      (.seq innerLoop postLoop)))

/-- The initial inverse of the low word of the modulus. -/
def inverse : List Instr := [
  .vg (.lsl .x .x20 .x11 2), .vg (.sub .x .x20 .x11 .x20), .eorImm .x20 .x20 1 63,
  .vg (.movz .x .x12 1 0), .vg (.madd .x .x12 .x11 .x20 .x12),
  .vg (.mul .x .x11 .x12 .x12), .vg (.madd .x .x20 .x12 .x20 .x20),
  .vg (.mul .x .x12 .x11 .x11), .vg (.madd .x .x20 .x11 .x20 .x20),
  .vg (.mul .x .x11 .x12 .x12), .vg (.madd .x .x20 .x12 .x20 .x20),
  .vg (.madd .x .x20 .x11 .x20 .x20)
]

/-- The complete structured block. -/
def progBody : Prog isa :=
  .seq (.block [
    .vg (.lsl .x .x10 .x0 3), .vg (.add .x .x21 .x4 .x10),
    .vg (.add .x .x22 .x21 .x10)
  ])
    (.seq copyLoop
      (.seq (.block ([
        .vg (.ldr .x .x11 .x4 0), .vg (.subImm .x .x12 .x11 1),
        .vg (.str .x .x12 .x4 0)
      ] ++ inverse ++ [
        .vg (.lsl .x .x2 .x0 7)
      ]))
        (.loop outerBody (.flags .hi))))

def prog : Prog isa :=
  .seq (.block [.savePair .x19 .x20, .savePair .x21 .x22])
    (.seq (.ite (.vg (.zero .x .x0)) (.block []) progBody)
      (.block [.restorePair .x21 .x22, .restorePair .x19 .x20]))

end Rind.AArch64.BignumModinv
