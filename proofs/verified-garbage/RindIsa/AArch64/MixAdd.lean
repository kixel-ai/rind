-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.AArch64
@[expose] public section

/-! The P-256 mixed addition in the inline Rust block. Each location
indexes a pair of 64-bit limbs. P-384 uses the upstream strong theorem. -/

namespace Rind.AArch64.MixAdd
open VG VG.AArch64

inductive Curve | p256
  deriving DecidableEq, Repr

def Curve.width : Curve → Nat | .p256 => 2
def Curve.dst : Curve → Reg | .p256 => .x15
def Curve.jac : Curve → Reg | .p256 => .x16
def Curve.aff : Curve → Reg | .p256 => .x17

inductive Space | jac | aff | tmp | out
  deriving DecidableEq, Repr

structure Loc where
  space : Space
  index : Nat
  deriving DecidableEq, Repr

def Loc.next (l : Loc) (n : Nat) : Loc := { l with index := l.index + n }

/-- The register instructions of the field operations. The destination is
supplied separately. Comparisons and SBCS to XZR only write flags. -/
inductive Alu
  | add (n m : Reg) | adds (n m : Reg) | addsLsl (n m : Reg) | addsOne (n : Reg)
  | adc (n m : Reg) | adcs (n m : Reg) | adcZr (n : Reg) | adcsZr (n : Reg) | adcZero
  | subs (n m : Reg) | sbcs (n m : Reg) | sbc (n m : Reg) | sbcsZr (n : Reg) | sbcZr (n : Reg)
  | sbcsFlags | cmpZr | csetCs | csetmCc
  | lsr (n : Reg) | lsl (n : Reg)
  | mul (n m : Reg) | umulh (n m : Reg) | logic (op : LogicOp) (n m : Reg)
  | movn (imm : BitVec 16) | movOne | mask (imms : Fin 63) (rot : Fin 64)
  | csel (n m : Reg) (cc : CondCode) | cselZr (n : Reg) (cc : CondCode)
  | cselZeroLeft (m : Reg) (cc : CondCode)
  deriving Repr

def Alu.ins (d : Reg) : Alu → Instr
  | .add n m => .vg (.add .x d n m)
  | .adds n m => .vg (.adds .x d n m)
  | .addsLsl n m => .addsLsl d n m 32
  | .addsOne n => .addsImm d n 1
  | .adc n m => .vg (.adc .x d n m)
  | .adcs n m => .vg (.adcs .x d n m)
  | .adcZr n => .adcZr d n
  | .adcsZr n => .adcsZr d n
  | .adcZero => .adcZero d
  | .subs n m => .vg (.subs .x d n m)
  | .sbcs n m => .vg (.sbcs .x d n m)
  | .sbc n m => .vg (.sbc .x d n m)
  | .sbcsZr n => .sbcsZr d n
  | .sbcZr n => .sbcZr d n
  | .sbcsFlags => .sbcsFlags d
  | .cmpZr => .cmpZr d
  | .csetCs => .csetCs d
  | .csetmCc => .csetmCc d
  | .lsr n => .vg (.lsr .x d n 32)
  | .lsl n => .vg (.lsl .x d n 32)
  | .mul n m => .vg (.mul .x d n m)
  | .umulh n m => .vg (.umulh d n m)
  | .logic op n m => .vg (.logic op .x d n m)
  | .movn imm => .movn d imm
  | .movOne => .vg (.movz .x d 1 0)
  | .mask len rot => .movMask d len rot
  | .csel n m cc => .vg (.cselc .x d n m cc)
  | .cselZr n cc => .cselZr d n cc
  | .cselZeroLeft m cc => .cselZeroLeft d m cc

inductive Op
  | calc (d : Reg) (op : Alu)
  | load (t u : Reg) (l : Loc)
  | store (t u : Reg) (l : Loc)
  deriving Repr

def Space.base (c : Curve) : (k : Space) → k ≠ .tmp → Reg
  | .jac, _ => c.jac
  | .aff, _ => c.aff
  | .out, _ => c.dst
  | .tmp, h => False.elim (h rfl)

def Op.ins (c : Curve) : Op → Instr
  | .calc d op => op.ins d
  | .load t u l =>
    if h : l.space = .tmp then .ldpSp t u (Fin.ofNat 64 (2 * l.index))
    else .vg (.ldp t u (l.space.base c h) (16 * l.index))
  | .store t u l =>
    if h : l.space = .tmp then .stpSp t u (Fin.ofNat 64 (2 * l.index))
    else .vg (.stp t u (l.space.base c h) (16 * l.index))

namespace P256

def almostSquare (dst a : Loc) : List Op := [
  .load .x2 .x3 a, .calc .x9 (.mul .x2 .x3), .calc .x10 (.umulh .x2 .x3), .load .x4 .x5 (a.next 1),
  .calc .x11 (.mul .x2 .x5), .calc .x12 (.umulh .x2 .x5), .calc .x6 (.mul .x2 .x4),
  .calc .x7 (.umulh .x2 .x4), .calc .x10 (.adds .x10 .x6), .calc .x11 (.adcs .x11 .x7),
  .calc .x6 (.mul .x3 .x4), .calc .x7 (.umulh .x3 .x4), .calc .x7 (.adcZr .x7),
  .calc .x11 (.adds .x11 .x6), .calc .x13 (.mul .x4 .x5), .calc .x14 (.umulh .x4 .x5),
  .calc .x12 (.adcs .x12 .x7), .calc .x6 (.mul .x3 .x5), .calc .x7 (.umulh .x3 .x5),
  .calc .x7 (.adcZr .x7), .calc .x12 (.adds .x12 .x6), .calc .x13 (.adcs .x13 .x7),
  .calc .x14 (.adcZr .x14), .calc .x9 (.adds .x9 .x9), .calc .x10 (.adcs .x10 .x10),
  .calc .x11 (.adcs .x11 .x11), .calc .x12 (.adcs .x12 .x12), .calc .x13 (.adcs .x13 .x13),
  .calc .x14 (.adcs .x14 .x14), .calc .x7 .csetCs, .calc .x6 (.umulh .x2 .x2), .calc .x8 (.mul .x2 .x2),
  .calc .x9 (.adds .x9 .x6), .calc .x6 (.mul .x3 .x3), .calc .x10 (.adcs .x10 .x6),
  .calc .x6 (.umulh .x3 .x3), .calc .x11 (.adcs .x11 .x6), .calc .x6 (.mul .x4 .x4),
  .calc .x12 (.adcs .x12 .x6), .calc .x6 (.umulh .x4 .x4), .calc .x13 (.adcs .x13 .x6),
  .calc .x6 (.mul .x5 .x5), .calc .x14 (.adcs .x14 .x6), .calc .x6 (.umulh .x5 .x5),
  .calc .x7 (.adc .x7 .x6), .calc .x9 (.addsLsl .x9 .x8), .calc .x3 (.lsr .x8),
  .calc .x10 (.adcs .x10 .x3), .calc .x3 (.mask 32 32), .calc .x2 (.mul .x8 .x3),
  .calc .x8 (.umulh .x8 .x3), .calc .x11 (.adcs .x11 .x2), .calc .x8 (.adcZr .x8),
  .calc .x10 (.addsLsl .x10 .x9), .calc .x3 (.lsr .x9), .calc .x11 (.adcs .x11 .x3),
  .calc .x3 (.mask 32 32), .calc .x2 (.mul .x9 .x3), .calc .x9 (.umulh .x9 .x3),
  .calc .x8 (.adcs .x8 .x2), .calc .x9 (.adcZr .x9), .calc .x11 (.addsLsl .x11 .x10),
  .calc .x3 (.lsr .x10), .calc .x8 (.adcs .x8 .x3), .calc .x3 (.mask 32 32), .calc .x2 (.mul .x10 .x3),
  .calc .x10 (.umulh .x10 .x3), .calc .x9 (.adcs .x9 .x2), .calc .x10 (.adcZr .x10),
  .calc .x8 (.addsLsl .x8 .x11), .calc .x3 (.lsr .x11), .calc .x9 (.adcs .x9 .x3),
  .calc .x3 (.mask 32 32), .calc .x2 (.mul .x11 .x3), .calc .x11 (.umulh .x11 .x3),
  .calc .x10 (.adcs .x10 .x2), .calc .x11 (.adcZr .x11), .calc .x8 (.adds .x8 .x12),
  .calc .x9 (.adcs .x9 .x13), .calc .x10 (.adcs .x10 .x14), .calc .x11 (.adcs .x11 .x7),
  .calc .x2 (.movn 0), .calc .x2 (.cselZeroLeft .x2 .lo), .calc .x3 (.mask 31 0),
  .calc .x3 (.cselZeroLeft .x3 .lo), .calc .x5 (.mask 32 32), .calc .x5 (.cselZeroLeft .x5 .lo),
  .calc .x8 (.subs .x8 .x2), .calc .x9 (.sbcs .x9 .x3), .calc .x10 (.sbcsZr .x10),
  .calc .x11 (.sbc .x11 .x5), .store .x8 .x9 dst, .store .x10 .x11 (dst.next 1)]

def multiply (dst a b : Loc) : List Op := [
  .load .x3 .x4 a, .load .x7 .x8 b, .calc .x12 (.mul .x3 .x7), .calc .x13 (.umulh .x3 .x7),
  .calc .x11 (.mul .x3 .x8), .calc .x14 (.umulh .x3 .x8), .calc .x13 (.adds .x13 .x11),
  .load .x9 .x10 (b.next 1), .calc .x11 (.mul .x3 .x9), .calc .x0 (.umulh .x3 .x9),
  .calc .x14 (.adcs .x14 .x11), .calc .x11 (.mul .x3 .x10), .calc .x1 (.umulh .x3 .x10),
  .calc .x0 (.adcs .x0 .x11), .calc .x1 (.adcZr .x1), .load .x5 .x6 (a.next 1), .calc .x11 (.mul .x4 .x7),
  .calc .x13 (.adds .x13 .x11), .calc .x11 (.mul .x4 .x8), .calc .x14 (.adcs .x14 .x11),
  .calc .x11 (.mul .x4 .x9), .calc .x0 (.adcs .x0 .x11), .calc .x11 (.mul .x4 .x10),
  .calc .x1 (.adcs .x1 .x11), .calc .x3 (.umulh .x4 .x10), .calc .x3 (.adcZr .x3),
  .calc .x11 (.umulh .x4 .x7), .calc .x14 (.adds .x14 .x11), .calc .x11 (.umulh .x4 .x8),
  .calc .x0 (.adcs .x0 .x11), .calc .x11 (.umulh .x4 .x9), .calc .x1 (.adcs .x1 .x11),
  .calc .x3 (.adcZr .x3), .calc .x11 (.mul .x5 .x7), .calc .x14 (.adds .x14 .x11),
  .calc .x11 (.mul .x5 .x8), .calc .x0 (.adcs .x0 .x11), .calc .x11 (.mul .x5 .x9),
  .calc .x1 (.adcs .x1 .x11), .calc .x11 (.mul .x5 .x10), .calc .x3 (.adcs .x3 .x11),
  .calc .x4 (.umulh .x5 .x10), .calc .x4 (.adcZr .x4), .calc .x11 (.umulh .x5 .x7),
  .calc .x0 (.adds .x0 .x11), .calc .x11 (.umulh .x5 .x8), .calc .x1 (.adcs .x1 .x11),
  .calc .x11 (.umulh .x5 .x9), .calc .x3 (.adcs .x3 .x11), .calc .x4 (.adcZr .x4),
  .calc .x11 (.mul .x6 .x7), .calc .x0 (.adds .x0 .x11), .calc .x11 (.mul .x6 .x8),
  .calc .x1 (.adcs .x1 .x11), .calc .x11 (.mul .x6 .x9), .calc .x3 (.adcs .x3 .x11),
  .calc .x11 (.mul .x6 .x10), .calc .x4 (.adcs .x4 .x11), .calc .x5 (.umulh .x6 .x10),
  .calc .x5 (.adcZr .x5), .calc .x10 (.mask 32 32), .calc .x13 (.addsLsl .x13 .x12),
  .calc .x11 (.lsr .x12), .calc .x14 (.adcs .x14 .x11), .calc .x11 (.mul .x12 .x10),
  .calc .x12 (.umulh .x12 .x10), .calc .x0 (.adcs .x0 .x11), .calc .x12 (.adcZr .x12),
  .calc .x11 (.umulh .x6 .x7), .calc .x1 (.adds .x1 .x11), .calc .x11 (.umulh .x6 .x8),
  .calc .x3 (.adcs .x3 .x11), .calc .x11 (.umulh .x6 .x9), .calc .x4 (.adcs .x4 .x11),
  .calc .x5 (.adcZr .x5), .calc .x14 (.addsLsl .x14 .x13), .calc .x11 (.lsr .x13),
  .calc .x0 (.adcs .x0 .x11), .calc .x11 (.mul .x13 .x10), .calc .x13 (.umulh .x13 .x10),
  .calc .x12 (.adcs .x12 .x11), .calc .x13 (.adcZr .x13), .calc .x0 (.addsLsl .x0 .x14),
  .calc .x11 (.lsr .x14), .calc .x12 (.adcs .x12 .x11), .calc .x11 (.mul .x14 .x10),
  .calc .x14 (.umulh .x14 .x10), .calc .x13 (.adcs .x13 .x11), .calc .x14 (.adcZr .x14),
  .calc .x12 (.addsLsl .x12 .x0), .calc .x11 (.lsr .x0), .calc .x13 (.adcs .x13 .x11),
  .calc .x11 (.mul .x0 .x10), .calc .x0 (.umulh .x0 .x10), .calc .x14 (.adcs .x14 .x11),
  .calc .x0 (.adcZr .x0), .calc .x12 (.adds .x12 .x1), .calc .x13 (.adcs .x13 .x3),
  .calc .x14 (.adcs .x14 .x4), .calc .x0 (.adcs .x0 .x5), .calc .x8 .csetCs, .calc .x11 (.mask 31 0),
  .calc .x1 (.addsOne .x12), .calc .x3 (.sbcs .x13 .x11), .calc .x4 (.sbcsZr .x14),
  .calc .x5 (.sbcs .x0 .x10), .calc .x8 .sbcsFlags, .calc .x12 (.csel .x12 .x1 .lo),
  .calc .x13 (.csel .x13 .x3 .lo), .calc .x14 (.csel .x14 .x4 .lo), .calc .x0 (.csel .x0 .x5 .lo),
  .store .x12 .x13 dst, .store .x14 .x0 (dst.next 1)]

def subtract (dst a b : Loc) : List Op := [
  .load .x5 .x6 a, .load .x4 .x3 b, .calc .x5 (.subs .x5 .x4), .calc .x6 (.sbcs .x6 .x3),
  .load .x7 .x8 (a.next 1), .load .x4 .x3 (b.next 1), .calc .x7 (.sbcs .x7 .x4),
  .calc .x8 (.sbcs .x8 .x3), .calc .x3 .csetmCc, .calc .x5 (.adds .x5 .x3), .calc .x4 (.mask 31 0),
  .calc .x4 (.logic .and .x4 .x3), .calc .x6 (.adcs .x6 .x4), .calc .x7 (.adcsZr .x7),
  .calc .x4 (.mask 32 32), .calc .x4 (.logic .and .x4 .x3), .calc .x8 (.adc .x8 .x4), .store .x5 .x6 dst,
  .store .x7 .x8 (dst.next 1)]

def square (dst a : Loc) : List Op := [
  .load .x2 .x3 a, .calc .x9 (.mul .x2 .x3), .calc .x10 (.umulh .x2 .x3), .load .x4 .x5 (a.next 1),
  .calc .x11 (.mul .x2 .x5), .calc .x12 (.umulh .x2 .x5), .calc .x6 (.mul .x2 .x4),
  .calc .x7 (.umulh .x2 .x4), .calc .x10 (.adds .x10 .x6), .calc .x11 (.adcs .x11 .x7),
  .calc .x6 (.mul .x3 .x4), .calc .x7 (.umulh .x3 .x4), .calc .x7 (.adcZr .x7),
  .calc .x11 (.adds .x11 .x6), .calc .x13 (.mul .x4 .x5), .calc .x14 (.umulh .x4 .x5),
  .calc .x12 (.adcs .x12 .x7), .calc .x6 (.mul .x3 .x5), .calc .x7 (.umulh .x3 .x5),
  .calc .x7 (.adcZr .x7), .calc .x12 (.adds .x12 .x6), .calc .x13 (.adcs .x13 .x7),
  .calc .x14 (.adcZr .x14), .calc .x9 (.adds .x9 .x9), .calc .x10 (.adcs .x10 .x10),
  .calc .x11 (.adcs .x11 .x11), .calc .x12 (.adcs .x12 .x12), .calc .x13 (.adcs .x13 .x13),
  .calc .x14 (.adcs .x14 .x14), .calc .x7 .csetCs, .calc .x6 (.umulh .x2 .x2), .calc .x8 (.mul .x2 .x2),
  .calc .x9 (.adds .x9 .x6), .calc .x6 (.mul .x3 .x3), .calc .x10 (.adcs .x10 .x6),
  .calc .x6 (.umulh .x3 .x3), .calc .x11 (.adcs .x11 .x6), .calc .x6 (.mul .x4 .x4),
  .calc .x12 (.adcs .x12 .x6), .calc .x6 (.umulh .x4 .x4), .calc .x13 (.adcs .x13 .x6),
  .calc .x6 (.mul .x5 .x5), .calc .x14 (.adcs .x14 .x6), .calc .x6 (.umulh .x5 .x5),
  .calc .x7 (.adc .x7 .x6), .calc .x9 (.addsLsl .x9 .x8), .calc .x3 (.lsr .x8),
  .calc .x10 (.adcs .x10 .x3), .calc .x3 (.mask 32 32), .calc .x2 (.mul .x8 .x3),
  .calc .x8 (.umulh .x8 .x3), .calc .x11 (.adcs .x11 .x2), .calc .x8 (.adcZr .x8),
  .calc .x10 (.addsLsl .x10 .x9), .calc .x3 (.lsr .x9), .calc .x11 (.adcs .x11 .x3),
  .calc .x3 (.mask 32 32), .calc .x2 (.mul .x9 .x3), .calc .x9 (.umulh .x9 .x3),
  .calc .x8 (.adcs .x8 .x2), .calc .x9 (.adcZr .x9), .calc .x11 (.addsLsl .x11 .x10),
  .calc .x3 (.lsr .x10), .calc .x8 (.adcs .x8 .x3), .calc .x3 (.mask 32 32), .calc .x2 (.mul .x10 .x3),
  .calc .x10 (.umulh .x10 .x3), .calc .x9 (.adcs .x9 .x2), .calc .x10 (.adcZr .x10),
  .calc .x8 (.addsLsl .x8 .x11), .calc .x3 (.lsr .x11), .calc .x9 (.adcs .x9 .x3),
  .calc .x3 (.mask 32 32), .calc .x2 (.mul .x11 .x3), .calc .x11 (.umulh .x11 .x3),
  .calc .x10 (.adcs .x10 .x2), .calc .x11 (.adcZr .x11), .calc .x8 (.adds .x8 .x12),
  .calc .x9 (.adcs .x9 .x13), .calc .x10 (.adcs .x10 .x14), .calc .x11 (.adcs .x11 .x7),
  .calc .x2 .csetCs, .calc .x3 (.mask 31 0), .calc .x5 (.mask 32 32), .calc .x12 (.addsOne .x8),
  .calc .x13 (.sbcs .x9 .x3), .calc .x14 (.sbcsZr .x10), .calc .x7 (.sbcs .x11 .x5), .calc .x2 .sbcsFlags,
  .calc .x8 (.csel .x8 .x12 .lo), .calc .x9 (.csel .x9 .x13 .lo), .calc .x10 (.csel .x10 .x14 .lo),
  .calc .x11 (.csel .x11 .x7 .lo), .store .x8 .x9 dst, .store .x10 .x11 (dst.next 1)]

def select : List Op := [
  .load .x0 .x1 ⟨.jac, 4⟩, .load .x2 .x3 ⟨.jac, 5⟩, .calc .x4 (.logic .orr .x0 .x1),
  .calc .x5 (.logic .orr .x2 .x3), .calc .x4 (.logic .orr .x4 .x5), .calc .x4 .cmpZr,
  .load .x0 .x1 ⟨.tmp, 0⟩, .load .x12 .x13 ⟨.aff, 0⟩, .calc .x0 (.csel .x0 .x12 .ne),
  .calc .x1 (.csel .x1 .x13 .ne), .load .x2 .x3 ⟨.tmp, 1⟩, .load .x12 .x13 ⟨.aff, 1⟩,
  .calc .x2 (.csel .x2 .x12 .ne), .calc .x3 (.csel .x3 .x13 .ne), .load .x4 .x5 ⟨.tmp, 8⟩,
  .load .x12 .x13 ⟨.aff, 2⟩, .calc .x4 (.csel .x4 .x12 .ne), .calc .x5 (.csel .x5 .x13 .ne),
  .load .x6 .x7 ⟨.tmp, 9⟩, .load .x12 .x13 ⟨.aff, 3⟩, .calc .x6 (.csel .x6 .x12 .ne),
  .calc .x7 (.csel .x7 .x13 .ne), .load .x8 .x9 ⟨.tmp, 10⟩, .calc .x12 .movOne, .calc .x13 (.mask 31 32),
  .calc .x8 (.csel .x8 .x12 .ne), .calc .x9 (.csel .x9 .x13 .ne), .load .x10 .x11 ⟨.tmp, 11⟩,
  .calc .x12 (.movn 0), .calc .x13 (.mask 30 63), .calc .x10 (.csel .x10 .x12 .ne),
  .calc .x11 (.csel .x11 .x13 .ne), .store .x0 .x1 ⟨.out, 0⟩, .store .x2 .x3 ⟨.out, 1⟩,
  .store .x4 .x5 ⟨.out, 2⟩, .store .x6 .x7 ⟨.out, 3⟩, .store .x8 .x9 ⟨.out, 4⟩,
  .store .x10 .x11 ⟨.out, 5⟩]

end P256

def core (c : Curve) : List Op :=
  let sq := P256.almostSquare
  let mul := P256.multiply
  let sub := P256.subtract
  let square := P256.square
  let select := P256.select
  let tmp := fun i => Loc.mk .tmp (c.width * i)
  let x₁ := Loc.mk .jac 0
  let y₁ := Loc.mk .jac c.width
  let z₁ := Loc.mk .jac (2 * c.width)
  let x₂ := Loc.mk .aff 0
  let y₂ := Loc.mk .aff c.width
  sq (tmp 0) z₁ ++ mul (tmp 1) z₁ y₂ ++
  mul (tmp 2) (tmp 0) x₂ ++ mul (tmp 1) (tmp 0) (tmp 1) ++
  sub (tmp 5) (tmp 2) x₁ ++ sub (tmp 1) (tmp 1) y₁ ++
  sq (tmp 3) (tmp 5) ++ square (tmp 0) (tmp 1) ++
  mul (tmp 4) (tmp 3) x₁ ++ mul (tmp 2) (tmp 3) (tmp 2) ++
  sub (tmp 0) (tmp 0) (tmp 4) ++ sub (tmp 3) (tmp 2) (tmp 4) ++
  mul (tmp 5) (tmp 5) z₁ ++ sub (tmp 0) (tmp 0) (tmp 2) ++
  sub (tmp 4) (tmp 4) (tmp 0) ++ mul (tmp 3) (tmp 3) y₁ ++
  mul (tmp 4) (tmp 1) (tmp 4) ++ sub (tmp 4) (tmp 4) (tmp 3) ++ select

def save : Curve → List Instr
  | .p256 => [.subSp 192]

def restore : Curve → List Instr
  | .p256 => [.addSp 192]

def pointers (c : Curve) : List Instr :=
  [.movReg c.dst .x0, .movReg c.jac .x1, .movReg c.aff .x2]

def program (c : Curve) : Prog isa :=
  .block (save c ++ pointers c ++ (core c).map (Op.ins c) ++ restore c)

end Rind.AArch64.MixAdd
