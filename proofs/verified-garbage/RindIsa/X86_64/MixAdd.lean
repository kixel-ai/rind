-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.X86_64.MixAddP256
public import RindIsa.X86_64.MixAddP384
@[expose] public section

/-!
# s2n-bignum's P-256 and P-384 mixed additions

The four inline blocks in low::x86_64. The two curves use the same six
temporary slots. P-384 saves the input pointers above them because the
field macros also use RSI and RCX as scratch. The output may overlap
either input: the mux loads both coordinates before the first store.
-/

namespace Rind.X86_64.MixAdd

open VG VG.X86_64

def m (base : Reg) (disp : Int) : MemOp := { base, disp }

def save (n : BitVec 32) : List Instr :=
  [.endbr64, .push .rbx, .push .rbp, .push .r12, .push .r13, .push .r14, .push .r15,
   .aluRsp .sub n]

def restore (n : BitVec 32) : List Instr :=
  [.aluRsp .add n, .pop .r15, .pop .r14, .pop .r13, .pop .r12, .pop .rbp, .pop .rbx]

def spill : List Instr :=
  [.vg (.store (m .rsp 288) .rsi), .vg (.store (m .rsp 296) .rdx)]

def load (d base : Reg) (disp : Int) : Instr := .vg (.mov d (.mem (m base disp)))

structure Field where
  mul : MemOp → MemOp → MemOp → List Instr
  sqr : MemOp → MemOp → List Instr
  almost : MemOp → MemOp → List Instr
  sub : MemOp → MemOp → MemOp → List Instr

def p256 : Field := ⟨P256.montmul, P256.montsqr, P256.amontsqr, P256.sub⟩
def p256Alt : Field := ⟨P256.montmulAlt, P256.montsqrAlt, P256.montsqrAlt, P256.sub⟩
def p384 : Field := ⟨P384.montmul, P384.montsqr, P384.amontsqr, P384.sub⟩
def p384Alt : Field := ⟨P384.montmulAlt, P384.montsqrAlt, P384.montsqrAlt, P384.sub⟩

/-- A field operation and the pointer reloads immediately preceding it. -/
structure Operation where
  reload : List Instr
  slot : Nat
  inputs : List MemOp
  code : List Instr

def schedule (f : Field) (wide : Bool) : List Operation :=
  let n : Int := if wide then 48 else 32
  let slot := fun (i : Nat) => m .rsp (i * n)
  let unary := fun (before : List Instr) j (op : MemOp → MemOp → List Instr) x =>
    Operation.mk before j [x] (op (slot j) x)
  let binary := fun (before : List Instr) j (op : MemOp → MemOp → MemOp → List Instr) x y =>
    Operation.mk before j [x, y] (op (slot j) x y)
  let q := if wide then Reg.rcx else Reg.rbp
  let x₁ := m .rsi 0
  let y₁ := m .rsi n
  let z₁ := m .rsi (2 * n)
  let x₂ := m q 0
  let y₂ := m q n
  let first := if wide then [load .rsi .rsp 288] else []
  let second := if wide then [load .rcx .rsp 296] else []
  [unary [] 0 f.almost z₁,
   binary (first ++ second) 1 f.mul z₁ y₂,
   binary second 2 f.mul (slot 0) x₂,
   binary [] 1 f.mul (slot 0) (slot 1),
   binary first 5 f.sub (slot 2) x₁,
   binary first 1 f.sub (slot 1) y₁,
   unary [] 3 f.almost (slot 5),
   unary [] 0 f.sqr (slot 1),
   binary first 4 f.mul (slot 3) x₁,
   binary [] 2 f.mul (slot 3) (slot 2),
   binary [] 0 f.sub (slot 0) (slot 4),
   binary [] 3 f.sub (slot 2) (slot 4),
   binary first 5 f.mul (slot 5) z₁,
   binary [] 0 f.sub (slot 0) (slot 2),
   binary [] 4 f.sub (slot 4) (slot 0),
   binary first 3 f.mul (slot 3) y₁,
   binary [] 4 f.mul (slot 1) (slot 4),
   binary [] 4 f.sub (slot 4) (slot 3)]

def testZero (wide : Bool) : List Instr :=
  let n : Int := if wide then 48 else 32
  let first := if wide then [load .rsi .rsp 288] else []
  let second := if wide then [load .rcx .rsp 296] else []
  first ++ [load .rax .rsi (2*n), load .rdx .rsi (2*n+8),
    .vg (.alu .or .rax (.mem (m .rsi (2*n+16)))), .vg (.alu .or .rdx (.mem (m .rsi (2*n+24))))] ++
  (if wide then [.vg (.alu .or .rax (.mem (m .rsi 128))), .vg (.alu .or .rdx (.mem (m .rsi 136)))] else []) ++
  [.vg (.alu .or .rax (.reg .rdx))] ++ second

def body (f : Field) (wide : Bool) : List Instr :=
  ((schedule f wide).flatMap fun op => op.reload ++ op.code) ++ testZero wide

def select (r : Reg) : Instr := .vg (.cmov .e r (.reg .rax))

def mux (wide : Bool) (rs : List Reg) (a b : Int) : List Instr :=
  rs.zipIdx.flatMap fun (r, i) =>
    let tmp := load r .rsp (a + 8*i)
    let input := load .rax (if wide then .rcx else .rbp) (b + 8*i)
    if wide then [input, tmp, select r] else [tmp, input, select r]

def stores (rs : List Reg) (a : Int) : List Instr :=
  rs.zipIdx.map fun (r, i) => .vg (.store (m .rdi (a + 8*i)) r)

def finish (wide : Bool) : List Instr :=
  let n : Int := if wide then 48 else 32
  let x := [Reg.r8, .r9, .r10, .r11] ++ if wide then [.rbx, .rbp] else []
  let y := [Reg.r12, .r13, .r14, .r15] ++ if wide then [.rdx, .rcx] else []
  mux wide x 0 0 ++ mux wide y (4*n) n ++ stores x 0 ++ stores y n ++
  (x.zipIdx.map fun (r, i) => load r .rsp (5*n + 8*i)) ++
  (if wide then
    [.vg (.movImm64 .rax 0xffffffff00000001), select .r8,
     .vg (.mov32 .rax (.imm 0xffffffff)), select .r9,
     .vg (.mov .rax (.imm 1)), select .r10,
     .vg (.mov32 .rax (.imm 0)), select .r11, select .rbx, select .rbp]
   else
    [.vg (.mov32 .rax (.imm 1)), select .r8,
     .vg (.movImm64 .rax 0xffffffff00000000), select .r9,
     .vg (.mov .rax (.imm 0xffffffff)), select .r10,
     .vg (.mov32 .rax (.imm 0xfffffffe)), select .r11]) ++
  stores x (2*n)

def core256 (f : Field) : Prog isa :=
  .seq (.block [.vg (.mov .rbp (.reg .rdx))]) (.seq (.block (body f false)) (.block (finish false)))

def core384 (f : Field) : Prog isa :=
  .seq (.block spill) (.seq (.block (body f true)) (.block (finish true)))

def block256 (f : Field) : Prog isa :=
  .seq (.block (save 192)) (.seq (core256 f) (.block (restore 192)))

def block384 (f : Field) : Prog isa :=
  .seq (.block (save 304)) (.seq (core384 f) (.block (restore 304)))

end Rind.X86_64.MixAdd
