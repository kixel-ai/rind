module
public import VerifiedGarbage.TCB.AArch64.Encode
@[expose] public section

/-!
# rind's extension of VG's AArch64 model

**Trusted.** VG's model (`VerifiedGarbage/TCB/AArch64/`) covers the
instructions VG's own code uses. rind proves code VG did not write, aws-lc's
assembly among it, which also uses the frame pointer `x29`, the multiple
structure forms of LD1 and ST1, LD4R, aws-lc's frame of `x29` and `x30`, a
frame of `d8`–`d15`, the immediate forms of SUBS, ADDS and AND, the zero
register as an operand, post- and pre-indexed loads and stores, LDP and STP
of `q` registers, LDR of a `d` register, CMP of two registers, UMOV of a
byte, the scalar and vector forms below for AES-192-GCM, and B.cond.
mlkem-native also uses LD2, the 8-byte ST1, MOVI
of a byte and SQRDMULH of 32-bit lanes. ML-DSA uses post-indexed LDR and STR
of `q` registers and signed widening vector products. Scalar SHA-256
uses shifted register operations, word loads and stores, and a 128-byte
frame with four additional spill slots. s2n-bignum's `bignum_eq` uses LDR
by a register offset scaled by 8 and CSET on EQ, `bignum_lt` CSET on CC
and SBCS to the zero register, `bignum_mux` STR by a register offset
scaled by 8, and `bignum_modadd` and `bignum_modsub` STR by a register
offset, ADDS and SUBS of the zero register, and MVN of a register. The Montgomery blocks use ADC with
XZR on the left, CSETM on CS and a scaled STR of XZR.
The state adds `x29` to VG's. The
instructions are VG's, run by VG's semantics on VG's part of the state, and
those below, each transcribing the pseudocode of the Arm Architecture
Reference Manual for A-profile (DDI 0487) the docs cite, in VG's style, so
that the leakage model of `TCB/Code.lean` applies unchanged: every memory
access faults outside the state's regions, and leaks its address.

`admin/prove vg` cosimulates each instruction of every program in
`RindIsa/` against the CPU (`Cosim/Rind.lean`), and `admin/prove lean`
checks that each program's bytes (`layout`) are the ones rind's build emits.
-/

namespace Rind.AArch64

open VG VG.AArch64

/-- VG's machine state with the frame pointer `x29`, which VG's model leaves
out (see its module docs) and aws-lc's frames save and restore. -/
structure State where
  vg : VG.AArch64.State
  x29 : BitVec 64

/-- Signed widening multiplication of two 32-bit lanes, optionally accumulated. -/
inductive SMulLong | smull | smlal | smlsl
  deriving DecidableEq, Repr

/-- DDI 0487 C7.2, SMULL, SMLAL and SMLSL (vector). The 2 forms read the
upper half of both sources. Products and sums are taken modulo 2^64. -/
def SMulLong.eval (op : SMulLong) (high : Bool) (d n m : BitVec 128) : BitVec 128 :=
  let lane := fun i =>
    let j := if high then i + 2 else i
    let p := (vword n j).signExtend 64 * (vword m j).signExtend 64
    match op with
    | .smull => p
    | .smlal => vdword d i + p
    | .smlsl => vdword d i - p
  ofVDwords (lane 0) (lane 1)

/-- Base of a scalar access to the stack frame. -/
inductive FrameBase | sp | fp
  deriving DecidableEq, Repr

def FrameBase.addr : FrameBase → State → Addr
  | .sp, s => s.vg.sp
  | .fp, s => s.x29

def FrameBase.index : FrameBase → Nat
  | .sp => 31
  | .fp => 29

/-- A general register or SP (encoding 31) used as an address base. -/
inductive Base | reg (r : Reg) | sp
  deriving DecidableEq, Repr

def Base.addr : Base → State → Addr
  | .sp, s => s.vg.sp
  | .reg r, s => s.vg.gpr r

def Base.index : Base → Nat
  | .sp => 31
  | .reg r => r.index

def Base.aligned (b : Base) (s : State) : Bool :=
  b != .sp || s.vg.sp.toNat % 16 == 0

inductive Instr
  /-- Unsigned offsets in units of the transfer size. -/
  | ldrbSp (t : Reg) (off : Fin 4096)
  | ldrSSp (t : VReg) (off : Fin 4096)
  | stpQ (t u : VReg) (n : Reg) (off : Fin 64)
  | strQRegShl (t : VReg) (n m : Reg)
  | negW (d m : Reg)
  /-- AND with a low mask of imms + 1 bits, and single-bit UBFX. -/
  | andImmW (d n : Reg) (imms : Fin 31)
  | ubfxW (d n : Reg) (bit : Fin 32)
  | ld1S (t : VReg) (n : Reg) (lane : Fin 4)
  /-- STRH at an unsigned offset in halfwords, and STURH `back` bytes below. -/
  | strhW (t n : Reg) (off : Fin 4096)
  | sturhW (t n : Reg) (back : Fin 257)
  | subhnS (high : Bool) (d n m : VReg)
  /-- TST of the low imms + 1 bits, and the explicit HINT #0. -/
  | tstLow (n : Reg) (imms : Fin 63)
  | nop
  /-- The frame record, with the adjustment in 16-byte units. -/
  | saveFp (units : Fin 33)
  | loadFp (units : Fin 16)
  /-- MOV SP, Xn (none names the frame pointer), SUB SP, Xn, #imm. -/
  | movSp (n : Option Reg)
  | subToSp (n : Reg) (bytes : Fin 4096)
  /-- Extended-register ADD/SUB from SP, UXTX. -/
  | addFromSp (d m : Reg)
  | subFromSp (d m : Reg) (sh : Fin 5)
  | cmpFp (n : Reg)
  /-- Zero as the left operand of ADCS or EXTR, or MOV's source. -/
  | adcsZeroLeft (d m : Reg)
  | extrZeroLeft (d m : Reg) (lsb : Fin 64)
  | movZero (d : Reg)
  /-- LDR and STR X with positive writeback, or unsigned register offset. -/
  | ldrPost (t n : Reg) (bytes : Fin 256)
  | ldrPre (t n : Reg) (bytes : Fin 256)
  | strPost (t n : Reg) (bytes : Fin 256)
  | ldrReg (t : Reg) (n : Base) (m : Reg)
  /-- LDUR/STUR at a nonpositive byte offset. None as data denotes XZR. -/
  | ldur (t n : Reg) (back : Fin 257)
  | stur (t : Option Reg) (n : Reg) (back : Fin 257)
  /-- STP at a nonpositive offset, with post-index, or of XZR twice.
  All offsets are in doublewords. -/
  | stpBack (t u n : Reg) (back : Fin 65)
  | stpPost (t u n : Reg) (off : Fin 64)
  | stpZeros (n : Base) (off : Fin 64)
  /-- ADRP and ADD of the same symbol plus a byte offset, relocated as a pair. -/
  | adrOffset (d : Reg) (name : String) (off : Nat)
  /-- BIC (32-bit, no shift), EOR (32-bit, LSR), ADD (64-bit, LSL). -/
  | bicW (d n m : Reg)
  | eorLsrW (d n m : Reg) (sh : Fin 32)
  | addLsl (d n m : Reg) (sh : Fin 64)
  /-- LDR W, post-increment by four. -/
  | ldrWPost (t n : Reg)
  /-- LDP W at a nonnegative word offset, or post-increment by eight. -/
  | ldpW (t u n : Reg) (off : Fin 64)
  | ldpWPost (t u n : Reg)
  | stpW (t u n : Reg) (off : Fin 64)
  /-- Frame accesses use scaled offsets, like their instruction fields. -/
  | ldrFrame (sz : Size) (t : Reg) (base : FrameBase) (off : Fin 4096)
  | strFrame (sz : Size) (t : Reg) (base : FrameBase) (off : Fin 4096)
  | ldpFrame (t u : Reg) (base : FrameBase) (off : Fin 64)
  | stpFrameAt (t u : Reg) (base : FrameBase) (off : Fin 64)
  /-- Save/restore x29 and x30 with a 128-byte frame, or adjust SP by 16. -/
  | saveFrame128 | restoreFrame128 | subSp16 | addSp16
  | smulLong (op : SMulLong) (high : Bool) (d n m : VReg)
  /-- LDR and STR (immediate, SIMD&FP), post-index by a nonnegative imm9. -/
  | ldrQPost (t : VReg) (n : Reg) (imm : BitVec 8)
  | strQPost (t : VReg) (n : Reg) (imm : BitVec 8)
  /-- An instruction of VG's model, with VG's semantics. -/
  | vg (i : VG.AArch64.Instr)
  /-- `ld1 {vt.<a>, …}, [xn]` with the `cnt` registers from `t` (LD1
  (multiple structures), no offset), or `ld1 {vt.<a>, …}, [xn], #(16 * cnt)`
  if `post` (post-index, immediate offset) -/
  | ld1 (cnt : Nat) (a : VArr) (t : VReg) (n : Reg) (post : Bool)
  /-- `st1 {vt.<a>, …}, [xn]` (ST1 (multiple structures)), as `ld1` -/
  | st1 (cnt : Nat) (a : VArr) (t : VReg) (n : Reg) (post : Bool)
  /-- `ld1 {vt.1d}, [xn]`, optionally post-indexed by 8 (Q = 0). -/
  | ld1D (t : VReg) (n : Reg) (post : Bool)
  /-- `st1 {vt.8b}, [xn], #8` (Q = 0). -/
  | st1B8Post (t : VReg) (n : Reg)
  /-- `ld2 {vt.<a>, v(t+1).<a>}, [xn], #32` (Q = 1). -/
  | ld2Post (a : VArr) (t : VReg) (n : Reg)
  /-- `movi vd.16b, #imm` (Q = 1, cmode = 1110, op = 0). -/
  | moviB (d : VReg) (imm : BitVec 8)
  /-- `sqrdmulh vd.4s, vn.4s, vm.4s` (Q = 1, size = 10). -/
  | sqrdmulhS (d n m : VReg)
  /-- `eor vd.8b, vn.8b, vm.8b` (Q = 0). -/
  | eor8 (d n m : VReg)
  /-- `ext vd.8b, vn.8b, vm.8b, #imm` (Q = 0). -/
  | ext8 (d n m : VReg) (imm : Fin 8)
  /-- `stp x29, x30, [sp, #-16]!` (STP, 64-bit, pre-index) -/
  | stpFrame
  /-- `mov x29, sp` (alias of ADD (immediate), `add x29, sp, #0`) -/
  | movFp
  /-- `ldr x29, [sp], #16` (LDR (immediate), 64-bit, post-index) -/
  | ldrFp
  /-- `ld4r {vt.4s - v(t+3).4s}, [xn]`, or `[xn], #16` if `post` (LD4R, 32-bit
  elements, `Q = 1`, no offset or post-index by the immediate) -/
  | ld4r (t : VReg) (n : Reg) (post : Bool)
  /-- `cmp xn, #imm` (alias of SUBS (immediate), 64-bit, `Rd = 31`, no shift) -/
  | cmpImm (n : Reg) (imm : Nat)
  /-- CMP (immediate) with 32-bit operands. -/
  | cmpImmW (n : Reg) (imm : Fin 4096)
  /-- TST (immediate), a single bit in an X register. -/
  | tstBit (n : Reg) (bit : Fin 64)
  /-- `subs xd, xn, #imm` (SUBS (immediate), 64-bit, no shift) -/
  | subsImm (d n : Reg) (imm : Nat)
  /-- `adds xd, xn, #imm` (ADDS (immediate), 64-bit, no shift), which the
  assembler also writes for `subs xd, xn, #-imm` -/
  | addsImm (d n : Reg) (imm : Nat)
  /-- `and xd, xn, #mask` (AND (immediate), 64-bit, `N = 1`): the mask of
  `ones` one bits, from bit 0, rotated right by `rot` -/
  | andImm (d n : Reg) (ones rot : Nat)
  /-- EOR immediate with the same mask encoding as AND. -/
  | eorImm (d n : Reg) (ones rot : Nat)
  /-- Restore the frame pointer and return address, advancing SP by 16. -/
  | restoreFrame16
  /-- `adc xd, xn, xzr` (ADC, 64-bit, `Rm = 31`) -/
  | adcZr (d n : Reg)
  /-- `neg xd, xm` (alias of SUB (shifted register), 64-bit, `Rn = 31`, no shift) -/
  | neg (d m : Reg)
  /-- `mov xd, xm` (alias of ORR (shifted register), 64-bit, `Rn = 31`, no shift) -/
  | movReg (d m : Reg)
  /-- `ldp xt1, xt2, [xn], #imm` (LDP, 64-bit, post-index, `imm` a multiple of 8
  less than 512) -/
  | ldpPost (t1 t2 n : Reg) (imm : Nat)
  /-- `ldrb wt, [xn, xm]` (LDRB (register), `option = 011`, `S = 0`) -/
  | ldrbReg (t n m : Reg)
  /-- `ldrb wt, [xn, #-1]!` (LDRB (immediate), pre-index, `imm9 = -1`) -/
  | ldrbPreDec (t n : Reg)
  /-- `strb wt, [xn], #1` (STRB (immediate), post-index, `imm9 = 1`) -/
  | strbPostInc (t n : Reg)
  /-- `umov wd, vn.b[i]` (UMOV, 8-bit element) -/
  | umovB (d : Reg) (n : VReg) (i : Nat)
  /-- `stp dt1, dt2, [sp, #-imm]!` (STP (SIMD&FP), 64-bit, pre-index) -/
  | stpDPre (t1 t2 : VReg) (imm : Nat)
  /-- `stp dt1, dt2, [sp, #off]` (STP (SIMD&FP), 64-bit, signed offset) -/
  | stpD (t1 t2 : VReg) (off : Nat)
  /-- `ldp dt1, dt2, [sp, #off]` (LDP (SIMD&FP), 64-bit, signed offset) -/
  | ldpD (t1 t2 : VReg) (off : Nat)
  /-- `ldp dt1, dt2, [sp], #imm` (LDP (SIMD&FP), 64-bit, post-index) -/
  | ldpDPost (t1 t2 : VReg) (imm : Nat)
  /-- `ldp qt1, qt2, [xn, #off]` (LDP (SIMD&FP), 128-bit, signed offset) -/
  | ldpQ (t1 t2 : VReg) (n : Reg) (off : Int)
  /-- `ldp qt1, qt2, [xn], #imm` (LDP (SIMD&FP), 128-bit, post-index) -/
  | ldpQPost (t1 t2 : VReg) (n : Reg) (imm : Nat)
  /-- `stp qt1, qt2, [xn], #imm` (STP (SIMD&FP), 128-bit, post-index) -/
  | stpQPost (t1 t2 : VReg) (n : Reg) (imm : Nat)
  /-- `ldr dt, [xn]` (LDR (immediate, SIMD&FP), 64-bit, unsigned offset 0) -/
  | ldrD (t : VReg) (n : Reg)
  /-- `movi vd.8b, #0` (Q = 0). -/
  | moviZero8 (d : VReg)
  /-- `mvn xd, xzr` (alias of ORN, both operands XZR). -/
  | mvnZr (d : Reg)
  /-- `stp xt, xzr, [sp, #off]` (STP, 64-bit, signed offset). -/
  | stpZr (t : Reg) (off : Nat)
  /-- `lsr xd, xn, xm` (alias of LSRV, 64-bit). -/
  | lsrv (d n m : Reg)
  /-- `lsl xd, xn, xm` (alias of LSLV, 64-bit). -/
  | lslv (d n m : Reg)
  /-- `add xd, xn, xm, lsr #sh` (ADD (shifted register), 64-bit). -/
  | addLsr (d n m : Reg) (sh : Fin 64)
  /-- `csel xd, xn, xzr, cc` (CSEL, 64-bit). -/
  | cselZr (d n : Reg) (cc : CondCode)
  /-- DDI 0487 C6.2, ADD/SUB immediate on SP inside an inline block.
  The block's precondition supplies the writable region, as for stpFrame. -/
  | subSp (bytes : Fin 4096)
  | addSp (bytes : Fin 4096)
  /-- LDP/STP, signed offset from SP, in doublewords. -/
  | ldpSp (t u : Reg) (off : Fin 64)
  | stpSp (t u : Reg) (off : Fin 64)
  /-- STP pre-index -16 and LDP post-index 16 on SP. -/
  | savePair (t u : Reg)
  | restorePair (t u : Reg)
  /-- ADDS with the second source shifted left. -/
  | addsLsl (d n m : Reg) (shift : Fin 64)
  /-- ORR Xd, XZR, #mask, N = 1, imms = len - 1, immr = rot. -/
  | movMask (d : Reg) (imms : Fin 63) (rot : Fin 64)
  /-- MOVN, unshifted. -/
  | movn (d : Reg) (imm : BitVec 16)
  /-- The carry bit as a word, via CSINC Xd, XZR, XZR, CC or ADC Xd, XZR, XZR. -/
  | csetCs (d : Reg)
  | adcZero (d : Reg)
  /-- CSINV Xd, XZR, XZR, CS gives the borrow mask. -/
  | csetmCc (d : Reg)
  /-- The zero flag as a word, via CSINC Xd, XZR, XZR, NE. -/
  | csetEq (d : Reg)
  /-- LDR Xt, [Xn, Xm, LSL #3]: a doubleword indexed by a limb count. -/
  | ldrRegShl (t n m : Reg)
  /-- The borrow bit as a word, via CSINC Xd, XZR, XZR, CS. -/
  | csetCc (d : Reg)
  /-- SBCS XZR, Xn, Xm and SBCS XZR, XZR, Xm only set flags. -/
  | sbcsCmp (n m : Reg)
  | sbcsCmpZeroLeft (m : Reg)
  /-- STR Xt, [Xn, Xm, LSL #3]. -/
  | strRegShl (t n m : Reg)
  /-- STR Xt, [Xn, Xm]: the store `ldrReg` loads. -/
  | strReg (t n m : Reg)
  /-- ADDS Xd, Xn, XZR, and ADDS or SUBS Xd, XZR, XZR, which zero Xd and
  clear or set the carry. -/
  | addsZr (d n : Reg)
  | addsZeros (d : Reg)
  | subsZeros (d : Reg)
  /-- `mvn xd, xm` (alias of ORN, `Rn = 31`). -/
  | mvnReg (d m : Reg)
  /-- CSEL Xd, XZR, Xm, cc. -/
  | cselZeroLeft (d m : Reg) (cc : CondCode)
  /-- Add/subtract with carry, Rm = XZR. -/
  | adcsZr (d n : Reg)
  | sbcsZr (d n : Reg)
  | sbcZr (d n : Reg)
  /-- SBCS XZR, Xn, XZR and CMP Xn, XZR only set flags. -/
  | sbcsFlags (n : Reg)
  | cmpZr (n : Reg)
  /-- `cmp xn, xm` (alias of SUBS (shifted register), 64-bit, `Rd = 31`, no shift) -/
  | cmpReg (n m : Reg)
  /-- `ccmp xn, xm, #nzcv, cc` (CCMP (register), 64-bit). -/
  | ccmpReg (n m : Reg) (nzcv : Fin 16) (cc : CondCode)
  /-- ADC Xd, XZR, Xm (the left operand is zero). -/
  | adcZeroLeft (d m : Reg)
  /-- CSINV Xd, XZR, XZR, CC gives the carry mask. -/
  | csetmCs (d : Reg)
  /-- STR XZR, [Xn, Xm, LSL #3]. -/
  | strZeroRegShl (n m : Reg)
  /-- `csetm xd, ne` (alias of CSINV Xd, XZR, XZR, EQ). -/
  | csetmNe (d : Reg)
  /-- `adds xzr, xn, xm` (ADDS (shifted register), 64-bit, `Rd = 31`, no shift). -/
  | addsFlags (n m : Reg)
  /-- `negs xd, xm` (alias of SUBS (shifted register), 64-bit, `Rn = 31`, no shift). -/
  | negs (d m : Reg)
  deriving DecidableEq, Repr

/-- Branch conditions: VG's CBZ and CBNZ, and B.cond on a condition code
(DDI 0487 C6.2, "B.cond": the branch is taken iff
`ConditionHolds(cond)`, `CondCode.holds`). -/
inductive Cond
  | vg (c : VG.AArch64.Cond)
  | flags (c : CondCode)
  deriving DecidableEq, Repr

/-- Load the `k` vector registers from `t`, 16 bytes each, from `a` on.
DDI 0487 C7.2, "LD1 (multiple structures)": for each register `r` and
element `e`, `Elem[V[t + r], e] = Mem[address + offs, ebytes]`, `offs`
advancing `ebytes` an element and `t` wrapping modulo 32 (`VReg.succ`).
Memory is little-endian, so whatever the arrangement, register `r` holds
the 16 bytes at `a + 16 r`, little-endian: what VG's `State.load` reads. -/
def ldVecs (g : VG.AArch64.State) (a : Addr) : VReg → Nat → Option VG.AArch64.State
  | _, 0 => some g
  | t, k + 1 => (g.load a 16).bind fun x => ldVecs (g.setV t x) (a + 16) t.succ k

/-- Store the `k` vector registers from `t` to `a` on, as `ldVecs` loads
them. DDI 0487 C7.2, "ST1 (multiple structures)": `Mem[address + offs,
ebytes] = Elem[V[t + r], e]`. -/
def stVecs (g : VG.AArch64.State) (a : Addr) : VReg → Nat → Option VG.AArch64.State
  | _, 0 => some g
  | t, k + 1 => (g.store a 16 (g.v t)).bind fun g' => stVecs g' (a + 16) t.succ k

/-- Load `k` vector registers from `t`, each the 32-bit element at `a + 4 r`
replicated to its four lanes. DDI 0487 C7.2, "LD4R": `selem = 4`, `replicate`:
for each structure element `s`, `element = Mem[address, ebytes]; V[t] =
Replicate(element, datasize)`, `address` advancing `ebytes`, `t` wrapping
modulo 32. -/
def ldReps (g : VG.AArch64.State) (a : Addr) : VReg → Nat → Option VG.AArch64.State
  | _, 0 => some g
  | t, k + 1 => (g.load a 4).bind fun x =>
    let w := x.setWidth 32
    ldReps (g.setV t (ofVWords w w w w)) (a + 4) t.succ k

/-- The 64-bit register `d<t>`: the low half of `v<t>`. -/
def dreg (g : VG.AArch64.State) (t : VReg) : BitVec 64 := (g.v t).setWidth 64

/-- Store `d<t1>` at `a` and `d<t2>` at `a + 8`, as STP (SIMD&FP), 64-bit,
does. -/
def stD (g : VG.AArch64.State) (a : Addr) (t1 t2 : VReg) : Option VG.AArch64.State :=
  (g.store a 8 (dreg g t1)).bind fun g => g.store (a + 8) 8 (dreg g t2)

/-- Load `d<t1>` from `a` and `d<t2>` from `a + 8`, as LDP (SIMD&FP), 64-bit,
does: a write of a 64-bit register zeroes the rest of the vector register
(`V[t, 64] = data`; DDI 0487 J1.2, `V[]`: the bits above the width written
become zero). `t1 = t2` is CONSTRAINED UNPREDICTABLE, so it faults. -/
def ldD (g : VG.AArch64.State) (a : Addr) (t1 t2 : VReg) : Option VG.AArch64.State :=
  if t1 = t2 then none else
  (g.load a 8).bind fun x => (g.load (a + 8) 8).map fun y =>
    (g.setV t1 (x.setWidth 128)).setV t2 (y.setWidth 128)

/-- Load `q<t1>` from `a` and `q<t2>` from `b`, the address 16 bytes on, as
LDP (SIMD&FP), 128-bit, does: `data1 = Mem[address, 16]; data2 =
Mem[address + 16, 16]; V[t] = data1; V[t2] = data2`. `t1 = t2` is
CONSTRAINED UNPREDICTABLE, so it faults. -/
def ldQ (g : VG.AArch64.State) (a b : Addr) (t1 t2 : VReg) : Option VG.AArch64.State :=
  if t1 = t2 then none else
  (g.load a 16).bind fun x => (g.load b 16).map fun y => (g.setV t1 x).setV t2 y

/-- Store `q<t1>` at `a` and `q<t2>` 16 bytes on, as STP (SIMD&FP), 128-bit,
does: `data1 = V[t]; data2 = V[t2]; Mem[address, 16] = data1;
Mem[address + 16, 16] = data2`. -/
def stQ (g : VG.AArch64.State) (a : Addr) (t1 t2 : VReg) : Option VG.AArch64.State :=
  (g.store a 16 (g.v t1)).bind fun g' => g'.store (a + BitVec.ofNat 64 16) 16 (g.v t2)

/-- DDI 0487 C7.2, SQRDMULH (vector), with 32-bit elements.
Double the signed product, add the rounding bit, then take the high
word. As in VG's 16-bit model, the only saturating case would set
FPSR.QC and faults in the model. -/
def sqrdmulhS (x y : BitVec 128) : Option (BitVec 128) := do
  let lane (i : Nat) :=
    let a := vword x i
    let b := vword y i
    if a = 0x80000000#32 ∧ b = 0x80000000#32 then none
    else some (BitVec.ofInt 32 ((2 * a.toInt * b.toInt + 2 ^ 31) >>> 32))
  return ofVWords (← lane 0) (← lane 1) (← lane 2) (← lane 3)

/-- The 64-bit mask of `ones` one bits rotated right by `rot`, as DDI 0487
J1.3 `DecodeBitMasks` gives it for `N = 1`, `imms = ones - 1`, `immr = rot`. -/
def bitMask (ones rot : Nat) : BitVec 64 := (BitVec.ofNat 64 (2 ^ ones - 1)).rotateRight rot

/-- The state after LD1 or ST1 of `cnt` registers through `n`: with `post`,
`n` advances by the bytes accessed (DDI 0487 C7.2, "LD1 (multiple
structures)", post-index, immediate: `offs = imm`, the `#<imm>` the
assembler requires to be `16 * cnt` for 128-bit registers; `if wback then
X[n, 64] = address + offs`). -/
def advance (g : VG.AArch64.State) (n : Reg) (base : Addr) (cnt : Nat) (post : Bool) :
    VG.AArch64.State :=
  if post then g.write .x n (base + BitVec.ofNat 64 (16 * cnt)) else g

/-- DDI 0487 C6.2, LDP (32-bit). Overlapping destinations and
writeback overlapping a destination are CONSTRAINED UNPREDICTABLE. -/
def loadPairW (s : State) (t u n : Reg) (a : Addr) (post : Bool) : Option State := do
  guard (t ≠ u ∧ (¬post ∨ (t ≠ n ∧ u ≠ n)))
  let x ← s.vg.load a 4
  let y ← s.vg.load (a + 4) 4
  let g := (s.vg.write .w t x).write .w u y
  return { s with vg := if post then g.write .x n (a + 8) else g }

/-- CheckSPAlignment is required only for SP-relative addressing. -/
def FrameBase.aligned (b : FrameBase) (s : State) : Bool :=
  b == .fp || s.vg.sp.toNat % 16 == 0

/-- Semantics:
* VG's instructions: VG's `exec`, on VG's part of the state.
* "LD1 (multiple structures)", "ST1 (multiple structures)", 1 to 4
  registers (`selem = 1`, `rpt = cnt`): `ldVecs`, `stVecs`, `advance`.
  `address = X[n, 64]` is read before any write, and the accesses are of
  Normal memory, which need no alignment (`SCTLR_ELx.A` 0, as VG's model has
  it for `LDR (immediate, SIMD&FP)`).
* "STP" 64-bit, pre-index, `Rn = SP`, `imm7 = -2` (`offset = -16`):
  `address = SP[] + offset; Mem[address, 8] = X[29]; Mem[address + 8, 8] =
  X[30]; SP[] = address`.
* "ADD (immediate)", `Rd = 29`, `Rn = SP`, `imm12 = 0`: `X[29] = SP[]`.
* "LDR (immediate)" 64-bit, post-index, `Rn = SP`, `imm9 = 16`: `address =
  SP[]; X[29] = Mem[address, 8]; SP[] = address + 16`.

* "LD4R", 32-bit elements, `Q = 1`: `ldReps`; post-index by the immediate
  (`Rm = 31`), `X[n, 64] = address + 16`.
* "SUBS (immediate)", "ADDS (immediate)", 64-bit, `sh = 0`, `imm12 = imm`:
  `(result, nzcv) = AddWithCarry(X[n], NOT(imm), '1')` or `AddWithCarry(X[n],
  imm, '0')`, `PSTATE.<N,Z,C,V> = nzcv`, `X[d] = result` unless `d = 31`
  (`cmpImm`), VG's `flagsAdd` and `addWithCarry`. `cmpImmW` takes the low
  32 bits and computes all four flags at that width.
* "ANDS (immediate)", 64-bit, Rd = 31, N = 1, imms = 0: set N and Z
  from the single-bit result and clear C and V.
* "AND (immediate)", 64-bit, `N = 1`: `X[d] = X[n] AND imm`, `imm` from
  `DecodeBitMasks` (`bitMask`).
* "ADC", `Rm = 31`: `X[d] = X[n] + 0 + PSTATE.C`; "SUB (shifted register)",
  `Rn = 31`: `X[d] = 0 - X[m]`; "ORR (shifted register)", `Rn = 31`: `X[d] =
  0 OR X[m]`.
* "LDP", 64-bit, post-index: `address = X[n]; X[t] = Mem[address, 8];
  X[t2] = Mem[address + 8, 8]; X[n] = address + imm`. `t = t2`, and `t` or
  `t2` equal to `n` with writeback, are CONSTRAINED UNPREDICTABLE, so they
  fault.
* "LDRB (register)", `option = 011` (LSL), `S = 0`: `address = X[n] + X[m];
  X[t] = ZeroExtend(Mem[address, 1])`.
* "LDRB (immediate)", pre-index, `imm9 = -1`: `address = X[n] - 1; X[t] =
  ZeroExtend(Mem[address, 1]); X[n] = address`; "STRB (immediate)",
  post-index, `imm9 = 1`: `address = X[n]; Mem[address, 1] = X[t]<7:0>;
  X[n] = address + 1`. `t = n` with writeback is CONSTRAINED UNPREDICTABLE,
  so it faults.
* "UMOV", 8-bit element: `X[d] = ZeroExtend(Elem[V[n], i, 8], 32)`.
* "STP (SIMD&FP)", "LDP (SIMD&FP)", 64-bit, `Rn = SP`: `stD`, `ldD`, at `SP +
  off`, or pre-index at `SP - imm` (`SP[] = address`), or post-index at `SP`
  (`SP[] = address + imm`).

* "LDP (SIMD&FP)", 128-bit (`opc = 10`): `ldQ` at `address = X[n] + off`,
  or post-index at `address = X[n]`, then `X[n] = address + imm`; "STP
  (SIMD&FP)", 128-bit, post-index: `stQ` at `X[n]`, then `X[n] = address +
  imm`. Each offset is `imm7` times 16, here a multiple of 16 below 1024.
* "LDR (immediate, SIMD&FP)", 64-bit, unsigned offset 0: `V[t] =
  ZeroExtend(Mem[X[n], 8])`, a write of a 64-bit register zeroing the rest
  of the vector register.
* "SUBS (shifted register)", 64-bit, `Rd = 31`, no shift: `(-, nzcv) =
  AddWithCarry(X[n], NOT(X[m]), '1')`, VG's `flagsAdd`.

* "STP", 64-bit, signed offset with `Rt2 = 31`:
  `Mem[SP + off, 8] = X[t]; Mem[SP + off + 8, 8] = 0`.
* "MOVI", `cmode = 1110`, `op = 0`, `imm8 = 0`: replicate the zero byte
  across the vector. With Q clear the upper half is zeroed too.
* "ORN", both inputs XZR: `X[d] = 0 OR NOT(0)`. "LSRV": shift right
  logically by `UInt(X[m]) MOD 64`. "ADD (shifted register)": add the
  right-shifted second operand. "CSEL": select `X[n]` if the condition
  holds, zero otherwise.

An access through `sp` faults unless it is 16-byte aligned, as Linux's
SCTLR_EL1.SA0 makes it (DDI 0487 D1.3.10, "SP alignment checking"), and
AAPCS64 keeps it (§6.4.5.1, "SP mod 16 = 0"). -/
def exec : Instr → State → Option State
  -- DDI 0487 C6.2, C7.2. LDR S clears the high bits, LD1 preserves other lanes.
  | .ldrbSp t k, s =>
    if s.vg.sp.toNat % 16 = 0 then
      (s.vg.load (s.vg.sp + BitVec.ofNat 64 k.val) 1).map fun b =>
        { s with vg := s.vg.write .w t (b.setWidth 32) }
    else none
  | .ldrSSp t k, s =>
    if s.vg.sp.toNat % 16 = 0 then
      (s.vg.load (s.vg.sp + BitVec.ofNat 64 (4 * k.val)) 4).map fun w =>
        { s with vg := s.vg.setV t (w.setWidth 128) }
    else none
  | .stpQ t u n k, s =>
    (stQ s.vg (s.vg.gpr n + BitVec.ofNat 64 (16 * k.val)) t u).map fun g => { s with vg := g }
  | .strQRegShl t n m, s =>
    (s.vg.store (s.vg.gpr n + (s.vg.gpr m <<< 4)) 16 (s.vg.v t)).map fun g => { s with vg := g }
  | .negW d m, s => some { s with vg := s.vg.write .w d (-(s.vg.read .w m)) }
  | .andImmW d n l, s =>
    some { s with vg := s.vg.write .w d (s.vg.read .w n &&& BitVec.ofNat 32 (2^(l.val+1)-1)) }
  | .ubfxW d n b, s =>
    some { s with vg := s.vg.write .w d (((s.vg.read .w n).extractLsb' b.val 1).setWidth 32) }
  | .ld1S t n i, s =>
    (s.vg.load (s.vg.gpr n) 4).map fun w => { s with vg := s.vg.setV t (setLane (s.vg.v t) 32 i.val w) }
  | .strhW t n k, s =>
    (s.vg.store (s.vg.gpr n + BitVec.ofNat 64 (2 * k.val)) 2 ((s.vg.read .w t).setWidth 16)).map
      fun g => { s with vg := g }
  | .sturhW t n k, s =>
    (s.vg.store (s.vg.gpr n - BitVec.ofNat 64 k.val) 2 ((s.vg.read .w t).setWidth 16)).map
      fun g => { s with vg := g }
  | .subhnS high d n m, s =>
    let lane := fun i => (vword (s.vg.v n) i - vword (s.vg.v m) i).extractLsb' 16 16
    let v := lane 3 ++ lane 2 ++ lane 1 ++ lane 0
    some { s with vg := s.vg.setV d (if high then v ++ dreg s.vg d else v.setWidth 128) }
  -- DDI 0487 C6.2. Writeback never aliases a transfer register.
  | .tstLow n k, s =>
    let v := s.vg.gpr n &&& bitMask (k.val + 1) 0
    some { s with vg := { s.vg with nf := v.msb, zf := decide (v = 0), c := false, vf := false } }
  | .nop, s => some s
  | .saveFp k, s =>
    if s.vg.sp.toNat % 16 = 0 then
      let a := s.vg.sp - BitVec.ofNat 64 (16 * k.val)
      (s.vg.store a 8 s.x29).bind fun g =>
        (g.store (a + 8) 8 (s.vg.gpr .x30)).map fun g => { s with vg := { g with sp := a } }
    else none
  | .loadFp k, s =>
    if s.vg.sp.toNat % 16 = 0 then
      (s.vg.load s.vg.sp 8).map fun x =>
        { vg := { s.vg with sp := s.vg.sp + BitVec.ofNat 64 (16 * k.val) }, x29 := x }
    else none
  | .movSp n, s => some { s with vg := { s.vg with sp := n.elim s.x29 s.vg.gpr } }
  | .subToSp n k, s => some { s with vg := { s.vg with sp := s.vg.gpr n - BitVec.ofNat 64 k.val } }
  | .addFromSp d m, s => some { s with vg := s.vg.write .x d (s.vg.sp + s.vg.gpr m) }
  | .subFromSp d m sh, s => some { s with vg := s.vg.write .x d (s.vg.sp - (s.vg.gpr m <<< sh.val)) }
  | .cmpFp n, s => some { s with vg := s.vg.flagsAdd (s.vg.gpr n) (~~~s.x29) true }
  | .adcsZeroLeft d m, s => some { s with vg := s.vg.addWithCarry .x d 0 (s.vg.gpr m) s.vg.c }
  | .extrZeroLeft d m k, s => some { s with vg := s.vg.write .x d (s.vg.gpr m >>> k.val) }
  | .movZero d, s => some { s with vg := s.vg.write .x d 0 }
  | .ldrPost t n k, s =>
    if t = n then none else
    (s.vg.load (s.vg.gpr n) 8).map fun x =>
      { s with vg := (s.vg.write .x t x).write .x n (s.vg.gpr n + BitVec.ofNat 64 k.val) }
  | .ldrPre t n k, s =>
    if t = n then none else
    let a := s.vg.gpr n + BitVec.ofNat 64 k.val
    (s.vg.load a 8).map fun x => { s with vg := (s.vg.write .x t x).write .x n a }
  | .strPost t n k, s =>
    if t = n then none else
    (s.vg.store (s.vg.gpr n) 8 (s.vg.gpr t)).map fun g =>
      { s with vg := g.write .x n (s.vg.gpr n + BitVec.ofNat 64 k.val) }
  | .ldrReg t n m, s =>
    if n.aligned s then
      (s.vg.load (n.addr s + s.vg.gpr m) 8).map fun x => { s with vg := s.vg.write .x t x }
    else none
  | .ldur t n k, s =>
    (s.vg.load (s.vg.gpr n - BitVec.ofNat 64 k.val) 8).map fun x => { s with vg := s.vg.write .x t x }
  | .stur t n k, s =>
    (s.vg.store (s.vg.gpr n - BitVec.ofNat 64 k.val) 8 (t.elim 0 s.vg.gpr)).map fun g => { s with vg := g }
  | .stpBack t u n k, s =>
    let a := s.vg.gpr n - BitVec.ofNat 64 (8 * k.val)
    (s.vg.store a 8 (s.vg.gpr t)).bind fun g =>
      (g.store (a + 8) 8 (s.vg.gpr u)).map fun g => { s with vg := g }
  | .stpPost t u n k, s =>
    if t = n ∨ u = n then none else
    let a := s.vg.gpr n
    (s.vg.store a 8 (s.vg.gpr t)).bind fun g =>
      (g.store (a + 8) 8 (s.vg.gpr u)).map fun g => { s with vg := g.write .x n (a + BitVec.ofNat 64 (8 * k.val)) }
  | .stpZeros n k, s =>
    if n.aligned s then
      let a := n.addr s + BitVec.ofNat 64 (8 * k.val)
      (s.vg.store a 8 0).bind fun g => (g.store (a + 8) 8 0).map fun g => { s with vg := g }
    else none
  | .adrOffset d name off, s =>
    some { s with vg := s.vg.write .x d (s.vg.syms name + BitVec.ofNat 64 off) }
  -- DDI 0487 C6.2, shifted register operations. W writes zero-extend.
  | .bicW d n m, s => some { s with vg := s.vg.write .w d (s.vg.read .w n &&& ~~~s.vg.read .w m) }
  | .eorLsrW d n m k, s =>
    some { s with vg := s.vg.write .w d (s.vg.read .w n ^^^ (s.vg.read .w m >>> k.val)) }
  | .addLsl d n m k, s =>
    some { s with vg := s.vg.write .x d (s.vg.gpr n + (s.vg.gpr m <<< k.val)) }
  -- DDI 0487 C6.2, LDR/STR (immediate), LDP/STP. Read the bases before
  -- writeback. A pair accesses two consecutive elements, lower address first.
  | .ldrWPost t n, s =>
    if t = n then none else
    (s.vg.load (s.vg.gpr n) 4).map fun x =>
      { s with vg := (s.vg.write .w t x).write .x n (s.vg.gpr n + 4) }
  | .ldpW t u n off, s => loadPairW s t u n (s.vg.gpr n + BitVec.ofNat 64 (4 * off.val)) false
  | .ldpWPost t u n, s => loadPairW s t u n (s.vg.gpr n) true
  | .stpW t u n off, s =>
    let a := s.vg.gpr n + BitVec.ofNat 64 (4 * off.val)
    (s.vg.store a 4 (s.vg.read .w t)).bind fun g =>
      (g.store (a + 4) 4 (s.vg.read .w u)).map fun g => { s with vg := g }
  | .ldrFrame sz t b off, s =>
    if b.aligned s then
      (s.vg.load (b.addr s + BitVec.ofNat 64 (sz.bytes * off.val)) sz.bytes).map fun x =>
        { s with vg := s.vg.write sz t (x.setWidth sz.bits) }
    else none
  | .strFrame sz t b off, s =>
    if b.aligned s then
      (s.vg.store (b.addr s + BitVec.ofNat 64 (sz.bytes * off.val)) sz.bytes
        ((s.vg.read sz t).setWidth (8 * sz.bytes))).map fun g => { s with vg := g }
    else none
  | .ldpFrame t u b off, s =>
    if b.aligned s ∧ t ≠ u then
      let a := b.addr s + BitVec.ofNat 64 (8 * off.val)
      (s.vg.load a 8).bind fun x => (s.vg.load (a + 8) 8).map fun y =>
        { s with vg := (s.vg.write .x t x).write .x u y }
    else none
  | .stpFrameAt t u b off, s =>
    if b.aligned s then
      let a := b.addr s + BitVec.ofNat 64 (8 * off.val)
      (s.vg.store a 8 (s.vg.gpr t)).bind fun g =>
        (g.store (a + 8) 8 (s.vg.gpr u)).map fun g => { s with vg := g }
    else none
  | .saveFrame128, s =>
    if s.vg.sp.toNat % 16 = 0 then
      let a := s.vg.sp - 128
      (s.vg.store a 8 s.x29).bind fun g =>
        (g.store (a + 8) 8 (s.vg.gpr .x30)).map fun g => { s with vg := { g with sp := a } }
    else none
  | .restoreFrame128, s =>
    if s.vg.sp.toNat % 16 = 0 then
      (s.vg.load s.vg.sp 8).bind fun fp => (s.vg.load (s.vg.sp + 8) 8).map fun lr =>
        { x29 := fp, vg := { s.vg.write .x .x30 lr with sp := s.vg.sp + 128 } }
    else none
  | .restoreFrame16, s =>
    if s.vg.sp.toNat % 16 = 0 then
      (s.vg.load s.vg.sp 8).bind fun fp => (s.vg.load (s.vg.sp + 8) 8).map fun lr =>
        { x29 := fp, vg := { s.vg.write .x .x30 lr with sp := s.vg.sp + 16 } }
    else none
  | .subSp16, s => some { s with vg := { s.vg with sp := s.vg.sp - 16 } }
  | .addSp16, s => some { s with vg := { s.vg with sp := s.vg.sp + 16 } }
  | .vg i, s => (VG.AArch64.exec i s.vg).map fun g => { s with vg := g }
  | .ld1D t n post, s =>
    let base := s.vg.gpr n
    (s.vg.load base 8).map fun x =>
      let g := s.vg.setV t (x.setWidth 128)
      { s with vg := if post then g.write .x n (base + 8) else g }
  | .smulLong op high d n m, s =>
    some { s with vg := s.vg.setV d (op.eval high (s.vg.v d) (s.vg.v n) (s.vg.v m)) }
  | .ldrQPost t n imm, s =>
    let a := s.vg.gpr n
    (s.vg.load a 16).map fun x => { s with vg := (s.vg.setV t x).write .x n (a + imm.setWidth 64) }
  | .strQPost t n imm, s =>
    let a := s.vg.gpr n
    (s.vg.store a 16 (s.vg.v t)).map fun g => { s with vg := g.write .x n (a + imm.setWidth 64) }
  | .st1B8Post t n, s =>
    let base := s.vg.gpr n
    (s.vg.store base 8 (dreg s.vg t)).map fun g => { s with vg := g.write .x n (base + 8) }
  | .ld2Post a t n, s =>
    -- LD2 (multiple structures) loads even and odd elements into consecutive registers.
    let base := s.vg.gpr n
    (s.vg.load base 32).map fun pair =>
      let lo := pair.extractLsb' 0 128
      let hi := pair.extractLsb' 128 128
      let g := s.vg.setV t (VPermOp.uzp1.eval a lo hi)
      let g := g.setV t.succ (VPermOp.uzp2.eval a lo hi)
      { s with vg := g.write .x n (base + 32) }
  | .moviB d imm, s => some { s with vg := s.vg.setV d (ofVBytes fun _ => imm) }
  | .sqrdmulhS d n m, s =>
    (sqrdmulhS (s.vg.v n) (s.vg.v m)).map fun x => { s with vg := s.vg.setV d x }
  | .eor8 d n m, s =>
    let x := (s.vg.v n ^^^ s.vg.v m).setWidth 64
    some { s with vg := s.vg.setV d (x.setWidth 128) }
  | .ext8 d n m imm, s =>
    let pair := (s.vg.v m).setWidth 64 ++ (s.vg.v n).setWidth 64
    let x := pair.extractLsb' (8 * imm.val) 64
    some { s with vg := s.vg.setV d (x.setWidth 128) }
  | .ld1 cnt _ t n post, s =>
    if 1 ≤ cnt ∧ cnt ≤ 4 then
      (ldVecs s.vg (s.vg.gpr n) t cnt).map fun g =>
        { s with vg := advance g n (s.vg.gpr n) cnt post }
    else none
  | .st1 cnt _ t n post, s =>
    if 1 ≤ cnt ∧ cnt ≤ 4 then
      (stVecs s.vg (s.vg.gpr n) t cnt).map fun g =>
        { s with vg := advance g n (s.vg.gpr n) cnt post }
    else none
  | .stpFrame, s =>
    if s.vg.sp.toNat % 16 = 0 then
      let a := s.vg.sp - 16
      (s.vg.store a 8 s.x29).bind fun g =>
        (g.store (a + 8) 8 (g.gpr .x30)).map fun g => { s with vg := { g with sp := a } }
    else none
  | .movFp, s => some { s with x29 := s.vg.sp }
  | .ldrFp, s =>
    if s.vg.sp.toNat % 16 = 0 then
      (s.vg.load s.vg.sp 8).map fun x => { vg := { s.vg with sp := s.vg.sp + 16 }, x29 := x }
    else none
  | .ld4r t n post, s =>
    (ldReps s.vg (s.vg.gpr n) t 4).map fun g => { s with vg := if post then g.write .x n (s.vg.gpr n + 16) else g }
  | .cmpImm n imm, s =>
    if imm < 4096 then some { s with vg := s.vg.flagsAdd (s.vg.gpr n) (~~~(BitVec.ofNat 64 imm)) true }
    else none
  | .cmpImmW n imm, s =>
    some { s with vg := s.vg.flagsAdd (s.vg.read .w n) (~~~(BitVec.ofNat 32 imm.val)) true }
  | .tstBit n bit, s =>
    let v := s.vg.gpr n &&& ((1 : BitVec 64) <<< bit.val)
    some { s with vg := { s.vg with nf := v.msb, zf := decide (v = 0), c := false, vf := false } }
  | .subsImm d n imm, s =>
    if imm < 4096 then some { s with vg := s.vg.addWithCarry .x d (s.vg.gpr n) (~~~(BitVec.ofNat 64 imm)) true }
    else none
  | .addsImm d n imm, s =>
    if imm < 4096 then some { s with vg := s.vg.addWithCarry .x d (s.vg.gpr n) (BitVec.ofNat 64 imm) false }
    else none
  | .andImm d n ones rot, s =>
    if 0 < ones ∧ ones < 64 ∧ rot < 64 then
      some { s with vg := s.vg.write .x d (s.vg.gpr n &&& bitMask ones rot) }
    else none
  | .eorImm d n ones rot, s =>
    if 0 < ones ∧ ones < 64 ∧ rot < 64 then
      some { s with vg := s.vg.write .x d (s.vg.gpr n ^^^ bitMask ones rot) }
    else none
  | .adcZr d n, s | .adcZeroLeft d n, s => some { s with vg := s.vg.write .x d (s.vg.gpr n + BitVec.ofNat 64 s.vg.c.toNat) }
  | .neg d m, s => some { s with vg := s.vg.write .x d (0 - s.vg.gpr m) }
  | .movReg d m, s => some { s with vg := s.vg.write .x d (s.vg.gpr m) }
  | .ldpPost t1 t2 n imm, s =>
    if t1 ≠ t2 ∧ t1 ≠ n ∧ t2 ≠ n ∧ imm % 8 = 0 ∧ imm < 512 then
      let a := s.vg.gpr n
      (s.vg.load a 8).bind fun x => (s.vg.load (a + 8) 8).map fun y =>
        let g := (s.vg.write .x t1 (x.setWidth 64)).write .x t2 (y.setWidth 64)
        { s with vg := g.write .x n (a + BitVec.ofNat 64 imm) }
    else none
  | .ldrbReg t n m, s =>
    (s.vg.load (s.vg.gpr n + s.vg.gpr m) 1).map fun x => { s with vg := s.vg.write .w t (x.setWidth 32) }
  | .ldrbPreDec t n, s =>
    if t ≠ n then
      let a := s.vg.gpr n - 1
      (s.vg.load a 1).map fun x => { s with vg := (s.vg.write .x n a).write .w t (x.setWidth 32) }
    else none
  | .strbPostInc t n, s =>
    if t ≠ n then
      let a := s.vg.gpr n
      (s.vg.store a 1 ((s.vg.gpr t).setWidth 8)).map fun g => { s with vg := g.write .x n (a + 1) }
    else none
  | .umovB d n i, s =>
    if i < 16 then some { s with vg := s.vg.write .w d ((s.vg.v n).extractLsb' (8 * i) 8 |>.setWidth 32) }
    else none
  | .stpDPre t1 t2 imm, s =>
    if s.vg.sp.toNat % 16 = 0 ∧ imm % 16 = 0 ∧ 0 < imm ∧ imm ≤ 512 then
      let a := s.vg.sp - BitVec.ofNat 64 imm
      (stD s.vg a t1 t2).map fun g => { s with vg := { g with sp := a } }
    else none
  | .stpD t1 t2 off, s =>
    if s.vg.sp.toNat % 16 = 0 ∧ off % 8 = 0 ∧ off < 512 then
      (stD s.vg (s.vg.sp + BitVec.ofNat 64 off) t1 t2).map fun g => { s with vg := g }
    else none
  | .ldpD t1 t2 off, s =>
    if s.vg.sp.toNat % 16 = 0 ∧ off % 8 = 0 ∧ off < 512 then
      (ldD s.vg (s.vg.sp + BitVec.ofNat 64 off) t1 t2).map fun g => { s with vg := g }
    else none
  | .ldpDPost t1 t2 imm, s =>
    if s.vg.sp.toNat % 16 = 0 ∧ imm % 16 = 0 ∧ imm < 512 then
      (ldD s.vg s.vg.sp t1 t2).map fun g => { s with vg := { g with sp := s.vg.sp + BitVec.ofNat 64 imm } }
    else none
  | .ldpQ t1 t2 n off, s =>
    if off % 16 = 0 ∧ -1024 ≤ off ∧ off < 1024 then
      (ldQ s.vg (s.vg.gpr n + BitVec.ofInt 64 off) (s.vg.gpr n + BitVec.ofInt 64 (off + 16)) t1 t2).map
        fun g => { s with vg := g }
    else none
  | .ldpQPost t1 t2 n imm, s =>
    if imm % 16 = 0 ∧ imm < 1024 then
      (ldQ s.vg (s.vg.gpr n) (s.vg.gpr n + BitVec.ofNat 64 16) t1 t2).map fun g =>
        { s with vg := g.write .x n (s.vg.gpr n + BitVec.ofNat 64 imm) }
    else none
  | .stpQPost t1 t2 n imm, s =>
    if imm % 16 = 0 ∧ imm < 1024 then
      (stQ s.vg (s.vg.gpr n) t1 t2).map fun g =>
        { s with vg := g.write .x n (s.vg.gpr n + BitVec.ofNat 64 imm) }
    else none
  | .ldrD t n, s => (s.vg.load (s.vg.gpr n) 8).map fun x => { s with vg := s.vg.setV t (x.setWidth 128) }
  | .moviZero8 d, s => some { s with vg := s.vg.setV d 0 }
  | .mvnZr d, s => some { s with vg := s.vg.write .x d (~~~0#64) }
  | .stpZr t off, s =>
    if s.vg.sp.toNat % 16 = 0 ∧ off % 8 = 0 ∧ off < 512 then
      let a := s.vg.sp + BitVec.ofNat 64 off
      (s.vg.store a 8 (s.vg.gpr t)).bind fun g =>
        (g.store (a + 8) 8 0).map fun g => { s with vg := g }
    else none
  | .lsrv d n m, s =>
    some { s with vg := s.vg.write .x d (s.vg.gpr n >>> ((s.vg.gpr m).toNat % 64)) }
  | .lslv d n m, s =>
    some { s with vg := s.vg.write .x d (s.vg.gpr n <<< ((s.vg.gpr m).toNat % 64)) }
  | .addLsr d n m sh, s =>
    some { s with vg := s.vg.write .x d (s.vg.gpr n + (s.vg.gpr m >>> sh.val)) }
  | .cselZr d n cc, s =>
    some { s with vg := s.vg.write .x d (if cc.holds s.vg then s.vg.gpr n else 0) }
  | .subSp k, s => some { s with vg := { s.vg with sp := s.vg.sp - BitVec.ofNat 64 k.val } }
  | .addSp k, s => some { s with vg := { s.vg with sp := s.vg.sp + BitVec.ofNat 64 k.val } }
  | .ldpSp t u off, s =>
    if s.vg.sp.toNat % 16 = 0 ∧ t ≠ u then
      let a := s.vg.sp + BitVec.ofNat 64 (8 * off.val)
      (s.vg.load a 8).bind fun x => (s.vg.load (a + 8) 8).map fun y =>
        { s with vg := (s.vg.write .x t x).write .x u y }
    else none
  | .stpSp t u off, s =>
    if s.vg.sp.toNat % 16 = 0 then
      let a := s.vg.sp + BitVec.ofNat 64 (8 * off.val)
      (s.vg.store a 8 (s.vg.gpr t)).bind fun g =>
        (g.store (a + 8) 8 (s.vg.gpr u)).map fun g => { s with vg := g }
    else none
  | .savePair t u, s =>
    if s.vg.sp.toNat % 16 = 0 then
      let a := s.vg.sp - 16
      (s.vg.store a 8 (s.vg.gpr t)).bind fun g =>
        (g.store (a + 8) 8 (s.vg.gpr u)).map fun g => { s with vg := { g with sp := a } }
    else none
  | .restorePair t u, s =>
    if s.vg.sp.toNat % 16 = 0 ∧ t ≠ u then
      (s.vg.load s.vg.sp 8).bind fun x => (s.vg.load (s.vg.sp + 8) 8).map fun y =>
        { s with vg := { (s.vg.write .x t x).write .x u y with sp := s.vg.sp + 16 } }
    else none
  | .addsLsl d n m sh, s =>
    some { s with vg := s.vg.addWithCarry .x d (s.vg.gpr n) (s.vg.gpr m <<< sh.val) false }
  | .movMask d len rot, s => some { s with vg := s.vg.write .x d (bitMask (len.val + 1) rot.val) }
  | .movn d imm, s => some { s with vg := s.vg.write .x d (~~~(imm.setWidth 64)) }
  | .csetCs d, s | .adcZero d, s => some { s with vg := s.vg.write .x d (BitVec.ofNat 64 s.vg.c.toNat) }
  | .csetmCs d, s => some { s with vg := s.vg.write .x d (if s.vg.c then ~~~0#64 else 0) }
  | .csetmCc d, s => some { s with vg := s.vg.write .x d (if s.vg.c then 0 else ~~~0#64) }
  | .csetEq d, s => some { s with vg := s.vg.write .x d (BitVec.ofNat 64 s.vg.zf.toNat) }
  -- DDI 0487 C6.2, LDR (register), 64-bit, option LSL (UXTX), S = 1.
  | .ldrRegShl t n m, s =>
    (s.vg.load (s.vg.gpr n + (s.vg.gpr m <<< 3)) 8).map fun x => { s with vg := s.vg.write .x t x }
  | .csetCc d, s => some { s with vg := s.vg.write .x d (BitVec.ofNat 64 (!s.vg.c).toNat) }
  -- DDI 0487 C6.2, SBCS, Rd = 31: AddWithCarry(X[n], NOT(X[m]), PSTATE.C) sets NZCV only.
  | .sbcsCmp n m, s => some { s with vg := s.vg.flagsAdd (s.vg.gpr n) (~~~(s.vg.gpr m)) s.vg.c }
  | .sbcsCmpZeroLeft m, s => some { s with vg := s.vg.flagsAdd (0#64) (~~~(s.vg.gpr m)) s.vg.c }
  -- DDI 0487 C6.2, STR (register), 64-bit, option LSL (UXTX), S = 1.
  | .strZeroRegShl n m, s =>
    (s.vg.store (s.vg.gpr n + (s.vg.gpr m <<< 3)) 8 0).map fun g => { s with vg := g }
  | .strRegShl t n m, s =>
    (s.vg.store (s.vg.gpr n + (s.vg.gpr m <<< 3)) 8 (s.vg.gpr t)).map fun g => { s with vg := g }
  -- STR (register), 64-bit, option LSL (UXTX), S = 0.
  | .strReg t n m, s =>
    (s.vg.store (s.vg.gpr n + s.vg.gpr m) 8 (s.vg.gpr t)).map fun g => { s with vg := g }
  -- ADDS and SUBS (shifted register): AddWithCarry(X[n], 0, '0'), (0, 0, '0'),
  -- (0, NOT(0), '1'). ORN: X[d] = 0 OR NOT(X[m]).
  | .addsZr d n, s => some { s with vg := s.vg.addWithCarry .x d (s.vg.gpr n) 0 false }
  | .addsZeros d, s => some { s with vg := s.vg.addWithCarry .x d 0 0 false }
  | .subsZeros d, s => some { s with vg := s.vg.addWithCarry .x d 0 (~~~0#64) true }
  | .mvnReg d m, s => some { s with vg := s.vg.write .x d (~~~(s.vg.gpr m)) }
  | .cselZeroLeft d m cc, s =>
    some { s with vg := s.vg.write .x d (if cc.holds s.vg then 0 else s.vg.gpr m) }
  | .adcsZr d n, s => some { s with vg := s.vg.addWithCarry .x d (s.vg.gpr n) 0 s.vg.c }
  | .sbcsZr d n, s => some { s with vg := s.vg.addWithCarry .x d (s.vg.gpr n) (~~~0#64) s.vg.c }
  | .sbcZr d n, s =>
    some { s with vg := s.vg.write .x d (s.vg.gpr n + ~~~0#64 + BitVec.ofNat 64 s.vg.c.toNat) }
  | .sbcsFlags n, s => some { s with vg := s.vg.flagsAdd (s.vg.gpr n) (~~~0#64) s.vg.c }
  -- Xn - 0 never borrows or overflows. Keep the zero operand out of
  -- flagsAdd: reducing the complemented constant in proofs expands 2^64-1.
  | .cmpZr n, s =>
    let x := s.vg.gpr n
    some { s with vg := { s.vg with nf := x.msb, zf := decide (x = 0), c := true, vf := false } }
  | .cmpReg n m, s => some { s with vg := s.vg.flagsAdd (s.vg.gpr n) (~~~(s.vg.gpr m)) true }
  | .ccmpReg n m nzcv cc, s =>
    some { s with vg := if cc.holds s.vg then
      s.vg.flagsAdd (s.vg.gpr n) (~~~(s.vg.gpr m)) true else { s.vg with
        nf := nzcv.val.testBit 3, zf := nzcv.val.testBit 2, c := nzcv.val.testBit 1,
        vf := nzcv.val.testBit 0 } }
  | .csetmNe d, s => some { s with vg := s.vg.write .x d (if s.vg.zf then 0 else ~~~0#64) }
  | .addsFlags n m, s => some { s with vg := s.vg.flagsAdd (s.vg.gpr n) (s.vg.gpr m) false }
  | .negs d m, s => some { s with vg := s.vg.addWithCarry .x d 0 (~~~(s.vg.gpr m)) true }

/-- The addresses an instruction accesses: VG's for its own, and for the
others each register's or doubleword's. -/
def addrs : Instr → State → List Addr
  | .ldrbSp _ k, s => [s.vg.sp + BitVec.ofNat 64 k.val]
  | .ldrSSp _ k, s => [s.vg.sp + BitVec.ofNat 64 (4 * k.val)]
  | .stpQ _ _ n k, s =>
    let a := s.vg.gpr n + BitVec.ofNat 64 (16 * k.val)
    [a, a + 16]
  | .strQRegShl _ n m, s => [s.vg.gpr n + (s.vg.gpr m <<< 4)]
  | .ld1S _ n _, s => [s.vg.gpr n]
  | .strhW _ n k, s => [s.vg.gpr n + BitVec.ofNat 64 (2 * k.val)]
  | .sturhW _ n k, s => [s.vg.gpr n - BitVec.ofNat 64 k.val]
  | .negW .., _ | .andImmW .., _ | .ubfxW .., _ | .subhnS .., _ => []
  | .tstLow .., _ | .nop, _ | .movSp .., _ | .subToSp .., _ | .addFromSp .., _ | .subFromSp .., _
  | .cmpFp .., _ | .adcsZeroLeft .., _ | .extrZeroLeft .., _ | .movZero .., _ => []
  | .saveFp k, s => let a := s.vg.sp - BitVec.ofNat 64 (16 * k.val); [a, a + 8]
  | .loadFp _, s => [s.vg.sp]
  | .ldrPost _ n _, s | .strPost _ n _, s => [s.vg.gpr n]
  | .ldrPre _ n k, s => [s.vg.gpr n + BitVec.ofNat 64 k.val]
  | .ldrReg _ n m, s => [n.addr s + s.vg.gpr m]
  | .ldrRegShl _ n m, s | .strRegShl _ n m, s | .strZeroRegShl n m, s => [s.vg.gpr n + (s.vg.gpr m <<< 3)]
  | .strReg _ n m, s => [s.vg.gpr n + s.vg.gpr m]
  | .ldur _ n k, s | .stur _ n k, s => [s.vg.gpr n - BitVec.ofNat 64 k.val]
  | .stpBack _ _ n k, s => let a := s.vg.gpr n - BitVec.ofNat 64 (8 * k.val); [a, a + 8]
  | .stpPost _ _ n _, s => [s.vg.gpr n, s.vg.gpr n + 8]
  | .stpZeros n k, s => let a := n.addr s + BitVec.ofNat 64 (8 * k.val); [a, a + 8]
  | .adrOffset .., _ => []
  | .bicW .., _ | .eorLsrW .., _ | .addLsl .., _ | .subSp16, _ | .addSp16, _ => []
  | .ldrWPost _ n, s => [s.vg.gpr n]
  | .ldpW _ _ n off, s | .stpW _ _ n off, s =>
    let a := s.vg.gpr n + BitVec.ofNat 64 (4 * off.val)
    [a, a + 4]
  | .ldpWPost _ _ n, s => [s.vg.gpr n, s.vg.gpr n + 4]
  | .ldrFrame sz _ b off, s | .strFrame sz _ b off, s =>
    [b.addr s + BitVec.ofNat 64 (sz.bytes * off.val)]
  | .ldpFrame _ _ b off, s | .stpFrameAt _ _ b off, s =>
    let a := b.addr s + BitVec.ofNat 64 (8 * off.val)
    [a, a + 8]
  | .saveFrame128, s => [s.vg.sp - 128, s.vg.sp - 128 + 8]
  | .restoreFrame128, s | .restoreFrame16, s => [s.vg.sp, s.vg.sp + 8]
  | .vg i, s => VG.AArch64.addrs i s.vg
  | .ld1D _ n _, s | .st1B8Post _ n, s => [s.vg.gpr n]
  | .ld2Post _ _ n, s => [s.vg.gpr n, s.vg.gpr n + 16]
  | .moviB .., _ | .sqrdmulhS .., _ => []
  | .ldrQPost _ n _, s | .strQPost _ n _, s => [s.vg.gpr n]
  | .eor8 .., _ | .ext8 .., _ | .smulLong .., _ => []
  | .ld1 cnt _ _ n _, s | .st1 cnt _ _ n _, s =>
    (List.range cnt).map fun j => s.vg.gpr n + BitVec.ofNat 64 (16 * j)
  | .ldpSp _ _ off, s | .stpSp _ _ off, s =>
    let a := s.vg.sp + BitVec.ofNat 64 (8 * off.val)
    [a, a + 8]
  | .restorePair .., s => [s.vg.sp, s.vg.sp + 8]
  | .savePair .., s => [s.vg.sp - 16, s.vg.sp - 16 + 8]
  | .subSp .., _ | .addSp .., _ | .addsLsl .., _ | .movMask .., _ | .movn .., _
  | .csetCs .., _ | .adcZero .., _ | .csetmCc .., _ | .csetmCs .., _ | .csetEq .., _ | .cselZeroLeft .., _
  | .adcsZr .., _ | .sbcsZr .., _ | .sbcZr .., _ | .sbcsFlags .., _ | .cmpZr .., _
  | .csetCc .., _ | .sbcsCmp .., _ | .sbcsCmpZeroLeft .., _
  | .addsZr .., _ | .addsZeros .., _ | .subsZeros .., _ | .mvnReg .., _ => []
  | .stpFrame, s => [s.vg.sp - 16, s.vg.sp - 8]
  | .ldrFp, s => [s.vg.sp]
  | .movFp, _ => []
  | .ld4r _ n _, s => (List.range 4).map fun j => s.vg.gpr n + BitVec.ofNat 64 (4 * j)
  | .ldpPost _ _ n _, s => [s.vg.gpr n, s.vg.gpr n + 8]
  | .ldrbReg _ n m, s => [s.vg.gpr n + s.vg.gpr m]
  | .ldrbPreDec _ n, s => [s.vg.gpr n - 1]
  | .strbPostInc _ n, s => [s.vg.gpr n]
  | .stpDPre _ _ imm, s => [s.vg.sp - BitVec.ofNat 64 imm, s.vg.sp - BitVec.ofNat 64 imm + 8]
  | .stpZr _ off, s | .stpD _ _ off, s | .ldpD _ _ off, s =>
    [s.vg.sp + BitVec.ofNat 64 off, s.vg.sp + BitVec.ofNat 64 off + 8]
  | .ldpDPost _ _ _, s => [s.vg.sp, s.vg.sp + 8]
  | .ldpQ _ _ n off, s =>
    [s.vg.gpr n + BitVec.ofInt 64 off, s.vg.gpr n + BitVec.ofInt 64 (off + 16)]
  | .ldpQPost _ _ n _, s | .stpQPost _ _ n _, s => [s.vg.gpr n, s.vg.gpr n + BitVec.ofNat 64 16]
  | .ldrD _ n, s => [s.vg.gpr n]
  | .moviZero8 .., _ | .mvnZr .., _ | .lsrv .., _ | .lslv .., _ | .addLsr .., _ | .cselZr .., _
  | .cmpImmW .., _ | .tstBit .., _
  | .cmpImm .., _ | .subsImm .., _ | .addsImm .., _ | .andImm .., _ | .eorImm .., _ | .adcZr .., _ | .adcZeroLeft .., _ | .neg .., _
  | .movReg .., _ | .umovB .., _ | .cmpReg .., _
  | .ccmpReg .., _ | .csetmNe .., _ | .addsFlags .., _ | .negs .., _ => []

/-- The CPU features beyond the baseline: VG's for its own, none for the
others, which are A64 and AdvSIMD baseline instructions. -/
def Instr.requires : Instr → List String
  | .vg i => i.requires
  | _ => []

/-- VG models BL and RET, including linker veneers that can overwrite
x16, x17 and NZCV. The extra x29 travels with the callee state. A top-level
return is the RET appended by `function`, with x30 preserved by its proof.
Only explicit frame instructions are supported. -/
abbrev isa : ISA where
  State := State
  Instr := Instr
  Cond := Cond
  exec := exec
  addrs := addrs
  eval
    | .vg c, s => VG.AArch64.eval c s.vg
    | .flags c, s => some (c.holds s.vg)
  call s := (VG.AArch64.call s.vg).map fun g => {s with vg := g}
  callAddrs _ := []
  ret s u := (VG.AArch64.ret s.vg u.vg).map fun g => {u with vg := g}
  retAddrs _ := []
  writesSp
    | .saveFp .. | .loadFp .. | .movSp .. | .subToSp .. => true
    | .saveFrame128 | .restoreFrame128 | .restoreFrame16 | .subSp16 | .addSp16 => true
    | .subSp .. | .addSp .. | .savePair .. | .restorePair .. => true
    | .stpFrame | .ldrFp | .stpDPre .. | .ldpDPost .. => true
    | _ => false
  push _ _ := none
  pop _ _ _ := none
  requires := Instr.requires
  -- As VG's own models set them (`ISA.ptrEq`): Lean's pointer test at this
  -- model's concrete code type.
  ptrEq := withPtrEq
  ptrEqDec := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl)

/-! ## Machine code -/

/-- The `opcode` field (15–12) of LD1 and ST1 (multiple structures) for
`cnt` registers: `0111` one, `1010` two, `0110` three, `0010` four. -/
def ldstOpcode : Nat → Option Nat
  | 1 => some 0b0111
  | 2 => some 0b1010
  | 3 => some 0b0110
  | 4 => some 0b0010
  | _ => none

/-- The machine code of an instruction (DDI 0487 C6.2 and C7.2): VG's
encoding of its own (`Instr.encode`); LD1 and ST1 (multiple structures),
128-bit (`Q = 1`), `0 Q 0011000 L 000000 opcode size Rn Rt` with no offset
and `0 Q 0011001 L 0 11111 opcode size Rn Rt` post-index by the immediate,
`L` 1 for LD1; and the frame's three fixed words. -/
def Instr.encode : Instr → Option (List Nat)
  | .ldrbSp t k => some [0x394003E0 ||| k.val <<< 10 ||| t.index]
  | .ldrSSp t k => some [0xBD4003E0 ||| k.val <<< 10 ||| t.index]
  | .stpQ t u n k => qpair 0xAD000000 t u n (16 * k.val : Nat)
  | .strQRegShl t n m => some [0x3CA07800 ||| Enc.rdnm t.index n.index m.index]
  | .negW d m => some [0x4B0003E0 ||| m.index <<< 16 ||| d.index]
  | .strhW t n k => some [0x79000000 ||| k.val <<< 10 ||| n.index <<< 5 ||| t.index]
  | .sturhW t n k => some [0x78000000 ||| ((512 - k.val) % 512) <<< 12 ||| n.index <<< 5 ||| t.index]
  | .andImmW d n l => some [0x12000000 ||| l.val <<< 10 ||| n.index <<< 5 ||| d.index]
  | .ubfxW d n b => some [0x53000000 ||| b.val <<< 16 ||| b.val <<< 10 ||| n.index <<< 5 ||| d.index]
  | .ld1S t n i =>
    some [0x0D408000 ||| (i.val / 2) <<< 30 ||| (i.val % 2) <<< 12 ||| n.index <<< 5 ||| t.index]
  | .subhnS high d n m =>
    some [(if high then 0x4E606000 else 0x0E606000) ||| Enc.rdnm d.index n.index m.index]
  | .tstLow n k => some [0xF240001F ||| k.val <<< 10 ||| n.index <<< 5]
  | .nop => some [0xD503201F]
  | .saveFp k => some [0xA9807BFD ||| ((128 - 2 * k.val) % 128) <<< 15]
  | .loadFp k => some [0xF84007FD ||| k.val <<< 16]
  | .movSp n => some [0x9100001F ||| (n.elim 29 Reg.index) <<< 5]
  | .subToSp n k => some [0xD100001F ||| k.val <<< 10 ||| n.index <<< 5]
  | .addFromSp d m => some [0x8B2063E0 ||| m.index <<< 16 ||| d.index]
  | .subFromSp d m sh => some [0xCB2063E0 ||| m.index <<< 16 ||| sh.val <<< 10 ||| d.index]
  | .cmpFp n => some [0xEB1D001F ||| n.index <<< 5]
  | .adcsZeroLeft d m => some [0xBA0003E0 ||| m.index <<< 16 ||| d.index]
  | .extrZeroLeft d m k => some [0x93C003E0 ||| m.index <<< 16 ||| k.val <<< 10 ||| d.index]
  | .movZero d => some [0xAA1F03E0 ||| d.index]
  | .ldrPost t n k => some [0xF8400400 ||| k.val <<< 12 ||| n.index <<< 5 ||| t.index]
  | .ldrPre t n k => some [0xF8400C00 ||| k.val <<< 12 ||| n.index <<< 5 ||| t.index]
  | .strPost t n k => some [0xF8000400 ||| k.val <<< 12 ||| n.index <<< 5 ||| t.index]
  | .ldrReg t n m => some [0xF8606800 ||| Enc.rdnm t.index n.index m.index]
  | .ldur t n k => some [0xF8400000 ||| ((512 - k.val) % 512) <<< 12 ||| n.index <<< 5 ||| t.index]
  | .stur t n k => some [0xF8000000 ||| ((512 - k.val) % 512) <<< 12 ||| n.index <<< 5 ||| t.elim 31 Reg.index]
  | .stpBack t u n k =>
    some [0xA9000000 ||| ((128 - k.val) % 128) <<< 15 ||| u.index <<< 10 ||| n.index <<< 5 ||| t.index]
  | .stpPost t u n k => some [0xA8800000 ||| k.val <<< 15 ||| u.index <<< 10 ||| n.index <<< 5 ||| t.index]
  | .stpZeros n k => some [0xA9007C1F ||| k.val <<< 15 ||| n.index <<< 5]
  | .adrOffset .. => none -- layout supplies the two ELF relocations
  -- DDI 0487 C6.2: shift field 01 for LSR, 00 for LSL.
  | .bicW d n m => some [0x0A200000 ||| Enc.rdnm d.index n.index m.index]
  | .eorLsrW d n m sh => some [0x4A400000 ||| sh.val <<< 10 ||| Enc.rdnm d.index n.index m.index]
  | .addLsl d n m sh => some [0x8B000000 ||| sh.val <<< 10 ||| Enc.rdnm d.index n.index m.index]
  -- The offsets in the signed imm7 fields here are nonnegative, except
  -- the fixed pre-index of -128 (-16 doublewords) for the frame record.
  | .ldrWPost t n => some [0xB8404400 ||| n.index <<< 5 ||| t.index]
  | .ldpW t u n off => some [0x29400000 ||| off.val <<< 15 ||| u.index <<< 10 ||| n.index <<< 5 ||| t.index]
  | .ldpWPost t u n => some [0x28C10000 ||| u.index <<< 10 ||| n.index <<< 5 ||| t.index]
  | .stpW t u n off => some [0x29000000 ||| off.val <<< 15 ||| u.index <<< 10 ||| n.index <<< 5 ||| t.index]
  | .ldrFrame sz t b off =>
    some [(if sz == .x then 0xF9400000 else 0xB9400000) ||| off.val <<< 10 ||| b.index <<< 5 ||| t.index]
  | .strFrame sz t b off =>
    some [(if sz == .x then 0xF9000000 else 0xB9000000) ||| off.val <<< 10 ||| b.index <<< 5 ||| t.index]
  | .ldpFrame t u b off => some [0xA9400000 ||| off.val <<< 15 ||| u.index <<< 10 ||| b.index <<< 5 ||| t.index]
  | .stpFrameAt t u b off => some [0xA9000000 ||| off.val <<< 15 ||| u.index <<< 10 ||| b.index <<< 5 ||| t.index]
  | .saveFrame128 => some [0xA9B87BFD]
  | .restoreFrame128 => some [0xA8C87BFD]
  | .restoreFrame16 => some [0xA8C17BFD]
  | .subSp16 => some [0xD10043FF]
  | .addSp16 => some [0x910043FF]
  | .vg i => i.encode
  | .ld1D t n post =>
    some [(if post then 0x0CDF7C00 else 0x0C407C00) ||| n.index <<< 5 ||| t.index]
  | .smulLong op high d n m =>
    let base := match op with
      | .smull => 0x0EA0C000
      | .smlal => 0x0EA08000
      | .smlsl => 0x0EA0A000
    some [Enc.v3 (base ||| high.toNat <<< 30) d n m]
  | .ldrQPost t n imm => some [0x3CC00400 ||| imm.toNat <<< 12 ||| n.index <<< 5 ||| t.index]
  | .strQPost t n imm => some [0x3C800400 ||| imm.toNat <<< 12 ||| n.index <<< 5 ||| t.index]
  | .st1B8Post t n => some [0x0C9F7000 ||| n.index <<< 5 ||| t.index]
  | .ld2Post a t n => some [0x4CDF8000 ||| Enc.vsize a <<< 10 ||| n.index <<< 5 ||| t.index]
  | .moviB d imm =>
    some [0x4F00E400 ||| (imm.toNat >>> 5) <<< 16 ||| (imm.toNat % 32) <<< 5 ||| d.index]
  | .sqrdmulhS d n m => some [Enc.v3 0x6EA0B400 d n m]
  | .eor8 d n m => some [Enc.v3 0x2E201C00 d n m]
  | .ext8 d n m imm => some [Enc.v3 (0x2E000000 ||| imm.val <<< 11) d n m]
  | .ld1 cnt a t n post =>
    (ldstOpcode cnt).map fun op =>
      [(if post then 0x4CDF0000 else 0x4C400000) ||| op <<< 12 ||| Enc.vsize a <<< 10 |||
        n.index <<< 5 ||| t.index]
  | .st1 cnt a t n post =>
    (ldstOpcode cnt).map fun op =>
      [(if post then 0x4C9F0000 else 0x4C000000) ||| op <<< 12 ||| Enc.vsize a <<< 10 |||
        n.index <<< 5 ||| t.index]
  -- STP (64-bit, pre-index): `10 101 0 011 0 imm7 Rt2 Rn Rt`, `imm7 = -2`.
  | .stpFrame => some [0xA9BF7BFD]
  -- ADD (immediate): `1 0 0 100010 0 imm12 Rn Rd`, `Rn = 31` (SP), `Rd = 29`.
  | .movFp => some [0x910003FD]
  -- LDR (immediate, 64-bit, post-index): `11 111 0 00 01 0 imm9 01 Rn Rt`, `imm9 = 16`.
  | .ldrFp => some [0xF84107FD]
  -- LD4R, `size = 10`, `Q = 1`: `0 Q 0011010 1 1 00000 111 0 size Rn Rt`, or
  -- post-index by the immediate, `0 Q 0011011 1 1 11111 111 0 size Rn Rt`.
  | .ld4r t n post => some [(if post then 0x4DFFE800 else 0x4D60E800) ||| n.index <<< 5 ||| t.index]
  -- SUBS (immediate), ADDS (immediate): `sf op 1 100010 0 imm12 Rn Rd`.
  | .cmpImm n imm => (Enc.addSubImm 0x71000000 .x Enc.r31 n.index imm).map ([·])
  | .cmpImmW n imm => (Enc.addSubImm 0x71000000 .w Enc.r31 n.index imm.val).map ([·])
  -- ANDS XZR, Xn, #mask. ROR of a single one by -bit mod 64.
  | .tstBit n bit => some [0xF240001F ||| ((64 - bit.val) % 64) <<< 16 ||| n.index <<< 5]
  | .subsImm d n imm => (Enc.addSubImm 0x71000000 .x d.index n.index imm).map ([·])
  | .addsImm d n imm => (Enc.addSubImm 0x31000000 .x d.index n.index imm).map ([·])
  -- AND (immediate), 64-bit: `1 00 100100 N immr imms Rn Rd`, `N = 1`.
  | .andImm d n ones rot =>
    if 0 < ones ∧ ones < 64 ∧ rot < 64 then
      some [0x92400000 ||| rot <<< 16 ||| (ones - 1) <<< 10 ||| n.index <<< 5 ||| d.index]
    else none
  -- EOR (immediate), opc = 10.
  | .eorImm d n ones rot =>
    if 0 < ones ∧ ones < 64 ∧ rot < 64 then
      some [0xD2400000 ||| rot <<< 16 ||| (ones - 1) <<< 10 ||| n.index <<< 5 ||| d.index]
    else none
  -- ADC: `1 0 0 11010000 Rm 000000 Rn Rd`, `Rm = 31`.
  | .adcZr d n => some [0x9A000000 ||| Enc.rdnm d.index n.index Enc.r31]
  -- SUB (shifted register): `1 1 0 01011 00 0 Rm 000000 Rn Rd`, `Rn = 31`.
  | .neg d m => some [0xCB000000 ||| Enc.rdnm d.index Enc.r31 m.index]
  -- ORR (shifted register): `1 01 01010 00 0 Rm 000000 Rn Rd`, `Rn = 31`.
  | .movReg d m => some [0xAA000000 ||| Enc.rdnm d.index Enc.r31 m.index]
  -- LDP, 64-bit, post-index: `10 101 0 001 1 imm7 Rt2 Rn Rt`, `imm7 = imm / 8`.
  | .ldpPost t1 t2 n imm =>
    if imm % 8 = 0 ∧ imm < 512 then
      some [0xA8C00000 ||| (imm / 8) <<< 15 ||| t2.index <<< 10 ||| n.index <<< 5 ||| t1.index]
    else none
  -- LDRB (register): `00 111 0 00 01 1 Rm 011 0 10 Rn Rt`.
  | .ldrbReg t n m => some [0x38606800 ||| Enc.rdnm t.index n.index m.index]
  -- LDRB (immediate), pre-index: `00 111 0 00 01 0 imm9 11 Rn Rt`, `imm9 = -1`.
  | .ldrbPreDec t n => some [0x385FFC00 ||| n.index <<< 5 ||| t.index]
  -- STRB (immediate), post-index: `00 111 0 00 00 0 imm9 01 Rn Rt`, `imm9 = 1`.
  | .strbPostInc t n => some [0x38001400 ||| n.index <<< 5 ||| t.index]
  -- UMOV, to a 32-bit register: `0 0 0 01110000 imm5 0 0111 1 Rn Rd`, `imm5 = i:1`.
  | .umovB d n i => (Enc.imm5 .b16 i).map fun m => [0x0E003C00 ||| m <<< 16 ||| n.index <<< 5 ||| d.index]
  -- STP and LDP (SIMD&FP), 64-bit (`opc = 01`), `Rn = 31` (SP): `01 101 1 mode L
  -- imm7 Rt2 Rn Rt`, `mode` 011 pre-index, 010 signed offset, 001 post-index.
  | .stpDPre t1 t2 imm => dpair 0x6D800000 t1 t2 ((128 - imm / 8) % 128)
  | .stpD t1 t2 off => dpair 0x6D000000 t1 t2 (off / 8)
  | .ldpD t1 t2 off => dpair 0x6D400000 t1 t2 (off / 8)
  | .ldpDPost t1 t2 imm => dpair 0x6CC00000 t1 t2 (imm / 8)
  -- LDP and STP (SIMD&FP), 128-bit (`opc = 10`): `10 101 1 mode L imm7 Rt2 Rn Rt`,
  -- `mode` 010 signed offset, 001 post-index, `imm7` the offset over 16.
  | .ldpQ t1 t2 n off => qpair 0xAD400000 t1 t2 n off
  | .ldpQPost t1 t2 n imm => qpair 0xACC00000 t1 t2 n imm
  | .stpQPost t1 t2 n imm => qpair 0xAC800000 t1 t2 n imm
  -- LDR (immediate, SIMD&FP), 64-bit, unsigned offset: `11 111 1 01 01 imm12 Rn Rt`, `imm12 = 0`.
  | .ldrD t n => some [0xFD400000 ||| n.index <<< 5 ||| t.index]
  -- MOVI (byte), `cmode = 1110`, `Q = 0`, `imm8 = 0`.
  | .moviZero8 d => some [0x0F00E400 ||| d.index]
  | .mvnZr d => some [0xAA200000 ||| Enc.rdnm d.index Enc.r31 Enc.r31]
  -- STP, signed offset, `imm7 = off / 8`, `Rt2 = Rn = 31`.
  | .stpZr t off =>
    if off % 8 = 0 ∧ off < 512 then
      some [0xA9000000 ||| (off / 8) <<< 15 ||| Enc.r31 <<< 10 ||| Enc.r31 <<< 5 ||| t.index]
    else none
  | .lsrv d n m => some [0x9AC02400 ||| Enc.rdnm d.index n.index m.index]
  | .lslv d n m => some [0x9AC02000 ||| Enc.rdnm d.index n.index m.index]
  | .addLsr d n m sh => some [0x8B400000 ||| sh.val <<< 10 ||| Enc.rdnm d.index n.index m.index]
  | .cselZr d n cc => some [0x9A800000 ||| Enc.cond cc <<< 12 ||| Enc.rdnm d.index n.index Enc.r31]
  | .subSp k => some [0xD10003FF ||| k.val <<< 10]
  | .addSp k => some [0x910003FF ||| k.val <<< 10]
  | .ldpSp t u off => some [0xA94003E0 ||| off.val <<< 15 ||| u.index <<< 10 ||| t.index]
  | .stpSp t u off => some [0xA90003E0 ||| off.val <<< 15 ||| u.index <<< 10 ||| t.index]
  | .savePair t u => some [0xA9BF03E0 ||| u.index <<< 10 ||| t.index]
  | .restorePair t u => some [0xA8C103E0 ||| u.index <<< 10 ||| t.index]
  | .addsLsl d n m sh => some [0xAB000000 ||| sh.val <<< 10 ||| Enc.rdnm d.index n.index m.index]
  | .movMask d len rot => some [0xB24003E0 ||| rot.val <<< 16 ||| len.val <<< 10 ||| d.index]
  | .movn d imm => some [0x92800000 ||| imm.toNat <<< 5 ||| d.index]
  | .csetCs d => some [0x9A9F37E0 ||| d.index]
  | .adcZeroLeft d m => some [0x9A000000 ||| Enc.rdnm d.index Enc.r31 m.index]
  | .adcZero d => some [0x9A1F03E0 ||| d.index]
  | .csetmCs d => some [0xDA9F33E0 ||| d.index]
  | .csetmCc d => some [0xDA9F23E0 ||| d.index]
  | .csetEq d => some [0x9A9F17E0 ||| d.index]
  | .ldrRegShl t n m => some [0xF8607800 ||| Enc.rdnm t.index n.index m.index]
  | .csetCc d => some [0x9A9F27E0 ||| d.index]
  | .sbcsCmp n m => some [0xFA000000 ||| Enc.rdnm Enc.r31 n.index m.index]
  | .sbcsCmpZeroLeft m => some [0xFA000000 ||| Enc.rdnm Enc.r31 Enc.r31 m.index]
  | .strZeroRegShl n m => some [0xF8207800 ||| Enc.rdnm Enc.r31 n.index m.index]
  | .strRegShl t n m => some [0xF8207800 ||| Enc.rdnm t.index n.index m.index]
  | .strReg t n m => some [0xF8206800 ||| Enc.rdnm t.index n.index m.index]
  | .addsZr d n => some [0xAB000000 ||| Enc.rdnm d.index n.index Enc.r31]
  | .addsZeros d => some [0xAB000000 ||| Enc.rdnm d.index Enc.r31 Enc.r31]
  | .subsZeros d => some [0xEB000000 ||| Enc.rdnm d.index Enc.r31 Enc.r31]
  | .mvnReg d m => some [0xAA200000 ||| Enc.rdnm d.index Enc.r31 m.index]
  | .cselZeroLeft d m cc => some [0x9A800000 ||| Enc.cond cc <<< 12 ||| Enc.rdnm d.index Enc.r31 m.index]
  | .adcsZr d n => some [0xBA1F0000 ||| n.index <<< 5 ||| d.index]
  | .sbcsZr d n => some [0xFA1F0000 ||| n.index <<< 5 ||| d.index]
  | .sbcZr d n => some [0xDA1F0000 ||| n.index <<< 5 ||| d.index]
  | .sbcsFlags n => some [0xFA1F001F ||| n.index <<< 5]
  | .cmpZr n => some [0xEB1F001F ||| n.index <<< 5]
  | .cmpReg n m => some [0xEB000000 ||| Enc.rdnm Enc.r31 n.index m.index]
  | .ccmpReg n m nzcv cc =>
    some [0xFA400000 ||| m.index <<< 16 ||| Enc.cond cc <<< 12 ||| n.index <<< 5 ||| nzcv.val]
  -- CSETM inverts the encoded CSINV condition: NE encodes EQ (0).
  | .csetmNe d => some [0xDA9F03E0 ||| d.index]
  | .addsFlags n m => some [0xAB000000 ||| Enc.rdnm Enc.r31 n.index m.index]
  | .negs d m => some [0xEB000000 ||| Enc.rdnm d.index Enc.r31 m.index]
where
  /-- An STP or LDP (SIMD&FP) through `sp` with `imm7`. -/
  dpair (base : Nat) (t1 t2 : VReg) (imm7 : Nat) : Option (List Nat) :=
    if imm7 < 128 then some [base ||| imm7 <<< 15 ||| t2.index <<< 10 ||| Enc.r31 <<< 5 ||| t1.index]
    else none
  /-- An LDP or STP (SIMD&FP), 128-bit, through `n`, by a signed
  seven-bit displacement scaled by 16. -/
  qpair (base : Nat) (t1 t2 : VReg) (n : Reg) (off : Int) : Option (List Nat) :=
    if off % 16 = 0 ∧ -1024 ≤ off ∧ off < 1024 then
      some [base ||| ((off / 16) % 128).toNat <<< 15 ||| t2.index <<< 10 ||| n.index <<< 5 ||| t1.index]
    else none

/-- A relocation the linker resolves in a program's machine code: the byte
offset of its instruction, ELF type, symbol and byte addend. -/
structure Reloc where
  off : Nat
  type : String
  sym : String
  addend : Nat
  deriving DecidableEq, Repr

/-- The word of a branch on `c` by `off` words from it: CBZ or CBNZ (`sf
011010 op imm19 Rt`), or B.cond (`0101010 0 imm19 0 cond`), `imm19` the
offset modulo `2 ^ 19`; `none` if it does not fit. -/
def branchWord (c : Cond) (off : Int) : Option Nat :=
  if -2 ^ 18 ≤ off ∧ off < 2 ^ 18 then
    let imm19 := (off % 2 ^ 19).toNat
    some (match c with
      | .vg (.zero sz r) => Enc.sf sz ||| 0b011010 <<< 25 ||| imm19 <<< 5 ||| r.index
      | .vg (.nonzero sz r) => Enc.sf sz ||| 0b011010 <<< 25 ||| 1 <<< 24 ||| imm19 <<< 5 ||| r.index
      | .flags cc => 0x54000000 ||| imm19 <<< 5 ||| Enc.cond cc)
  else none

/-- The word of `b` by `off` words (B: `000101 imm26`); `none` if it
does not fit. -/
def jumpWord (off : Int) : Option Nat :=
  if -2 ^ 25 ≤ off ∧ off < 2 ^ 25 then some (0x14000000 ||| (off % 2 ^ 26).toNat) else none

/-- NOP (`HINT #0`), which `align` pads with. -/
def nopWord : Nat := 0xD503201F

/-- Both halves address the same symbol plus addend, even when the
offset carries into a different page. -/
def address (ws : List Nat) (rs : List Reloc) (o : Nat) (d : Reg)
    (name : String) (off : Nat) : List Nat × List Reloc :=
  let pos := 4 * (o + ws.length)
  (ws ++ [0x90000000 ||| d.index, 0x91000000 ||| d.index <<< 5 ||| d.index],
    rs ++ [⟨pos, "R_AARCH64_ADR_PREL_PG_HI21", name, off⟩,
      ⟨pos + 4, "R_AARCH64_ADD_ABS_LO12_NC", name, off⟩])

/-- The number of NOPs from word `o` to the next 16-byte boundary. -/
def pad16 (o : Nat) := (4 - o % 4) % 4

/-- NOPs skipped by the even path into the shared CTR or CBC pair loop. -/
def pairPadding (pairs : Prog isa) (start : Nat) : Nat :=
  match pairs with
  -- A shared round entry begins with B, even when the entry itself is ALIGN.
  | .seq (.block [.vg (.align 4)]) (.ite _ (.loop (.seq (.block _) (.block _)) _) (.block [])) => 0
  | .seq (.block [.vg (.align 4)]) _ => pad16 start
  | _ => 0

/-- NOPs skipped by a branch to an aligned block. -/
def blockPadding (t : Prog isa) (start : Nat) : Nat :=
  match t with
  | .block (.vg (.align 4) :: _) => pad16 start
  | _ => 0

/-- Encode an instruction at the end of a block, retaining the block's
start offset for alignment and relocation sites. -/
def layoutInstr (o : Nat) (acc : List Nat × List Reloc) (i : Instr) :
    Option (List Nat × List Reloc) :=
  let (ws, rs) := acc
  match i with
  | .vg (.adrSym d name) => some (address ws rs o d name 0)
  | .adrOffset d name off => some (address ws rs o d name off)
  | .vg (.align k) =>
    if 4 ≤ k ∧ k ≤ 6 then
      let w := 2 ^ (k - 2)
      some (ws ++ List.replicate ((w - (o + ws.length) % w) % w) nopWord, rs)
    else none
  | i => i.encode.map fun w => (ws ++ w, rs)

/-- Lay out straight-line code without rebuilding a program node. -/
def layoutBlock (is : List Instr) (o : Nat) :=
  is.foldlM (layoutInstr o) ([], [])

/-- The initial jump and every back edge share the round entry. -/
def layoutRounds (entry body tail : List Instr) (c test : Cond) (o : Nat) :
    Option (List Nat × List Reloc) := do
  guard (entry == tail && c == test)
  let pad := pad16 (o + 1)
  let (wb, rb) ← layoutBlock body (o + 1 + pad)
  let (we, re) ← layoutBlock tail (o + 1 + pad + wb.length)
  let j ← jumpWord (1 + pad + wb.length)
  let b ← branchWord c (-((wb.length + we.length) : Int))
  return (j :: List.replicate pad nopWord ++ wb ++ we ++ [b], rb ++ re)

/-- The odd-block prologue and even path must agree on the shared loop,
including every relocation at its final address. -/
def layoutPairs (pairs : Prog isa) (odd loop rest : Nat → Option (List Nat × List Reloc))
    (o : Nat) : Option (List Nat × List Reloc) := do
  let (wo, ro) ← odd (o + 1)
  let start := o + wo.length + 2
  let (wp, rp) ← loop start
  guard ((← rest start) == (wp, rp))
  let even ← branchWord (.flags .eq) (wo.length + 2 + pairPadding pairs start : Nat)
  let done ← branchWord (.flags .ls) (wp.length + 1 : Nat)
  return (even :: wo ++ done :: wp, ro ++ rp)

/-- The machine code of a program from word `o` on, as rind's build emits
it, in a function that starts on a 64-byte boundary:

* each instruction's words; `adrSym` and `adrOffset` as `adrp` and `add` with zero
  immediates and their relocations for the linker to fill (ELF for the Arm
  64-bit Architecture, `R_AARCH64_ADR_PREL_PG_HI21` and
  `R_AARCH64_ADD_ABS_LO12_NC`); and `align k`'s NOPs to the next `2 ^ k`-byte
  boundary, as `.p2align k` pads (`k` 4 to 6);
* `ite c t e` as VG's printer lowers it (`TCB/Print.lean`): the branch on
  `c` to `t`, `e`, a `b` past `t`, and `t`; or, if `t` is an empty block, the
  branch on `c` past `e`, and `e`, which the `b` would only jump to the next
  word from;
* `loop body c` as its body followed by the branch on `c` back to its first
  word. For a zero test guarding a loop with the identical test at its
  tail, share the header: `cmp; b.eq exit; body; b header`. After the
  first test the model records NE where the machine branches on EQ.
  Inverting those outcomes and inserting the fixed jumps reveals no more.
* `ite c (ite EQ skip (loop body NE)) e`, whose `t` is a NE-tested loop
  entered at its test, as the branch on `c` straight to the loop's B.NE,
  `e`, a `b` past the loop, `body` and that B.NE. The machine's first NE
  test is the model's EQ test inverted, which reveals no more.
* `entry; if c then do (body; entry) while c` with block operands as
  B to the shared entry, padding to a 16-byte boundary, body, entry and
  the branch on c back to body. Both copies of entry and both tests must
  agree. The unconditional B and the skipped padding have no leaks;
* direct BL to the symbol whose function body `rind-asm` checks.

`none` for any other control flow, which no program here has, for a branch
that does not reach, and for an instruction that does not encode. -/
def layout : Prog isa → Nat → Option (List Nat × List Reloc)
  | .block is, o => layoutBlock is o
  | .call name _, o => some ([0x94000000], [⟨4 * o, "R_AARCH64_CALL26", name, 0⟩])
  | .seq a b, o =>
    match a, b with
    | .block entry, .ite c (.loop (.seq (.block body) (.block tail)) test) (.block []) =>
      layoutRounds entry body tail c test o
    | .block [.cmpImm r 0], .ite (.flags .eq) (.block [])
        (.loop (.seq body (.block [.cmpImm r' 0])) (.flags .ne)) => do
      guard (r == r')
      let test ← Instr.encode (.cmpImm r 0)
      let (wb, rb) ← layout body (o + 2)
      let exit ← branchWord (.flags .eq) (wb.length + 2 : Nat)
      let back ← jumpWord (-((wb.length + 2 : Nat) : Int))
      return (test ++ [exit] ++ wb ++ [back], rb)
    | a, b => do
      let (wa, ra) ← layout a o
      let (wb, rb) ← layout b (o + wa.length)
      return (wa ++ wb, ra ++ rb)
  | .ite c t e, o =>
    match t with
    | .block [] => do
      let (we, re) ← layout e (o + 1)
      let b ← branchWord c (we.length + 1 : Nat)
      return (b :: we, re)
    | .ite (.flags .eq) (.block []) (.loop body (.flags .ne)) => do
      let (we, re) ← layout e (o + 1)
      let (wb, rb) ← layout body (o + we.length + 2)
      let b ← branchWord c (we.length + 2 + wb.length : Nat)
      let j ← jumpWord (wb.length + 2)
      let back ← branchWord (.flags .ne) (-(wb.length : Int))
      return (b :: we ++ j :: wb ++ [back], re ++ rb)
    | t =>
      match c, e with
      | .flags .eq, .seq odd (.ite (.flags .ls) (.block []) rest) =>
        layoutPairs t (layout odd) (layout t) (layout rest) o
      | c, e => do
        let (we, re) ← layout e (o + 1)
        let (wt, rt) ← layout t (o + we.length + 2)
        let pad := blockPadding t (o + we.length + 2)
        let b ← branchWord c (we.length + 2 + pad : Nat)
        let j ← jumpWord (wt.length + 1)
        return (b :: we ++ j :: wt, re ++ rt)
  | .loop body c, o => do
    let (wb, rb) ← layout body o
    let b ← branchWord c (-(wb.length : Int))
    return (wb ++ [b], rb)
  | _, _ => none

termination_by structural p => p

/-- A loop with a conditional exit between its head and tail. The
duplicated head must encode identically at the shared address. Both
tests in the model use CBNZ, the inverse of the CBZ to the shared exit. -/
def scheduleArm (arm : Prog isa) (o : Nat) :
    Option (Nat × List Reloc × (Nat → Option (List Nat))) := do
  let .seq init (.seq head (.ite (.vg (.nonzero .x r))
      (.loop (.seq tail again) (.vg (.nonzero .x r'))) (.block []))) := arm | none
  guard (r == r')
  let (wi, ri) ← layout init o
  let start := o + wi.length
  let (wh, rh) ← layout head start
  guard ((← layout again start) == (wh, rh))
  let test := start + wh.length
  let (wt, rt) ← layout tail (test + 1)
  let back ← jumpWord (-((wh.length + wt.length + 1 : Nat) : Int))
  let stop := test + wt.length + 2
  let pad := pad16 stop
  return (stop + pad, ri ++ rh ++ rt, fun exit => do
    let out ← branchWord (.vg (.zero .x r)) ((exit : Int) - test)
    return wi ++ wh ++ out :: wt ++ back :: List.replicate pad nopWord)

/-- Function-level layouts where multiple branches share a return or
final block. Each subprogram uses its real word offset for relocations. -/
def functionBody : Prog isa → Option (List Nat × List Reloc)
  -- Three aligned key schedules all exit to the same final transform.
  | .seq init (.seq (.ite (.flags .hi) large (.ite (.flags .eq) medium small)) last) => do
    let (wi, ri) ← layout init 0
    let (m, rs, smallWords) ← scheduleArm small (wi.length + 2)
    let (l, rm, mediumWords) ← scheduleArm medium m
    let (exit, rl, largeWords) ← scheduleArm large l
    let hi ← branchWord (.flags .hi) ((l : Int) - wi.length)
    let eq ← branchWord (.flags .eq) ((m : Int) - wi.length - 1)
    let (wf, rf) ← layout last exit
    return (wi ++ [hi, eq] ++ (← smallWords exit) ++ (← mediumWords exit) ++
      (← largeWords exit) ++ wf, ri ++ rs ++ rm ++ rl ++ rf)
  -- CBC: the empty case returns at the end of the encryption arm.
  -- Encryption unconditionally jumps over padding to its loop.
  | .ite (.vg (.zero .x r)) (.block []) (.seq (.block [.cmpImmW d 0])
      (.ite (.flags .eq) dec (.seq init enc))) => do
    let cmp ← Instr.encode (.cmpImmW d 0)
    let (wi, ri) ← layout init 3
    let pad := pad16 (4 + wi.length)
    let j ← jumpWord (pad + 1)
    let start := 4 + wi.length + pad
    let (we, re) ← layout enc start
    let abort := start + we.length
    let skip := pad16 (abort + 1)
    let empty ← branchWord (.vg (.zero .x r)) abort
    let decrypt ← branchWord (.flags .eq) ((abort : Int) + 1 + skip - 2)
    let (wd, rd) ← layout dec (abort + 1 + skip)
    return (empty :: cmp ++ [decrypt] ++ wi ++ j :: List.replicate pad nopWord ++ we ++
      retWord :: List.replicate skip nopWord ++ wd, ri ++ re ++ rd)
  | c => layout c 0

/-- The machine code of a function whose body is `c`: the body, then `ret`. -/
def function (c : Prog isa) : Option (List Nat × List Reloc) :=
  (functionBody c).map fun (ws, rs) => (ws ++ [retWord], rs)

end Rind.AArch64
