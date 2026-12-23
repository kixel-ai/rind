import Rind.X86_64.Kraken
import Cosim.ProgsX86_64Roots
import Cosim.RindX86_64
import AvxIfma.Progs
import Kraken.X64.Parser

/-!
Decode the bytes fed to the RindIsa object checks and require the same
Kraken AST as the proof. GNU objdump supplies instruction boundaries and
AT&T syntax, Kraken's parser resolves operand widths and register numbers.
-/

open Cosim.X86_64 (regs xregs vregs)
open Rind.X86_64.Ground

open Rind.X86_64 in
/-- Lock the physical layouts to the inline assembly bytes that admin/prove
checks in the object. The shared header's JE skips 26 bytes and the final
short JMP returns 32 bytes to the start. -/
example : (layout Compare.bytes 0).map Prod.fst = some [
    0x48, 0x83, 0xfa, 0x00, 0x74, 0x1a, 0x0f, 0xb6, 0x0f, 0x44, 0x0f, 0xb6, 0x06, 0x44, 0x31, 0xc1,
    0x09, 0xc8, 0x48, 0x83, 0xc7, 0x01, 0x48, 0x83, 0xc6, 0x01, 0x48, 0x83, 0xea, 0x01, 0xeb, 0xe0] := by
  decide +kernel

/-- `NOT` and `OR` of memory, byte `CMP` and `SUB`, and the one-off stores and loads. -/
private def oneOffs (base : VG.X86_64.Reg) (m : MemOp) : Array Rind.X86_64.Instr :=
  #[.notMem m, .orMem m base, .orMem m .r9, .cmpByteZero m, .storeImm m 0, .storeImm m 0x7fffffff,
    .storeImm m 0x80000001, .vstoreQ false m .xmm3, .vstoreQ false m .xmm15,
    .vmovdquLoadD32 .xmm4 m, .vmovdquLoadD32 .xmm14 m, .sub8Mem .r10 m] ++
    (if base = .rsp then #[] else #[.sub8Mem base m]) ++
    -- Its encoder takes no index.
    if m.index.isSome then #[] else #[.mulxD32 base .rax m, .mulxD32 .r12 base m]

private def stackMoves : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for r in regs do
    is := is.push (.movRsp r)
    if r != .rsp then is := is ++ #[.push r, .pop r]
    for disp in [0, 8, 127, 128, -128, -129, 2147483647, -2147483648] do
      is := is.push (.leaRsp { base := r, disp })
    is := is.push (.leaRsp { base := r, index := some .r12, disp := 32, scale := 8 })
  for op in [VG.X86_64.AluOp.add, .sub, .and] do
    for v in [0#32, 8, 127, 128, 0x7fffffff, 0x80000000, 0xffffff80, 0xffffffc0, 0xffffffff] do
      is := is.push (.aluRsp op v)
  return is

private def packedReads (m : Rind.X86_64.Mem) : Array Rind.X86_64.Instr :=
  #[.xload .pandn .xmm12 m, .xload .paddd .xmm15 m, .xload .paddw .xmm6 m, .xload .pxor .xmm7 m,
    .xload .por .xmm10 m, .xload .pand .xmm11 m, .xload .pshufb .xmm2 m,
    vbinRead .vpaddd .l128 .xmm1 .xmm8 m, vbinRead .vpaddd .l256 .xmm9 .xmm9 m,
    vbinRead .vpor .l128 .xmm2 .xmm7 m, vbinRead .vpor .l256 .xmm10 .xmm10 m,
    vbinRead .vpand .l128 .xmm3 .xmm8 m, vbinRead .vpand .l256 .xmm11 .xmm11 m,
    vbinRead .vpandn .l128 .xmm4 .xmm9 m, vbinRead .vpandn .l256 .xmm12 .xmm12 m,
    vbinRead .vpshufb .l128 .xmm8 .xmm8 m, vbinRead .vpshufb .l256 .xmm15 .xmm0 m]

private def packedReadsQ (m : Rind.X86_64.Mem) : Array Rind.X86_64.Instr :=
  #[vbinRead .vpaddq .l128 .xmm3 .xmm10 m, vbinRead .vpaddq .l256 .xmm11 .xmm11 m]

private def packedReadsW (m : Rind.X86_64.Mem) : Array Rind.X86_64.Instr :=
  #[vbinRead .vpaddw .l128 .xmm4 .xmm12 m, vbinRead .vpaddw .l256 .xmm13 .xmm13 m]

private def packedReadsXor (m : Rind.X86_64.Mem) : Array Rind.X86_64.Instr :=
  #[vbinRead .vpxor .l128 .xmm5 .xmm14 m, vbinRead .vpxor .l256 .xmm15 .xmm15 m]

private def vexOps : List VG.X86_64.VBinOp :=
  [.vpaddd, .vpaddq, .vpaddw, .vpxor, .vpor, .vpand, .vpandn, .vpshufb,
    .vpunpckldq, .vpunpckhdq, .vpunpcklqdq, .vpunpckhqdq, .vpunpcklwd, .vpunpckhwd]
private def zOps : List VG.X86_64.ZBinOp :=
  [.vpaddd, .vpaddq, .vpaddw, .vpshufb, .vpunpckldq, .vpunpckhdq, .vpunpcklqdq, .vpunpckhqdq]
private def sseOps : List VG.X86_64.XBinOp :=
  [.movdqa, .paddd, .paddq, .paddw, .pxor, .por, .pand, .pandn, .pshufb, .sha256msg1, .sha256msg2,
    .punpckldq, .punpckhdq, .punpcklqdq, .punpckhqdq, .punpcklwd, .punpckhwd]
private def vexShifts : List VG.X86_64.XShiftOp := [.pslld, .psrld, .psllq, .psrlq, .psllw, .psrlw]

/-- Scalar register forms, with every shift count. -/
private def scalars : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in regs do
    for n in [1:64] do
      is := is ++ #[.sar d n, .vg (.shld d .r9 n), .vg (.shld .rcx d n)]
      if d != .rsp then is := is.push (.rol d n)
      if n < 32 then is := is.push (.shrd32Self d n)
    is := is ++ #[.inc d, .dec d, .dec32 d]
    for r in xregs do is := is.push (.vmovqR d r)
    if d != .rsp then is := is ++ #[.leaSym d ⟨"static", 0⟩, .movSym d ⟨"static", 0⟩]
  return is

private def permutes : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in xregs do
    for r in xregs do
      is := is ++ #[.vg (.vop (.vperm2i128 d r .xmm9 0x20)), .vg (.vop (.vperm2i128 d .xmm9 r 0x31))]
  for n in [0:256] do
    is := is.push (.vg (.vop (.vperm2i128 .xmm7 .xmm8 .xmm15 (.ofNat 8 n))))
  return is

/-- EVEX.512 forms that reach `zmm16`–`zmm31`. -/
private def highZmm : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in vregs do
    for r in vregs do
      for op in zOps do
        is := is ++ #[.zv (.bin op d r (.hi .xmm25)), .zv (.bin op d (.lo .xmm6) r)]
      is := is ++ #[.zv (.vpternlogd d r (.hi .xmm20) 0x96), .zv (.vpternlogd d (.lo .xmm5) r 0xca)]
    if let .hi b := d then
      for a in xregs do
        is := is ++ #[.vg (.zop (.zbinH .vpaddd a .xmm9 b)), .vg (.zop (.zbinH .vpaddd .xmm1 a b))]
  for n in [0:256] do
    is := is.push (.zv (.vpternlogd (.hi .xmm17) (.lo .xmm3) (.hi .xmm28) (.ofNat 8 n)))
  return is

/-- Memory operands: every base, the displacement encodings and every scale. -/
private def memories : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  let words := [0#64, 1, 2, 3, 4, 5, 6, 7]
  for base in regs do
    for disp in [0, 127, 128, 512, 576, 2147483647, -128, -129, -2147483648] do
      let m : MemOp := { base, disp }
      is := is ++ #[.lea .rax m, .lea32 .r9 m, .mulMem m, .imulMem .r10 m,
        .prefetcht0 m, .vg (.vmovqLoad .xmm14 m),
        .vg (.vmovdqu32Load .xmm3 m),
        .vg (.vmovdqu32Store m .xmm12), .vg (.e5InsertLoad (.hi .xmm31) (.lo .xmm9) m 0)]
      is := is ++ oneOffs base m
      is := is ++ #[.movdqaLoad .xmm3 m, .movdqaStore m .xmm12, .xload .movdqa .xmm11 (.op m),
        .vmovdqaLoad .l128 .xmm3 (.op m), .vmovdqaStore .l128 m .xmm12,
        .vmovdqaLoad .l256 .xmm3 (.op m), .vmovdqaStore .l256 m .xmm12]
      is := is ++ packedReads (.op m)
      is := is ++ packedReadsQ (.op m)
      is := is ++ packedReadsW (.op m)
      is := is ++ packedReadsXor (.op m)
      for r in xregs do
        is := is ++ #[.vmovdStore m r, .ps (.movdquLoad r m), .ps (.movdquStore m r)]
      for d in vregs do
        is := is ++ #[.vg (.evLoad d m), .vg (.evStore m d), .vg (.e5Load d m), .vg (.e5Store m d)]
    for scale in [1, 2, 4, 8] do
      let m : MemOp := { base, index := some .r12, disp := 32, scale }
      is := is ++ #[.vg (.movdquTbl .xmm15 m "table" words),
        .vg (.vmovdquTbl .xmm8 m "table" words), .vg (.vmovdqu32Tbl .xmm0 m "table" words)]
      is := is ++ oneOffs base m
      is := is ++ #[.lea .r15 m, .lea32 .rbx m, .mulMem m, .imulMem base m, .prefetcht0 m, .vg (.adcx base (.mem m)), .vg (.adox base (.mem m)),
        .vg (.e5InsertLoad (.lo .xmm1) (.hi .xmm16) m 0xff),
        .vg (.mulx .rdx base (.mem m)), .vg (.cmov .b base (.mem m)), .vg (.vmovqLoad .xmm14 m),
        .vg (.vmovdqu32Load .xmm15 m), .vg (.vmovdqu32Store m .xmm8),
        .movdqaLoad .xmm3 m, .movdqaStore m .xmm12, .xload .movdqa .xmm11 (.op m),
        .vmovdqaLoad .l128 .xmm3 (.op m), .vmovdqaStore .l128 m .xmm12,
        .vmovdqaLoad .l256 .xmm3 (.op m), .vmovdqaStore .l256 m .xmm12]
      is := is ++ packedReads (.op m)
      is := is ++ packedReadsQ (.op m)
      is := is ++ packedReadsW (.op m)
      is := is ++ packedReadsXor (.op m)
      for r in xregs do
        is := is ++ #[.vmovdStore m r, .ps (.movdquLoad r m), .ps (.movdquStore m r)]
      for d in vregs do
        is := is ++ #[.vg (.evLoad d m), .vg (.evStore m d), .vg (.e5Load d m), .vg (.e5Store m d)]
      for op in Cosim.X86_64.aluOps do
        is := is ++ #[.vg (.alu op base (.mem m)), .vg (.alu32 op base (.mem m)),
          .vg (.aluTbl op base m "table" words)]
  return is

/-- Immediate shifts and rotates by every count. -/
private def shifts : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in regs do
    for op in [VG.X86_64.VarShiftOp.shl, .shr, .sar] do is := is.push (.vg (.shiftCl op d))
    for op in [VG.X86_64.ShiftOp.ror, .shl, .shr] do is := is.push (.shift0 op d)
  for n in [1:64] do
    for op in [VG.X86_64.ShiftOp.ror, .shl, .shr] do
      is := is.push (.vg (.shift op .r14 n))
      if n < 32 then is := is.push (.vg (.shift32 op .rax n))
    is := is.push (.vg (.rorx .r14 .rax n))
    if n < 32 then is := is.push (.vg (.rorx32 .rax .r14 n))
  return is

/-- Register and immediate forms of the general-purpose instructions. -/
private def gprs : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in regs do
    for v in [0#32, 127, 128, 0x7fffffff, 0x80000000, 0xffffff7f, 0xffffff80, 0xffffffff] do
      is := is ++ #[.vg (.imul3 d .rax v), .vg (.mov d (.imm v)), .vg (.mov32 d (.imm v)),
        .vg (.movImm64 d (v.setWidth 64)), .vg (.movImm64 d (v ++ v))]
      for op in Cosim.X86_64.aluOps do
        is := is ++ #[.vg (.alu op d (.imm v)), .vg (.alu32 op d (.imm v))]
    is := is ++ #[.vg (.mul d), .vg (.bswap d), .vg (.bswap32 d)]
    if d != .rsp then is := is.push (.notReg d)
    for r in regs do
      is := is ++ #[.vg (.mov d (.reg r)), .vg (.mov32 d (.reg r)),
        .vg (.imul d r), .imul32 d r, .vg (.adcx d (.reg r)), .vg (.adox d (.reg r)), .vg (.popcnt d r)]
      for op in Cosim.X86_64.aluOps do
        is := is ++ #[.vg (.alu op d (.reg r)), .vg (.alu32 op d (.reg r))]
      for c in Cosim.X86_64.conds do
        is := is ++ #[.vg (.cmov c d (.reg r)), .cmov (.vg c) d r]
      for c in [Rind.X86_64.Cond.a, .be, .g, .ge, .l, .le] do
        is := is.push (.cmov c d r)
      if d != .rsp then
        is := is.push (.movzx8Reg d r)
        if r != .rsp then is := is.push (.xchg d r)
      for c in regs do
        is := is ++ #[.vg (.shiftx .shlx d r c), .vg (.shiftx .shrx d r c),
          .vg (.mulx d r (.reg c))]
  return is

/-- Symbol reads and forms without a register sweep. -/
private def symbols : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  is := is ++ packedReads (.sym ⟨"static", 0⟩)
  is := is.push (.vg (.vop .vzeroupper))
  for d in xregs do
    is := is ++ #[.rip (.movdqa d) "static" [], .rip (.vmovdqu .l128 d) "static" [],
      .rip (.vmovdqu .l256 d) "static" []]
    for op in [VG.X86_64.VBinOp.vpaddd, .vpaddw, .vpxor, .vpor, .vpand, .vpandn, .vpshufb] do
      is := is ++ #[.rip (.vbin op .l128 d .xmm9) "static" [], .rip (.vbin op .l256 .xmm7 d) "static" []]
  for d in vregs do is := is.push (.rip (.vmovdqa64 d) "static" [])
  for imm in [0#8, 1, 15, 16, 17, 31, 32, 128, 255] do
    is := is ++ #[.vg (.xop (.palignr .xmm0 .xmm15 imm)), .vg (.xop (.pblendw .xmm2 .xmm2 imm))]
  return is

/-- Every pair of `xmm0`–`xmm15` and their wider views. -/
private def xmms : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in xregs do
    let sym := Rind.X86_64.Mem.sym ⟨"static", 0⟩
    is := is ++ #[.xload .movdqa d sym, .vmovdqaLoad .l128 d sym, .vmovdqaLoad .l256 d sym]
    for r in regs do is := is ++ #[.vmovd d r, .vg (.vop (.vmovq d r))]
    for op in vexShifts do is := is.push (.vg (.xop (.shift op d 5)))
    for n in [0#8, 0x96, 0xca, 0xe8, 0xff] do
      is := is ++ #[.vg (.vop (.vpternlogd .l128 d .xmm7 .xmm9 n)),
        .vg (.vop (.vpternlogd .l256 d .xmm9 .xmm7 n)), .vg (.zop (.vpternlogd d .xmm9 .xmm7 n))]
    for r in xregs do
      -- `xmm0, r` and `r, xmm9` take both sides of the encoder's VEX swap.
      for op in vexOps do
        is := is ++ #[.vg (.vop (.vbin op .l128 d .xmm0 r)), .vg (.vop (.vbin op .l256 d r .xmm9))]
      for l in [VG.X86_64.VLen.l128, .l256] do
        is := is ++ #[.vg (.vop (.vbin .vpshufb l d r d)), .vg (.vop (.vprorq l d r 63))]
        for op in vexShifts do
          is := is.push (.vg (.vop (.vshift op l d r 31)))
      for op in zOps do
        is := is ++ #[.vg (.zop (.zbin op d r .xmm9)), .vg (.zop (.zbin op d .xmm9 r))]
      for op in sseOps do
        is := is.push (.vg (.xop (.bin op d r)))
      is := is ++ #[.vg (.xop (.pshufd d r 0xe4)), .vg (.xop (.sha256rnds2 d r)),
        .vg (.zop (.vmovdqa64 d r)), .vg (.zop (.vshift .vpsllq d r 1)),
        .vg (.zop (.vshift .vpsrlq d r 1)), .vg (.zop (.vprorq d r 1)),
        .vg (.vop (.vmovdqa .l128 d r)), .vg (.vop (.vmovdqa .l256 d r)), .vmovdqu d r]
  return is

/-- Every vector immediate. -/
private def immediates : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for n in [0:256] do
    let n := BitVec.ofNat 8 n
    for op in vexShifts do
      is := is.push (.vg (.xop (.shift op .xmm9 n)))
      for l in [VG.X86_64.VLen.l128, .l256] do
        is := is.push (.vg (.vop (.vshift op l .xmm15 .xmm8 n)))
    for l in [VG.X86_64.VLen.l128, .l256] do
      is := is.push (.vg (.vop (.vprorq l .xmm7 .xmm8 n)))
    is := is ++ #[.vg (.zop (.vshift .vpsllq .xmm1 .xmm14 n)), .vg (.zop (.vshift .vpsrlq .xmm14 .xmm1 n)),
      .vg (.zop (.vprorq .xmm8 .xmm7 n)), .vg (.e5op (.shift .vpsllq (.hi .xmm16) (.lo .xmm8) n)),
      .vg (.e5op (.shift .vpsrlq (.lo .xmm7) (.hi .xmm31) n)), .vg (.e5op (.vprorq (.hi .xmm24) (.hi .xmm23) n)),
      .vg (.eop (.shift .vpsllq (.lo .xmm3) (.lo .xmm12) n)), .vg (.eop (.shift .vpsrlq (.hi .xmm19) (.lo .xmm2) n)),
      .vg (.eop (.vprorq (.lo .xmm5) (.hi .xmm30) n))]
    is := is.push (.vg (.e5op (.vinserti64x4 (.hi .xmm17) (.lo .xmm9) (.hi .xmm31) n)))
  return is

/-- Every pair of EVEX registers. -/
private def evexes : Array Rind.X86_64.Instr := Id.run do
  let mut is : Array Rind.X86_64.Instr := #[]
  for d in vregs do
    is := is ++ #[.vg (.e5op (.vinserti64x4 d d (.lo .xmm0) 0)),
      .vg (.e5op (.vinserti64x4 d (.hi .xmm30) d 1))]
    for r in vregs do
      is := is ++ #[.vg (.e5op (.shift .vpsllq d r 7)), .vg (.e5op (.shift .vpsrlq d r 7)),
        .vg (.e5op (.vprorq d r 7)), .vg (.eop (.shift .vpsllq d r 9)),
        .vg (.eop (.shift .vpsrlq d r 9)), .vg (.eop (.vprorq d r 9))]
      -- `lo xmm0, r` and `r, lo xmm9` take both sides of the VEX swap when all are low.
      for op in [VG.X86_64.EBinOp.vpaddq, .vpshufb] do
        is := is ++ #[.vg (.e5op (.bin op d r (.hi .xmm25))), .vg (.e5op (.bin op d (.lo .xmm6) r)),
          .vg (.eop (.bin op d (.lo .xmm0) r)), .vg (.eop (.bin op d r (.lo .xmm9)))]
    for r in regs do is := is.push (.vg (.eop (.vmovq d r)))
    for r in vregs do
      is := is ++ #[.vg (.eop (.vmovdqa64 d r)), .vg (.e5op (.vmovdqa64 d r)),
        .vg (.eop (.vmovqx d r))]
  return is

/-- Elaboration time grows steeply with the length of a `do` block, so each
family has its own definition. -/
private def instructions : Array Rind.X86_64.Instr :=
  memories ++ shifts ++ gprs ++ scalars ++ symbols ++ xmms ++ permutes ++ immediates ++ evexes ++ highZmm ++ stackMoves

/-- The extension families with no Kraken proof must stay outside the
translator even when their operands fit in the low sixteen registers. -/
example [Kraken.Labels] (k : MachineData) (p : Std.Rco Int64) (a : AddrExpr) :
    X86Observer.before k p (.regular .W64 .W64 (.call (.mem a))) = none := by rfl
example (op : VG.X86_64.ZOp) : (translate (.vg (.zop op))).isSome =
    (match op with
      | .zbin .vpaddd .. | .zbin .vpaddq .. | .zbin .vpaddw .. | .zbin .vpshufb ..
      | .zbin .vpunpckldq .. | .zbin .vpunpckhdq .. | .zbin .vpunpcklqdq .. | .zbin .vpunpckhqdq ..
      | .zbinH .vpaddd .. | .vshift .. | .vprorq .. | .vpternlogd .. | .vmovdqa64 .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _ _; cases o <;> rfl)
example (op : Rind.X86_64.ZVOp) : (translate (.zv op)).isSome =
    (match op with
      | .bin .vpaddd .. | .bin .vpaddq .. | .bin .vpaddw .. | .bin .vpshufb .. | .bin .vpunpckldq ..
      | .bin .vpunpckhdq .. | .bin .vpunpcklqdq .. | .bin .vpunpckhqdq .. | .vpternlogd .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _ _; cases o <;> rfl)
example (op : VG.X86_64.EOp) : (translate (.vg (.eop op))).isSome =
    (match op with
      | .bin .vpaddq .. | .bin .vpshufb .. | .shift .. | .vprorq .. | .vmovq .. | .vmovqx ..
      | .vmovdqa64 .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _ _; cases o <;> rfl)
example (op : VG.X86_64.E5Op) : (translate (.vg (.e5op op))).isSome =
    (match op with
      | .bin .vpaddq .. | .bin .vpshufb .. | .shift .. | .vprorq .. | .vinserti64x4 ..
      | .vmovdqa64 .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _ _; cases o <;> rfl)
example (op : VG.X86_64.XOp) : (translate (.vg (.xop op))).isSome =
    (match op with
      | .bin .movdqa .. | .bin .paddd .. | .bin .paddq .. | .bin .paddw .. | .bin .pxor ..
      | .bin .por .. | .bin .pand .. | .bin .pandn .. | .bin .pshufb .. | .bin .sha256msg1 ..
      | .bin .sha256msg2 .. | .bin .punpckldq .. | .bin .punpckhdq .. | .bin .punpcklqdq ..
      | .bin .punpckhqdq .. | .bin .punpcklwd .. | .bin .punpckhwd ..
      | .shift .pslld .. | .shift .psrld .. | .shift .psllq .. | .shift .psrlq .. | .shift .psllw ..
      | .shift .psrlw .. | .pshufd .. | .palignr .. | .pblendw .. | .sha256rnds2 .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _; cases o <;> rfl)
example (op : VG.X86_64.VOp) : (translate (.vg (.vop op))).isSome =
    (match op with
      | .vbin .vpaddd .. | .vbin .vpaddq .. | .vbin .vpaddw .. | .vbin .vpxor .. | .vbin .vpor ..
      | .vbin .vpand .. | .vbin .vpandn .. | .vbin .vpshufb .. | .vbin .vpunpckldq ..
      | .vbin .vpunpckhdq .. | .vbin .vpunpcklqdq .. | .vbin .vpunpckhqdq .. | .vbin .vpunpcklwd ..
      | .vbin .vpunpckhwd .. | .vshift .pslld .. | .vshift .psrld .. | .vshift .psllq ..
      | .vshift .psrlq .. | .vshift .psllw .. | .vshift .psrlw .. | .vprorq .. | .vpternlogd ..
      | .vmovdqa .. | .vmovq .. | .vzeroupper | .vperm2i128 .. => true
      | _ => false) := by
  cases op <;> first | rfl | (rename_i o _ _ _ _; cases o <;> rfl)
example (m r n) : translate (.vg (.e5ExtractStore m r n)) = none := by rfl
example (d k r) : translate (.vg (.vpcompressw d k r)) = none := by rfl
example (d k m) : translate (.vmovdqu8LoadZ d k m) = none := by rfl
example (k r) : translate (.kmovq k r) = none := by rfl

/-- Walk the same straight-line instructions as vg-print and vg-cosim.
A missing proof leaves the instruction under the existing hardware/SDE
checks. No hardware result can supply a proof. -/
private def corpus : List Rind.X86_64.Instr :=
  let vg := Cosim.ProgsX86_64.x86_64Routines ++ AvxIfma.vexRoutines
  (vg.flatMap fun (_, p) => (Cosim.RindX86_64.parts p).1.map .vg) ++
    Cosim.RindX86_64.programs.flatMap fun p => (Cosim.RindX86_64.parts p).1

/-- The encoder leaves a zero disp32 for the linker. Only the encoding check
uses that placeholder, the step proof requires the actual displacement. -/
private def encodingAst (i : Rind.X86_64.Instr) : Option _root_.Instr :=
  (translate i).map Subtype.val <|> (translateUpdate i).map Subtype.val <|>
    (translateStack i).map Subtype.val <|>
    (translateLoad 0 i).map Subtype.val <|> (translateTable i).map TableRead.ast <|>
    (translateStatic 0 i).map StaticRead.ast

/-- The line VG emits for its symbol LEA, whose operand `SymPart.ripRel`
defines as `[rip + <sym>]`. -/
private def leaText (d : VG.X86_64.Reg) (name : String) : IO String := do
  let some [.sym text .ripRel sym] := VG.X86_64.printer.symLines (.leaSym d name) |
    throw (.userError s!"a symbol address of {name} is not one RIP-relative line")
  return s!"{text}[rip + {sym}]"

/-- VG prints its symbol LEA as text and leaves the encoding to the
assembler, so the check runs that text through GNU `as`. The bytes a build
links come from its own assembler, as the disp32 of any relocation does. -/
private def assembled (texts : Array String) : IO ByteArray :=
  IO.FS.withTempDir fun dir => do
    let path name := (dir / name).toString
    IO.FS.writeFile (path "text.s") (texts.foldl (· ++ · ++ "\n") ".intel_syntax noprefix\n")
    discard <| IO.Process.run { cmd := "as", args := #["--64", "-o", path "text.o", path "text.s"] }
    discard <| IO.Process.run
      { cmd := "objcopy", args := #["-O", "binary", "-j", ".text", path "text.o", path "text.bin"] }
    IO.FS.readBinFile (path "text.bin")

/-- What Kraken's parser rejects or its semantics lack has no witness of any kind. -/
example (n i) : encodingAst (.pad n i) = none := by rfl
example (m r) : encodingAst (.vstoreQ true m r) = none := by rfl
example (d m) : encodingAst (.movdMem d m) = none := by rfl
/-- The witness without premises must not cover a form that moves the stack or accesses
memory twice. -/
example (r) : translate (.push r) = none := by rfl
example (r) : translate (.pop r) = none := by rfl
example (op v) : translate (.aluRsp op v) = none := by rfl
example (m) : translate (.leaRsp m) = none := by rfl
example (r) : translate (.movRsp r) = none := by rfl
/-- VG's frames run as none in RindIsa, so a refinement of one would be vacuous. -/
example (r) : encodingAst (.vg (.push r)) = none := by rfl
example (r k) : encodingAst (.vg (.pop r k)) = none := by rfl
example (m) : translate (.notMem m) = none := by rfl
example (m r) : translate (.orMem m r) = none := by rfl
example (op d m) : translate (.xload op d (.sym m)) = none := by cases op <;> rfl
example (op l d r m) : translate (.vbinSym op l d r m) = none := by rfl
example (l d m) : translate (.vmovdqaLoad l d (.sym m)) = none := by rfl
example (op d m n ws) : translate (.vg (.aluTbl op d m n ws)) = none := by rfl
example (d m n ws) : translate (.vg (.movdquTbl d m n ws)) = none := by rfl
example (d m n ws) : translate (.vg (.vmovdquTbl d m n ws)) = none := by rfl
example (d m n ws) : translate (.vg (.vmovdqu32Tbl d m n ws)) = none := by rfl

def main : IO Unit := do
  let mut included := #[]
  let mut unseen := 0
  let mut covered := 0
  let mut linked := 0
  let mut tables := 0
  let mut texts := #[]
  let mut seen : Std.HashMap (List Nat) _root_.Instr := {}
  for i in corpus do
    let some j := encodingAst i | do
      unseen := unseen + 1
      continue
    covered := covered + 1
    if (symbol i).isSome || (translateStatic 0 i).isSome then linked := linked + 1
    if (translateTable i).isSome then tables := tables + 1
    if let .vg (.leaSym d name) := i then
      texts := texts.push (d, name)
      continue
    let some bs := i.encode 0 | throw (.userError s!"no encoding for {repr i}")
    if let some ast := seen[bs]? then
      unless ast = j do throw (.userError s!"conflicting interpretations for {repr i}")
    else
      included := included.push i
      seen := seen.insert bs j
  IO.println s!"Kraken covers {covered} program instructions ({included.size} encodings), {unseen} unproved"
  IO.println s!"{texts.size} covered symbol addresses are text the assembler encodes"
  IO.println s!"{linked} covered RIP-relative operands require a linked displacement"
  IO.println s!"{tables} covered reads require a table image"
  let mut code := ByteArray.empty
  let mut expected := #[]
  let mut proved := #[]
  for i in included ++ instructions do
    let some j := encodingAst i | throw (.userError s!"missing proof for {repr i}")
    proved := proved.push (i, j)
  for (i, j) in proved do
    let some bytes := i.encode 0 | throw (.userError s!"no encoding for {repr i}")
    expected := expected.push (bytes.length, j)
    for b in bytes do
      if b > 255 then throw (.userError s!"invalid byte {b}")
      code := code.push b.toUInt8
  let mut leas := #[]
  for d in regs do
    for (_, name) in #[(d, "static")] ++ texts.filter (·.1 = d) do
      unless leas.contains (d, name) do leas := leas.push (d, name)
  let bytes ← assembled (← leas.mapM fun (d, name) => leaText d name)
  if bytes.size != 7 * leas.size then throw (.userError "a symbol address is not one 7-byte LEA")
  code := code ++ bytes
  for (d, name) in leas do
    let some j := encodingAst (.vg (.leaSym d name)) | throw (.userError "missing symbol address proof")
    expected := expected.push (7, j)
  let output ← IO.FS.withTempFile fun h path => do
    h.write code
    h.flush
    IO.Process.run { cmd := "objdump", args := #["-D", "-z", "-b", "binary", "-m",
      "i386:x86-64", "--insn-width=16", path.toString] }
  let lines : List (Nat × String) := output.splitOn "\n" |>.filterMap fun line =>
    match line.splitOn "\t" with
    | [_, raw, asm] => some ((raw.trimAscii.toString.splitOn " ").length, asm)
    | _ => none
  if lines.length != expected.size then throw (.userError "wrong instruction count")
  let mut n := 0
  -- Bound the size of the expression elaborated by the parser.
  let rows := lines.toArray
  for off in [0:rows.size:64] do
    let chunk := (rows.extract off (off + 64)).toList
    let parsed ← Kraken.X64.Parser.parse (String.intercalate "\n" (chunk.map Prod.snd) ++ "\n")
    if parsed.length != chunk.length then throw (.userError "wrong directive count")
    for (size, asm) in chunk, actual in parsed do
      let some (width, ast) := expected[n]? | throw (.userError "unexpected instruction")
      unless size == width && decide (actual = .instr ast) do
        throw (.userError s!"{asm} ({size} bytes) differs from {repr ast} ({width} bytes)")
      n := n + 1
  IO.println s!"checked {n} x86_64 encodings against Kraken"
