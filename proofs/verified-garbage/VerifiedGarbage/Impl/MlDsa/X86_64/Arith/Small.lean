module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Vec
public import VerifiedGarbage.Impl.MlKem.X86_64.Avx

/-!
# ML-DSA on x86-64: multiplying by the challenge without the NTT

The challenge `c` has `τ` nonzero coefficients, all `±1`, so `c · s` is a sum
of `τ` polynomials `±Xⁱ · s`. For `s` with coefficients in `[-b, b]`, the table
`E` of `s` is the 1024 bytes `b - s, b + s, b - s, b + s` (256 of each), in
which the coefficients of `±Xⁱ · s`, each plus `b`, are the 256 bytes from
`256 - i` (`+`) or `512 - i` (`-`): a *window*.

* `smallTable η` (`vg_mldsa_small_table{2,4}(v = rdi, e = rsi)`) writes the
  table of the polynomial packed at `v`, with `b = 5` for `η = 2` and `b = 11`
  for `η = 4`: any bytes at `v` unpack to coefficients in `[-b, b]`. It takes
  eight coefficients at a time, spread to the bytes of a register.
* `windows` (`vg_mldsa_windows(c = rdi, w = rsi)`) writes the offsets of the
  windows of the challenge `c`, as `u32`s.
* `addWindows` (`vg_mldsa_add_windows(f = rdi, w = rsi, e = rdx, tau = rcx,
  group = r8, bias = r9)`) adds the sum of the `tau` windows at the offsets at
  `w`, less `bias = b · tau`, to the polynomial `f`. Four registers add the bytes
  of the windows, at most `group` at a time, so that none reaches 256; then
  the sums of the even and the odd bytes are added to words (`fl`). At the
  end, the sums are doublewords, added to `f` (`fin`). With AVX2 (`y`), it
  computes 128 coefficients at a time, with SSE2, 64.

The offsets depend on the challenge, which is not secret; every other address,
and every branch, depends only on the pointers.
-/

@[expose] public section

namespace VG.Impl.MlDsa.X86_64.Arith.Small

open VG.X86_64
open VG.Impl.MlKem.X86_64 (at_ xb xmov toY yconst)

/-! ## The sum of windows -/

/-- SSE2 code on registers, or with AVX2, the same on each lane. -/
def em (y : Bool) (is : List Instr) : List Instr := bif y then toY is else is

/-- The bytes of a register. -/
def wid (y : Bool) : Nat := bif y then 32 else 16

/-- `d ← op d, [m]`, with a temporary `xmm13`. -/
def opM (y : Bool) (op : XBinOp) (vop : VBinOp) (d : XReg) (m : MemOp) : List Instr :=
  bif y then [.vbinLoad vop .l256 d d m] else [.movdquLoad .xmm13 m, xb op d .xmm13]

/-- `[m] ← r` -/
def stV (y : Bool) (m : MemOp) (r : XReg) : List Instr :=
  bif y then [.vmovdquStore .l256 m r] else [.movdquStore m r]

/-- `v` in every doubleword of `r`, through `rax`. -/
def cst (y : Bool) (r : XReg) (v : BitVec 32) : List Instr :=
  bif y then yconst r v else [.mov32 .rax (.imm v), .xop (.movq r .rax), .xop (.pshufd r r 0)]

/-- The register `k` of the sums of bytes, of the even words, and of the odd words. -/
def rA (k : Nat) : XReg := [XReg.xmm0, .xmm1, .xmm2, .xmm3].getD k .xmm0
@[inherit_doc rA] def rE (k : Nat) : XReg := [XReg.xmm4, .xmm5, .xmm6, .xmm7].getD k .xmm4
@[inherit_doc rA] def rO (k : Nat) : XReg := [XReg.xmm8, .xmm9, .xmm10, .xmm11].getD k .xmm8

/-- `r ← 0` for each. -/
def zer (rs : List XReg) : List Instr := rs.map fun r => xb .pxor r r

/-- A window added to the sums of bytes. -/
def win (y : Bool) : Prog isa :=
  .seq (.block [.mov32 .rax (.mem (at_ .rsi 0)), .alu .add .rsi (.imm 4), .alu .add .rax (.reg .rdx)])
    (.block ((List.range 4).flatMap (fun k => opM y .paddw .vpaddw (rA k) (at_ .rax (wid y * k))) ++
      ([.alu .sub .r11 (.imm 1)] : List Instr)))

/-- The bytes of `rA k` added to the words of `rE k` and `rO k`. -/
def fl (k : Nat) : List Instr :=
  [xmov .xmm13 (rA k), xb .pand .xmm13 .xmm12, xb .paddw (rE k) .xmm13, .xop (.shift .psrlw (rA k) 8),
    xb .paddw (rO k) (rA k)]

/-- `r11 = min r8 r10` windows next, of the `r10` left. -/
def count (y : Bool) : Prog isa :=
  .seq (.block (em y (zer [.xmm0, .xmm1, .xmm2, .xmm3]) ++ ([.mov .r11 (.reg .r8), .alu .cmp .r10 (.reg .r8)] : List Instr)))
    (.seq (.ite .b (.block [.mov .r11 (.reg .r10)]) (.block [])) (.block [.alu .sub .r10 (.reg .r11)]))

/-- At most `r8` windows of the `r10` left. -/
def group (y : Bool) : Prog isa :=
  .seq (count y) (.seq (.loop (win y) .ne)
    (.block ((List.range 4).flatMap (fun k => em y (fl k)) ++ ([.alu .test .r10 (.reg .r10)] : List Instr))))

/-- The doublewords of the sums `k`, sixteen from each lane, to `xmm0`, `xmm1`, `xmm2` and `rE k`. -/
def spread (k : Nat) : List Instr :=
  [xmov .xmm0 (rE k), xb .punpcklwd .xmm0 (rO k), xb .punpckhwd (rE k) (rO k), xb .pxor (rO k) (rO k),
    xmov .xmm1 .xmm0, xb .punpcklwd .xmm0 (rO k), xb .punpckhwd .xmm1 (rO k),
    xmov .xmm2 (rE k), xb .punpcklwd .xmm2 (rO k), xb .punpckhwd (rE k) (rO k)]

/-- With AVX2, the lanes of the four registers put in order. -/
def order (k : Nat) : List Instr :=
  [.vop (.vperm2i128 .xmm3 .xmm0 .xmm1 0x20), .vop (.vperm2i128 .xmm0 .xmm0 .xmm1 0x31),
    .vop (.vperm2i128 .xmm1 .xmm2 (rE k) 0x20), .vop (.vperm2i128 .xmm2 .xmm2 (rE k) 0x31)]

/-- The registers that then hold the sums of consecutive coefficients. -/
def outs (y : Bool) (k : Nat) : List XReg := bif y then [.xmm3, .xmm1, .xmm0, .xmm2] else [.xmm0, .xmm1, .xmm2, rE k]

/-- `r`, less `bias`, added to the coefficients at `[rdi + o]`. -/
def put (y : Bool) (r : XReg) (o : Nat) : List Instr :=
  opM y .paddd .vpaddd r (at_ .rdi o) ++ em y (xb .psubd r .xmm14 :: vcadd r .xmm13 ++ vcsub r .xmm13) ++ stV y (at_ .rdi o) r

/-- The sums `k` added to `f`. -/
def fin (y : Bool) (k : Nat) : List Instr :=
  em y (spread k) ++ (bif y then order k else []) ++
    (List.range 4).flatMap fun i => put y ((outs y k).getD i .xmm0) (4 * wid y * k + wid y * i)

/-- The coefficients of `4 · wid` bytes of the windows. -/
def pass (y : Bool) : Prog isa :=
  .seq (.block (em y (zer [.xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]) ++ ([.mov .r10 (.reg .rcx)] : List Instr)))
    (.seq (.loop (group y) .ne) (.block ((List.range 4).flatMap (fin y) ++
      ([.mov .rax (.reg .rcx), .shift .shl .rax 2, .alu .sub .rsi (.reg .rax), .alu .add .rdx (.imm (BitVec.ofNat 32 (4 * wid y))),
        .alu .add .rdi (.imm (BitVec.ofNat 32 (16 * wid y))), .alu .sub .r9 (.imm 1)] : List Instr))))

/-- `bias` in every doubleword of `xmm14`. -/
def bias (y : Bool) : List Instr :=
  bif y then [.vop (.vmovq .xmm14 .r9), .vop (.vpbroadcastd .l256 .xmm14 .xmm14)] else [.xop (.movq .xmm14 .r9), .xop (.pshufd .xmm14 .xmm14 0)]

/-- `vg_mldsa_add_windows` -/
def addWindows (y : Bool) : Prog isa :=
  .seq (.block (bias y ++ (cst y .xmm15 8380417 ++ cst y .xmm12 0x00ff00ff ++ ([.mov32 .r9 (.imm (BitVec.ofNat 32 (64 / wid y)))] : List Instr))))
    (.seq (.loop (pass y) .ne) (.block (bif y then [.vop .vzeroupper] else [])))

/-! ## The windows of a challenge -/

/-- The offset `rcx - i + 256 (c[i] = q - 1)` of the window of `c[i]` to `[rsi]`, which is kept if `c[i] ≠ 0`. -/
def offBody : List Instr :=
  [.mov32 .rax (.mem (at_ .rdi 0)), .alu .add .rdi (.imm 4), .mov .rdx (.reg .rax), .shift .shr .rdx 14, .alu .and .rdx (.imm 256),
    .alu .add .rdx (.reg .rcx), .store32 (at_ .rsi 0) .rdx, .alu .add .rax (.reg .r8), .shift .shr .rax 30,
    .alu .and .rax (.imm 4), .alu .add .rsi (.reg .rax), .alu .sub .rcx (.imm 1)]

/-- `vg_mldsa_windows` -/
def windows : Prog isa :=
  .seq (.block [.mov32 .r8 (.imm 0xffffffff), .mov32 .rcx (.imm 256)]) (.loop (.block offBody) .ne)

/-! ## The table of a secret polynomial -/

/-- `rax ← (rax | rax << n) & m`. -/
def spr (n : Nat) (m : Reg) : List Instr :=
  [.mov .rdx (.reg .rax), .shift .shl .rdx n, .alu .or .rax (.reg .rdx), .alu .and .rax (.reg m)]

/-- The next eight coefficients' bits to `rax`. -/
def bits (η : Nat) : List Instr :=
  bif η == 2 then [.movzx16 .rax (at_ .rdi 0), .movzx8 .rdx (at_ .rdi 2), .shift .shl .rdx 16, .alu .or .rax (.reg .rdx), .alu .add .rdi (.imm 3)]
  else [.mov32 .rax (.mem (at_ .rdi 0)), .alu .add .rdi (.imm 4)]

/-- The bytes of eight coefficients of the table: `b + s` (`r11` less the bits), and `b - s` (the bits and `r11'`). -/
def tabBody (η : Nat) : List Instr :=
  bits η ++ (bif η == 2 then spr 20 .r8 ++ spr 10 .r9 ++ spr 5 .r10 else spr 16 .r8 ++ spr 8 .r9 ++ spr 4 .r10) ++
    ([.mov .rdx (.reg .r10), .alu .sub .rdx (.reg .rax), .alu .add .rax (.reg .r11), .store (at_ .rsi 0) .rax, .store (at_ .rsi 256) .rdx,
      .store (at_ .rsi 512) .rax, .store (at_ .rsi 768) .rdx, .alu .add .rsi (.imm 8), .alu .sub .rcx (.imm 1)] : List Instr)

/-- `vg_mldsa_small_table{2,4}` -/
def smallTable (η : Nat) : Prog isa :=
  .seq (.block ((bif η == 2 then [.movImm64 .r8 0x00000fff00000fff, .movImm64 .r9 0x003f003f003f003f, .movImm64 .r10 0x0707070707070707,
        .movImm64 .r11 0x0303030303030303]
      else [.movImm64 .r8 0x0000ffff0000ffff, .movImm64 .r9 0x00ff00ff00ff00ff, .movImm64 .r10 0x0f0f0f0f0f0f0f0f,
        .movImm64 .r11 0x0707070707070707]) ++ ([.mov32 .rcx (.imm 32)] : List Instr)))
    (.loop (.block (tabBody η)) .ne)

end VG.Impl.MlDsa.X86_64.Arith.Small
