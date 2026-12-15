module
public import Rind.ChaCha20Stream
public import Rind.X86_64.ChaCha20Poly1305Rounds
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open Rind.X86_64.ChaCha20Poly1305 (m x v)

/-!
# ChaCha20 feed-forward and full-width XOR on x86_64

The rounds leave each ChaCha20 block without its feed-forward sum.
`paddd_keyBlock` identifies the sum in one 128-bit lane. The XOR blocks
then write 16 or 32 bytes at a time, leaving the rest of memory as it was.
-/

namespace rind.x86_64.chacha20poly1305asm

open rind.spec.chacha20stream (keyBlock keyBlock_get ksOf ksOf_chunk)

/-- The wordwise feed-forward sum in either an SSE register or an AVX2 lane. -/
theorem paddd_keyBlock (st : List chacha20.Word) (h : st.length = 16) (k : Nat) (hk : k < 4) :
    XBinOp.eval .paddd (row (chacha20.innerBlock^[10] st) k) (row st k) = row (keyBlock st) k := by
  simp only [row, paddd_W]
  rw [keyBlock_get st h _ (by omega), keyBlock_get st h (4 * k + 1) (by omega),
    keyBlock_get st h (4 * k + 2) (by omega), keyBlock_get st h (4 * k + 3) (by omega)]

/-- A feed-forward row, encoded as the corresponding 16 bytes of the stream. -/
theorem paddd_keystream (st : List chacha20.Word) (h : st.length = 16) (n i k : Nat)
    (hi : i < n) (hk : k < 4) :
    let b := chacha20stream.bump st (i + 1)
    (XBinOp.eval .paddd (row (chacha20.innerBlock^[10] b) k) (row b k)).toLEBytes =
      ((ksOf st n).drop (64 * i + 16 * k)).take 16 := by
  dsimp only
  rw [paddd_keyBlock _ (by rw [chacha20stream.bump_length, h]) k hk, ksOf_chunk st h n i k hi hk]
  rfl

/-- Read `n` memory bytes in the same order as a packed vector's lanes. -/
theorem read_bytes (mem : Mem) (a : Addr) (n : Nat) :
    (mem.read a n).toLEBytes = bytesAt mem a n :=
  leNum_inj (by rw [BitVec.toLEBytes_length, bytesAt_length]; omega)
    (by rw [leNum_toLEBytes, read_toNat])

/-- Bytewise effect of a full-width vector XOR and store. -/
private theorem xor_store_bytes (mem : Mem) (src dst : Addr) (n : Nat) (hn : n < 2^64)
    (ks : BitVec (8 * n)) :
    bytesAt (mem.writeW dst (ks ^^^ mem.readW src (8 * n))) dst n =
      List.zipWith (· ^^^ ·) (bytesAt mem src n) ks.toLEBytes := by
  have readW_eq (m : Mem) (a : Addr) : m.readW a (8 * n) = m.read a n := by
    rw [Mem.readW, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
    simp
  rw [← read_bytes, ← readW_eq, Mem.readW_writeW_self _ _ n _ hn, BitVec.xor_comm,
    rind.vale.toLEBytes_xor]
  change List.zipWith (· ^^^ ·) (mem.readW src (8 * n)).toLEBytes ks.toLEBytes = _
  rw [readW_eq, read_bytes]

private theorem ea_setXmm (g : VG.X86_64.State) (r : XReg) (val : BitVec 128) (operand : MemOp) :
    (g.setXmm r val).ea operand = g.ea operand := rfl

private theorem ea_setV (g : VG.X86_64.State) (l : VLen) (r : XReg) (lo hi : BitVec 128) (operand : MemOp) :
    (g.setV l r lo hi).ea operand = g.ea operand := rfl

private theorem wr_setXmm (g : VG.X86_64.State) (r : XReg) (val : BitVec 128) :
    (g.setXmm r val).wr = g.wr := rfl

private theorem wr_setV (g : VG.X86_64.State) (l : VLen) (r : XReg) (lo hi : BitVec 128) :
    (g.setV l r lo hi).wr = g.wr := rfl

/-- Loading the input, XORing one SSE row, and storing it changes exactly the destination range. -/
theorem xorSse_store (s : S) (r tmp : XReg) (hne : r ≠ tmp) (src dst : MemOp)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea src) 16)
    (hw : InRegions s.vg.wr (s.vg.ea dst) 16) :
    let input := s.vg.mem.readW (s.vg.ea src) 128
    let val := s.vg.xmm r ^^^ input
    let mixed := (s.vg.setXmm tmp input).setXmm r val
    let out := {s with vg := setMem mixed (s.vg.mem.writeW (s.vg.ea dst) val)}
    execBlock I [.vg (.movdquLoad tmp src), x (.bin .pxor r tmp), .vg (.movdquStore dst r)] s =
      some (out, [.addr (s.vg.ea src), .addr (s.vg.ea dst)]) ∧
    bytesAt out.vg.mem (s.vg.ea dst) 16 =
      List.zipWith (· ^^^ ·) (bytesAt s.vg.mem (s.vg.ea src) 16) (s.vg.xmm r).toLEBytes := by
  dsimp only
  refine ⟨?_, xor_store_bytes _ _ _ 16 (by decide) _⟩
  simp only [execBlock, I, Rind.X86_64.isa, x, Rind.X86_64.exec, VG.X86_64.exec, State.load128, hr,
    Option.map_some, XOp.exec, XBinOp.eval, xmm_setXmm, hne, ↓reduceIte, State.store128, setMem]
  simp [Rind.X86_64.addrs, VG.X86_64.addrs, ea_setXmm, wr_setXmm, hw]
  rfl

/-- VEX.128 XORs the low lane using a memory operand before writing 16 bytes. -/
theorem xorAvx128_store (s : S) (r ks : XReg) (src dst : MemOp)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea src) 16)
    (hw : InRegions s.vg.wr (s.vg.ea dst) 16) :
    let val := s.vg.xmm ks ^^^ s.vg.mem.readW (s.vg.ea src) 128
    let out := {s with vg := setMem (s.vg.setV .l128 r val 0) (s.vg.mem.writeW (s.vg.ea dst) val)}
    execBlock I [.vg (.vbinLoad .vpxor .l128 r ks src), .vg (.vmovdquStore .l128 dst r)] s =
      some (out, [.addr (s.vg.ea src), .addr (s.vg.ea dst)]) ∧
    bytesAt out.vg.mem (s.vg.ea dst) 16 =
      List.zipWith (· ^^^ ·) (bytesAt s.vg.mem (s.vg.ea src) 16) (s.vg.xmm ks).toLEBytes := by
  dsimp only
  refine ⟨?_, xor_store_bytes _ _ _ 16 (by decide) _⟩
  simp only [execBlock, I, Rind.X86_64.isa, Rind.X86_64.exec, VG.X86_64.exec, State.load128, hr,
    Option.map_some, VBinOp.sse, XBinOp.eval, lane_0, State.store128, xmm_setV, ↓reduceIte, setMem]
  simp [Rind.X86_64.addrs, VG.X86_64.addrs, ea_setV, wr_setV, hw]
  rfl

/-- VEX.256 XORs both lanes using a memory operand before writing 32 bytes. -/
theorem xorAvx256_store (s : S) (r ks : XReg) (src dst : MemOp)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea src) 32)
    (hw : InRegions s.vg.wr (s.vg.ea dst) 32) :
    let input := s.vg.mem.readW (s.vg.ea src) 256
    let mixed := s.vg.setV .l256 r (s.vg.xmm ks ^^^ input.extractLsb' 0 128)
      (s.vg.ymmHi ks ^^^ input.extractLsb' 128 128)
    let out := {s with vg := setMem mixed (s.vg.mem.writeW (s.vg.ea dst) (s.vg.ymm ks ^^^ input))}
    execBlock I [.vg (.vbinLoad .vpxor .l256 r ks src), .vg (.vmovdquStore .l256 dst r)] s =
      some (out, [.addr (s.vg.ea src), .addr (s.vg.ea dst)]) ∧
    bytesAt out.vg.mem (s.vg.ea dst) 32 =
      List.zipWith (· ^^^ ·) (bytesAt s.vg.mem (s.vg.ea src) 32) (s.vg.ymm ks).toLEBytes := by
  dsimp only
  refine ⟨?_, xor_store_bytes _ _ _ 32 (by decide) _⟩
  let input := s.vg.mem.readW (s.vg.ea src) 256
  have hxor : (s.vg.ymmHi ks ^^^ input.extractLsb' 128 128) ++
      (s.vg.xmm ks ^^^ input.extractLsb' 0 128) = s.vg.ymm ks ^^^ input := by
    rw [← BitVec.xor_append, BitVec.extractLsb'_append_extractLsb', State.ymm]
  dsimp only [input, State.ymm] at hxor
  simp only [execBlock, I, Rind.X86_64.isa, Rind.X86_64.exec, VG.X86_64.exec, State.load256, hr,
    Option.map_some, VBinOp.sse, XBinOp.eval, lane_0, lane_1, State.store256, State.ymm, xmm_setV,
    ymmHi_setV256, ↓reduceIte, setMem]
  simp [Rind.X86_64.addrs, VG.X86_64.addrs, ea_setV, wr_setV, hw, hxor]
  rfl

namespace Buffer

/-- Scalar and memory permissions carried across the XOR-only paths. -/
structure Keeps (s t : S) : Prop where
  regs : ∀ r ∉ [Reg.rsi, .rdi, .rbx], t.vg.gpr r = s.vg.gpr r
  rd : t.vg.rd = s.vg.rd
  wr : t.vg.wr = s.vg.wr
  syms : t.vg.syms = s.vg.syms
  lo : t.lo = s.lo
  k : t.k = s.k
  mxcsr : t.vg.mxcsr = s.vg.mxcsr

theorem Keeps.refl (s : S) : Keeps s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {s t u : S} (f : Keeps s t) (g : Keeps t u) : Keeps s u :=
  ⟨fun r h => (g.regs r h).trans (f.regs r h), g.rd.trans f.rd, g.wr.trans f.wr,
    g.syms.trans f.syms, g.lo.trans f.lo, g.k.trans f.k, g.mxcsr.trans f.mxcsr⟩

end Buffer

/-- One iteration of the AVX2 open tail writes the next 32 bytes, advances
both pointers, and shifts the remaining lanes down for the next iteration. -/
theorem openAvx2_tail128_xor (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi) 32)
    (hw : InRegions s.vg.wr (s.vg.gpr .rdi) 32) :
    ∃ out,
      execBlock I Rind.X86_64.ChaCha20Poly1305.OpenAvx2.tail128Xor_1 s =
        some (out, [.addr (s.vg.gpr .rsi), .addr (s.vg.gpr .rdi)]) ∧
      out.vg.gpr .rbx = s.vg.gpr .rbx - 32 ∧
      out.vg.gpr .rsi = s.vg.gpr .rsi + 32 ∧
      out.vg.gpr .rdi = s.vg.gpr .rdi + 32 ∧
      out.vg.ymm .xmm0 = s.vg.ymm .xmm4 ∧
      out.vg.ymm .xmm4 = s.vg.ymm .xmm8 ∧
      out.vg.ymm .xmm8 = s.vg.ymm .xmm12 ∧
      out.vg.mem = s.vg.mem.writeW (s.vg.gpr .rdi) (s.vg.ymm .xmm0 ^^^ s.vg.mem.readW (s.vg.gpr .rsi) 256) ∧
      bytesAt out.vg.mem (s.vg.gpr .rdi) 32 =
        List.zipWith (· ^^^ ·) (bytesAt s.vg.mem (s.vg.gpr .rsi) 32) (s.vg.ymm .xmm0).toLEBytes ∧
      Buffer.Keeps s out := by
  let len := s.vg.gpr .rbx
  let a : S := {s with vg := (arithFlags s.vg (len - 32) (decide (len < 32))
    (subOverflow len 32 (len - 32))).setReg .rbx (len - 32)}
  have ha : execBlock I [.vg (.alu .sub .rbx (.imm 32))] s = some (a, []) := rfl
  have hs : a.vg.ea (m .rsi 0) = s.vg.gpr .rsi := by
    change s.vg.gpr .rsi + 0 = _
    exact BitVec.add_zero _
  have hd : a.vg.ea (m .rdi 0) = s.vg.gpr .rdi := by
    change s.vg.gpr .rdi + 0 = _
    exact BitVec.add_zero _
  have hx := xorAvx256_store a .xmm0 .xmm0 (m .rsi 0) (m .rdi 0) (hs ▸ hr) (hd ▸ hw)
  dsimp only at hx
  rw [hs, hd] at hx
  have hsplit : Rind.X86_64.ChaCha20Poly1305.OpenAvx2.tail128Xor_1 =
      [.vg (.alu .sub .rbx (.imm 32))] ++
      [.vg (.vbinLoad .vpxor .l256 .xmm0 .xmm0 (m .rsi 0)),
        .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0)] ++
      [.lea .rsi (m .rsi 32), .lea .rdi (m .rdi 32),
        v (.vmovdqa .l256 .xmm0 .xmm4), v (.vmovdqa .l256 .xmm4 .xmm8), v (.vmovdqa .l256 .xmm8 .xmm12)] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  pick_goal 2
  · rw [hsplit, execBlock_append, execBlock_append, ha]
    simp only [Option.bind_some, hx.1, Option.map_some, List.nil_append]
    rfl
  all_goals try exact rfl
  · exact xor_store_bytes _ _ _ 32 (by decide) _
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro r h
    simp only [List.mem_cons, not_or] at h
    change (if r = .rdi then _ else if r = .rsi then _ else if r = .rbx then _ else s.vg.gpr r) = _
    simp [h.1, h.2.1, h.2.2.1]

end rind.x86_64.chacha20poly1305asm
