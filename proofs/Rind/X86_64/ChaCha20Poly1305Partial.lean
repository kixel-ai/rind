module
public import Rind.ChaCha20Poly1305Mem
public import Rind.X86_64.ChaCha20Poly1305Poly
public import Rind.X86_64.ChaCha20Poly1305Xor
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

/-!
# The last 0–15 bytes of the x86_64 one pass

Both instruction sets finish with the same SSE4.1 code. The first loop
reads backwards into a zeroed register, so the second can write forwards
even when the buffers alias. Open saves the input for Poly1305 before
XOR. Seal saves the result and masks off the unused keystream bytes.
-/

namespace rind.x86_64.chacha20poly1305asm.Partial

/-- What the length block and the epilogue still need. -/
structure Stack (s t : S) : Prop where
  bp : t.vg.gpr .rbp = s.vg.gpr .rbp
  sp : t.vg.gpr .rsp = s.vg.gpr .rsp
  wr : t.vg.wr = s.vg.wr
  other : others t.vg = others s.vg
  lo : t.lo = s.lo

theorem Stack.trans {s t u : S} (h : Stack s t) (k : Stack t u) : Stack s u :=
  ⟨k.bp.trans h.bp, k.sp.trans h.sp, k.wr.trans h.wr, k.other.trans h.other, k.lo.trans h.lo⟩

theorem Stack.rd {s t : S} (h : Stack s t) : t.vg.rd = s.vg.rd :=
  congrArg (fun x => x.2.2.2.2.2.1) h.other

theorem Stack.syms {s t : S} (h : Stack s t) : t.vg.syms = s.vg.syms :=
  congrArg (fun x => x.2.2.2.2.2.2.2) h.other

/-- Neither byte loop touches the accumulator. -/
private structure Kept (s t : S) : Prop extends Stack s t where
  h0 : t.vg.gpr .r10 = s.vg.gpr .r10
  h1 : t.vg.gpr .r11 = s.vg.gpr .r11
  h2 : t.vg.gpr .r12 = s.vg.gpr .r12

private theorem Kept.trans {s t u : S} (h : Kept s t) (k : Kept t u) : Kept s u :=
  ⟨h.toStack.trans k.toStack, k.h0.trans h.h0, k.h1.trans h.h1, k.h2.trans h.h2⟩

private theorem Kept.acc {s t : S} (h : Kept s t) {a : Nat} (ha : Acc s a) : Acc t a := by
  constructor <;> rw [h.h0, h.h1, h.h2]
  · exact ha.lt
  · exact ha.mod

private abbrev inputReg (isSeal : Bool) : XReg := if isSeal then .xmm15 else .xmm3
private abbrev streamReg (isSeal : Bool) : XReg := if isSeal then .xmm0 else .xmm1
private abbrev outputReg (isSeal : Bool) : XReg := if isSeal then .xmm0 else .xmm3
private abbrev readCount (isSeal : Bool) : Reg := if isSeal then .rcx else .r8
private abbrev writeCount (isSeal : Bool) : Reg := if isSeal then .rcx else .rbx

private def pushByte (v : BitVec 128) (b : BitVec 8) : BitVec 128 :=
  ((v <<< 8) &&& ~~~255#128) ||| b.setWidth 128

private theorem pushByte_val (v : BitVec 128) (b : BitVec 8) (h : v.toNat < 2 ^ 120) :
    (pushByte v b).toNat = b.toNat + 256 * v.toNat := by
  have e : pushByte v b = v.extractLsb' 0 120 ++ b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold pushByte
    rw [show 255#128 = (255#8).setWidth 128 from rfl]
    by_cases h8 : i < 8
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_append, hi, h8, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.false_or, Bool.true_and, ↓reduceIte]
    · have h' : i - 8 < 120 := by omega
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, h8, h',
        BitVec.getLsbD_of_ge b i (by omega), BitVec.getLsbD_of_ge 255#8 i (by omega)]
      simp
  rw [e, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]
  omega

private theorem ea_zero (g : VG.X86_64.State) (r : Reg) : g.ea (m r 0) = g.gpr r :=
  BitVec.add_zero _

private theorem load_shift (g : VG.X86_64.State) (r : XReg) (v : BitVec 128) (a : Addr) :
    (g.setXmm r v).load8 a = g.load8 a := rfl

private theorem gpr_shift (g : VG.X86_64.State) (r : XReg) (v : BitVec 128) :
    (g.setXmm r v).gpr = g.gpr := rfl

private theorem shift_zero (v : BitVec 128) : BitVec.shiftLeft v 0 = v := BitVec.shiftLeft_zero v

private theorem compose_one (isSeal : Bool) (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi) 1) :
    ∃ t, execBlock I (if isSeal then SealSse.tail16Compose else OpenSse.tail16Compose) s =
        some (t, [.addr (s.vg.gpr .rsi)]) ∧
      t.vg.xmm (inputReg isSeal) = pushByte (s.vg.xmm (inputReg isSeal)) (s.vg.mem (s.vg.gpr .rsi)) ∧
      t.vg.gpr .rsi = s.vg.gpr .rsi - 1 ∧
      t.vg.gpr (readCount isSeal) = s.vg.gpr (readCount isSeal) - 1 ∧
      t.vg.zf = some (t.vg.gpr (readCount isSeal) == 0) ∧
      t.vg.xmm (streamReg isSeal) = s.vg.xmm (streamReg isSeal) ∧
      t.vg.gpr .rbx = s.vg.gpr .rbx ∧ t.vg.gpr .rdi = s.vg.gpr .rdi ∧
      t.vg.mem = s.vg.mem ∧ Kept s t := by
  cases isSeal <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      simp only [SealSse.tail16Compose, OpenSse.tail16Compose, Bool.false_eq_true, ↓reduceIte,
        execAcc_cons, x, Rind.X86_64.exec, VG.X86_64.exec, XOp.exec, Rind.X86_64.addrs,
        VG.X86_64.addrs, shift_zero, Nat.mul_zero,
        Option.map_some, ea_zero, gpr_shift, load_shift, load8_of hr, show 0 < 16 by decide]
      rfl
    · rfl
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩)
  · rfl
  · exact add_neg_one (s.vg.gpr .rsi)

private theorem extract_one (isSeal : Bool) (s : S) (hw : InRegions s.vg.wr (s.vg.gpr .rdi) 1) :
    ∃ t, execBlock I (if isSeal then SealSse.tail16Extract else OpenSse.tail16Extract) s =
        some (t, [.addr (s.vg.gpr .rdi)]) ∧
      t.vg.mem = s.vg.mem.write (s.vg.gpr .rdi) 1 ((s.vg.xmm (outputReg isSeal)).extractLsb' 0 8) ∧
      t.vg.xmm (outputReg isSeal) = s.vg.xmm (outputReg isSeal) >>> 8 ∧
      t.vg.gpr .rdi = s.vg.gpr .rdi + 1 ∧
      t.vg.gpr (writeCount isSeal) = s.vg.gpr (writeCount isSeal) - 1 ∧
      t.vg.zf = some (t.vg.gpr (writeCount isSeal) == 0) ∧
      t.vg.xmm .xmm15 = s.vg.xmm .xmm15 ∧ (isSeal → t.vg.gpr .rbx = s.vg.gpr .rbx) ∧
      t.vg.gpr .r13 = s.vg.gpr .r13 ∧ t.vg.gpr .r14 = s.vg.gpr .r14 ∧ Kept s t := by
  cases isSeal <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      simp only [SealSse.tail16Extract, OpenSse.tail16Extract, Bool.false_eq_true, ↓reduceIte,
        execAcc_cons, Rind.X86_64.exec, Rind.X86_64.addrs, ea_zero, State.store8, hw, Option.map_some, show 0 < 16 by decide]
      rfl
    · rfl
    · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩
      · simp only [Mem.writeW, Nat.reduceDiv, Nat.reduceMul, BitVec.setWidth_eq]; rfl
      · intro h; first | rfl | contradiction)

/-- Both loops decrement a public byte count and branch on the new value. -/
private theorem byte_loop (n : Nat) (hn : 0 < n) (hn' : n < 16) (body : List Ins)
    (Inv : Nat → S → Prop) (addr : Nat → Addr) (s : S) (init : Inv 0 s)
    (step : ∀ j t, Inv j t → j < n → ∃ u,
      execBlock I body t = some (u, [.addr (addr j)]) ∧
      u.vg.zf = some (BitVec.ofNat 64 (n - (j + 1)) == 0) ∧ Inv (j + 1) u) :
    ∃ tr t, Exec I (.loop (.block body) (.vg .ne)) s tr t ∧ Inv n t := by
  obtain ⟨t, x, h⟩ := loop_ok (body := .block body) (c := .vg .ne) Inv (· < n)
    (fun j => decide (j + 1 < n)) (fun j => [.addr (addr j)]) 1
    (by
      intro j t inv hj
      obtain ⟨u, x, zf, inv'⟩ := step j t inv hj
      refine ⟨u, Exec.block x, ?_, inv'⟩
      rw [eval_ne, zf, beq_toNat]
      simp only [Option.map_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - (j + 1) < 2 ^ 64)]
      by_cases e : j + 1 < n <;> simp [e] <;> omega)
    (n - 1) 0 s init (by intro i hi; omega)
    (by intro i hi; simp only [decide_eq_true_eq]; omega) (by simp only [decide_eq_false_iff_not]; omega)
  rw [show 0 + 1 * (n - 1 + 1) = n by omega] at h
  exact ⟨_, t, x, h⟩

private structure ReadInv (isSeal : Bool) (s : S) (src : Addr) (n j : Nat) (t : S) : Prop where
  srcPtr : t.vg.gpr .rsi = src + BitVec.ofNat 64 (n - j) - 1
  count : t.vg.gpr (readCount isSeal) = BitVec.ofNat 64 (n - j)
  input : (t.vg.xmm (inputReg isSeal)).toNat = leNum (bytesAt s.vg.mem (src + BitVec.ofNat 64 (n - j)) j)
  stream : t.vg.xmm (streamReg isSeal) = s.vg.xmm (streamReg isSeal)
  len : t.vg.gpr .rbx = s.vg.gpr .rbx
  dst : t.vg.gpr .rdi = s.vg.gpr .rdi
  mem : t.vg.mem = s.vg.mem
  kept : Kept s t

private theorem compose (isSeal : Bool) (s : S) (src : Addr) (n : Nat) (hn : 0 < n) (hn' : n < 16)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) src n)
    (hp : s.vg.gpr .rsi = src + BitVec.ofNat 64 n - 1)
    (hc : s.vg.gpr (readCount isSeal) = BitVec.ofNat 64 n) (hz : s.vg.xmm (inputReg isSeal) = 0) :
    ∃ tr t, Exec I (.loop (.block (if isSeal then SealSse.tail16Compose else OpenSse.tail16Compose))
      (.vg .ne)) s tr t ∧ ReadInv isSeal s src n n t := by
  refine byte_loop n hn hn' _ (ReadInv isSeal s src n)
    (fun j => src + BitVec.ofNat 64 (n - (j + 1))) s
    ⟨hp, hc, by simp [hz, bytesAt, leNum], rfl, rfl, rfl, rfl,
      ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩ ?_
  intro j t h hj
  have he : n - j = n - (j + 1) + 1 := by omega
  have ptr : t.vg.gpr .rsi = src + BitVec.ofNat 64 (n - (j + 1)) := by
    rw [h.srcPtr, he, ← add_ofNat, one_eq, BitVec.add_sub_cancel]
  obtain ⟨u, x, v, p, c, z, ks, len, dst, mem, kept⟩ := compose_one isSeal t
    (by rw [ptr, h.kept.rd, h.kept.wr]; exact InRegions.sub hr _ 1 (by omega))
  rw [ptr] at x v p
  rw [h.count, he, BitVec.ofNat_add, one_eq, BitVec.add_sub_cancel] at c
  refine ⟨u, x, by rw [z, c], p, c, ?_, ks.trans h.stream, len.trans h.len, dst.trans h.dst,
    mem.trans h.mem, h.kept.trans kept⟩
  have bound : (t.vg.xmm (inputReg isSeal)).toNat < 2 ^ 120 := by
    rw [h.input]
    have lt := leNum_lt (bytesAt s.vg.mem (src + BitVec.ofNat 64 (n - j)) j)
    rw [bytesAt_length] at lt
    exact lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 256) (by omega : j ≤ 15))
  rw [v, pushByte_val _ _ bound, h.input, h.mem, bytesAt_succ, leNum_cons, one_eq, add_ofNat, ← he]

private structure WriteInv (isSeal : Bool) (s : S) (n j : Nat) (t : S) : Prop where
  dst : t.vg.gpr .rdi = s.vg.gpr .rdi + BitVec.ofNat 64 j
  count : t.vg.gpr (writeCount isSeal) = BitVec.ofNat 64 (n - j)
  output : t.vg.xmm (outputReg isSeal) = s.vg.xmm (outputReg isSeal) >>> (8 * j)
  mem : MemOut t.vg.mem s.vg.mem (s.vg.gpr .rdi) ((s.vg.xmm (outputReg isSeal)).toLEBytes.take j)
  saved : t.vg.xmm .xmm15 = s.vg.xmm .xmm15
  len : isSeal → t.vg.gpr .rbx = s.vg.gpr .rbx
  low : t.vg.gpr .r13 = s.vg.gpr .r13
  high : t.vg.gpr .r14 = s.vg.gpr .r14
  kept : Kept s t

private theorem extract (isSeal : Bool) (s : S) (n : Nat) (hn : 0 < n) (hn' : n < 16)
    (hw : InRegions s.vg.wr (s.vg.gpr .rdi) n) (hc : s.vg.gpr (writeCount isSeal) = BitVec.ofNat 64 n) :
    ∃ tr t, Exec I (.loop (.block (if isSeal then SealSse.tail16Extract else OpenSse.tail16Extract))
      (.vg .ne)) s tr t ∧ WriteInv isSeal s n n t := by
  refine byte_loop n hn hn' _ (WriteInv isSeal s n) (fun j => s.vg.gpr .rdi + BitVec.ofNat 64 j) s
    ⟨by simp, hc, by simp, by intro x; simp, rfl, fun _ => rfl, rfl, rfl,
      ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩ ?_
  intro j t h hj
  obtain ⟨u, x, m, o, d, c, z, saved, len, lo, hi, kept⟩ := extract_one isSeal t
    (by rw [h.dst, h.kept.wr]; exact InRegions.sub hw _ 1 (by omega))
  rw [h.dst] at x m d
  rw [h.count, show n - j = n - (j + 1) + 1 by omega, BitVec.ofNat_add, one_eq, BitVec.add_sub_cancel] at c
  refine ⟨u, x, by rw [z, c], by rw [d, one_eq, add_ofNat], c, ?_, ?_, saved.trans h.saved,
    fun e => (len e).trans (h.len e), lo.trans h.low, hi.trans h.high, h.kept.trans kept⟩
  · rw [o, h.output]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_ushiftRight]
    congr 1; omega
  · let v := s.vg.xmm (outputReg isSeal)
    have hl : j < v.toLEBytes.length := by rw [show v.toLEBytes.length = 16 by simp]; omega
    have b : (t.vg.xmm (outputReg isSeal)).extractLsb' 0 8 = v.extractLsb' (8 * j) 8 := by
      rw [h.output]
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, v]
    rw [m, b, List.take_add_one, List.getElem?_eq_getElem hl, getElem_toLEBytes' (n := 16), Option.toList_some,
      ← toLEBytes_byte]
    exact memOut_write h.mem j 1 (by rw [List.length_take]; exact Nat.min_eq_left hl.le) _ (by omega)

private theorem init (isSeal : Bool) (s : S) :
    ∃ t, execBlock I (if isSeal then SealSse.tail16_1 else OpenSse.tail16_1) s = some (t, []) ∧
      t.vg.gpr .rsi = s.vg.gpr .rsi + s.vg.gpr .rbx - 1 ∧
      t.vg.gpr (readCount isSeal) = s.vg.gpr .rbx ∧ t.vg.xmm (inputReg isSeal) = 0 ∧
      t.vg.xmm (streamReg isSeal) = s.vg.xmm (streamReg isSeal) ∧
      t.vg.gpr .rbx = s.vg.gpr .rbx ∧ t.vg.gpr .rdi = s.vg.gpr .rdi ∧
      t.vg.mem = s.vg.mem ∧ Kept s t := by
  have ptr : s.vg.gpr .rsi + s.vg.gpr .rbx * 1#64 + BitVec.ofInt 64 (-1) =
      s.vg.gpr .rsi + s.vg.gpr .rbx - 1 := by bv_omega
  cases isSeal <;> (
    apply ex_of_eq
    · rfl
    · rfl
    · exact ⟨ptr, rfl, BitVec.xor_self, rfl, rfl, rfl, rfl,
        ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩)

private theorem mix (isSeal : Bool) (s : S) :
    let v := s.vg.xmm (inputReg isSeal)
    let w := v ^^^ s.vg.xmm (streamReg isSeal)
    ∃ t, execBlock I (if isSeal then SealSse.tail16Compose_1 else OpenSse.tail16Compose_1) s =
        some (t, []) ∧
      t.vg.xmm (outputReg isSeal) = w ∧ t.vg.gpr (writeCount isSeal) = s.vg.gpr .rbx ∧
      t.vg.gpr .rdi = s.vg.gpr .rdi ∧ t.vg.gpr .rbx = s.vg.gpr .rbx ∧
      (if isSeal then t.vg.xmm .xmm15 = w else
        (t.vg.gpr .r13).toNat + 2 ^ 64 * (t.vg.gpr .r14).toNat = v.toNat) ∧
      t.vg.mem = s.vg.mem ∧ Kept s t := by
  dsimp only
  cases isSeal <;> (
    apply ex_of_eq
    · rfl
    · rfl
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩)
  · exact rind.spec.chacha20stream.halves_toNat (s.vg.xmm .xmm3)
  · rfl

/-- Only the low `n` bytes of the XOR are stored. -/
private theorem mix_bytes (input : List VG.Byte) (v ks : BitVec 128) (hv : v.toNat = leNum input)
    (hn : input.length < 16) :
    (v ^^^ ks).toLEBytes.take input.length = List.zipWith (· ^^^ ·) input ks.toLEBytes := by
  have e : v.toLEBytes.take input.length = input := by
    refine bytes_ext (by simp; omega) ?_
    rw [leNum_take_mod _ _ (by simp; omega), leNum_toLEBytes, hv, Nat.mod_eq_of_lt (leNum_lt _)]
  rw [rind.vale.toLEBytes_xor, rind.vale.xorBytes, List.take_zipWith, e]
  conv_rhs => rw [← List.take_of_length_le (show (List.zipWith (· ^^^ ·) input ks.toLEBytes).length ≤
                  input.length by simp), List.take_zipWith, List.take_length]

/-- The mask for `n` ciphertext bytes starts at entry `n - 1` of the table. -/
def maskAddr (syms : String → Addr) (n : Nat) : Addr :=
  kAt syms 192 + BitVec.ofNat 64 (16 * (n - 1))

/-- The low and high words of the mask in the static checked against the object. -/
def mask (n : Nat) : BitVec 128 :=
  consts[25 + 2 * (n - 1)]! ++ consts[24 + 2 * (n - 1)]!

private theorem mask_val (n : Nat) (hn : 0 < n) (hn' : n < 16) : (mask n).toNat = 2 ^ (8 * n) - 1 := by
  interval_cases n <;> decide +kernel

private theorem masked_val (v : BitVec 128) (n : Nat) (hn : 0 < n) (hn' : n < 16) :
    (v &&& mask n).toNat = leNum (v.toLEBytes.take n) := by
  rw [BitVec.toNat_and, mask_val n hn hn', Nat.and_two_pow_sub_one_eq_mod,
    leNum_take_mod _ _ (by simp; omega), leNum_toLEBytes, pow_mul]
  rfl

private theorem mask_ea (g : VG.X86_64.State) (n : Nat) (hn : 0 < n)
    (h15 : g.gpr .r15 = kAt g.syms 192) (hb : g.gpr .rbx = BitVec.ofNat 64 n <<< 4) :
    (Rind.X86_64.Mem.op (mi .r15 .rbx (-16))).ea g = maskAddr g.syms n := by
  change g.gpr .r15 + g.gpr .rbx * 1#64 + BitVec.ofInt 64 (-16) = _
  rw [h15, hb, maskAddr]
  bv_omega

private theorem mask_block (s : S) (n : Nat) (hn : 0 < n) (hn' : n < 16)
    (hb : s.vg.gpr .rbx = BitVec.ofNat 64 n)
    (ha : (maskAddr s.vg.syms n).toNat % 16 = 0)
    (hm : s.vg.load128 (maskAddr s.vg.syms n) = some (mask n)) :
    ∃ t, execBlock I (SealSse.processPartialBlock.take 5) s = some (t, [.addr (maskAddr s.vg.syms n)]) ∧
      (t.vg.gpr .r13).toNat + 2 ^ 64 * (t.vg.gpr .r14).toNat =
        leNum ((s.vg.xmm .xmm15).toLEBytes.take n) ∧ t.vg.mem = s.vg.mem ∧ Kept s t := by
  let a := kAt s.vg.syms 192
  let b := s.vg.gpr .rbx
  let shifted := b <<< 4
  let g := ((s.vg.setReg .r15 a).setFlags (some (b.getLsbD 60)) none (some (shifted == 0))
    (some shifted.msb)).setReg .rbx shifted
  have setup : execBlock I (SealSse.processPartialBlock.take 2) s = some ({ s with vg := g }, []) := rfl
  have ea := mask_ea g n hn rfl (by change (s.vg.gpr .rbx <<< 4) = _; rw [hb])
  change _ = maskAddr s.vg.syms n at ea
  have load : g.load128 (maskAddr s.vg.syms n) = some (mask n) := hm
  have split : SealSse.processPartialBlock.take 5 =
      SealSse.processPartialBlock.take 2 ++ (SealSse.processPartialBlock.drop 2).take 3 := rfl
  have loadMask : execBlock I ((SealSse.processPartialBlock.drop 2).take 1) {s with vg := g} =
      some ({s with vg := g.setXmm .xmm15 (s.vg.xmm .xmm15 &&& mask n)}, [.addr (maskAddr s.vg.syms n)]) := by
    change execBlock I [.xload .pand .xmm15 (.op (mi .r15 .rbx (-16)))] _ = _
    rw [execBlock_acc]
    simp only [execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, ea, ha, ↓reduceIte, load,
      Option.map_some]
    rfl
  rw [split, show (SealSse.processPartialBlock.drop 2).take 3 =
      (SealSse.processPartialBlock.drop 2).take 1 ++ (SealSse.processPartialBlock.drop 3).take 2 from rfl,
      ← List.append_assoc]
  let v := s.vg.xmm .xmm15 &&& mask n
  let t := {s with vg := ((g.setXmm .xmm15 v).setReg .r13 (v.extractLsb' 0 64)).setReg .r14 (v.extractLsb' 64 64)}
  have halves : execBlock I ((SealSse.processPartialBlock.drop 3).take 2) {s with vg := g.setXmm .xmm15 v} =
      some (t, []) := rfl
  refine ⟨t, execBlock_append_of (execBlock_append_of setup loadMask) halves, ?_, rfl,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩
  exact (rind.spec.chacha20stream.halves_toNat (s.vg.xmm .xmm15 &&& mask n)).trans
    (masked_val _ n hn hn')

/-- The selected seal mask is readable, aligned, and outside the output. -/
structure MaskAt (s : S) (n : Nat) : Prop where
  aligned : (maskAddr s.vg.syms n).toNat % 16 = 0
  load : s.vg.load128 (maskAddr s.vg.syms n) = some (mask n)
  sep : Mem.Sep (maskAddr s.vg.syms n) 16 (s.vg.gpr .rdi) n

theorem Stack.key {s t : S} (st : Stack s t) {kp r0 r1 : Addr} (key : Key s kp r0 r1)
    {dst : Addr} {out : List VG.Byte} (hm : MemOut t.vg.mem s.vg.mem dst out)
    (sep : Mem.Sep kp 16 dst out.length) : Key t kp r0 r1 := by
  refine ⟨st.bp.trans key.rbp, by rw [st.rd, st.wr]; exact key.rd0,
    by rw [st.rd, st.wr]; exact key.rd1, ?_, ?_⟩
  · refine (Mem.readW_congr (m' := s.vg.mem) ?_).trans key.m0
    exact hm.agree kp _ fun i hi => Nat.le_of_not_gt (sep _ (by bv_omega))
  · refine (Mem.readW_congr (m' := s.vg.mem) ?_).trans key.m1
    exact hm.agree (kp + 8#64) _ fun i hi => Nat.le_of_not_gt (sep _ (by bv_omega))

private theorem MaskAt.after {s t : S} {n : Nat} (h : MaskAt s n) (st : Stack s t)
    {out : List VG.Byte} (hm : MemOut t.vg.mem s.vg.mem (s.vg.gpr .rdi) out) (hl : out.length = n) :
    t.vg.load128 (maskAddr t.vg.syms n) = some (mask n) := by
  have e : t.vg.mem.readW (maskAddr s.vg.syms n) 128 = s.vg.mem.readW (maskAddr s.vg.syms n) 128 := by
    refine Mem.readW_congr (hm.agree _ _ ?_)
    intro i hi
    rw [hl]
    exact Nat.le_of_not_gt (h.sep _ (by bv_omega))
  rw [st.syms, State.load128, st.rd, st.wr, e]
  exact h.load

/-- The ciphertext is the output on seal and the input on open. -/
def ciphertext (isSeal : Bool) (input out : List VG.Byte) := if isSeal then out else input

private theorem hash (isSeal : Bool) (s : S) (n : Nat) (hn : 0 < n) (hn' : n < 16)
    (input out : List VG.Byte) (hi : input.length = n) (ho : out.length = n)
    (hs : isSeal → s.vg.gpr .rbx = BitVec.ofNat 64 n ∧ (s.vg.xmm .xmm15).toLEBytes.take n = out ∧
      (maskAddr s.vg.syms n).toNat % 16 = 0 ∧ s.vg.load128 (maskAddr s.vg.syms n) = some (mask n))
    (hd : isSeal = false → (s.vg.gpr .r13).toNat + 2 ^ 64 * (s.vg.gpr .r14).toNat = leNum input)
    (kp r0 r1 : Addr) (key : Key s kp r0 r1) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (a : Nat) (acc : Acc s a) :
    ∃ t tr, execBlock I (if isSeal then SealSse.processPartialBlock else OpenSse.tail16Extract_1) s =
        some (t, tr) ∧
      Acc t (padBlocks (r0.toNat + 2 ^ 64 * r1.toNat) a (ciphertext isSeal input out)) ∧
      t.vg.mem = s.vg.mem ∧ Stack s t := by
  let prefixCode := if isSeal then SealSse.processPartialBlock.take 5 else []
  have prep : ∃ u tr, execBlock I prefixCode s = some (u, tr) ∧
      (u.vg.gpr .r13).toNat + 2 ^ 64 * (u.vg.gpr .r14).toNat = leNum (ciphertext isSeal input out) ∧
      u.vg.mem = s.vg.mem ∧ Kept s u := by
    cases isSeal
    · exact ⟨s, [], rfl, hd rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩
    · obtain ⟨b, o, align, load⟩ := hs rfl
      obtain ⟨u, x, e, m, f⟩ := mask_block s n hn hn' b align load
      rw [o] at e
      exact ⟨u, _, x, e, m, f⟩
  obtain ⟨u, tr, x, limbsEq, m, f⟩ := prep
  have ku : Key u kp r0 r1 := by
    refine ⟨f.bp.trans key.rbp, by rw [f.rd, f.wr]; exact key.rd0, by rw [f.rd, f.wr]; exact key.rd1,
      by rw [m]; exact key.m0, by rw [m]; exact key.m1⟩
  obtain ⟨t, y, h, mt, ft⟩ := hashTail_ok mul_multiplies u kp r0 r1 ku hr0 hr1 a (f.acc acc)
  have split : (if isSeal then SealSse.processPartialBlock else OpenSse.tail16Extract_1) =
      prefixCode ++ (Rind.X86_64.PolyHashAd.addTail ++ Rind.X86_64.PolyHashAd.mul) := by cases isSeal <;> rfl
  rw [split]
  refine ⟨t, _, execBlock_append_of x y, ?_, mt.trans m,
    f.toStack.trans ⟨ft.gpr _ (by decide), ft.gpr _ (by decide), ft.wr, ft.others, ft.lo⟩⟩
  have hl : (ciphertext isSeal input out).length = n := by unfold ciphertext; split <;> [exact ho; exact hi]
  rw [limbsEq] at h
  rw [padBlocks_block _ _ (List.ne_nil_of_length_pos (by omega)) (by omega)]
  exact ⟨h.lt, by rw [Nat.mod_mod]; exact h.mod⟩

/-- The nonempty arm of the last-block test in all four programs. -/
def body (isSeal : Bool) : Prog I :=
  seqs [.block (if isSeal then SealSse.tail16_1 else OpenSse.tail16_1),
    .loop (.block (if isSeal then SealSse.tail16Compose else OpenSse.tail16Compose)) (.vg .ne),
    .block (if isSeal then SealSse.tail16Compose_1 else OpenSse.tail16Compose_1),
    .loop (.block (if isSeal then SealSse.tail16Extract else OpenSse.tail16Extract)) (.vg .ne),
    .block (if isSeal then SealSse.processPartialBlock else OpenSse.tail16Extract_1)]

/-- The bytes read before the first store. -/
def input (s : S) (n : Nat) := bytesAt s.vg.mem (s.vg.gpr .rsi) n

/-- XOR with the next keystream row, truncated to the remaining input length. -/
def output (isSeal : Bool) (s : S) (n : Nat) :=
  List.zipWith (· ^^^ ·) (input s n) (s.vg.xmm (if isSeal then .xmm0 else .xmm1)).toLEBytes

theorem output_length (isSeal : Bool) (s : S) (n : Nat) (hn : n < 16) :
    (output isSeal s n).length = n := by
  simp [output, input, bytesAt_length]; omega

/-- The partial block needs the key and the seal mask only if there are bytes left. -/
structure Pre (isSeal : Bool) (s : S) (n : Nat) (kp r0 r1 : Addr) : Prop where
  src : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi) n
  dst : InRegions s.vg.wr (s.vg.gpr .rdi) n
  key : Key s kp r0 r1
  sep : Mem.Sep kp 16 (s.vg.gpr .rdi) n
  mask : isSeal → MaskAt s n
  hr0 : r0.toNat < 2 ^ 60
  hr1 : r1.toNat < 2 ^ 60

/-- Exactly the output bytes were written, and the accumulator includes just the ciphertext. -/
structure Post (isSeal : Bool) (s t : S) (n r a : Nat) : Prop where
  mem : MemOut t.vg.mem s.vg.mem (s.vg.gpr .rdi) (output isSeal s n)
  acc : Acc t (padBlocks r a (ciphertext isSeal (input s n) (output isSeal s n)))
  stack : Stack s t

set_option maxHeartbeats 800000 in
private theorem nonempty (isSeal : Bool) (s : S) (n : Nat) (hn : 0 < n) (hn' : n < 16)
    (hb : s.vg.gpr .rbx = BitVec.ofNat 64 n) (kp r0 r1 : Addr) (pre : Pre isSeal s n kp r0 r1)
    (a : Nat) (acc : Acc s a) :
    ∃ t tr, Exec I (body isSeal) s tr t ∧ Post isSeal s t n (r0.toNat + 2 ^ 64 * r1.toNat) a := by
  obtain ⟨s₁, x₁, p₁, c₁, z₁, ks₁, b₁, d₁, m₁, f₁⟩ := init isSeal s
  rw [hb] at p₁ c₁ b₁
  obtain ⟨_, s₂, x₂, read⟩ := compose isSeal s₁ (s.vg.gpr .rsi) n hn hn'
    (by rw [f₁.rd, f₁.wr]; exact pre.src) p₁ c₁ z₁
  have v := read.input
  rw [Nat.sub_self, ofNat_zero, add_zero', m₁] at v
  have b₂ := read.len.trans b₁
  obtain ⟨s₃, x₃, w, c₃, d₃, b₃, saved, m₃, f₃⟩ := mix isSeal s₂
  have f := (f₁.trans read.kept).trans f₃
  have dst := d₃.trans (read.dst.trans d₁)
  have bytes : (s₃.vg.xmm (outputReg isSeal)).toLEBytes.take n = output isSeal s n := by
    rw [w, read.stream, ks₁]
    have e := mix_bytes (input s n) _ (s.vg.xmm (streamReg isSeal)) v
      (by rw [input, bytesAt_length]; exact hn')
    rw [show (input s n).length = n from bytesAt_length _ _ _] at e
    exact e
  obtain ⟨_, s₄, x₄, write⟩ := extract isSeal s₃ n hn hn'
    (by rw [f.wr, dst]; exact pre.dst) (c₃.trans b₂)
  have mem := write.mem
  rw [bytes, dst, m₃, read.mem, m₁] at mem
  have kept := f.trans write.kept
  have len := output_length isSeal s n hn'
  have key := kept.toStack.key pre.key mem (by rw [len]; exact pre.sep)
  obtain ⟨s₅, _, x₅, acc₅, m₅, f₅⟩ := hash isSeal s₄ n hn hn' (input s n) (output isSeal s n)
    (bytesAt_length _ _ _) len (by
      intro h
      rw [ite_eq_left h] at saved
      have mask := pre.mask h
      refine ⟨(write.len h).trans (b₃.trans b₂), ?_, ?_, mask.after kept.toStack mem len⟩
      · rw [write.saved, saved, ← w]; exact bytes
      · rw [kept.syms]; exact mask.aligned) (by
      intro h
      rw [ite_eq_right (by simp [h])] at saved
      rw [write.low, write.high, saved]; exact v) kp r0 r1 key pre.hr0 pre.hr1 a (kept.acc acc)
  exact ⟨s₅, _, Exec.seq (Exec.block x₁) (Exec.seq x₂ (Exec.seq (Exec.block x₃) (Exec.seq x₄ (Exec.block x₅)))),
    by rw [m₅]; exact mem, acc₅, kept.toStack.trans f₅⟩

/-- The common final byte test, through the last ciphertext multiply when needed. -/
def code (isSeal : Bool) : Prog I :=
  .seq (.block SealSse.tail16) (.ite (.vg .e) (.block []) (body isSeal))

/-- All four partial paths, including the zero-length case which makes no memory access. -/
theorem correct (isSeal : Bool) (s : S) (n : Nat) (hn : n < 16) (hb : s.vg.gpr .rbx = BitVec.ofNat 64 n)
    (kp r0 r1 : Addr) (pre : 0 < n → Pre isSeal s n kp r0 r1) (a : Nat) (acc : Acc s a) :
    ∃ t tr, Exec I (code isSeal) s tr t ∧ Post isSeal s t n (r0.toNat + 2 ^ 64 * r1.toNat) a := by
  let b := s.vg.gpr .rbx
  let t := {s with vg := arithFlags s.vg (b &&& b) false false}
  have test : execBlock I SealSse.tail16 s = some (t, []) := rfl
  have flag : I.eval (.vg .e) t = some (decide (n = 0)) := by
    change some ((b &&& b) == 0) = _
    rw [BitVec.and_self, beq_toNat]
    simp [b, hb]; omega
  by_cases hz : n = 0
  · subst n
    refine ⟨t, _, Exec.seq (Exec.block test) (Exec.iteT (by simpa using flag) (Exec.block rfl)), ?_, ?_,
      ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro x; simp [input, output, bytesAt, t]
    · simp [ciphertext, input, output, bytesAt]; exact ⟨acc.lt, acc.mod⟩
  · have p := pre (by omega)
    have hp : Pre isSeal t n kp r0 r1 :=
      ⟨p.src, p.dst, ⟨p.key.rbp, p.key.rd0, p.key.rd1, p.key.m0, p.key.m1⟩, p.sep,
        fun h => ⟨(p.mask h).aligned, (p.mask h).load, (p.mask h).sep⟩, p.hr0, p.hr1⟩
    obtain ⟨u, _, x, post⟩ := nonempty isSeal t n (by omega) hn hb kp r0 r1 hp a ⟨acc.lt, acc.mod⟩
    have st : Stack s t := ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨u, _, Exec.seq (Exec.block test) (Exec.iteF (by simpa [hz] using flag) x),
      post.mem, post.acc, st.trans post.stack⟩

end rind.x86_64.chacha20poly1305asm.Partial

/-- info: 'rind.x86_64.chacha20poly1305asm.Partial.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Partial.correct
