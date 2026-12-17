module
public import Rind.X86_64.GhashSsse3Loop
import VerifiedGarbage.Proof.Gcm.X86_64.Rev
import Std.Tactic.BVDecide
@[expose] public section

/-!
# SSSE3 GHASH for nonempty inputs

The counter is the number of remaining input bytes. The inner loops
rewind the table after each product. Only the final store writes memory.
-/

namespace rind.x86_64.ssse3
open VG Rind.X86_64
open Rind.X86_64.GhashSsse3 hiding block
open Rind.X86_64.Ssse3 (run_vector run_nil xmm_set ReadRow)
open VG.X86_64 (XOp XBinOp XShiftOp arithFlags subOverflow)
open rind.vale

private theorem reverse_eq (v : Quad32) : XBinOp.eval .pshufb v rev = reverseBytesQuad32 v := by
  rw [show rev = VG.Proof.Gcm.X86_64.revMask by decide, VG.Proof.Gcm.X86_64.pshufb_rev]
  apply eq_of_byte_eq
  intro i hi
  have e := VG.Proof.Gcm.X86_64.byte_ofBytes (fun j => VG.X86_64.byte v (15 - j)) hi
  change VG.X86_64.byte _ i = _
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change (byte v (15 - i)).getLsbD j = _
  rw [getLsbD_byte _ _ hj, getLsbD_byte _ _ hj, getLsbD_reverseBytesQuad32 _ (by omega)]
  congr 1
  omega

private theorem mask_low (v : Quad32) : v &&& mask = nibbles v 0 := by
  apply eq_of_byte_eq
  intro i hi
  rw [nibbles, byte_ofBytes _ hi]
  have hm : byte mask i = 15 := by interval_cases i <;> decide
  simp [byte, BitVec.extractLsb'_and, show mask.extractLsb' (8 * i) 8 = 15 from hm]

private theorem mask_high (v : Quad32) :
    XShiftOp.eval .psrld (~~~mask &&& v) 4 = nibbles v 4 := by
  have he : XShiftOp.eval .psrld (~~~mask &&& v) 4 = (v >>> 4) &&& mask := by
    rw [show mask = 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#128 by decide]
    simp [XShiftOp.eval, VG.X86_64.dword, VG.X86_64.ofDwords]
    bv_decide
  rw [he, mask_low]
  apply eq_of_byte_eq
  intro i hi
  rw [nibbles, byte_ofBytes _ hi, nibbles, byte_ofBytes _ hi]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.zero_add,
    getLsbD_byte _ _ hj]
  by_cases h : j < 4
  · rw [getLsbD_byte _ _ (by omega), show 4 + (8 * i + j) = 8 * i + (4 + j) by omega]
  · have hz : (15#8).getLsbD j = false := by interval_cases j <;> decide
    simp [hz]

/-- The current input pointer and remaining byte count. -/
def Cursor.inc (c : Cursor) := { c with data := c.data + 16, len := c.len - 16 }

private structure Ready (c : Cursor) (y : Quad32) (s : State) : Prop where
  keep : frame s = frame c.start
  src : s.vg.gpr .rdx = c.data
  len : s.vg.gpr .rcx = c.len
  ptr : s.vg.gpr .rsi = c.start.vg.gpr .rsi
  reverse : s.vg.xmm .xmm10 = rev
  lowMask : s.vg.xmm .xmm11 = mask
  xi : s.vg.xmm .xmm0 = y
  clear : s.vg.xmm .xmm3 = 0

private theorem read_input {s : State} {r : VG.X86_64.Reg} {d : VG.X86_64.XReg} {v : Quad32}
    (h : s.vg.load128 (s.vg.gpr r) = some v) :
    isa.exec (.vg (.movdquLoad d (m r 0))) s = some { s with vg := s.vg.setXmm d v } := by
  simp only [isa, Rind.X86_64.exec, VG.X86_64.exec, VG.X86_64.State.ea, m,
    show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, h, Option.map_some]

private theorem rewind (a : Addr) : a + BitVec.ofNat 64 (16 * 16) + BitVec.ofInt 64 (-256) = a := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (16 * 16) + BitVec.ofInt 64 (-256) = 0#64 by decide,
    BitVec.add_zero]

private theorem block_spec {s : State} {c : Cursor} {y h b : Quad32}
    (hs : Ready c y s) (ht : c.Readable) (hr : TableRows h c.table)
    (hb : c.start.vg.load128 c.data = some (reverseBytesQuad32 b)) :
    WP isa GhashSsse3.block s fun t =>
      Ready c.inc (VG.Spec.Gcm.mul (y ^^^ b) h) t ∧ t.vg.zf = some (c.inc.len == 0) := by
  have hrb : s.vg.load128 (s.vg.gpr .rdx) = some (reverseBytesQuad32 b) := by
    rw [hs.src, load_frame hs.keep, hb]
  unfold GhashSsse3.block x
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, read_input hrb, ?_⟩
  apply WP.of_runBlock
  simp only [run_vector, run_nil, XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false,
    show ∀ a b, XBinOp.eval .movdqa a b = b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pxor a b = a ^^^ b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pand a b = a &&& b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pandn a b = ~~~a &&& b from fun _ _ => rfl,
    hs.xi, hs.reverse, hs.lowMask, reverse_eq, reverseBytesQuad32_involutive,
    mask_high, mask_low, BitVec.xor_self]
  refine ⟨_, rfl, WP.seq ?_⟩
  refine WP.mono (group_spec (v := y ^^^ b) (i := 0) ht ?_ 5 (by decide) (by decide) (by decide)) ?_
  · refine ⟨Eq.trans ?_ hs.keep, hs.src, hs.len, ?_, hs.reverse, hs.lowMask, rfl, rfl, ?_, ?_⟩
    · simp only [frame, VG.X86_64.State.setXmm]
      congr 2
      funext r
      cases r <;> rfl
    · change s.vg.gpr .rsi = _
      simp [Cursor.ptr, hs.ptr]
    · change s.vg.xmm .xmm3 <<< (8 * 0) = _
      simp [hs.clear]
    · change folded 0 (s.vg.xmm .xmm3) = _
      rw [hs.clear, folded_zero]; rfl
  intro t ht5
  apply WP.seq
  refine WP.mono (group_spec ht ht5 5 (by decide) (by decide) (by decide)) ?_
  intro u ht10
  apply WP.seq
  refine WP.mono (group_spec ht ht10 6 (by decide) (by decide) (by decide)) ?_
  intro w hw
  have clear : w.vg.xmm .xmm3 = 0 := by simpa using hw.bound
  have prod : w.vg.xmm .xmm2 = VG.Spec.Gcm.mul (y ^^^ b) h := by
    apply toPoly_inj
    rw [vg.toPoly_mul, ← product_spec _ _ _ hr, ← show folded _ _ = rows _ 16 from hw.val, clear, folded_zero]
  iterate 4 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_nil ⟨⟨Eq.trans ?_ hw.keep, ?_, ?_, ?_, hw.reverse, hw.mask, prod, clear⟩, ?_⟩
  · simp only [frame, VG.X86_64.State.setReg, VG.X86_64.State.setXmm, XOp.exec,
      arithFlags, VG.X86_64.State.setFlags]
    congr 2 <;> funext r <;> cases r <;> rfl
  · change w.vg.gpr .rdx + 16 = c.data + 16
    rw [hw.src]
  · change w.vg.gpr .rcx - 16 = c.len - 16
    rw [hw.len]
  · change w.vg.gpr .rsi + BitVec.ofInt 64 (-256) = c.start.vg.gpr .rsi
    rw [hw.ptr]
    exact rewind _
  · change some (w.vg.gpr .rcx - 16 == 0) = some (c.len - 16 == 0)
    rw [hw.len]

/-- The successive unaligned input loads, in SP 800-38D byte order. -/
def Reads (s : State) (p : Addr) : List Quad32 → Prop
  | [] => True
  | b :: bs => s.vg.load128 p = some (reverseBytesQuad32 b) ∧ Reads s (p + 16) bs

private theorem blocks_spec {s : State} {c : Cursor} {y h : Quad32} {bs : List Quad32}
    (hs : Ready c y s) (ht : c.Readable) (hr : TableRows h c.table)
    (hb : Reads c.start c.data bs) (hn : c.len.toNat = 16 * bs.length) (he : bs ≠ []) :
    WP isa (.loop GhashSsse3.block (.vg .ne)) s fun t =>
      frame t = frame c.start ∧ t.vg.xmm .xmm0 = VG.Spec.Gcm.ghashFrom h y bs ∧ t.vg.xmm .xmm10 = rev := by
  induction bs generalizing s c y with
  | nil => contradiction
  | cons b bs ih =>
    rw [Reads] at hb
    obtain ⟨tr, t, run, hl, hz⟩ := block_spec hs ht hr hb.1
    simp only [List.length_cons] at hn
    have hl' : c.inc.len.toNat = 16 * bs.length := by
      rw [Cursor.inc, BitVec.toNat_sub_of_le (by change 16 ≤ c.len.toNat; omega)]
      simp
      omega
    have cond : isa.eval (.vg .ne) t = some (!(decide (16 * bs.length = 0))) := by
      change t.vg.zf.map (!·) = _
      have hf : c.inc.len = 0 ↔ 16 * bs.length = 0 := by
        rw [← hl', ← BitVec.toNat_inj]
        simp
      have e : (c.inc.len == 0) = decide (16 * bs.length = 0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq, hf]
      rw [hz, e]; rfl
    by_cases empty : bs = []
    · subst bs
      exact ⟨_, _, .loopExit run cond, hl.keep, hl.xi, hl.reverse⟩
    · have hpos := List.length_pos_of_ne_nil empty
      simp only [decide_eq_false (show ¬16 * bs.length = 0 by omega), Bool.not_false] at cond
      obtain ⟨tr', u, run', hu⟩ := ih hl ht hr hb.2 hl' empty
      exact ⟨_, _, .loopNext run cond run', hu⟩

/-- The inputs to the byte-checked SysV entry. The table and static rows
are aligned. The input and output need only be readable and writable. -/
structure Call (s : State) (table : Nat → Quad32) (y : Quad32) (bs : List Quad32) : Prop where
  xi : s.vg.load128 (s.vg.gpr .rdi) = some (reverseBytesQuad32 y)
  write : InRegions s.vg.wr (s.vg.gpr .rdi) 16
  tab : Cursor.Readable ⟨s, table, s.vg.gpr .rdx, s.vg.gpr .rcx⟩
  input : Reads s (s.vg.gpr .rdx) bs
  len : (s.vg.gpr .rcx).toNat = 16 * bs.length
  nonempty : bs ≠ []
  reverse : ReadRow s (s.vg.syms reverseName) rev
  lowMask : ReadRow s (s.vg.syms maskName) mask

/-- The one permitted write is the updated GHASH state in GCM byte order. -/
def store (s : State) (value : Quad32) : State :=
  { s with vg := { s.vg with mem := s.vg.mem.writeW (s.vg.gpr .rdi) (reverseBytesQuad32 value) } }

private theorem load_mask {s : State} {sym : String} {v : Quad32} {d : VG.X86_64.XReg}
    (h : ReadRow s (s.vg.syms sym) v) :
    isa.exec (.xload .movdqa d (.sym ⟨sym, 0⟩)) s =
      some { s with vg := s.vg.setXmm d v } := by
  simp only [isa, Rind.X86_64.exec, Rind.X86_64.Mem.ea, show BitVec.ofInt 64 0 = 0#64 by decide,
    BitVec.add_zero, h.1, ite_true, h.2, Option.map_some]
  rfl

private theorem store_xi {s : State} (hw : InRegions s.vg.wr (s.vg.gpr .rdi) 16) :
    isa.exec (.vg (.movdquStore (m .rdi 0) .xmm0)) s =
      some { s with vg := { s.vg with mem := s.vg.mem.writeW (s.vg.gpr .rdi) (s.vg.xmm .xmm0) } } := by
  simp only [isa, Rind.X86_64.exec, VG.X86_64.exec, VG.X86_64.State.ea, m,
    show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, VG.X86_64.State.store128,
    hw, ite_true, Option.map_some]

private theorem round_len (len : Addr) (n : Nat) (hl : len.toNat = 16 * n) :
    len &&& (-16 : BitVec 32).signExtend 64 = len := by
  have e : len = BitVec.ofNat 64 16 * BitVec.ofNat 64 n := by
    rw [← BitVec.ofNat_mul, ← hl]
    simp
  rw [e]
  bv_decide

/-- For any nonempty list, the exact assembly program stores SP 800-38D's
GHASH continued from y, preserving memory elsewhere and the callee-saved registers. -/
theorem ghash_spec {s : State} {table : Nat → Quad32} {y h : Quad32} {bs : List Quad32}
    (hc : Call s table y bs) (hr : TableRows h table) :
    WP isa prog s fun t => ∃ value, frame t = frame (store s value) ∧
      toPoly value = ghashPoly (toPoly h) (toPoly y) (bs.map toPoly) := by
  unfold prog x
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, read_input hc.xi, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load_mask (v := rev) ?_, ?_⟩
  · exact hc.reverse
  refine WP.block_cons_iff.mpr ⟨_, load_mask (v := mask) ?_, ?_⟩
  · exact hc.lowMask
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  apply WP.of_runBlock
  simp only [run_vector, run_nil]
  refine ⟨_, rfl, WP.seq ?_⟩
  refine WP.mono (blocks_spec (y := y) ?_ hc.tab hr hc.input hc.len hc.nonempty) ?_
  · refine ⟨?_, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [frame, VG.X86_64.State.setReg, VG.X86_64.State.setXmm, XOp.exec,
        arithFlags, VG.X86_64.State.setFlags]
      congr 2 <;> funext r <;> cases r <;> rfl
    · exact round_len _ _ hc.len
    · change XBinOp.eval .pshufb (reverseBytesQuad32 y) rev = y
      rw [reverse_eq, reverseBytesQuad32_involutive]
    · exact BitVec.xor_self
  rintro u ⟨hu, hy, hm⟩
  have hw : InRegions u.vg.wr (u.vg.gpr .rdi) 16 := by
    change InRegions (frame u).vg.wr ((frame u).vg.gpr .rdi) 16
    rw [hu]
    exact hc.write
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, store_xi ?_, ?_⟩
  · exact hw
  apply WP.of_runBlock
  simp only [run_vector, run_nil]
  refine ⟨_, rfl, ?_⟩
  refine ⟨_, ?_, vg.toPoly_ghashFrom h bs y⟩
  refine Eq.trans ?_ (congrArg (fun t => store t (VG.Spec.Gcm.ghashFrom h y bs)) hu)
  simp only [frame, store, XOp.exec, ite_true, hy, hm, reverse_eq,
    VG.X86_64.State.setXmm]
  congr 2
  funext r
  cases r <;> rfl

end rind.x86_64.ssse3
