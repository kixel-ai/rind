module
public import Rind.X86_64.VpaesMode
@[expose] public section

/-!
# SP 800-38A CBC in place

RCX is decremented by a block before entering the loop. The carry from
the subtraction at the end of a pass selects the last IV store. For
decryption XMM7 saves the ciphertext before the in-place overwrite.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

def Mode.chain (b : Mode) (dec : Bool) : Nat → Quad32
  | 0 => b.iv
  | i+1 => if dec then b.input i else aesEncrypt b.alg b.key (b.input i ^^^ b.chain dec i)

def Mode.cbc (b : Mode) (dec : Bool) (i : Nat) :=
  if dec then aesDecrypt b.alg b.key (b.input i) ^^^ b.chain dec i else b.chain dec (i+1)

def Mode.remaining (b : Mode) (i : Nat) := BitVec.ofNat 64 (16 * (b.n-i))

private structure Cbc (b : Mode) (dec : Bool) (i : Nat) (s : State) : Prop where
  walk : Walk b dec (b.cbc dec) i s
  hot : Warm s
  iv : s.vg.xmm .xmm6 = b.chain dec i
  len : s.vg.gpr .rcx = b.remaining i - 16

variable {b : Mode} {dec : Bool} {s : State} {i : Nat}

private def More (b : Mode) (dec : Bool) (i : Nat) (t : State) :=
  Cbc b dec (i+1) t ∧ isa.eval (.vg .ae) t = some (decide (i+1 < b.n))

local macro "warmRegs " h:ident : term =>
  `(⟨⟨($h).mask, ($h).inv, ($h).inva, ($h).sbhi, ($h).sblo⟩, ($h).hi, ($h).lo⟩)

local macro "sameWalk " h:ident : term =>
  `(⟨($h).valid, ⟨($h).live.valid, ($h).live.keep, ⟨($h).live.stack.sp, ($h).live.stack.wr⟩,
    ($h).live.frame, ($h).live.ptr⟩, ($h).blocks, ($h).src, ($h).dst, ($h).iv⟩)

private theorem store_cbc (h : Walk b dec (b.cbc dec) i s) (hi : i < b.n) (hot : Warm s)
    (hc : s.vg.gpr .rcx = b.remaining i - 16)
    (hv : s.vg.xmm .xmm0 = b.cbc dec i) (h6 : s.vg.xmm .xmm6 = b.chain dec (i+1)) :
    WP isa (.block [.vg (.movdquStore (indexed .rsi .rdi 0) .xmm0),
      .lea .rdi (m .rdi 16), .vg (.alu .sub .rcx (.imm 16))]) s (More b dec i) := by
  have hlen : s.vg.gpr .rcx = b.remaining (i+1) := by
    rw [hc, Mode.remaining, Mode.remaining, show b.n-i = b.n-(i+1)+1 by omega,
      Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  refine WP.block_cons_iff.mpr ⟨_, store_u (h.write hi) h.dest hv, ?_⟩
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_nil ⟨⟨⟨h.valid, ⟨h.live.valid, h.live.keep, ⟨h.live.stack.sp, h.live.stack.wr⟩,
    h.put hi h.live.frame, h.live.ptr⟩, h.blocks.put h.valid hi, ?_, h.dst, h.iv⟩,
    warmRegs hot, h6, ?_⟩, ?_⟩
  · change s.vg.gpr .rdi + 16 = _
    rw [h.src, b.next]
  · exact congrArg (fun r => r - 16) hlen
  · change (some (decide ((s.vg.gpr .rcx).toNat < 16))).map (!·) = _
    have := h.valid.bound
    rw [hlen, Mode.remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp; omega

private theorem cbc_step (h : Cbc b dec i s) (hi : i < b.n) :
    WP isa (if dec then cbcDec else cbcEnc) s (More b dec i) := by
  obtain ⟨w, hot, iv, len⟩ := h
  cases dec
  · change WP isa cbcEnc _ _
    unfold cbcEnc
    apply WP.seq
    refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, load_u (w.source hi), ?_⟩⟩
    refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (WP.seq ?_)⟩
    refine WP.mono (single_call (c := b.toCipher) (dec := false)
      ⟨w.live.valid, w.live.keep, ⟨w.live.stack.sp, w.live.stack.wr⟩, w.live.frame, w.live.ptr⟩
      (warmRegs hot)) ?_
    rintro t ⟨r, ht, v, _⟩
    have he : t.vg.xmm .xmm0 = b.chain false (i+1) := by
      change t.vg.xmm .xmm0 = aesEncrypt b.alg b.key (b.input i ^^^ b.chain false i)
      rw [← iv]; exact v
    refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
    have wt : Walk b false (b.cbc false) i t :=
      ⟨w.valid, r.toLive, w.blocks.scratch w.valid r.scratch, r.src.trans w.src,
        r.dst.trans w.dst, r.iv.trans w.iv⟩
    exact store_cbc (b := b) (dec := false) (i := i) (sameWalk wt) hi (warmRegs ht)
      (r.len.trans len) he he
  · change WP isa cbcDec _ _
    unfold cbcDec
    apply WP.seq
    refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, load_u (w.source hi), ?_⟩⟩
    refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (WP.seq ?_)⟩
    refine WP.mono (single_call (c := b.toCipher) (dec := true)
      ⟨w.live.valid, w.live.keep, ⟨w.live.stack.sp, w.live.stack.wr⟩, w.live.frame, w.live.ptr⟩
      (warmRegs hot)) ?_
    rintro t ⟨r, ht, v, m6, m7, _⟩
    have he : t.vg.xmm .xmm0 ^^^ t.vg.xmm .xmm6 = b.cbc true i :=
      congrArg₂ (· ^^^ ·) v (m6.trans iv)
    have wt : Walk b true (b.cbc true) i t :=
      ⟨w.valid, r.toLive, w.blocks.scratch w.valid r.scratch, r.src.trans w.src,
        r.dst.trans w.dst, r.iv.trans w.iv⟩
    iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
    exact store_cbc (b := b) (dec := true) (i := i) (sameWalk wt) hi (warmRegs ht)
      (r.len.trans len) he m7

private theorem cbc_loop (h : Cbc b dec 0 s) (hn : 0 < b.n) :
    WP isa (.loop (if dec then cbcDec else cbcEnc) (.vg .ae)) s (Cbc b dec b.n) := by
  refine WP.loop (fun k t => ∃ i, i < b.n ∧ k = b.n-i ∧ Cbc b dec i t) ?_ _ _ ⟨0, hn, rfl, h⟩
  rintro _ t ⟨j, hj, rfl, ht⟩
  refine WP.mono (cbc_step ht hj) ?_
  rintro u ⟨hu, hz⟩
  by_cases he : j+1 < b.n
  · exact .inr ⟨by simpa [he] using hz, b.n-(j+1), by omega, j+1, he, rfl, hu⟩
  · exact .inl ⟨by simpa [he] using hz, (show j+1 = b.n by omega) ▸ hu⟩

structure Mode.CbcCall (b : Mode) (dec : Bool) : Prop extends mode : b.Valid dec where
  len : b.start.vg.gpr .rdx = BitVec.ofNat 64 (16*b.n)
  dir : (b.start.vg.gpr .r9).setWidth 32 = if dec then 0 else 1
  writeIV : InRegions b.stack.wr b.ivPtr 16
  apartIV : ∀ j < b.n, Region.Disjoint ⟨b.buf j, 16⟩ ⟨b.ivPtr, 16⟩

def Mode.CbcOutput (b : Mode) (dec : Bool) (s : State) :=
  b.Output (b.cbc dec) s ∧ s.vg.mem.readW b.ivPtr 128 = b.chain dec b.n

private theorem cbc_end (v : b.CbcCall dec) (h : Cbc b dec b.n s) :
    WP isa (.block [.vg (.movdquStore (m .r8 0) .xmm6)]) s (b.CbcOutput dec) := by
  obtain ⟨r, hr, hc⟩ := v.writeIV
  have out := h.walk.finish
  refine WP.block_cons_iff.mpr ⟨_, store_u (b := b.ivPtr) ?_ ?_ h.iv, WP.block_nil ?_⟩
  · rw [h.walk.live.stack.wr]
    exact ⟨_, List.mem_cons_of_mem _ hr, hc⟩
  · change s.vg.gpr .r8 + 0#64 = _
    rw [h.walk.iv, BitVec.add_zero]
  refine ⟨⟨out.keep, ⟨out.stack.sp, out.stack.wr⟩,
    out.frame.writeW (List.mem_cons_of_mem _ hr) _ hc, ?_⟩,
    VG.Mem.readW_writeW_self _ _ 16 _ (by decide)⟩
  intro j hj
  exact (VG.Mem.readW_writeW_sep ((v.apartIV _ hj).sep (Region.contains_self _ 16)
    (Region.contains_self _ 16)) (by decide)).trans (out.result j hj)

private theorem choose_cbc (h : Cbc b dec 0 s) (hn : 0 < b.n)
    (hd : (s.vg.gpr .r9).setWidth 32 = if dec then 0 else 1) :
    WP isa (.seq (.block [.vg (.alu32 .cmp .r9 (.imm 0))])
      (.ite (.vg .e) (.loop cbcDec (.vg .ae))
        (.seq (.block [.jmpAlign 16]) (.loop cbcEnc (.vg .ae))))) s (Cbc b dec b.n) := by
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (WP.ite dec ?_ ?_ ?_)⟩
  · change some ((s.vg.gpr .r9).setWidth 32 - 0 == 0) = _
    rw [hd]; cases dec <;> rfl
  · rintro rfl
    obtain ⟨w, hot, v, len⟩ := h
    refine cbc_loop (dec := true) ?_ hn
    exact ⟨sameWalk w, warmRegs hot, v, len⟩
  · rintro rfl
    obtain ⟨w, hot, v, len⟩ := h
    apply WP.seq
    refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (cbc_loop (dec := false) ?_ hn)⟩
    exact ⟨sameWalk w, warmRegs hot, v, len⟩

/-- The byte count and mode are the wrapper's, including a zero-length slice.
Both directions return the final ciphertext block in the IV buffer. -/
theorem cbc_spec (h : b.CbcCall dec) :
    WP isa cbcEncrypt b.start (b.CbcOutput dec) := by
  have hb := h.bound
  unfold cbcEncrypt
  apply WP.seq
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_nil (WP.ite (decide (b.n = 0)) ?_ ?_ ?_)
  · change some (decide ((b.start.vg.gpr .rdx).toNat < 16)) = _
    rw [h.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp
  · intro hz
    have hn := of_decide_eq_true hz
    refine WP.block_nil ⟨⟨rfl, ⟨h.stack.sp, h.stack.wr⟩, Frame.refl _ _, fun j hj => by omega⟩, ?_⟩
    have he := h.ivRead
    unfold VG.X86_64.State.load128 at he
    split at he
    · rw [hn, Mode.chain]; exact Option.some.inj he
    · contradiction
  intro hz
  have hn : 0 < b.n := by simp at hz; omega
  unfold cbcNonempty
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, load_u (v := b.iv) ?_, WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (WP.seq ?_)⟩⟩
  · change b.start.vg.load128 (b.start.vg.gpr .r8 + 0#64) = _
    rw [BitVec.add_zero]; exact h.ivRead
  refine WP.mono (heat (c := b.toCipher) (dec := dec)
    ⟨h.mode.toValid, rfl, ⟨h.stack.sp, h.stack.wr⟩, Frame.refl _ _, h.keyPtr⟩) ?_
  rintro t ⟨r, hot, _, _, v, dir⟩
  refine bind_seq (choose_cbc (b := b) (dec := dec) ?_ hn
    ((congrArg (BitVec.setWidth 32) dir).trans h.dir)) fun _ => cbc_end h
  refine ⟨⟨h.mode, r.toLive, (h.mode.initial _).scratch h.mode r.scratch, r.src.trans b.buf_zero.symm,
    r.dst.trans ?_, r.iv⟩, hot, v, r.len.trans ?_⟩
  · change b.start.vg.gpr .rsi - b.start.vg.gpr .rdi = _
    simp [h.inplace]
  · exact congrArg (fun r => r - 16) h.len

end Rind.X86_64.Vpaes
