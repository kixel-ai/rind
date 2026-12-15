module
public import Rind.X86_64.VpaesLoops
@[expose] public section

/-!
# First schedule store and selection by key size

AES-192's second load overlaps the first by two words. It supplies the
trailing words for the first expansion, and the high half of XMM6.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

def bits (a : Algorithm) := BitVec.ofNat 32 (32 * nk a)

def firstMask (a : Algorithm) (dec : Bool) :=
  if dec then shiftIndex (nr a % 4) else shiftIndex 3

def Source (s : State) (dest : List Region) (addr : Addr) (v : Quad32) :=
  Read s addr v ∧ ∀ r ∈ dest, Region.Disjoint ⟨addr, 16⟩ r

structure Input (s : State) (dest : List Region) (a : Algorithm) (key : List (BitVec 32)) : Prop where
  first : Source s dest (s.vg.gpr .rdi) (roundKey a key 0)
  extra192 : a = .AES_192 → Source s dest (s.vg.gpr .rdi + 8) (window192 key 0)
  extra256 : a = .AES_256 → Source s dest (s.vg.gpr .rdi + 16) (roundKey .AES_256 key 1)

structure Writer.Start (w : Writer) (a : Algorithm) : Prop extends w.Layout where
  input : Input w.start w.changes a w.key
  size : (w.start.vg.gpr .rsi).setWidth 32 = bits a
  ptr : w.start.vg.gpr .rdx = w.addr a 0
  dir : w.start.vg.gpr .rcx = if w.dec then 1 else 0
  idx : w.start.vg.gpr .r8 = firstMask a w.dec

variable {w : Writer} {a : Algorithm} {s t : State}

theorem syms_saved (h : saved s = saved t) : s.vg.syms = t.vg.syms := congrArg (fun u => u.vg.syms) h
theorem rd_saved (h : saved s = saved t) : s.vg.rd = t.vg.rd := congrArg (fun u => u.vg.rd) h
theorem lo_saved (h : saved s = saved t) : s.lo = t.lo := congrArg (fun u => u.lo) h

private structure Prepared (w : Writer) (a : Algorithm) (s : State) : Prop where
  keep : saved s = saved w.start
  stack : w.stack.At s
  mem : Frame [w.stack.slot] w.start.vg.mem s.vg.mem
  hot : Hot s
  val : s.vg.xmm .xmm0 = encode (roundKey a w.key 0)
  raw : s.vg.xmm .xmm3 = roundKey a w.key 0
  rc : s.vg.xmm .xmm8 = rcon 0
  ptr : s.vg.gpr .rdx = w.addr a 0
  dir : s.vg.gpr .rcx = if w.dec then 1 else 0
  idx : s.vg.gpr .r8 = firstMask a w.dec
  src : s.vg.gpr .rdi = w.start.vg.gpr .rdi
  size : (s.vg.gpr .rsi).setWidth 32 = bits a
  base : s.vg.gpr .r11 = s.vg.syms constsName + 48

private theorem prepare (h : w.Start a) :
    WP isa (.seq (call "vpaes_preheat" preheat) <|
      .seq (.block [.xload .movdqa .xmm8 (.sym ⟨constsName, 368⟩),
        .vg (.movdquLoad .xmm0 (m .rdi 0)), x .movdqa .xmm3 .xmm0,
        .leaSym .r11 ⟨constsName, 48⟩]) (call "vpaes_schedule_transform" scheduleTransform))
      w.start (Prepared w a) := by
  have hd := h.apart _ List.mem_cons_self
  apply WP.seq
  refine WP.mono (preheat_call h.stack (h.tables.push hd)) ?_
  rintro s ⟨keep, sp, mem, reg, hot, _⟩
  have ht := h.tables.frame (t := s) (rd_saved keep) (syms_saved keep) mem (by simpa)
  have hr := h.input.first.1.frame (t := s) (rd_saved keep) mem
    (by simpa using h.input.first.2 _ List.mem_cons_self)
  have hreg := reg .rdi (by decide)
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, load_static ht.constants (i := 23) (by decide) rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load_u (v := roundKey a w.key 0) ?_, ?_⟩
  · change s.vg.load128 (s.vg.gpr .rdi + 0#64) = _
    rw [hreg, BitVec.add_zero]
    exact hr.load
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_nil (WP.mono (transform_call (p := w.stack) ?_ ?_ ?_ 3 (by decide) rfl) ?_)
  · exact ⟨⟨sp.sp, sp.wr⟩, show s.lo.toNat + 8 ≤ _ by rw [lo_saved keep]; exact h.stack.room⟩
  · exact ht.push (by rw [syms_saved keep]; exact hd)
  · exact ⟨hot.mask, hot.inv, hot.inva, hot.sbhi, hot.sblo⟩
  rintro t ⟨kt, st, mt, rt, ht', vt, raw, _, rc⟩
  refine ⟨kt.trans keep, st, mem.trans mt, ht', vt.trans (transform_encode _), raw, rc,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [rt]
  · exact (reg .rdx (by decide)).trans h.ptr
  · exact (reg .rcx (by decide)).trans h.dir
  · exact (reg .r8 (by decide)).trans h.idx
  · exact hreg
  · exact (congrArg (BitVec.setWidth 32) (reg .rsi (by decide))).trans h.size
  · rw [syms_saved kt]; rfl

private structure First (w : Writer) (a : Algorithm) (s : State) : Prop extends Cursor w a 0 s where
  val : s.vg.xmm .xmm0 = encode (roundKey a w.key 0)
  copy : s.vg.xmm .xmm7 = s.vg.xmm .xmm0
  rc : s.vg.xmm .xmm8 = rcon 0
  src : s.vg.gpr .rdi = w.start.vg.gpr .rdi
  size : (s.vg.gpr .rsi).setWidth 32 = bits a
  tab : s.vg.gpr .r11 = s.vg.syms constsName + 48

private theorem store_first (h : w.Start a) (u : Prepared w a s) :
    WP isa (.seq (.block [x .movdqa .xmm7 .xmm0,
      .leaSym .r10 ⟨constsName, 304⟩, .vg (.alu .test .rcx (.reg .rcx))])
      (.ite (.vg .ne) (.block [.movdqaLoad .xmm1 (indexed .r8 .r10 0),
        x .pshufb .xmm3 .xmm1, .vg (.movdquStore (m .rdx 0) .xmm3),
        .vg (.alu .xor .r8 (.imm 0x30))]) (.block [.vg (.movdquStore (m .rdx 0) .xmm0)])))
      s (First w a) := by
  have hw := h.toLayout.write w.stack rfl u.stack (Nat.zero_le (nr a))
  have hm : Written w a 1 (s.vg.mem.writeW (w.addr a 0) (w.value a 0)) :=
    Written.put ⟨u.mem.mono (by simp [Writer.changes]), by simp⟩ (Nat.zero_le _)
  have hn : 0 < nr a := by cases a <;> decide
  have hp : s.vg.gpr .rdx + 0#64 = w.addr a 0 := by rw [BitVec.add_zero, u.ptr]
  apply WP.seq
  iterate 3 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_nil (WP.ite w.dec ?_ ?_ ?_)
  · change (some (s.vg.gpr .rcx &&& s.vg.gpr .rcx == 0)).map (!·) = _
    rw [u.dir]
    cases w.dec <;> rfl
  · intro hd
    have ht := h.tables.frame (t := s) (rd_saved u.keep) (syms_saved u.keep) u.mem
      (by simpa using h.apart _ List.mem_cons_self)
    have idx : s.vg.gpr .r8 = shiftIndex (nr a % 4) := by rw [u.idx, hd]; rfl
    refine WP.block_cons_iff.mpr ⟨_, load (shift_mask _ (nr a % 4) (by omega) ?_ idx rfl), ?_⟩
    · exact ht.constants
    refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
    have he : permute (nr a % 4) (s.vg.xmm .xmm3) = w.value a 0 := by
      simp only [u.raw, Writer.value, Writer.keys, Writer.index, hd, ite_true,
        Nat.sub_zero, decKey, ite_eq_right (Nat.ne_of_gt hn), Nat.sub_self]
    refine WP.block_cons_iff.mpr ⟨_, store_u (b := w.addr a 0) (v := w.value a 0) ?_ hp he, ?_⟩
    · exact hw
    refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩
    refine ⟨⟨h.toLayout, u.keep, ⟨u.stack.sp, u.stack.wr⟩, hm,
      ⟨u.hot.mask, u.hot.inv, u.hot.inva, u.hot.sbhi, u.hot.sblo⟩, u.ptr, u.dir, ?_, rfl⟩,
      u.val, rfl, u.rc, u.src, u.size, u.base⟩
    change s.vg.gpr .r8 ^^^ 48#64 = _
    rw [idx, Writer.mask, hd]
    cases a <;> decide
  · intro hd
    have he : s.vg.xmm .xmm0 = w.value a 0 := by
      simp only [u.val, Writer.value, Writer.keys, Writer.index, hd, Bool.false_eq_true, ite_false,
        encKey, ite_true]
    refine WP.block_cons_iff.mpr ⟨_, store_u (b := w.addr a 0) (v := w.value a 0) ?_ hp he, WP.block_nil ?_⟩
    · exact hw
    refine ⟨⟨h.toLayout, u.keep, ⟨u.stack.sp, u.stack.wr⟩, hm,
      ⟨u.hot.mask, u.hot.inv, u.hot.inva, u.hot.sbhi, u.hot.sblo⟩, u.ptr, u.dir, ?_, rfl⟩,
      u.val, rfl, u.rc, u.src, u.size, u.base⟩
    change s.vg.gpr .r8 = _
    rw [u.idx, Writer.mask, hd]
    rfl

theorem bind_seq {b c d : Prog isa} {P Q : State → Prop}
    (h : WP isa (.seq b c) s P) (k : ∀ t, P t → WP isa d t Q) :
    WP isa (.seq b (.seq c d)) s Q := by
  obtain ⟨_, t, run, ht⟩ := h
  cases run with
  | seq l r => exact WP.seq ⟨_, _, l, WP.seq ⟨_, _, r, k t ht⟩⟩

private theorem extra (u : First w a s) (d : Int) (v : Quad32)
    (hv : Source w.start w.changes (w.start.vg.gpr .rdi + BitVec.ofInt 64 d) v) :
    WP isa (.seq (.block [.align 16, .vg (.movdquLoad .xmm0 (m .rdi d))])
      (call "vpaes_schedule_transform" scheduleTransform)) s fun t =>
      Cursor w a 0 t ∧ t.vg.xmm .xmm0 = encode v ∧
      t.vg.xmm .xmm7 = encode (roundKey a w.key 0) ∧ t.vg.xmm .xmm8 = rcon 0 := by
  have hr := hv.1.frame (t := s) (rd_saved u.keep) u.written.frame hv.2
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load_u (v := v) ?_, WP.block_nil ?_⟩
  · change s.vg.load128 (s.vg.gpr .rdi + BitVec.ofInt 64 d) = _
    rw [u.src]
    exact hr.load
  refine WP.mono (transform_call (p := w.stack) ?_ ?_ ?_ 3 (by decide) u.tab) ?_
  · exact ⟨⟨u.stack.sp, u.stack.wr⟩, u.ready.room⟩
  · exact u.constants
  · exact ⟨u.hot.mask, u.hot.inv, u.hot.inva, u.hot.sbhi, u.hot.sblo⟩
  rintro t ⟨kt, st, mt, rt, ht, vt, _, k, rc⟩
  refine ⟨⟨u.layout, kt.trans u.keep, st, u.written.scratch u.layout (by omega) mt, ht,
    ?_, ?_, ?_, ?_⟩, vt.trans (transform_encode _), k.trans (u.copy.trans u.val), rc.trans u.rc⟩
  all_goals rw [rt]
  · exact u.ptr
  · exact u.dir
  · exact u.idx
  · rw [syms_saved kt]; exact u.base

private theorem init192 (key : List (BitVec 32)) :
    qword (encode (window192 key 0)) 1 ++ 0#64 = encode (tail192 key 0) := by
  have z : encodeWord 0 = 0 := by decide +kernel
  simp only [window192, tail192, encode_four, z]
  unfold qword mkfour
  bv_decide

private theorem select (h : w.Start a) (u : First w a s) :
    WP isa (.seq (.block [.vg (.alu32 .cmp .rsi (.imm 192))])
      (.seq (.ite .a key256 (.ite (.vg .e) key192 key128)) (.block [.align 16]))) s (Last w a) := by
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (WP.seq ?_)⟩
  suffices ∀ t, First w a t → isa.eval .a t = some (decide (a = .AES_256)) →
      isa.eval (.vg .e) t = some (decide (a = .AES_192)) →
      WP isa (.ite .a key256 (.ite (.vg .e) key192 key128)) t (Last w a) by
    refine WP.mono (this _ ?_ ?_ ?_) ?_
    · exact ⟨⟨u.layout, u.keep, ⟨u.stack.sp, u.stack.wr⟩, u.written,
        ⟨u.hot.mask, u.hot.inv, u.hot.inva, u.hot.sbhi, u.hot.sblo⟩, u.ptr, u.dir, u.idx, u.base⟩,
        u.val, u.copy, u.rc, u.src, u.size, u.tab⟩
    · change some (!(decide (((s.vg.gpr .rsi).setWidth 32).toNat < 192)) &&
        !((s.vg.gpr .rsi).setWidth 32 - 192 == 0)) = _
      rw [u.size]; cases a <;> rfl
    · change some ((s.vg.gpr .rsi).setWidth 32 - 192 == 0) = _
      rw [u.size]; cases a <;> rfl
    · intro t ht
      exact WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ht⟩
  intro t ht ha he
  cases a with
  | AES_128 =>
    refine WP.ite false ha (by simp) fun _ => WP.ite false he (by simp) fun _ => ?_
    exact key128_spec ht.toCursor ht.val ht.copy ht.rc
  | AES_192 =>
    refine WP.ite false ha (by simp) fun _ => WP.ite true he (fun _ => ?_) (by simp)
    unfold key192 rounds
    apply WP.seq
    unfold key192Init
    refine bind_seq (extra ht 8 _ (h.input.extra192 rfl)) ?_
    rintro b ⟨hb, v, k, rc⟩
    iterate 4 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
    refine WP.block_nil (passes192 (w := w) ?_ rfl v ?_ k rc)
    · exact ⟨hb.layout, hb.keep, ⟨hb.stack.sp, hb.stack.wr⟩, hb.written,
        ⟨hb.hot.mask, hb.hot.inv, hb.hot.inva, hb.hot.sbhi, hb.hot.sblo⟩, hb.ptr, hb.dir, hb.idx, hb.base⟩
    · change qword (b.vg.xmm .xmm0) 1 ++ qword (b.vg.xmm .xmm4 ^^^ b.vg.xmm .xmm4) 1 = encode (tail192 w.key 0)
      rw [v, BitVec.xor_self]
      exact init192 _
  | AES_256 =>
    refine WP.ite true ha (fun _ => ?_) (by simp)
    unfold key256 rounds
    apply WP.seq
    unfold key256Init
    refine bind_seq (extra ht 16 _ (h.input.extra256 rfl)) ?_
    rintro b ⟨hb, v, k, rc⟩
    refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (passes256 (w := w) ?_ rfl v k rc)⟩
    exact ⟨hb.layout, hb.keep, ⟨hb.stack.sp, hb.stack.wr⟩, hb.written,
      ⟨hb.hot.mask, hb.hot.inv, hb.hot.inva, hb.hot.sbhi, hb.hot.sblo⟩, hb.ptr, hb.dir, hb.idx, hb.base⟩

/-- Execute the initial store, the key-size dispatch, and all passes. -/
theorem expand_schedule (h : w.Start a) :
    WP isa (.seq scheduleStart (.seq (.ite .a key256 (.ite (.vg .e) key192 key128)) (.block [.align 16])))
      w.start (Last w a) := by
  unfold scheduleStart
  obtain ⟨_, t, run, ht⟩ := prepare h
  obtain ⟨_, u, put, hu⟩ := store_first h ht
  obtain ⟨_, v, sel, hv⟩ := select h hu
  cases run with | seq r1 r2 =>
    cases r2 with | seq r3 r4 =>
      cases put with | seq r5 r6 =>
        cases sel with | seq r7 r8 =>
          exact ⟨_, _, .seq (.seq r1 (.seq r3 (.seq r4 (.seq r5 (.seq r6 r7))))) r8, hv⟩

end Rind.X86_64.Vpaes
