module
public import Rind.X86_64.VpaesMode
public import Rind.X86_64.AesModesSpec
import Std.Tactic.BVDecide
@[expose] public section

/-!
# CTR32 over the single and paired vpaes cores

The first block of an odd input uses the single-block core. The pair
loop keeps two successive counters in XMM14 and XMM15 and adds two
to each high dword, with the big-endian conversion outside the addition.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes bswap32
open rind.vale

open rind.x86_64 (aesCtr32Block bswap32)

def Mode.ctr (b : Mode) (i : Nat) :=
  b.input i ^^^ aesEncrypt b.alg b.key (aesCtr32Block b.iv i)

private def counter (iv : Quad32) (i : Nat) :=
  (bswap32 (iv.extractLsb' 96 32) + BitVec.ofNat 32 i) ++ iv.extractLsb' 0 96

private theorem shuffle (v : Quad32) :
    XBinOp.eval .pshufb v (row 49) = bswap32 (v.extractLsb' 96 32) ++ v.extractLsb' 0 96 := by
  have h : row 49 = 0x0c0d0e0f0b0a09080706050403020100#128 := by decide +kernel
  rw [h]
  change VG.X86_64.ofBytes (fun i => VG.X86_64.byte v (if i < 12 then i else 27-i)) = _
  unfold VG.X86_64.ofBytes VG.X86_64.byte bswap32
  simp only [Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceMul]
  bv_decide

private theorem shuffle_counter (v : Quad32) (i : Nat) :
    XBinOp.eval .pshufb (counter v i) (row 49) = aesCtr32Block v i := by
  rw [shuffle, counter, aesCtr32Block]
  generalize bswap32 _ + _ = x
  bv_decide

private theorem inc_counter (v : Quad32) (i d : Nat) (w : Quad32)
    (hw : w = BitVec.ofNat 32 d ++ 0#96) :
    XBinOp.eval .paddd (counter v i) w = counter v (i+d) := by
  rw [hw, counter, counter, BitVec.ofNat_add]
  generalize bswap32 _ = x
  generalize BitVec.ofNat 32 i = y
  generalize BitVec.ofNat 32 d = z
  simp only [XBinOp.eval, dword, ofDwords]
  bv_decide

private theorem plus_one (v : Quad32) (i : Nat) :
    XBinOp.eval .paddd (counter v i) (row 50) = counter v (i+1) :=
  inc_counter v i 1 _ (by decide +kernel)

private theorem plus_two (v : Quad32) (i : Nat) :
    XBinOp.eval .paddd (counter v i) (row 51) = counter v (i+2) :=
  inc_counter v i 2 _ (by decide +kernel)

variable {b : Mode} {s : State} {i : Nat}

private structure Pair (b : Mode) (i : Nat) (s : State) : Prop where
  walk : Walk b false b.ctr i s
  count : s.vg.gpr .rcx = BitVec.ofNat 64 (b.n-i)
  mask : s.vg.xmm .xmm9 = row 2
  inv : s.vg.xmm .xmm10 = row 0
  lo : s.vg.xmm .xmm14 = counter b.iv i
  hi : s.vg.xmm .xmm15 = counter b.iv (i+1)

private theorem pair_call (h : Pair b i s) :
    WP isa (.seq (.block [.xload .movdqa .xmm1 (.sym ⟨constsName, 784⟩),
      x .movdqa .xmm0 .xmm14, x .movdqa .xmm6 .xmm15, x .pshufb .xmm0 .xmm1, x .pshufb .xmm6 .xmm1])
      (call "vpaes_encrypt_core_2x" encryptCore2x)) s fun t =>
      Pair b i t ∧ t.vg.xmm .xmm0 = aesEncrypt b.alg b.key (aesCtr32Block b.iv i) ∧
      t.vg.xmm .xmm6 = aesEncrypt b.alg b.key (aesCtr32Block b.iv (i+1)) := by
  have w := h.walk
  have p := w.live
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, load_static p.tables.constants (i := 49) (by decide) rfl, ?_⟩
  apply WP.of_runBlock
  simp only [x, run_vector, run_nil, XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false, move_eq,
    h.lo, h.hi, shuffle_counter]
  simp only [VG.X86_64.State.setXmm]
  refine ⟨_, rfl, ?_⟩
  suffices ∀ t, Live b.toCipher false t → t.vg.gpr = s.vg.gpr → t.vg.mem = s.vg.mem →
      t.vg.xmm .xmm9 = row 2 → t.vg.xmm .xmm10 = row 0 →
      t.vg.xmm .xmm14 = counter b.iv i → t.vg.xmm .xmm15 = counter b.iv (i+1) →
      t.vg.xmm .xmm0 = aesCtr32Block b.iv i → t.vg.xmm .xmm6 = aesCtr32Block b.iv (i+1) →
      WP isa (call "vpaes_encrypt_core_2x" encryptCore2x) t fun u =>
        Pair b i u ∧ u.vg.xmm .xmm0 = aesEncrypt b.alg b.key (aesCtr32Block b.iv i) ∧
        u.vg.xmm .xmm6 = aesEncrypt b.alg b.key (aesCtr32Block b.iv (i+1)) by
    apply this
    · exact ⟨p.valid, p.keep, ⟨p.stack.sp, p.stack.wr⟩, p.frame, p.ptr⟩
    · rfl
    · rfl
    · exact h.mask
    · exact h.inv
    · exact h.lo
    · exact h.hi
    · rfl
    · rfl
  intro t ht g m m9 m10 m14 m15 m0 m6
  refine invoke ht.ready (encrypt_core_2x_spec (b.toCipher.core t) ⟨ht.schedule, m9, m10⟩) ?_
  rintro u ⟨e, x0, x6⟩
  obtain ⟨a, hr, r⟩ := return_core ht e
  have x := congrArg (fun z => z.vg.xmm) e
  have wt : Walk b false b.ctr i t :=
    ⟨w.valid, ht, m ▸ w.blocks, (congrFun g _).trans w.src,
      (congrFun g _).trans w.dst, (congrFun g _).trans w.iv⟩
  refine ⟨a, hr, ⟨wt.after r, r.len.trans ((congrFun g _).trans h.count),
    (congrFun x .xmm9).trans m9, (congrFun x .xmm10).trans m10,
    (congrFun x .xmm14).trans m14, (congrFun x .xmm15).trans m15⟩,
    x0.trans (congrArg (aesEncrypt b.alg b.key) m0), x6.trans (congrArg (aesEncrypt b.alg b.key) m6)⟩

private def Paired (b : Mode) (i : Nat) (t : State) :=
  Pair b (i+2) t ∧ isa.eval (.vg .ne) t = some (decide (i+2 < b.n))

private theorem store_pair (w : Walk b false b.ctr i s) (hi : i+2 ≤ b.n)
    (hc : s.vg.gpr .rcx = BitVec.ofNat 64 (b.n-i))
    (m9 : s.vg.xmm .xmm9 = row 2) (m10 : s.vg.xmm .xmm10 = row 0)
    (lo : s.vg.xmm .xmm14 = counter b.iv (i+2)) (high : s.vg.xmm .xmm15 = counter b.iv (i+3))
    (x0 : s.vg.xmm .xmm0 = b.ctr i) (x6 : s.vg.xmm .xmm6 = b.ctr (i+1)) :
    WP isa (.block [.vg (.movdquStore (indexed .rsi .rdi 0) .xmm0),
      .vg (.movdquStore (indexed .rsi .rdi 16) .xmm6), .vg (.alu .sub .rcx (.imm 2)),
      .lea .rdi (m .rdi 32)]) s (Paired b i) := by
  have dest : s.vg.ea (indexed .rsi .rdi 16) = b.buf (i+1) := by
    change s.vg.gpr .rsi + s.vg.gpr .rdi * 1#64 + 16#64 = _
    simp [w.dst, w.src]
    exact b.next i
  have count : s.vg.gpr .rcx - 2 = BitVec.ofNat 64 (b.n-(i+2)) := by
    rw [hc, show b.n-(i+2) = b.n-i-2 by omega]
    exact sub_nat (d := 2) (by omega)
  refine WP.block_cons_iff.mpr ⟨_, store_u (w.write (by omega)) w.dest x0, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, store_u (b := b.buf (i+1)) ?_ dest x6, ?_⟩
  · exact w.write (by omega)
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  have f := w.put (j := i+1) (by omega) (w.put (j := i) (by omega) w.live.frame)
  refine WP.block_nil ⟨⟨⟨w.valid, ⟨w.live.valid, w.live.keep, ⟨w.live.stack.sp, w.live.stack.wr⟩,
    f, w.live.ptr⟩, (w.blocks.put w.valid (by omega)).put w.valid (by omega), ?_, w.dst, w.iv⟩,
    count, m9, m10, lo, high⟩, ?_⟩
  · change s.vg.gpr .rdi + 32#64 = _
    rw [w.src, ← b.next, ← b.next, BitVec.add_assoc]
    rfl
  · change (some (s.vg.gpr .rcx - 2 == 0)).map (!·) = _
    rw [count]
    have := w.valid.bound
    simp only [Option.map_some, Option.some.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', beq_eq_false_iff_ne, Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]
    simp; omega

private theorem pair_step (h : Pair b i s) (hi : i+2 ≤ b.n) :
    WP isa ctrPair s (Paired b i) := by
  unfold ctrPair
  refine bind_seq (pair_call h) ?_
  rintro t ⟨u, x0, x6⟩
  have w := u.walk
  have hr : t.vg.load128 (t.vg.ea (m .rdi 16)) = some (b.input (i+1)) := by
    change t.vg.load128 (t.vg.gpr .rdi + 16) = _
    rw [w.src, b.next]
    exact w.load (by omega) (by omega)
  refine WP.block_cons_iff.mpr ⟨_, load_u (w.source (by omega)), ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load_u (v := b.input (i+1)) ?_, ?_⟩
  · exact hr
  refine WP.block_cons_iff.mpr ⟨_, load_static (i := 51) ?_ (by decide) rfl, ?_⟩
  · exact w.live.tables.constants
  iterate 4 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  simp only [XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false,
    move_eq, xor_eq, x0, x6, u.lo, u.hi, plus_two]
  simp only [VG.X86_64.State.setXmm]
  refine store_pair (b := b) (i := i) ?_ hi u.count u.mask u.inv rfl rfl ?_ ?_
  · exact ⟨w.valid, ⟨w.live.valid, w.live.keep, ⟨w.live.stack.sp, w.live.stack.wr⟩, w.live.frame,
      w.live.ptr⟩, w.blocks, w.src, w.dst, w.iv⟩
  · exact BitVec.xor_comm _ _
  · exact BitVec.xor_comm _ _

private theorem pairs (h : Pair b i s) (hi : i < b.n) (he : (b.n-i) % 2 = 0) :
    WP isa (.loop ctrPair (.vg .ne)) s (b.Output b.ctr) := by
  refine WP.loop (fun k t => ∃ j, j < b.n ∧ (b.n-j) % 2 = 0 ∧ k = b.n-j ∧ Pair b j t)
    ?_ _ _ ⟨i, hi, he, rfl, h⟩
  rintro _ t ⟨j, hj, heven, rfl, ht⟩
  refine WP.mono (pair_step ht (by omega)) ?_
  rintro u ⟨hu, hz⟩
  by_cases more : j+2 < b.n
  · exact .inr ⟨by simpa [more] using hz, b.n-(j+2), by omega, j+2, more, by omega, rfl, hu⟩
  · have endpos : j+2 = b.n := by omega
    rw [endpos] at hu
    exact .inl ⟨by simpa [more] using hz, hu.walk.finish⟩

private structure Solo (b : Mode) (i : Nat) (s : State) : Prop where
  walk : Walk b false b.ctr i s
  count : s.vg.gpr .rcx = BitVec.ofNat 64 (b.n-i)
  mask : s.vg.xmm .xmm9 = row 2
  inv : s.vg.xmm .xmm10 = row 0
  ctr : s.vg.xmm .xmm6 = counter b.iv i
  one : s.vg.xmm .xmm8 = row 50

private theorem to_pairs (h : Solo b i s) (hi : i < b.n) (he : (b.n-i) % 2 = 0) :
    WP isa ctrPairs s (b.Output b.ctr) := by
  have w := h.walk
  unfold ctrPairs
  apply WP.seq
  apply WP.of_runBlock
  simp only [x, run_vector, run_nil, XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false, move_eq,
    h.ctr, h.one, plus_one]
  simp only [VG.X86_64.State.setXmm]
  refine ⟨_, rfl, pairs ?_ hi he⟩
  exact ⟨⟨w.valid, ⟨w.live.valid, w.live.keep, ⟨w.live.stack.sp, w.live.stack.wr⟩,
    w.live.frame, w.live.ptr⟩, w.blocks, w.src, w.dst, w.iv⟩, h.count, h.mask, h.inv, rfl, rfl⟩

private theorem odd (h : Solo b 0 s) (hi : 0 < b.n) (hot : Warm s) (iv : s.vg.xmm .xmm0 = b.iv) :
    WP isa ctrOdd s fun t => Solo b 1 t ∧ isa.eval (.vg .e) t = some (decide (b.n = 1)) := by
  have w := h.walk
  unfold ctrOdd
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, load_u (w.source hi), WP.block_nil (WP.seq ?_)⟩
  refine WP.mono (single_call (c := b.toCipher) (dec := false)
    ⟨w.live.valid, w.live.keep, ⟨w.live.stack.sp, w.live.stack.wr⟩, w.live.frame, w.live.ptr⟩
    ⟨⟨hot.mask, hot.inv, hot.inva, hot.sbhi, hot.sblo⟩, hot.hi, hot.lo⟩) ?_
  rintro t ⟨r, ht, v, m6, m7, m8⟩
  have wt : Walk b false b.ctr 0 t :=
    ⟨w.valid, r.toLive, w.blocks.scratch w.valid r.scratch, r.src.trans w.src,
      r.dst.trans w.dst, r.iv.trans w.iv⟩
  have iv0 : aesCtr32Block b.iv 0 = b.iv := by
    unfold aesCtr32Block bswap32
    bv_decide
  have hv : t.vg.xmm .xmm0 ^^^ t.vg.xmm .xmm7 = b.ctr 0 := by
    have he : t.vg.xmm .xmm0 = aesEncrypt b.alg b.key b.iv := v.trans (congrArg (aesEncrypt b.alg b.key) iv)
    have hx : t.vg.xmm .xmm7 = b.input 0 := m7
    rw [he, hx, Mode.ctr, iv0, BitVec.xor_comm]
  have next : XBinOp.eval .paddd (t.vg.xmm .xmm6) (t.vg.xmm .xmm8) = counter b.iv 1 := by
    rw [m6.trans h.ctr, m8.trans h.one, plus_one]
  have count : t.vg.gpr .rcx - 1 = BitVec.ofNat 64 (b.n-1) := by
    rw [r.len.trans h.count, Nat.sub_zero]
    exact sub_nat (d := 1) hi
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, store_u (b := b.buf 0) ?_ wt.dest hv, ?_⟩
  · exact wt.write hi
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_nil ⟨⟨⟨wt.valid, ⟨r.valid, r.keep, ⟨r.stack.sp, r.stack.wr⟩,
    wt.put hi r.frame, r.ptr⟩, wt.blocks.put wt.valid hi, ?_, wt.dst, wt.iv⟩,
    count, ht.mask, ht.inv, next, m8.trans h.one⟩, ?_⟩
  · change t.vg.gpr .rdi + 16 = _
    rw [wt.src, b.next]
  · change some (t.vg.gpr .rcx - 1 == 0) = _
    rw [count]
    have := w.valid.bound
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]
    simp; omega

private theorem choose_ctr (h : Solo b 0 s) (hi : 0 < b.n) (hot : Warm s) (iv : s.vg.xmm .xmm0 = b.iv)
    (hz : isa.eval (.vg .e) s = some (decide (b.n % 2 = 0))) :
    WP isa (.ite (.vg .e) ctrPairs (.seq ctrOdd (.ite (.vg .e) (.block []) ctrPairs))) s
      (b.Output b.ctr) := by
  refine WP.ite _ hz ?_ ?_
  · intro e
    exact to_pairs h hi (of_decide_eq_true e)
  · intro e
    apply WP.seq
    refine WP.mono (odd h hi hot iv) ?_
    rintro t ⟨ht, z⟩
    refine WP.ite _ z ?_ ?_
    · intro h1
      have w := ht.walk
      rw [← of_decide_eq_true h1] at w
      exact WP.block_nil w.finish
    · intro h1
      simp at h1 e
      exact to_pairs ht (by omega) (by omega)

/-- In-place CTR with Rust's whole-block count, including the zero-length return. -/
theorem ctr_spec (h : b.Valid false) (len : b.start.vg.gpr .rdx = BitVec.ofNat 64 b.n) :
    WP isa ctr32EncryptBlocks b.start (b.Output b.ctr) := by
  have hb := h.bound
  unfold ctr32EncryptBlocks
  apply WP.seq
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_nil (WP.ite (decide (b.n = 0)) ?_ ?_ ?_)
  · change some (b.start.vg.gpr .rdx &&& b.start.vg.gpr .rdx == 0) = _
    rw [len, BitVec.and_self]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]
    rfl
  · intro hz
    have hn := of_decide_eq_true hz
    exact WP.block_nil ⟨rfl, ⟨h.stack.sp, h.stack.wr⟩, Frame.refl _ _, fun j hj => by omega⟩
  intro hz
  have hn : 0 < b.n := by simp at hz; omega
  unfold ctrNonempty
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, load_u (v := b.iv) ?_, ?_⟩
  · change b.start.vg.load128 (b.start.vg.gpr .r8 + 0#64) = _
    rw [BitVec.add_zero]; exact h.ivRead
  refine WP.block_cons_iff.mpr ⟨_, load_static (i := 50) ?_ (by decide) rfl, ?_⟩
  · exact h.tables.constants
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (WP.seq ?_)⟩
  refine WP.mono (heat (c := b.toCipher) (dec := false)
    ⟨h.toValid, rfl, ⟨h.stack.sp, h.stack.wr⟩, Frame.refl _ _, h.keyPtr⟩) ?_
  rintro t ⟨r, hot, v, m8, _⟩
  have wt : Walk b false b.ctr 0 t := by
    refine ⟨h, r.toLive, (h.initial _).scratch h r.scratch, r.src.trans b.buf_zero.symm, r.dst.trans ?_, r.iv⟩
    change b.start.vg.gpr .rsi - b.start.vg.gpr .rdi = _
    simp [h.inplace]
  have count : t.vg.gpr .rcx = BitVec.ofNat 64 b.n := r.len.trans len
  have init : XBinOp.eval .pshufb (t.vg.xmm .xmm0) (row 49) = counter b.iv 0 := by
    rw [show t.vg.xmm .xmm0 = b.iv from v, shuffle, counter]
    simp
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load_static (i := 49) ?_ (by decide) rfl, ?_⟩
  · exact r.toLive.tables.constants
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (choose_ctr ?_ hn ?_ v ?_)⟩
  · exact ⟨⟨h, ⟨h.toValid, r.keep, ⟨r.stack.sp, r.stack.wr⟩, r.frame, r.ptr⟩,
      wt.blocks, wt.src, wt.dst, wt.iv⟩, count, hot.mask, hot.inv, init, m8⟩
  · exact ⟨⟨hot.mask, hot.inv, hot.inva, hot.sbhi, hot.sblo⟩, hot.hi, hot.lo⟩
  · change some (t.vg.gpr .rcx &&& 1 == 0) = _
    rw [count]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]
    exact congrArg (· = 0) (Nat.and_one_is_mod b.n) |>.to_iff

end Rind.X86_64.Vpaes
