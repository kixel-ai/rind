module
public import Rind.X86_64.Mul4xiPass
public import Rind.X86_64.Mul4xInternalSpec
public import Rind.X86_64.Post4xProof
@[expose] public section

/-! # rind's `bn_mul4x_internal`, proven

`internal_correct`: the routine `RindIsa/X86_64/Mul4xInternal.lean` gives as `prog`, run in rind's extension of VG's
x86_64 model from a state `InPre` holds of, terminates in one `mulx4xi.InPost` relates it to, on the trace `mT` of
its width, pointers, the increments' address, and frame alone: `rp = a · table[p] / 2^(64k) mod n`, as
`bn_mulx4x_internal`'s (`Mulx4xiProof`).

The proof runs `setup` and the first gather (`Mul4xiAsm`), the first pass and the loop of the others on their
invariant (`Mul4xiPass`), the final mask (`Mul4xiMul`), and `bn_post4x_internal`'s body, loop, and tail
(`Post4xProof`), and closes on `Mulx4xiProof`'s arithmetic (`final_mont`). -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.mul4xi

/-! ## Memory past the masks -/

/-- A byte past the frame's words 8 to `k + 43` keeps its value through the masks' writes. -/
theorem masks_keep (M : Mem) (fp : Addr) (k : Nat) (K : Nat → BitVec 128) (n : Nat) (hn : n ≤ 16)
    (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64) (y : Addr) (h8 : 8 * k + 280 ≤ (y - wa fp 8).toNat) :
    mulx4xi.writeMasks M fp k K n y = M y := by
  have e8 := mulx4xi.wa_toNat fp 8 (by omega)
  simp only [BitVec.toNat_sub, e8] at h8
  exact mulx4xi.writeMasks_other _ _ _ _ _ _ fun j hj => by
    rw [BitVec.toNat_sub, mulx4xi.wa_toNat fp _ (by omega)]; omega

/-- A read apart from the frame sees through the masks' writes. -/
theorem masks_read (M : Mem) (fp : Addr) (k : Nat) (K : Nat → BitVec 128) (n : Nat) (hn : n ≤ 16)
    (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64) (p x : Addr) (len off w : Nat) (hA : mulx4xi.Away p len fp k)
    (hx : x.toNat = p.toNat + off) (hw : off + w / 8 ≤ len) :
    (mulx4xi.writeMasks M fp k K n).readW x w = M.readW x w :=
  mulx4xi.readW_bytes fun c hc => by
    obtain ⟨-, b⟩ := mulx4xi.away_keeps p x fp len k off c hfp hA hx (by omega)
    exact masks_keep M fp k K n hn hfp _ b

/-- Two of the frame's words apart. -/
theorem slot_disj {fp : Addr} {k : Nat} (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64) (i j : Nat) (hi : i ≤ k + 42)
    (hj : j ≤ k + 42) (hne : i ≠ j) : 64 / 8 ≤ (wa fp j - wa fp i).toNat ∧ 64 / 8 ≤ (wa fp i - wa fp j).toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub, mulx4xi.wa_toNat fp i (by omega), mulx4xi.wa_toNat fp j (by omega)]
  omega

/-- A byte the routine keeps lies apart from `t` and the slots the first pass stores. -/
theorem keeps_slots (fp y : Addr) (k : Nat) (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64)
    (h1 : 32 ≤ (y - wa fp 1).toNat) (h8 : 8 * k + 280 ≤ (y - wa fp 8).toNat) :
    8 * (k + 1) ≤ (y - wa fp 9).toNat ∧ 64 / 8 ≤ (y - wa fp 9).toNat ∧ 64 / 8 ≤ (y - wa fp 8).toNat ∧
      64 / 8 ≤ (y - wa fp 3).toNat := by
  simp only [BitVec.toNat_sub, mulx4xi.wa_toNat fp 1 (by omega), mulx4xi.wa_toNat fp 3 (by omega),
    mulx4xi.wa_toNat fp 8 (by omega), mulx4xi.wa_toNat fp 9 (by omega)] at h1 h8 ⊢
  omega

/-- `t`'s top word is its carry: below two, as `t < a + n < 2^(64k + 1)`. -/
theorem top_bit (a n t : Nat → BitVec 64) (k : Nat) (hV : val t (k + 1) < val a k + val n k) :
    ∃ c : Bool, t k = (BitVec.ofBool c).setWidth 64 ∧ val t (k + 1) = val t k + 2 ^ (64 * k) * c.toNat := by
  have e : val t (k + 1) = val t k + (t k).toNat * 2 ^ (64 * k) := rfl
  have ha := val_lt a k; have hn := val_lt n k
  have h2 : (t k).toNat * 2 ^ (64 * k) < 2 * 2 ^ (64 * k) := by omega
  have hb := Nat.lt_of_mul_lt_mul_right h2
  rcases (by omega : (t k).toNat = 0 ∨ (t k).toNat = 1) with h | h
  · exact ⟨false, BitVec.eq_of_toNat_eq (by simp [h]), by rw [e, h]; simp⟩
  · exact ⟨true, BitVec.eq_of_toNat_eq (by simp [h]), by rw [e, h]; simp⟩

/-! ## The routine -/

/-- The routine's trace. -/
def mT (k : Nat) (ap np tp rp argp incA fp : Addr) : List Leak :=
  mul4xi.setupTrace argp incA ++ ((mulx4xi.gather0ATrace fp k ++ mulx4xi.gather0BTrace tp fp k) ++
    (mul4xi.body0Trace ap np fp ++ (mul4xi.firstLoopTrace ap np fp k ++ (mul4xi.firstTailTrace ap np fp (k - 3) ++
    (mul4xi.outerTrace ap np tp fp k ++ (mul4xi.finalTrace np fp ++ (postx4x.bodyTrace (wa fp 9) rp 0 ++
    (post4x.loopPart k np (wa fp 9) rp ++ []))))))))

set_option maxHeartbeats 16000000 in
/-- `bn_mul4x_internal` meets its contract. -/
theorem internal_correct : mul4xi.Internal mT := by
  intro s k ap np tp rp argp fp a n b n0 p h
  have hk := h.k29; have hk8 := h.k8; have hk0 := h.k0; have hfp := h.ar.hfp
  obtain ⟨oA1, oA2⟩ := h.ar.oA
  obtain ⟨oN1, oN2⟩ := h.ar.oN
  obtain ⟨e9, htp9⟩ := mul4xi.t9_bounds (k := k) hfp
  -- `setup` and the first gather
  have hKl : ∀ m < 16, mulx4xi.lo (mulx4xi.headK s.vg.mem argp m) = mulx4xi.sm p (2 * m) ∧
      mulx4xi.hi (mulx4xi.headK s.vg.mem argp m) = mulx4xi.sm p (2 * m + 1) := fun m hm => by
    have e : wa argp 1 = argp + 8 := by
      unfold wa; rw [show BitVec.ofNat 64 1 * 8#64 = (8 : BitVec 64) from by decide]
    have hw : (s.vg.mem.readW (wa argp 1) 32).toNat = p := by rw [e]; exact h.pw
    have := mulx4xi.mask_halves (s.vg.mem.readW (wa argp 1) 32) m hm
    rw [hw] at this; exact this
  obtain ⟨s₁, hx1, x0, x1, x5, r10₁, r12₁, r13₁, r9₁, -, mem1, F1⟩ :=
    mul4xi.setup_ok s k ap np tp rp argp fp _ h.ar hk hk8 h.rsp h.r9 h.rdx h.rax rfl h.alI
  obtain ⟨i0, i1⟩ := mulx4xi.read_inc s.vg.mem (s.vg.syms Rind.X86_64.Mulx4xInternal.incName) h.hI
  have ar1 := h.ar.frameX F1
  obtain ⟨s₂, hx2, y0, y1, y2, y3, mem2, F2⟩ := mulx4xi.gather0A_ok s₁ k ap np tp rp argp fp ar1 hk hk8 hk0 h.al r10₁
  rw [x0, x1, x5, i0, i1] at y0 y1 y2 y3 mem2
  have ar2 := ar1.frameX F2
  obtain ⟨s₃, hx3, z_bx, z_12, mem3, F3⟩ := mul4xi.gather0B_ok s₂ k ap np tp rp argp fp ar2 hk hk8 hk0 h.al h.alT
    ((F2.gpr .r10 (by decide)).trans r10₁) ((F2.gpr .r12 (by decide)).trans r12₁)
  have m2 : s₂.vg.mem = mulx4xi.writeMasks s.vg.mem fp k (mulx4xi.headK s.vg.mem argp) 15 := by
    rw [mem2, mem1]; rfl
  have m3 : s₃.vg.mem = mulx4xi.writeMasks s.vg.mem fp k (mulx4xi.headK s.vg.mem argp) 16 := by
    rw [mem3, m2, y3, show k + 41 = k + 11 + 2 * 15 by omega]; rfl
  have hR0 : ∀ m < 16, mulx4xi.rowR s₂.vg.mem tp 0 m = s.vg.mem.readW (wa tp (0 + 2 * m)) 128 := fun m hm => by
    simp only [mulx4xi.rowR]
    rw [m2, masks_read _ _ _ _ _ (by omega) hfp tp _ (256 * k) (8 * (0 + 2 * m)) 128 h.ar.oT
      (mulx4xi.wa_toNat tp _ (by have := h.ar.htp; omega)) (by omega)]
  have hM0 : ∀ m < 16, mulx4xi.maskK0 s₂.vg.mem fp k (mulx4xi.headK s.vg.mem argp 12)
      (mulx4xi.headK s.vg.mem argp 13) (mulx4xi.headK s.vg.mem argp 14) (mulx4xi.headK s.vg.mem argp 15) m =
      mulx4xi.headK s.vg.mem argp m := fun m hm => by
    unfold mulx4xi.maskK0
    split_ifs with e12 e13 e14 e15
    · rw [e12]
    · rw [e13]
    · rw [e14]
    · rw [e15]
    · simp only [mulx4xi.maskK]; rw [m2]; exact mulx4xi.writeMasks_read _ _ _ _ hfp m 15 (by omega) (by omega)
  have hb0 : s.vg.mem.readW (wa tp (0 + p)) 64 = b 0 := by
    rw [show 0 + p = 32 * 0 + p by omega]; exact h.hB 0 (by omega)
  have h3bx : s₃.vg.gpr .rbx = b 0 := by
    rw [z_bx]
    rw [y0, y1, y2, y3]
    exact (mul4xi.gsel0o_congr hR0 hM0).trans ((mul4xi.gsel0o_eq s.vg.mem tp 0 p h.p32 (mulx4xi.headK s.vg.mem argp)
      (fun m hm => (hKl m hm).1) (fun m hm => (hKl m hm).2)).trans hb0)
  have Fh : FrameX s s₃ allButSp :=
    (F1.mono (by decide)).trans ((F2.mono (by decide)).trans (F3.mono (by decide)))
  have ar3 := h.ar.frameX Fh
  have g3 : ∀ r, r ∉ [Reg.rax, .rbx, .r9, .r10, .r12, .r13] → s₃.vg.gpr r = s.vg.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [F3.gpr r (by simp [hr]), F2.gpr r (by simp), F1.gpr r (by simp [hr])]
  have hA3 : ∀ i < k, s₃.vg.mem.readW (wa ap i) 64 = a i := fun i hi => by
    rw [m3, masks_read _ _ _ _ _ (le_refl _) hfp ap _ (8 * k) (8 * i) 64 h.ar.oA
      (mulx4xi.wa_toNat ap i (by omega)) (by omega)]
    exact h.hA i hi
  have hN3 : ∀ i < k, s₃.vg.mem.readW (wa np i) 64 = n i := fun i hi => by
    rw [m3, masks_read _ _ _ _ _ (le_refl _) hfp np _ (8 * k) (8 * i) 64 h.ar.oN
      (mulx4xi.wa_toNat np i (by omega)) (by omega)]
    exact h.hN i hi
  have h5 : s₃.vg.mem.readW (wa fp 5) 64 = n0 := by
    rw [m3, mulx4xi.writeMasks_readW _ _ _ _ _ _ _ fun j hj => by
      rw [BitVec.toNat_sub, BitVec.toNat_sub, mulx4xi.wa_toNat fp 5 (by omega), mulx4xi.wa_toNat fp _ (by omega)]
      omega]
    exact h.s5
  have hn0 : n 0 ≠ 0 := fun e => by have := h.n0; rw [e] at this; simp at this
  have hpos : 0 < val a k + val n k := by
    have := mulx4xi.val_ge0 n k (by omega)
    have : 0 < (n 0).toNat := by
      rcases Nat.eq_zero_or_pos (n 0).toNat with e | e
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) hn0
      · exact e
    omega
  -- the first pass
  obtain ⟨sb, s₄, s₅, hxb, hx4, hx5, ⟨w, hsb⟩, pF, psi, p9, p8, I5⟩ :=
    mul4xi.pass0_run s₃ k ap np tp rp argp fp (wa tp (32 * k + 16)) n0 a b n hk8 hk0 hk ar3
      ((g3 .rsi (by decide)).trans h.rsi) h3bx ((g3 .rcx (by decide)).trans h.rcx)
      ((g3 .rsp (by decide)).trans h.rsp) ((g3 .rdi (by decide)).trans h.rdi) ((g3 .r8 (by decide)).trans h.r8)
      ((F3.gpr .r9 (by decide)).trans ((F2.gpr .r9 (by decide)).trans r9₁))
      ((F3.gpr .r13 (by decide)).trans ((F2.gpr .r13 (by decide)).trans r13₁)) z_12 hA3 hN3 h5 h.n0 hpos
  have arb := ar3.frameX (FrameX.of pF)
  have hspb : sb.vg.gpr .rsp = fp := (pF.gpr .rsp (by decide)).trans ((g3 .rsp (by decide)).trans h.rsp)
  -- what the passes read
  have skip3 : ∀ (x : Addr) (wd : Nat), (∀ c < wd / 8, 8 ≤ (x + BitVec.ofNat 64 c - wa fp 9).toNat) →
      (∀ c < wd / 8, 8 ≤ (x + BitVec.ofNat 64 c - wa fp 8).toNat) →
      (∀ c < wd / 8, 8 ≤ (x + BitVec.ofNat 64 c - wa fp 3).toNat) →
      sb.vg.mem.readW x wd = s₃.vg.mem.readW x wd := fun x wd c9 c8 c3 => by
    rw [hsb, mul4xi.readW_skip w c9, mul4xi.readW_skip rp c8, mul4xi.readW_skip (wa tp (32 * k + 16)) c3]
  have cx : mul4xi.Reads sb.vg.mem k ap np tp rp fp a b n := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_, fun i hi => ?_⟩
    · have ex := mulx4xi.wa_toNat ap i (by omega)
      rw [skip3 _ _ (fun c hc => mul4xi.away_bytes ex oA1 hfp oA2 (by omega) c (by omega))
        (fun c hc => mul4xi.away_bytes ex oA1 hfp oA2 (by omega) c (by omega))
        (fun c hc => mul4xi.away_bytes ex oA1 hfp oA2 (by omega) c (by omega))]
      exact hA3 i hi
    · have ex := mulx4xi.wa_toNat np i (by omega)
      rw [skip3 _ _ (fun c hc => mul4xi.away_bytes ex oN1 hfp oN2 (by omega) c (by omega))
        (fun c hc => mul4xi.away_bytes ex oN1 hfp oN2 (by omega) c (by omega))
        (fun c hc => mul4xi.away_bytes ex oN1 hfp oN2 (by omega) c (by omega))]
      exact hN3 i hi
    · rw [hsb, readW_writeW_disj _ _ _ _ _ (slot_disj hfp 9 3 (by omega) (by omega) (by omega)),
        readW_writeW_disj _ _ _ _ _ (slot_disj hfp 8 3 (by omega) (by omega) (by omega)), readW_writeW_self]
    · rw [hsb, readW_writeW_disj _ _ _ _ _ (slot_disj hfp 9 8 (by omega) (by omega) (by omega)), readW_writeW_self]
    · obtain ⟨oT1, oT2⟩ := h.ar.oT
      have hR : ∀ m < 16, mulx4xi.rowR sb.vg.mem tp (32 * i) m = s.vg.mem.readW (wa tp (32 * i + 2 * m)) 128 :=
        fun m hm => by
          have ex := mulx4xi.wa_toNat tp (32 * i + 2 * m) (by have := h.ar.htp; omega)
          simp only [mulx4xi.rowR]
          rw [skip3 _ _ (fun c hc => mul4xi.away_bytes ex oT1 hfp oT2 (by omega) c (by omega))
            (fun c hc => mul4xi.away_bytes ex oT1 hfp oT2 (by omega) c (by omega))
            (fun c hc => mul4xi.away_bytes ex oT1 hfp oT2 (by omega) c (by omega)),
            m3, masks_read _ _ _ _ _ (le_refl _) hfp tp _ (256 * k) (8 * (32 * i + 2 * m)) 128 h.ar.oT ex
              (by omega)]
      have hM : ∀ m < 16, mulx4xi.maskK sb.vg.mem fp k m = mulx4xi.headK s.vg.mem argp m := fun m hm => by
        simp only [mulx4xi.maskK]
        rw [skip3 _ _ (fun c hc => mul4xi.frame_bytes hfp (by omega) (by omega) (by omega))
          (fun c hc => mul4xi.frame_bytes hfp (by omega) (by omega) (by omega))
          (fun c hc => mul4xi.frame_bytes hfp (by omega) (by omega) (by omega)), m3]
        exact mulx4xi.writeMasks_read _ _ _ _ hfp m 16 hm (le_refl _)
      obtain ⟨g, -⟩ := mulx4xi.gsel_eq s.vg.mem tp (32 * i) p h.p32 (mulx4xi.headK s.vg.mem argp)
        (fun m hm => (hKl m hm).1) (fun m hm => (hKl m hm).2)
      exact (mulx4xi.gsel_congr hR hM).trans (g.trans (h.hB i hi))
  -- the other passes
  obtain ⟨s₇, hx7, I7⟩ := mul4xi.outer_run sb k ap np tp rp argp fp n0 a b n hk8 hk0 hk arb h.al h.alT psi p9 p8 hspb cx
    h.n0 s₅ I5
  obtain ⟨F7, -, h7cx, h7r14, -, h7r15, h7bp, hag, t, ht, h7di, h7r13, hV, Q, hQ⟩ := I7
  have ar7 := arb.frameX F7
  have sN : np.toNat + 8 * k ≤ (wa fp 9).toNat ∨ (wa fp 9).toNat + 8 * (k + 3) ≤ np.toNat := by omega
  have hN7 : ∀ i < k, s₇.vg.mem.readW (wa np i) 64 = n i := fun i hi =>
    (Agree.arr hag (by omega) htp9 oN1 sN hi).trans (cx.hN i hi)
  have hN7' : ∀ i, i < 4 → s₇.vg.mem.readW (wa np i) 64 = n i := fun i hi => hN7 i (by omega)
  have h8 : s₇.vg.mem.readW (wa fp 8) 64 = rp := (Agree.slot9 hag (le_refl _) hfp (by omega)).trans cx.s8
  -- the final mask
  obtain ⟨s₈, hx8, f_ax, f_bx, f_bp, f_di, f_cx, f_10, f_12, f_13, f_14, f_15, f_mem, F8⟩ :=
    mul4xi.final_ok s₇ k ap np tp rp argp fp (BitVec.ofNat 64 (18446744073709551616 - 8 * k)) (t k) (t (k - 1))
      (n (k - 1)) rp n ar7 hk8 ((F7.gpr .rsp (by decide)).trans hspb) h7r14 ((F7.gpr .r9 (by decide)).trans p9)
      (mulx4xi.wa_neg8k fp k 9 hk) h7di (h7bp (by omega)) h7r13 h7r15 h7cx
      (by have := hN7' 0 (by omega); rwa [wa_zero] at this) (hN7' 1 (by omega)) (hN7' 2 (by omega))
      (hN7' 3 (by omega)) h8
  obtain ⟨c, hc, ev⟩ := top_bit a n t k hV
  rw [hc] at f_ax
  generalize hd : decide ((n (k - 1)).toNat < (t (k - 1)).toNat) = d at f_ax
  obtain ⟨-, -, -, -, -, ⟨oP1, oP2⟩, -, -, sepPN, -, rN, -, -, -, rP, LF, hLF, rF⟩ := ar7
  have parr : postx4x.Arr s₈ k np (wa fp 9) rp :=
    ⟨hk, oN1, by omega, oP1, sepPN, by omega, by rw [F8.rd, F8.wr]; exact rN,
      ⟨fp, LF, by rw [F8.rd, F8.wr]; exact List.mem_append_right _ rF, by omega, by omega⟩, by rw [F8.wr]; exact rP⟩
  -- `bn_post4x_internal`'s body, loop, and tail
  obtain ⟨s₉, s₁₀, hx9, hx10, hout, hkeep10, F10⟩ :=
    post4x.main_ok s₈ k np (wa fp 9) rp t n (c || d) hk8 hk0 parr f_12 f_13 f_14 f_15
      (by rw [f_ax, mulx4xi.or_bits]) (by rw [f_10]; rfl) (by rw [f_cx]; exact postx4x.sar_neg8k k hk8 hk hk0)
      f_di f_bp f_bx (fun i hi => by rw [f_mem]; exact ht i hi) (fun i hi => by rw [f_mem]; exact hN7 i hi) hn0
  have r9₁₀ : s₁₀.vg.gpr .r9 = BitVec.ofNat 64 (18446744073709551616 - 8 * k) := by
    rw [F10.gpr .r9 (by decide), F8.gpr .r9 (by decide), F7.gpr .r9 (by decide), p9]
  obtain ⟨s₁₁, hx11, -, -, m11, F11⟩ := post4x.tail_ok s₁₀ k hk (r9₁₀.trans (by norm_num))
  refine ⟨s₁₁, Exec.seq (Exec.block hx1) (Exec.seq (Exec.block (by rw [mul4xi.gather0_split]; exact mulx4xi.blk_append hx2 hx3))
    (Exec.seq hxb (Exec.seq hx4 (Exec.seq hx5 (Exec.seq hx7 (Exec.seq (Exec.block hx8) (Exec.seq hx9
    (Exec.seq hx10 (Exec.block hx11))))))))), ⟨?_, ?_, ?_⟩⟩
  · rw [m11]
    rw [ev] at hV hQ
    exact mulx4xi.final_mont _ _ _ _ Q _ _ c d (val_lt n k) hV (val_lt a k) hQ
      (fun hd' _ => mulx4xi.le_of_top t n k (by omega) (by rw [← hd] at hd'; exact of_decide_eq_true hd')) hout
      (val_lt t k)
  · intro y y1 y8 yr
    obtain ⟨k9, w9, w8, w3⟩ := keeps_slots fp y k hfp y1 y8
    rw [m11, hkeep10 y yr, f_mem, hag y k9, hsb, mulx4xi.writeW_other _ _ _ _ w9, mulx4xi.writeW_other _ _ _ _ w8,
      mulx4xi.writeW_other _ _ _ _ w3, m3]
    exact masks_keep _ _ _ _ _ (le_refl _) hfp y y8
  · exact Fh.trans ((FrameX.of pF).mono (by decide) |>.trans ((F7.mono (by decide)).trans (FrameX.of
      ((F8.mono (by decide)).trans ((F10.mono (by decide)).trans (F11.mono (by decide)))))))

end rind.x86_64.mul4xi

/-- info: 'rind.x86_64.mul4xi.internal_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.mul4xi.internal_correct
