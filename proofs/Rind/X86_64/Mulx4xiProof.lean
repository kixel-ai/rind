module
public import Rind.X86_64.Mulx4xiPass
public import Rind.X86_64.Mulx4xiArith
public import Rind.X86_64.Postx4xProof
@[expose] public section

/-!
# rind's `bn_mulx4x_internal`, proven

`internal_correct`: the routine `RindIsa/X86_64/Mulx4xInternal.lean` gives as `prog` meets its contract
`Mulx4xInternalSpec.Internal` on the trace `mT`, of its width, pointers, the increments' address, and frame alone.

The proof runs `setup`; the first gather, whose masks select the table's entry `p` from each row (`gsel_eq`,
`mask_halves`); the passes (`Mulx4xiPass`); the final mask; and `bn_postx4x_internal`'s subtraction loop
(`postx4x.main_ok`), whose result is `V` or `V - n` (`final_mont`).
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x

set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 512

namespace rind.x86_64.mulx4xi

/-! ## The frame's writes -/

theorem writeW_other (M : Mem) (a : Addr) {w : Nat} (v : BitVec w) (y : Addr) (h : w / 8 ≤ (y - a).toNat) :
    (M.writeW a v) y = M y := by
  unfold Mem.writeW; exact write_other _ _ _ _ _ h

theorem readW_bytes {M M' : Mem} {x : Addr} {w : Nat}
    (h : ∀ c < w / 8, M' (x + BitVec.ofNat 64 c) = M (x + BitVec.ofNat 64 c)) : M'.readW x w = M.readW x w := by
  simp only [Mem.readW]; congr 1; exact read_congr _ _ _ _ h

theorem writeMasks_other (M : Mem) (fp : Addr) (k : Nat) (K : Nat → BitVec 128) (y : Addr) (n : Nat)
    (h : ∀ j < n, 16 ≤ (y - wa fp (k + 11 + 2 * j)).toNat) : writeMasks M fp k K n y = M y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [writeMasks]
    rw [writeW_other _ _ _ _ (by simpa using h n (by omega)), ih fun j hj => h j (by omega)]

theorem writeMasks_read (M : Mem) (fp : Addr) (k : Nat) (K : Nat → BitVec 128)
    (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64) (m n : Nat) (hm : m < n) (hn : n ≤ 16) :
    (writeMasks M fp k K n).readW (wa fp (k + 11 + 2 * m)) 128 = K m := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [writeMasks]
    by_cases e : m = n
    · subst e; exact readW_writeW128_self _ _ _
    · rw [readW_writeW_disj _ _ _ _ _ (by simp only [wa]; constructor <;> bv_omega), ih (by omega) (by omega)]

theorem writeMasks_readW (M : Mem) (fp : Addr) (k : Nat) (K : Nat → BitVec 128) (x : Addr) (w n : Nat)
    (h : ∀ j < n, 16 ≤ (x - wa fp (k + 11 + 2 * j)).toNat ∧ w / 8 ≤ (wa fp (k + 11 + 2 * j) - x).toNat) :
    (writeMasks M fp k K n).readW x w = M.readW x w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [writeMasks]
    rw [readW_writeW_disj _ _ _ _ _ (h n (by omega)), ih fun j hj => h j (by omega)]

/-- What `setup` and the first gather leave in memory: four slots, and the first `n` masks from word `k + 11`. -/
def headMem (M : Mem) (fp tp rp : Addr) (k : Nat) (K : Nat → BitVec 128) (n : Nat) : Mem :=
  writeMasks ((((M.writeW (wa fp 1) (BitVec.ofNat 64 (2 ^ 64 - 8 * k))).writeW (wa fp 3)
    (wa tp (32 * k + 16))).writeW (wa fp 4) (BitVec.ofNat 64 (k / 4) - 1)).writeW (wa fp 8) rp) fp k K n

theorem wa_toNat (p : Addr) (j : Nat) (h : p.toNat + 8 * j < 2 ^ 64) : (wa p j).toNat = p.toNat + 8 * j := by
  simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

/-- A byte outside slots 1 to 4 and the frame from word 8 keeps its value through the head's writes. -/
theorem head_keeps (M : Mem) (fp tp rp : Addr) (k : Nat) (K : Nat → BitVec 128) (n : Nat) (hn : n ≤ 16)
    (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64) (y : Addr) (h1 : 32 ≤ (y - wa fp 1).toNat)
    (h8 : 8 * k + 280 ≤ (y - wa fp 8).toNat) : headMem M fp tp rp k K n y = M y := by
  have e1 := wa_toNat fp 1 (by omega); have e3 := wa_toNat fp 3 (by omega)
  have e4 := wa_toNat fp 4 (by omega); have e8 := wa_toNat fp 8 (by omega)
  simp only [BitVec.toNat_sub, e1, e8] at h1 h8
  unfold headMem
  rw [writeMasks_other _ _ _ _ _ _ fun j hj => by
      rw [BitVec.toNat_sub, wa_toNat fp _ (by omega)]; omega,
    writeW_other _ _ _ _ (by rw [BitVec.toNat_sub, e8]; omega),
    writeW_other _ _ _ _ (by rw [BitVec.toNat_sub, e4]; omega),
    writeW_other _ _ _ _ (by rw [BitVec.toNat_sub, e3]; omega),
    writeW_other _ _ _ _ (by rw [BitVec.toNat_sub, e1]; omega)]

/-- The slots the head stores, and slot 5, which it keeps. -/
theorem head_slots (M : Mem) (fp tp rp : Addr) (k : Nat) (K : Nat → BitVec 128) (n : Nat) (hn : n ≤ 16)
    (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64) :
    (headMem M fp tp rp k K n).readW (wa fp 1) 64 = BitVec.ofNat 64 (2 ^ 64 - 8 * k) ∧
      (headMem M fp tp rp k K n).readW (wa fp 3) 64 = wa tp (32 * k + 16) ∧
      (headMem M fp tp rp k K n).readW (wa fp 4) 64 = BitVec.ofNat 64 (k / 4) - 1 ∧
      (headMem M fp tp rp k K n).readW (wa fp 5) 64 = M.readW (wa fp 5) 64 ∧
      (headMem M fp tp rp k K n).readW (wa fp 8) 64 = rp := by
  have e : ∀ i, i ≤ 8 → ∀ j < n, 16 ≤ (wa fp i - wa fp (k + 11 + 2 * j)).toNat ∧
      64 / 8 ≤ (wa fp (k + 11 + 2 * j) - wa fp i).toNat := fun i hi j hj => by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, wa_toNat fp i (by omega), wa_toNat fp _ (by omega)]; omega
  have d : ∀ i i', i ≤ 8 → i' ≤ 8 → i ≠ i' → 64 / 8 ≤ (wa fp i' - wa fp i).toNat ∧
      64 / 8 ≤ (wa fp i - wa fp i').toNat := fun i i' hi hi' hne => by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, wa_toNat fp i (by omega), wa_toNat fp i' (by omega)]; omega
  unfold headMem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [writeMasks_readW _ _ _ _ _ _ _ (e _ (by omega))]
  · rw [readW_writeW_disj _ _ _ _ _ (d 8 1 (by omega) (by omega) (by omega)),
      readW_writeW_disj _ _ _ _ _ (d 4 1 (by omega) (by omega) (by omega)),
      readW_writeW_disj _ _ _ _ _ (d 3 1 (by omega) (by omega) (by omega)), readW_writeW_self]
  · rw [readW_writeW_disj _ _ _ _ _ (d 8 3 (by omega) (by omega) (by omega)),
      readW_writeW_disj _ _ _ _ _ (d 4 3 (by omega) (by omega) (by omega)), readW_writeW_self]
  · rw [readW_writeW_disj _ _ _ _ _ (d 8 4 (by omega) (by omega) (by omega)), readW_writeW_self]
  · rw [readW_writeW_disj _ _ _ _ _ (d 8 5 (by omega) (by omega) (by omega)),
      readW_writeW_disj _ _ _ _ _ (d 4 5 (by omega) (by omega) (by omega)),
      readW_writeW_disj _ _ _ _ _ (d 3 5 (by omega) (by omega) (by omega)),
      readW_writeW_disj _ _ _ _ _ (d 1 5 (by omega) (by omega) (by omega))]
  · rw [readW_writeW_self]

/-- A byte of a region apart from the frame lies outside what the routine writes there. -/
theorem away_keeps (p x fp : Addr) (len k off c : Nat) (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64)
    (hA : Away p len fp k) (hx : x.toNat = p.toNat + off) (hc : off + c < len) :
    32 ≤ (x + BitVec.ofNat 64 c - wa fp 1).toNat ∧ 8 * k + 280 ≤ (x + BitVec.ofNat 64 c - wa fp 8).toNat := by
  obtain ⟨h1, h2⟩ := hA
  have e : (x + BitVec.ofNat 64 c).toNat = p.toNat + off + c := by
    rw [BitVec.toNat_add, hx, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub, BitVec.toNat_sub, e, wa_toNat fp 1 (by omega), wa_toNat fp 8 (by omega)]; omega

/-- A read apart from the frame sees through the head's writes. -/
theorem head_read (M : Mem) (fp tp rp : Addr) (k : Nat) (K : Nat → BitVec 128) (n : Nat) (hn : n ≤ 16)
    (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64) (p x : Addr) (len off w : Nat) (hA : Away p len fp k)
    (hx : x.toNat = p.toNat + off) (hw : off + w / 8 ≤ len) : (headMem M fp tp rp k K n).readW x w = M.readW x w :=
  readW_bytes fun c hc => by
    obtain ⟨a, b⟩ := away_keeps p x fp len k off c hfp hA hx (by omega)
    exact head_keeps M fp tp rp k K n hn hfp _ a b

/-- The first gather's selection, from the first row and the masks it leaves partly in registers. -/
theorem gsel0_congr {R R' K K' : Nat → BitVec 128} (hR : ∀ m < 16, R m = R' m) (hK : ∀ m < 16, K m = K' m) :
    gsel0 R K = gsel0 R' K' := by
  simp only [gsel0, hR 0 (by omega), hR 1 (by omega), hR 2 (by omega), hR 3 (by omega), hR 4 (by omega),
    hR 5 (by omega), hR 6 (by omega), hR 7 (by omega), hR 8 (by omega), hR 9 (by omega), hR 10 (by omega),
    hR 11 (by omega), hR 12 (by omega), hR 13 (by omega), hR 14 (by omega), hR 15 (by omega), hK 0 (by omega),
    hK 1 (by omega), hK 2 (by omega), hK 3 (by omega), hK 4 (by omega), hK 5 (by omega), hK 6 (by omega),
    hK 7 (by omega), hK 8 (by omega), hK 9 (by omega), hK 10 (by omega), hK 11 (by omega), hK 12 (by omega),
    hK 13 (by omega), hK 14 (by omega), hK 15 (by omega)]

theorem val_ge0 (f : Nat → BitVec 64) (m : Nat) (hm : 0 < m) : (f 0).toNat ≤ val f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    show (f 0).toNat ≤ val f m + (f m).toNat * 2 ^ (64 * m)
    rcases Nat.eq_zero_or_pos m with rfl | h
    · show (f 0).toNat ≤ 0 + (f 0).toNat * 2 ^ (64 * 0); simp
    · have := ih h; omega

theorem or_bits (c d : Bool) :
    (BitVec.ofBool c).setWidth 64 ||| (BitVec.ofBool d).setWidth 64 = (BitVec.ofBool (c || d)).setWidth 64 := by
  cases c <;> cases d <;> decide

theorem wa9 (p : Addr) (i : Nat) : wa (wa p 9) i = wa (wa p 1) (i + 8) := by simp only [wa]; bv_omega

theorem neg_r9_any (s : S) :
    ∃ s', execBlock I [Rind.X86_64.Instr.neg .r9] s = some (s', []) ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.r9] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    px_run [BitVec.add_zero]
    rfl
  · rfl
  · refine ⟨rfl, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [gpr_setReg, gpr_arithFlags, hr, ↓reduceIte]

/-- The routine's keeps in `bn_mulx4x_mont`'s terms, one word up the frame. -/
theorem keeps_keep (fp y : Addr) (k : Nat) (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64)
    (h1 : 32 ≤ (y - wa fp 1).toNat) (h8 : 8 * k + 280 ≤ (y - wa fp 8).toNat) :
    8 ≤ (y - wa (wa fp 1) 1).toNat ∧ 8 * (k + 1) ≤ (y - wa (wa fp 1) 8).toNat := by
  rw [wa1, wa1]
  simp only [BitVec.toNat_sub, wa_toNat fp 1 (by omega), wa_toNat fp 8 (by omega), wa_toNat fp 2 (by omega),
    wa_toNat fp 9 (by omega)] at h1 h8 ⊢
  omega

theorem blk_append {a b : List Rind.X86_64.Instr} {s s₁ s₂ : S} {t₁ t₂ : List Leak}
    (h₁ : execBlock I a s = some (s₁, t₁)) (h₂ : execBlock I b s₁ = some (s₂, t₂)) :
    execBlock I (a ++ b) s = some (s₂, t₁ ++ t₂) := by
  rw [execBlock_append, h₁]; simp [h₂]

/-- The masks, from the increments and the power's word broadcast. -/
def headK (M : Mem) (argp : Addr) : Nat → BitVec 128 := mask inc0 inc1 (bcast M argp)

set_option maxHeartbeats 4000000 in
/-- `setup` and the first gather: the slots and masks stored, and the first row's entry `p` in `rdx`. -/
theorem head_ok (s : S) (k : Nat) (ap np tp rp argp fp : Addr) (a n b : Nat → BitVec 64) (n0 : BitVec 64)
    (p : Nat) (h : InPre s k ap np tp rp argp fp a n b n0 p) :
    ∃ s₁ s₃, Exec I (.block Rind.X86_64.Mulx4xInternal.setup) s
        (setupTrace fp argp (s.vg.syms Rind.X86_64.Mulx4xInternal.incName)) s₁ ∧
      Exec I (.block Rind.X86_64.Mulx4xInternal.gather0) s₁ (gather0ATrace fp k ++ gather0BTrace tp fp k) s₃ ∧
      s₃.vg.mem = headMem s.vg.mem fp tp rp k (headK s.vg.mem argp) 16 ∧
      s₃.vg.gpr .rsi = ap ∧ s₃.vg.gpr .rcx = np ∧ s₃.vg.gpr .rsp = fp ∧ s₃.vg.gpr .rdx = b 0 ∧
      s₃.vg.gpr .rdi = wa tp 48 ∧ FrameX s s₃ allButSp ∧
      ∀ m < 16, lo (headK s.vg.mem argp m) = sm p (2 * m) ∧ hi (headK s.vg.mem argp m) = sm p (2 * m + 1) := by
  have hk := h.k29; have hk8 := h.k8; have hk0 := h.k0; have hfp := h.ar.hfp
  have hKl : ∀ m < 16, lo (headK s.vg.mem argp m) = sm p (2 * m) ∧
      hi (headK s.vg.mem argp m) = sm p (2 * m + 1) := fun m hm => by
    have e : wa argp 1 = argp + 8 := by
      unfold wa; rw [show BitVec.ofNat 64 1 * 8#64 = (8 : BitVec 64) from by decide]
    have hw : (s.vg.mem.readW (wa argp 1) 32).toNat = p := by rw [e]; exact h.pw
    have := mask_halves (s.vg.mem.readW (wa argp 1) 32) m hm
    rw [hw] at this; exact this
  obtain ⟨s₁, hx1, x0, x1, x5, r10, rdi1, -, mem1, F1⟩ :=
    setup_ok s k ap np tp rp argp fp _ h.ar hk hk8 h.rsp h.r9 h.rdx h.rax h.rdi rfl h.alI
  obtain ⟨i0, i1⟩ := read_inc s.vg.mem (s.vg.syms Rind.X86_64.Mulx4xInternal.incName) h.hI
  have ar1 := h.ar.frameX F1
  obtain ⟨s₂, hx2, y0, y1, y2, y3, mem2, F2⟩ := gather0A_ok s₁ k ap np tp rp argp fp ar1 hk hk8 hk0 h.al r10
  rw [x0, x1, x5, i0, i1] at y0 y1 y2 y3 mem2
  have ar2 := ar1.frameX F2
  obtain ⟨s₃, hx3, z_dx, z_di, mem3, F3⟩ := gather0B_ok s₂ k ap np tp rp argp fp ar2 hk hk8 hk0 h.al h.alT
    ((F2.gpr .r10 (by decide)).trans r10) ((F2.gpr .rdi (by decide)).trans rdi1)
  have m2 : s₂.vg.mem = headMem s.vg.mem fp tp rp k (headK s.vg.mem argp) 15 := by rw [mem2, mem1]; rfl
  have m3 : s₃.vg.mem = headMem s.vg.mem fp tp rp k (headK s.vg.mem argp) 16 := by
    rw [mem3, m2, y3]; unfold headMem; rw [writeMasks.eq_2, show k + 11 + 2 * 15 = k + 41 by omega]; rfl
  have hR : ∀ m < 16, rowR s₂.vg.mem tp 0 m = s.vg.mem.readW (wa tp (0 + 2 * m)) 128 := fun m hm => by
    simp only [rowR]
    rw [m2, head_read _ _ _ _ _ _ _ (by omega) hfp tp _ (256 * k) (8 * (0 + 2 * m)) 128 h.ar.oT
      (wa_toNat tp _ (by have := h.ar.htp; omega)) (by omega)]
  have hM : ∀ m < 16, maskK0 s₂.vg.mem fp k (headK s.vg.mem argp 12) (headK s.vg.mem argp 13)
      (headK s.vg.mem argp 14) (headK s.vg.mem argp 15) m = headK s.vg.mem argp m := fun m hm => by
    unfold maskK0
    split_ifs with e12 e13 e14 e15
    · rw [e12]
    · rw [e13]
    · rw [e14]
    · rw [e15]
    · simp only [maskK]; rw [m2]; exact writeMasks_read _ _ _ _ hfp m 15 (by omega) (by omega)
  obtain ⟨-, g0⟩ := gsel_eq s.vg.mem tp 0 p h.p32 (headK s.vg.mem argp) (fun m hm => (hKl m hm).1)
    (fun m hm => (hKl m hm).2)
  have hb0 : s.vg.mem.readW (wa tp (0 + p)) 64 = b 0 := by
    rw [show 0 + p = 32 * 0 + p by omega]; exact h.hB 0 (by omega)
  refine ⟨s₁, s₃, Exec.block hx1, Exec.block (by rw [gather0_split]; exact blk_append hx2 hx3), m3,
    (F3.gpr .rsi (by decide)).trans ((F2.gpr .rsi (by decide)).trans ((F1.gpr .rsi (by decide)).trans h.rsi)),
    (F3.gpr .rcx (by decide)).trans ((F2.gpr .rcx (by decide)).trans ((F1.gpr .rcx (by decide)).trans h.rcx)),
    (F3.gpr .rsp (by decide)).trans ((F2.gpr .rsp (by decide)).trans ((F1.gpr .rsp (by decide)).trans h.rsp)),
    ?_, z_di, (F1.mono (by decide)).trans ((F2.mono (by decide)).trans (F3.mono (by decide))), hKl⟩
  rw [z_dx, y0, y1, y2, y3]
  exact (gsel0_congr hR hM).trans (g0.trans hb0)

/-- The routine's trace. -/
def mT (k : Nat) (ap np tp rp argp incA fp : Addr) : List Leak :=
  setupTrace fp argp incA ++ ((gather0ATrace fp k ++ gather0BTrace tp fp k) ++ (body0Trace ap np fp ++
    (firstLoopTrace ap np (wa fp 1) k ++ (firstTailTrace fp k ++ (outerTrace ap np tp fp k ++
    (finalTrace np fp k ++ (postx4x.bodyTrace (wa fp 9) rp 0 ++ (postx4x.loopPart k np (wa fp 9) rp ++ []))))))))

set_option maxHeartbeats 16000000 in
/-- `bn_mulx4x_internal` meets its contract. -/
theorem internal_correct : Internal mT := by
  intro s k ap np tp rp argp fp a n b n0 p h
  have hk := h.k29; have hk8 := h.k8; have hk0 := h.k0; have hfp := h.ar.hfp
  obtain ⟨s₁, s₃, hx1, hx2, hmem3, h3si, h3cx, h3sp, h3dx, h3di, F3, hKl⟩ :=
    head_ok s k ap np tp rp argp fp a n b n0 p h
  have ar3 := h.ar.frameX F3
  have arr3 := ar3.arr hk
  obtain ⟨sl1, sl3, sl4, sl5, sl8⟩ := head_slots s.vg.mem fp tp rp k (headK s.vg.mem argp) 16 (le_refl _) hfp
  rw [← hmem3] at sl1 sl3 sl4 sl5 sl8
  have hA3 : ∀ i < k, s₃.vg.mem.readW (wa ap i) 64 = a i := fun i hi => by
    rw [hmem3, head_read _ _ _ _ _ _ _ (le_refl _) hfp ap _ (8 * k) (8 * i) 64 h.ar.oA
      (wa_toNat ap i (by have := h.ar.oA.1; omega)) (by omega)]
    exact h.hA i hi
  have hN3 : ∀ i < k, s₃.vg.mem.readW (wa np i) 64 = n i := fun i hi => by
    rw [hmem3, head_read _ _ _ _ _ _ _ (le_refl _) hfp np _ (8 * k) (8 * i) 64 h.ar.oN
      (wa_toNat np i (by have := h.ar.oN.1; omega)) (by omega)]
    exact h.hN i hi
  have h4 : s₃.vg.mem.readW (wa fp 4) 64 = BitVec.ofNat 64 (k / 4 - 1) := by
    have e1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [sl4]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, e1]; omega
  have hG : ∀ i < k, gsel (rowR s₃.vg.mem tp (32 * i)) (maskK s₃.vg.mem fp k) = b i := fun i hi => by
    have hR : ∀ m < 16, rowR s₃.vg.mem tp (32 * i) m = s.vg.mem.readW (wa tp (32 * i + 2 * m)) 128 :=
      fun m hm => by
        simp only [rowR]
        rw [hmem3, head_read _ _ _ _ _ _ _ (le_refl _) hfp tp _ (256 * k) (8 * (32 * i + 2 * m)) 128 h.ar.oT
          (wa_toNat tp _ (by have := h.ar.htp; omega)) (by omega)]
    have hM : ∀ m < 16, maskK s₃.vg.mem fp k m = headK s.vg.mem argp m := fun m hm => by
      simp only [maskK]; rw [hmem3]; exact writeMasks_read _ _ _ _ hfp m 16 hm (le_refl _)
    obtain ⟨g, -⟩ := gsel_eq s.vg.mem tp (32 * i) p h.p32 (headK s.vg.mem argp) (fun m hm => (hKl m hm).1)
      (fun m hm => (hKl m hm).2)
    exact (gsel_congr hR hM).trans (g.trans (h.hB i hi))
  have hn0 : n 0 ≠ 0 := fun e => by have := h.n0; rw [e] at this; simp at this
  have hpos : 0 < val a k + val n k := by
    have := val_ge0 n k (by omega)
    have : 0 < (n 0).toNat := by
      rcases Nat.eq_zero_or_pos (n 0).toNat with e | e
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) hn0
      · exact e
    omega
  obtain ⟨s₄, s₅, s₆, hx4, hx5, hx6, I6⟩ :=
    pass0_ok s₃ k ap np tp rp argp fp (BitVec.ofNat 64 (2 ^ 64 - 8 * k)) n0 a b n hk8 (by omega) hk ar3 h3si h3dx
      h3cx h3sp h3di hA3 hN3 sl1 h4 (sl5.trans h.s5) rfl h.n0 hpos
  obtain ⟨s₇, hx7, I7⟩ := outer_ok s₃ k ap np tp rp argp fp (BitVec.ofNat 64 (2 ^ 64 - 8 * k)) n0 a b n hk8 hk0 hk
    ar3 h.al h.alT h3sp hA3 hN3 ⟨sl1, sl3, h4, sl5.trans h.s5, hG⟩ rfl h.n0 s₆ I6
  obtain ⟨F7, h7ax, -, -, h7cx, h7bx, keep7, ⟨c, h7bp, hV, Q, hQ⟩, h7top⟩ := I7
  have ar7 := ar3.frameX F7
  have hN7 : ∀ i < k, s₇.vg.mem.readW (wa np i) 64 = n i := fun i hi =>
    (Keep.arr keep7 arr3.hfp arr3.hnp arr3.sepN hi).trans (hN3 i hi)
  have hN7' : ∀ i, i < 4 → s₇.vg.mem.readW (wa np i) 64 = n i := fun i hi => hN7 i (by omega)
  have h8 : s₇.vg.mem.readW (wa fp 8) 64 = rp := by
    have := slot_keep keep7 arr3.hfp (i := 7) (by omega) (by omega)
    rw [show wa fp (7 + 1) = wa fp 8 from rfl] at this
    rw [this, sl8]
  generalize hT : tw s₇.vg.mem (wa fp 1) = T at hV hQ h7top
  obtain ⟨s₈, hx8, f_ax, f_bp, f_di, f_dx, f_cx, f_r8, f_12, f_13, f_14, f_15, f_mem, F8⟩ :=
    final_ok s₇ k ap np tp rp argp fp (BitVec.ofNat 64 (2 ^ 64 - 8 * k)) ((BitVec.ofBool c).setWidth 64)
      (T (k - 1)) rp n ar7 hk8 ((F7.gpr .rsp (by decide)).trans h3sp) h7bx h7bp h7cx h7ax h7top
      (fun _ => wa_neg8k0 np k hk) (fun _ => wa_neg8k fp k 9 hk)
      (by rw [nTop_eq np k (by omega) (by omega)]; exact hN7 _ (by omega))
      (by have := hN7' 0 (by omega); rwa [wa_zero] at this) (hN7' 1 (by omega)) (hN7' 2 (by omega))
      (hN7' 3 (by omega)) h8
  generalize hd : decide ((n (k - 1)).toNat < (T (k - 1)).toNat) = d at f_ax
  obtain ⟨hfp', -, -, ⟨oN1, -⟩, -, ⟨oP1, oP2⟩, -, -, sepPN, -, rN, -, -, -, rP, LF, hLF, rF⟩ := ar7
  have e9 := wa_toNat fp 9 (by omega)
  have parr : postx4x.Arr s₈ k np (wa fp 9) rp :=
    ⟨hk, oN1, by omega, oP1, sepPN, by omega, by rw [F8.rd, F8.wr]; exact rN,
      ⟨fp, LF, by rw [F8.rd, F8.wr]; exact List.mem_append_right _ rF, by omega, by omega⟩, by rw [F8.wr]; exact rP⟩
  obtain ⟨s₉, s₁₀, hx9, hx10, hout, hkeep10, F10⟩ :=
    postx4x.main_ok s₈ k np (wa fp 9) rp T n (c || d) hk8 hk0 parr f_12 f_13 f_14 f_15
      (by rw [f_ax, or_bits]) (by rw [f_r8]; rfl) (by rw [f_cx]; exact postx4x.sar_neg8k k hk8 hk hk0) f_dx f_bp f_di
      (fun i hi => by rw [f_mem, wa9, ← hT]) (fun i hi => by rw [f_mem]; exact hN7 i hi) hn0
  obtain ⟨s₁₁, hx11, m11, F11⟩ := neg_r9_any s₁₀
  refine ⟨s₁₁, Exec.seq hx1 (Exec.seq hx2 (Exec.seq hx4 (Exec.seq hx5 (Exec.seq hx6 (Exec.seq hx7
    (Exec.seq (Exec.block hx8) (Exec.seq hx9 (Exec.seq hx10 (Exec.block hx11))))))))), ⟨?_, ?_, ?_⟩⟩
  · rw [m11]
    rw [← hT] at hout hV hQ hd
    exact final_mont _ _ _ _ Q _ _ c d (val_lt n k) hV (val_lt a k) hQ
      (fun hd' _ => le_of_top _ n k (by omega) (by rw [← hd] at hd'; exact of_decide_eq_true hd')) hout (val_lt _ k)
  · intro y y1 y8 yr
    obtain ⟨k1, k2⟩ := keeps_keep fp y k hfp y1 y8
    rw [m11, hkeep10 y yr, f_mem, keep7 y k1 k2, hmem3]
    exact head_keeps _ _ _ _ _ _ _ (le_refl _) hfp y y1 y8
  · exact F3.trans (F7.trans (FrameX.of ((F8.mono (by decide)).trans ((F10.mono (by decide)).trans
      (F11.mono (by decide))))))

end rind.x86_64.mulx4xi

/-- info: 'rind.x86_64.mulx4xi.internal_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.mulx4xi.internal_correct
