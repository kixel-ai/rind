module
public import Rind.X86_64.Mulx4xiTail
public import Rind.X86_64.Mulx4xPass
@[expose] public section

/-! # bn_mulx4x_internal's passes, whole

The passes run on `bn_mulx4x_mont`'s layout one word up the frame, at `fq = fp + 8`: `t` from `fq`'s word 8, its
top bit at word `k + 8`, and the row pointer at word 1. The first pass is `body0`, `bn_mulx4x_mont`'s loop of
`first`, and `firstTail`; each later pass gathers its row's entry, then runs `outerHead`, its loop of `inner`, and
`outerTail`. The passes keep `bn_mulx4x_mont`'s identity, with the top bit in `rbp` rather than its negation in
`r15`. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x

set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 512

namespace rind.x86_64.mulx4xi

theorem wa1 (p : Addr) (j : Nat) : wa (wa p 1) j = wa p (j + 1) := by simp only [wa]; bv_omega

theorem FrameX.syms {s s' : S} {gs : List Reg} (h : FrameX s s' gs) : s'.vg.syms = s.vg.syms := by
  have := congrArg (fun o => o.2.2.2.2.2.2.2) h.others
  simpa [others] using this

theorem MArr.frameX {s s' : S} {k : Nat} {ap np tp rp argp fp : Addr} {gs : List Reg}
    (ar : MArr s k ap np tp rp argp fp) (h : FrameX s s' gs) : MArr s' k ap np tp rp argp fp := by
  obtain ⟨hfp, htp, oA, oN, oT, oP, oW, oI, sepPN, rA, rN, rT, rW, rI, rP, rF⟩ := ar
  have hs := FrameX.syms h
  exact ⟨hfp, htp, oA, oN, oT, oP, oW, by rw [hs]; exact oI, sepPN, by rw [h.rd, h.wr]; exact rA,
    by rw [h.rd, h.wr]; exact rN, by rw [h.rd, h.wr]; exact rT, by rw [h.rd, h.wr]; exact rW,
    by rw [hs, h.rd, h.wr]; exact rI, by rw [h.wr]; exact rP, by rw [h.wr]; exact rF⟩

/-- The routine's arrays, as `bn_mulx4x_mont`'s blocks see them on the frame one word up, `a` as both factors. -/
theorem MArr.arr {s : S} {k : Nat} {ap np tp rp argp fp : Addr} (ar : MArr s k ap np tp rp argp fp)
    (hk : k < 2 ^ 29) : Arr s k ap ap np (wa fp 1) := by
  obtain ⟨hfp, -, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, -, -, -, -, -, rA, rN, -, -, -, -, LF, hLF, rF⟩ := ar
  have e : (wa fp 1).toNat = fp.toNat + 8 := by simp only [wa]; bv_omega
  exact ⟨hk, oA1, oA1, oN1, by omega, by omega, by omega, by omega, rA, rA, rN,
    ⟨fp, LF, rF, by omega, by omega⟩⟩

theorem readW_writeW128_self (m : Mem) (a : Addr) (v : BitVec 128) : (m.writeW a v).readW a 128 = v :=
  eq_lohi (by rw [lo_readW, readW_writeW128_lo]; rfl) (by rw [hi_readW, readW_writeW128_hi]; rfl)

/-- A 16-byte value apart from `t` and the row pointer keeps its value. -/
theorem Keep.readW128 {M₀ M : Mem} {fq x : Addr} {k : Nat} (h : Keep M₀ M fq k)
    (hx : ∀ c < 16, 8 ≤ (x + BitVec.ofNat 64 c - wa fq 1).toNat ∧
      8 * (k + 1) ≤ (x + BitVec.ofNat 64 c - wa fq 8).toNat) : M.readW x 128 = M₀.readW x 128 := by
  simp only [Mem.readW]; congr 1; apply read_congr; intro c hc
  exact h _ (hx c (by omega)).1 (hx c (by omega)).2

/-- A row's entry's 16 bytes lie apart from `t` and the row pointer. -/
theorem row_away (tp fp : Addr) (k i m c : Nat) (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64)
    (oT1 : tp.toNat + 256 * k ≤ 2 ^ 64) (oT2 : tp.toNat + 256 * k ≤ fp.toNat ∨ fp.toNat + (8 * k + 344) ≤ tp.toNat)
    (hi : i < k) (hm : m < 16) (hc : c < 16) :
    8 ≤ (wa tp (32 * i + 2 * m) + BitVec.ofNat 64 c - wa (wa fp 1) 1).toNat ∧
      8 * (k + 1) ≤ (wa tp (32 * i + 2 * m) + BitVec.ofNat 64 c - wa (wa fp 1) 8).toNat := by
  have e1 : (wa tp (32 * i + 2 * m) + BitVec.ofNat 64 c).toNat = tp.toNat + 8 * (32 * i + 2 * m) + c := by
    simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have e2 : (wa (wa fp 1) 1).toNat = fp.toNat + 16 := by
    simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have e3 : (wa (wa fp 1) 8).toNat = fp.toNat + 72 := by
    simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  simp only [BitVec.toNat_sub, e1, e2, e3]; omega

/-- A mask's 16 bytes lie apart from `t` and the row pointer. -/
theorem mask_away (fp : Addr) (k m c : Nat) (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64) (hm : m < 16) (hc : c < 16) :
    8 ≤ (wa fp (k + 11 + 2 * m) + BitVec.ofNat 64 c - wa (wa fp 1) 1).toNat ∧
      8 * (k + 1) ≤ (wa fp (k + 11 + 2 * m) + BitVec.ofNat 64 c - wa (wa fp 1) 8).toNat := by
  have e1 : (wa fp (k + 11 + 2 * m) + BitVec.ofNat 64 c).toNat = fp.toNat + 8 * (k + 11 + 2 * m) + c := by
    simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have e2 : (wa (wa fp 1) 1).toNat = fp.toNat + 16 := by
    simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have e3 : (wa (wa fp 1) 8).toNat = fp.toNat + 72 := by
    simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  simp only [BitVec.toNat_sub, e1, e2, e3]; omega

theorem gsel_congr {R R' K K' : Nat → BitVec 128} (hR : ∀ m < 16, R m = R' m) (hK : ∀ m < 16, K m = K' m) :
    gsel R K = gsel R' K' := by
  simp only [gsel, hR 0 (by omega), hR 1 (by omega), hR 2 (by omega), hR 3 (by omega), hR 4 (by omega),
    hR 5 (by omega), hR 6 (by omega), hR 7 (by omega), hR 8 (by omega), hR 9 (by omega), hR 10 (by omega),
    hR 11 (by omega), hR 12 (by omega), hR 13 (by omega), hR 14 (by omega), hR 15 (by omega), hK 0 (by omega),
    hK 1 (by omega), hK 2 (by omega), hK 3 (by omega), hK 4 (by omega), hK 5 (by omega), hK 6 (by omega),
    hK 7 (by omega), hK 8 (by omega), hK 9 (by omega), hK 10 (by omega), hK 11 (by omega), hK 12 (by omega),
    hK 13 (by omega), hK 14 (by omega), hK 15 (by omega)]

theorem posBit (c : Bool) : decide ((0 : BitVec 64).toNat < ((BitVec.ofBool c).setWidth 64).toNat) = c := by
  cases c <;> decide

/-- `topT`, the last pass's top bit read from the word `c` holds. -/
theorem topTi_nat (cA cN : BitVec 64) (cf c : Bool) (h : cN.toNat + cf.toNat < 2 ^ 64) :
    (topT cA cN ((BitVec.ofBool c).setWidth 64) cf).1.toNat +
        2 ^ 64 * (topT cA cN ((BitVec.ofBool c).setWidth 64) cf).2.toNat =
      cA.toNat + cN.toNat + cf.toNat + c.toNat := by
  have hr := adc0_nat cN cf
  have hr2 := adc0_snd cN cf h
  simp only [topT, posBit]
  rw [adc_nat]
  rw [hr2] at hr
  simp only [Bool.toNat_false] at hr
  omega

theorem eval_b {s : S} {c : Bool} (h : s.vg.cf = some c) : I.eval (Rind.X86_64.Cond.vg .b) s = some c := by
  simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, h]

/-! ## A pass's loop of `inner` -/

theorem inner_step (s₁ : S) (k : Nat) (ap bp np fp b q : Addr) (a n T : Nat → BitVec 64)
    (ar : Arr s₁ k ap bp np fp) (hr9 : s₁.vg.gpr .r9 = b) (hr8 : s₁.vg.gpr .r8 = q) (hrbp : s₁.vg.gpr .rbp = 0)
    (hA : ∀ i < k, s₁.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s₁.vg.mem.readW (wa np i) 64 = n i)
    (hT : ∀ i, 3 ≤ i → i < k → s₁.vg.mem.readW (wa fp (i + 8)) 64 = T i)
    (hk4 : k % 4 = 0) (j : Nat) (s : S) (hI : PInv s₁ s k ap np fp a n T b q j) (hR : j + 5 ≤ k) :
    ∃ s', Exec I (.block Rind.X86_64.Mulx4xInternal.inner) s (mulx4xi.innerTrace ap np fp j) s' ∧
      I.eval (Rind.X86_64.Cond.vg .ne) s' = some (decide (j + 5 < k)) ∧
      PInv s₁ s' k ap np fp a n T b q (j + 4) := by
  have hF := hI.frame
  have hfp := ar.hfp
  have hk := ar.k29
  have j3 := hI.j3
  have g : ∀ r, r ∉ [Reg.rax, .rdx, .rdi, .rsi, .rcx, .rbx, .r10, .r11, .r12, .r13, .r14, .r15] →
      s.vg.gpr r = s₁.vg.gpr r := hF.gpr
  obtain ⟨d1, d2⟩ := dec_ne ((k - 1 - j) / 4) (by omega) (by omega)
  have e1 : (decide (1 < (k - 1 - j) / 4)) = decide (j + 5 < k) := by simp only [decide_eq_decide]; omega
  have e2 : (k - 1 - j) / 4 - 1 = (k - 1 - (j + 4)) / 4 := by omega
  have o1 := subOverflow_dec ((k - 1 - j) / 4) (by omega) (by omega)
  obtain ⟨cA, cN, cf, h14, h15, hcf, hlt, hsum⟩ := hI.sum
  obtain ⟨s', hx, osi, ocx, obx, odx, o14, o15, ocf, odi, ozf, oof, omem, oF⟩ :=
    mulx4xi.inner_ok s j k ((k - 1 - j) / 4) ap bp np fp b q cA cN cf a n (fun i => T (i - 8)) hR (ar.frame hF)
      hI.rsi hI.rcx hI.rbx ((g .r9 (by decide)).trans hr9) hI.rdx ((g .r8 (by decide)).trans hr8)
      ((g .rbp (by decide)).trans hrbp) h14 h15 hI.rdi hcf hI.of
      (fun i hi => (hI.agree.arrF (by omega) hfp ar.hap ar.sepA hi).trans (hA i hi))
      (fun i hi => (hI.agree.arrF (by omega) hfp ar.hnp ar.sepN hi).trans (hN i hi))
      (fun i h1 h2 => by
        have := (hI.agree.twF (k := k) (i := i - 8) (by omega) (by omega) hfp).trans
          (hT (i - 8) (by omega) (by omega))
        rwa [show i - 8 + 8 = i by omega] at this)
  simp only [show j + 9 - 8 = j + 1 by omega, show j + 10 - 8 = j + 2 by omega, show j + 11 - 8 = j + 3 by omega,
    show j + 12 - 8 = j + 4 by omega] at o14 o15 ocf omem
  have FN := inner_nat (a (j + 1)) (a (j + 2)) (a (j + 3)) (a (j + 4)) (n (j + 1)) (n (j + 2)) (n (j + 3))
    (n (j + 4)) (T (j + 1)) (T (j + 2)) (T (j + 3)) (T (j + 4)) b q cA cN cf hlt
  refine ⟨s', Exec.block hx, ?_, ?_⟩
  · rw [eval_ne ozf, d2, e1]
  refine ⟨by omega, by omega, hF.trans oF, osi, ocx, obx, odx, ?_, ?_, ?_, ⟨_, _, _, o14, o15, ocf, FN.2, ?_⟩⟩
  · rw [odi, d1, e2]
  · rw [oof, o1]
  · rw [omem]; exact hI.agree.trans (agree_four _ _ _ _ _ _ _) (by omega)
  · rw [omem]
    refine sum_step hfp (by omega) a n T b q cA cN cf _ hsum ?_
    rw [FN.1]; ring

/-! ## The passes -/

/-- The loop of passes before pass `i`, from the state `s₀` the first gather leaves: the words `t` and the top bit
`c` the passes so far left, with their bound and value, and the row pointer at row `i`. -/
structure OInv (s₀ s : S) (k : Nat) (ap np tp fp X : Addr) (a b n : Nat → BitVec 64) (i : Nat) : Prop where
  frame : FrameX s₀ s allButSp
  rax : s.vg.gpr .rax = X
  rdi : s.vg.gpr .rdi = wa tp (32 * i + 16)
  rsi : s.vg.gpr .rsi = ap
  rcx : s.vg.gpr .rcx = wa np k
  rbx : s.vg.gpr .rbx = wa fp (k + 9)
  keep : Keep s₀.vg.mem s.vg.mem (wa fp 1) k
  words : ∃ c : Bool, s.vg.gpr .rbp = (BitVec.ofBool c).setWidth 64 ∧
    val (tw s.vg.mem (wa fp 1)) k + 2 ^ (64 * k) * c.toNat < val a k + val n k ∧
    ∃ Q, 2 ^ (64 * i) * (val (tw s.vg.mem (wa fp 1)) k + 2 ^ (64 * k) * c.toNat) = val a k * val b i + Q * val n k
  top : s.vg.gpr .r14 = tw s.vg.mem (wa fp 1) (k - 1)

theorem slot_keep {M₀ M : Mem} {fp : Addr} {k i : Nat} (h : Keep M₀ M (wa fp 1) k)
    (hfq : (wa fp 1).toNat + 8 * (k + 9) ≤ 2 ^ 64) (hi : i < 8) (h1 : i ≠ 1) :
    M.readW (wa fp (i + 1)) 64 = M₀.readW (wa fp (i + 1)) 64 := by
  have := h.slot hfq hi h1; rwa [wa1] at this

set_option maxHeartbeats 4000000 in
/-- The first pass: `body0`, its loop of `first`, and `firstTail`. -/
theorem pass0_ok (s : S) (k : Nat) (ap np tp rp argp fp X n0' : Addr) (a b n : Nat → BitVec 64)
    (hk8 : 8 ≤ k) (hk4 : k % 4 = 0) (hk : k < 2 ^ 29) (ar : MArr s k ap np tp rp argp fp)
    (hrsi : s.vg.gpr .rsi = ap) (hrdx : s.vg.gpr .rdx = b 0) (hrcx : s.vg.gpr .rcx = np)
    (hrsp : s.vg.gpr .rsp = fp) (hrdi : s.vg.gpr .rdi = wa tp 48)
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (h1 : s.vg.mem.readW (wa fp 1) 64 = X) (h4 : s.vg.mem.readW (wa fp 4) 64 = BitVec.ofNat 64 (k / 4 - 1))
    (h5 : s.vg.mem.readW (wa fp 5) 64 = n0') (hXv : X = BitVec.ofNat 64 (2 ^ 64 - 8 * k))
    (hn0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0) (hpos : 0 < val a k + val n k) :
    ∃ s₁ s₂ s₃, Exec I (.block Rind.X86_64.Mulx4xInternal.body0) s (body0Trace ap np fp) s₁ ∧
      Exec I (.loop (.block Rind.X86_64.Mulx4xInternal.first) (Rind.X86_64.Cond.vg .ne)) s₁
        (firstLoopTrace ap np (wa fp 1) k) s₂ ∧
      Exec I (.block Rind.X86_64.Mulx4xInternal.firstTail) s₂ (firstTailTrace fp k) s₃ ∧
      OInv s s₃ k ap np tp fp X a b n 1 := by
  have arr := ar.arr hk
  have hfq := arr.hfp
  have hA0 : s.vg.mem.readW ap 64 = a 0 := by have := hA 0 (by omega); rwa [wa_zero] at this
  have hN0 : s.vg.mem.readW np 64 = n 0 := by have := hN 0 (by omega); rwa [wa_zero] at this
  obtain ⟨s₁, hx1, p_si, p_cx, p_bx, p_dx, p_9, p_8, p_bp, p_di, p_14, p_15, p_cf, p_of, pmem, pF⟩ :=
    body0_ok s k (k / 4 - 1) ap np tp rp argp fp (wa tp 48) n0' a n (b 0) ar hk8 hrsi hrdx hrcx hrsp hrdi hA hN
      hA0 hN0 h5 h4
  rw [show wa fp 2 = wa (wa fp 1) 1 from (wa1 fp 1).symm, show wa fp 9 = wa (wa fp 1) 8 from (wa1 fp 8).symm,
    show wa fp 10 = wa (wa fp 1) 9 from (wa1 fp 9).symm, show wa fp 11 = wa (wa fp 1) 10 from (wa1 fp 10).symm]
    at pmem
  rw [show wa fp 13 = wa (wa fp 1) 12 from (wa1 fp 12).symm] at p_bx
  simp only [body0Fi_eq] at p_14 p_15 p_cf p_of pmem
  have BN := body0_nat (a 0) (a 1) (a 2) (a 3) (n 0) (n 1) (n 2) (n 3) (b 0) n0' hn0
  dsimp only at BN
  have BO := body0F_of (a 0) (a 1) (a 2) (a 3) (n 0) (n 1) (n 2) (n 3) (b 0) (mulLo (b 0) (a 0) * n0')
  generalize mulLo (b 0) (a 0) * n0' = q at p_8 p_14 p_15 p_cf p_of pmem BN BO
  generalize body0F (a 0) (a 1) (a 2) (a 3) (n 0) (n 1) (n 2) (n 3) (b 0) q = F at p_14 p_15 p_cf p_of pmem BN BO
  obtain ⟨BW0, BS, BL⟩ := BN
  have ar1 := arr.frame pF
  have hI1 : PInv s₁ s₁ k ap np (wa fp 1) a n (fun _ => 0) (b 0) q 3 := by
    refine ⟨rfl, by omega, Frame.refl _ _, p_si, p_cx, p_bx, p_dx, ?_, ?_, Agree.refl _ _ _,
      ⟨_, _, _, p_14, p_15, p_cf, BL, ?_⟩⟩
    · rw [p_di, show (k - 1 - 3) / 4 = k / 4 - 1 by omega]
    · rw [p_of, BO]
    · have r : ∀ i, i < 3 → tw s₁.vg.mem (wa fp 1) i = [F.w1, F.w2, F.w3].getD i 0 := by
        intro i hi
        simp only [tw, pmem]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · rw [readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
            readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega), readW_writeW_self]; rfl
        · rw [readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega), readW_writeW_self]; rfl
        · rw [readW_writeW_self]; rfl
      rw [val_three, r 0 (by omega), r 1 (by omega), r 2 (by omega)]
      show v4 0 F.w1 F.w2 F.w3 + 2 ^ 256 * _ = _ * val a 4 + _ * val n 4 + val (fun _ => 0) 4
      rw [val_four, val_four, val_zero, ← BW0, Nat.add_zero]
      exact BS
  have keep1 : Keep s.vg.mem s₁.vg.mem (wa fp 1) k := by
    rw [pmem]
    exact ((((Keep.refl _ _ _).write1 _).writeT (i := 0) _ (by omega)).writeT (i := 1) _ (by omega)).writeT
      (i := 2) _ (by omega)
  obtain ⟨s₂, hx2, hI2⟩ := loop_ok (body := .block Rind.X86_64.Mulx4xInternal.first)
    (c := Rind.X86_64.Cond.vg .ne)
    (fun j s => PInv s₁ s k ap np (wa fp 1) a n (fun _ => 0) (b 0) q j) (fun j => j + 5 ≤ k)
    (fun j => decide (j + 5 < k)) (mulx4x.firstTrace ap np (wa fp 1)) 4
    (fun j s' hI hR => first_step s₁ k ap ap np (wa fp 1) (b 0) q a n ar1 p_9 p_8 p_bp
      (fun i hi => (keep1.arr hfq arr.hap arr.sepA hi).trans (hA i hi))
      (fun i hi => (keep1.arr hfq arr.hnp arr.sepN hi).trans (hN i hi)) hk4 j s' hI hR)
    ((k - 8) / 4) 3 s₁ hI1 (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  rw [show 3 + 4 * ((k - 8) / 4 + 1) = k - 1 by omega] at hI2
  have F2 := hI2.frame
  have keep2 : Keep s.vg.mem s₂.vg.mem (wa fp 1) k := keep1.agree hI2.agree (by omega)
  have h1' : s₂.vg.mem.readW (wa fp 1) 64 = X := by
    have := slot_keep keep2 hfq (i := 0) (by omega) (by omega); rw [Nat.zero_add] at this
    rw [this, h1]
  have h2' : s₂.vg.mem.readW (wa fp 2) 64 = wa tp 48 := by
    rw [show wa fp 2 = wa (wa fp 1) 1 from (wa1 fp 1).symm,
      hI2.agree.slotF (k := k) (i := 1) (by omega) hfq (by omega), pmem,
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega), readW_writeW_self]
  obtain ⟨cA, cN, cf, h14, h15, hcf, hlt, hsum⟩ := hI2.sum
  have hX : wa ap k + X * 1#64 = ap := by rw [hXv]; exact wa_neg8k0 ap k hk
  obtain ⟨s₃, hx3, oax, osi, odi, o14, obp, omem, oF⟩ :=
    firstTail_ok s₂ k ap np tp rp argp fp cA cN X (wa tp 48) cf (ar.frameX (FrameX.of (pF.trans (F2.mono (by decide))))) hk8
      ((F2.gpr .rsp (by decide)).trans ((pF.gpr .rsp (by decide)).trans hrsp))
      (by rw [hI2.rbx, wa1, show k - 1 + 9 + 1 = k + 9 by omega]) ((F2.gpr .rbp (by decide)).trans p_bp)
      (by rw [hI2.rsi, show k - 1 + 1 = k by omega]) hX h14 h15 hcf h1' h2'
  rw [show wa fp (k + 8) = wa (wa fp 1) (k - 1 + 8) by rw [wa1, show k - 1 + 8 + 1 = k + 8 by omega]] at omem
  refine ⟨s₁, s₂, s₃, Exec.block hx1, hx2, Exec.block hx3,
    ⟨FrameX.of (pF.trans ((F2.mono (by decide)).trans (oF.mono (by decide)))), oax, odi, osi, ?_, ?_, ?_,
      ⟨_, obp, ?_⟩, by rw [o14, omem]; simp only [tw, readW_writeW_self]⟩⟩
  · rw [oF.gpr .rcx (by decide), hI2.rcx, show k - 1 + 1 = k by omega]
  · rw [oF.gpr .rbx (by decide), hI2.rbx, wa1, show k - 1 + 9 + 1 = k + 9 by omega]
  · rw [omem]; exact keep2.writeT _ (by omega)
  -- The pass's arithmetic.
  have TV := tail_val (M := s₂.vg.mem) (fp := wa fp 1) (K := k - 1) (by omega) (topF cA cN cf).1
  rw [show k - 1 + 1 = k by omega, ← omem] at TV
  have TN := topF_nat cA cN cf hlt
  have H := tail_sum _ _ _ _ _ _ _ _ _ 0 (k - 1) hsum (by rw [TN]; ring)
  rw [show k - 1 + 1 = k by omega, ← TV, val_zero] at H
  obtain ⟨m1, m2⟩ := mont_step (val a k) (val n k) 0 _ 0 0 (b 0).toNat q.toNat 0 (b 0).isLt q.isLt
    (by rw [H]; ring) hpos (by simp)
  exact ⟨m1, _, m2⟩

/-- An outer pass's trace. -/
def passTrace (ap np tp fp : Addr) (k i : Nat) : List Leak :=
  gatherTrace tp fp k i ++ (outerHeadTrace ap np fp k ++
    (loopTrace (mulx4xi.innerTrace ap np (wa fp 1)) 4 3 ((k - 8) / 4) ++ outerTailTrace fp k))

/-- What the passes read from the frame and the table: the slots `setup` stores and `n0`, and each row's entry
gathered by the masks. -/
structure Ctx (M : Mem) (k : Nat) (tp fp X n0' : Addr) (b : Nat → BitVec 64) : Prop where
  s1 : M.readW (wa fp 1) 64 = X
  s3 : M.readW (wa fp 3) 64 = wa tp (32 * k + 16)
  s4 : M.readW (wa fp 4) 64 = BitVec.ofNat 64 (k / 4 - 1)
  s5 : M.readW (wa fp 5) 64 = n0'
  hG : ∀ i < k, gsel (rowR M tp (32 * i)) (maskK M fp k) = b i

set_option maxHeartbeats 8000000 in
/-- Outer pass `i`: the gather, `outerHead`, its loop of `inner`, and `outerTail`. -/
theorem outer_step (s₀ : S) (k : Nat) (ap np tp rp argp fp X n0' : Addr) (a b n : Nat → BitVec 64)
    (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (hk : k < 2 ^ 29) (ar : MArr s₀ k ap np tp rp argp fp)
    (al : (fp.toNat + 8) % 16 = 0) (alT : tp.toNat % 16 = 0) (hrsp : s₀.vg.gpr .rsp = fp)
    (hA : ∀ i < k, s₀.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s₀.vg.mem.readW (wa np i) 64 = n i)
    (cx : Ctx s₀.vg.mem k tp fp X n0' b) (hXv : X = BitVec.ofNat 64 (2 ^ 64 - 8 * k))
    (hn0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0)
    (i : Nat) (s : S) (hI : OInv s₀ s k ap np tp fp X a b n i) (hi : i < k) :
    ∃ s', Exec I Rind.X86_64.Mulx4xInternal.pass s (passTrace ap np tp fp k i) s' ∧
      I.eval (Rind.X86_64.Cond.vg .b) s' = some (decide (i + 1 < k)) ∧
      OInv s₀ s' k ap np tp fp X a b n (i + 1) := by
  obtain ⟨hF, hax, hdi, hsi, hcx, hbx, hkeep, ⟨c, hbp, hV, Q, hQ⟩, -⟩ := hI
  have hk4 : k % 4 = 0 := by omega
  have arr := ar.arr hk
  have hfq := arr.hfp
  have ar' := ar.frameX hF
  have g : ∀ r, r ∉ allButSp → s.vg.gpr r = s₀.vg.gpr r := hF.gpr
  have hfp := ar.hfp; have htp := ar.htp; have oT := ar.oT
  have hA' : ∀ j < k, s.vg.mem.readW (wa ap j) 64 = a j := fun j hj =>
    (Keep.arr hkeep hfq arr.hap arr.sepA hj).trans (hA j hj)
  have hN' : ∀ j < k, s.vg.mem.readW (wa np j) 64 = n j := fun j hj =>
    (Keep.arr hkeep hfq arr.hnp arr.sepN hj).trans (hN j hj)
  have hA0 : s.vg.mem.readW ap 64 = a 0 := by have := hA' 0 (by omega); rwa [wa_zero] at this
  have hN0 : s.vg.mem.readW np 64 = n 0 := by have := hN' 0 (by omega); rwa [wa_zero] at this
  have sk : ∀ j, j < 8 → j ≠ 1 → s.vg.mem.readW (wa fp (j + 1)) 64 = s₀.vg.mem.readW (wa fp (j + 1)) 64 :=
    fun j h1 h2 => slot_keep hkeep hfq h1 h2
  -- The gather.
  obtain ⟨sg, hxg, g_dx, g_di, g_mem, gF⟩ := gather_ok s k i ap np tp rp argp fp ar' hk hk8 hk0 hi al alT hbx hdi
  have hb : sg.vg.gpr .rdx = b i := by
    rw [g_dx, ← cx.hG i hi]
    apply gsel_congr
    · intro m hm
      obtain ⟨oT1, oT2⟩ := oT
      exact Keep.readW128 hkeep fun c hc => row_away tp fp k i m c hfp oT1 oT2 hi hm hc
    · intro m hm
      exact Keep.readW128 hkeep fun c hc => mask_away fp k m c hfp hm hc
  -- The pass's first block.
  have hX1 : wa fp (k + 9) + X * 1#64 = wa fp 9 := by rw [hXv]; exact wa_neg8k fp k 9 hk
  have hX2 : wa np k + X * 1#64 = np := by rw [hXv]; exact wa_neg8k0 np k hk
  obtain ⟨s₁, hx1, p_si, p_cx, p_bx, p_dx, p_9, p_8, p_bp, p_di, p_14, p_15, p_cf, p_of, pmem, pF⟩ :=
    outerHead_ok sg k (k / 4 - 1) ap np tp rp argp fp (wa tp (32 * i + 48)) n0' (b i)
      ((BitVec.ofBool c).setWidth 64) X a n (fun j => tw s.vg.mem (wa fp 1) (j - 9)) (ar'.frameX gF) hk8 hk
      ((gF.gpr .rsi (by decide)).trans hsi) hb ((gF.gpr .rcx (by decide)).trans hcx)
      ((gF.gpr .rsp (by decide)).trans ((g .rsp (by decide)).trans hrsp)) g_di
      ((gF.gpr .rbx (by decide)).trans hbx) ((gF.gpr .rbp (by decide)).trans hbp)
      ((gF.gpr .rax (by decide)).trans hax) hX1 hX2 (by rw [g_mem]; exact hA') (by rw [g_mem]; exact hN')
      (by rw [g_mem]; exact hA0) (by rw [g_mem]; exact hN0)
      (fun j h1 h2 => by
        rw [g_mem]; show _ = s.vg.mem.readW (wa (wa fp 1) (j - 9 + 8)) 64
        rw [wa1, show j - 9 + 8 + 1 = j by omega])
      (by rw [g_mem, sk 4 (by omega) (by omega), cx.s5])
      (by rw [g_mem, sk 3 (by omega) (by omega), cx.s4])
  simp only [Nat.reduceSub] at p_8 p_14 p_15 p_cf p_of pmem
  rw [show wa fp (k + 9) = wa (wa fp 1) (k + 8) by rw [wa1],
    show wa fp 2 = wa (wa fp 1) 1 from (wa1 fp 1).symm, show wa fp 9 = wa (wa fp 1) 8 from (wa1 fp 8).symm,
    show wa fp 10 = wa (wa fp 1) 9 from (wa1 fp 9).symm, show wa fp 11 = wa (wa fp 1) 10 from (wa1 fp 10).symm]
    at pmem
  rw [show wa fp 13 = wa (wa fp 1) 12 from (wa1 fp 12).symm] at p_bx
  rw [g_mem] at pmem
  have ON := outerHeadi_nat (a 0) (a 1) (a 2) (a 3) (n 0) (n 1) (n 2) (n 3) (tw s.vg.mem (wa fp 1) 0)
    (tw s.vg.mem (wa fp 1) 1) (tw s.vg.mem (wa fp 1) 2) (tw s.vg.mem (wa fp 1) 3) (b i) n0' hn0
  dsimp only at ON
  have OO := outerHeadFi_of (a 0) (a 1) (a 2) (a 3) (n 0) (n 1) (n 2) (n 3) (tw s.vg.mem (wa fp 1) 0)
    (tw s.vg.mem (wa fp 1) 1) (tw s.vg.mem (wa fp 1) 2) (tw s.vg.mem (wa fp 1) 3) (b i)
    (outerHeadX (a 0) (tw s.vg.mem (wa fp 1) 0) (b i) * n0')
  generalize outerHeadX (a 0) (tw s.vg.mem (wa fp 1) 0) (b i) * n0' = q at p_8 p_14 p_15 p_cf p_of pmem ON OO
  generalize outerHeadFi (a 0) (a 1) (a 2) (a 3) (n 0) (n 1) (n 2) (n 3) (tw s.vg.mem (wa fp 1) 0)
    (tw s.vg.mem (wa fp 1) 1) (tw s.vg.mem (wa fp 1) 2) (tw s.vg.mem (wa fp 1) 3) (b i) q = F
    at p_14 p_15 p_cf p_of pmem ON OO
  obtain ⟨OW0, OS, OL⟩ := ON
  have ar1 := ((ar'.frameX gF).arr hk).frame pF
  have hI1 : PInv s₁ s₁ k ap np (wa fp 1) a n (tw s.vg.mem (wa fp 1)) (b i) q 3 := by
    refine ⟨rfl, by omega, Frame.refl _ _, p_si, p_cx, p_bx, p_dx, ?_, ?_, Agree.refl _ _ _,
      ⟨_, _, _, p_14, p_15, p_cf, OL, ?_⟩⟩
    · rw [p_di, show (k - 1 - 3) / 4 = k / 4 - 1 by omega]
    · rw [p_of, OO]
    · have r : ∀ i, i < 3 → tw s₁.vg.mem (wa fp 1) i = [F.w1, F.w2, F.w3].getD i 0 := by
        intro i hi
        simp only [tw, pmem]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · rw [readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
            readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega), readW_writeW_self]; rfl
        · rw [readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega), readW_writeW_self]; rfl
        · rw [readW_writeW_self]; rfl
      rw [val_three, r 0 (by omega), r 1 (by omega), r 2 (by omega)]
      show v4 0 F.w1 F.w2 F.w3 + 2 ^ 256 * _ = _ * val a 4 + _ * val n 4 + val (tw s.vg.mem (wa fp 1)) 4
      rw [val_four, val_four, val_four, ← OW0]
      exact OS
  have hT1 : ∀ j, 3 ≤ j → j < k → s₁.vg.mem.readW (wa (wa fp 1) (j + 8)) 64 = tw s.vg.mem (wa fp 1) j := by
    intro j h1 h2
    rw [pmem, readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega)]
  have keep1 : Keep s.vg.mem s₁.vg.mem (wa fp 1) k := by
    rw [pmem]
    exact (((((Keep.refl _ _ _).writeT (i := k) _ (by omega)).write1 _).writeT (i := 0) _ (by omega)).writeT
      (i := 1) _ (by omega)).writeT (i := 2) _ (by omega)
  have keep1' := Keep.trans hkeep keep1
  obtain ⟨s₂, hx2, hI2⟩ := loop_ok (body := .block Rind.X86_64.Mulx4xInternal.inner)
    (c := Rind.X86_64.Cond.vg .ne)
    (fun j s' => PInv s₁ s' k ap np (wa fp 1) a n (tw s.vg.mem (wa fp 1)) (b i) q j) (fun j => j + 5 ≤ k)
    (fun j => decide (j + 5 < k)) (mulx4xi.innerTrace ap np (wa fp 1)) 4
    (fun j s' hI hR => inner_step s₁ k ap ap np (wa fp 1) (b i) q a n (tw s.vg.mem (wa fp 1)) ar1 p_9 p_8 p_bp
      (fun i hi => (keep1'.arr hfq arr.hap arr.sepA hi).trans (hA i hi))
      (fun i hi => (keep1'.arr hfq arr.hnp arr.sepN hi).trans (hN i hi)) hT1 hk4 j s' hI hR)
    ((k - 8) / 4) 3 s₁ hI1 (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  rw [show 3 + 4 * ((k - 8) / 4 + 1) = k - 1 by omega] at hI2
  have F2 := hI2.frame
  have keep2 : Keep s₀.vg.mem s₂.vg.mem (wa fp 1) k := keep1'.agree hI2.agree (by omega)
  have sk2 : ∀ j, j < 8 → j ≠ 1 → s₂.vg.mem.readW (wa fp (j + 1)) 64 = s₀.vg.mem.readW (wa fp (j + 1)) 64 :=
    fun j h1 h2 => slot_keep keep2 hfq h1 h2
  have h2 : s₂.vg.mem.readW (wa fp 2) 64 = wa tp (32 * i + 48) := by
    rw [show wa fp 2 = wa (wa fp 1) 1 from (wa1 fp 1).symm,
      hI2.agree.slotF (k := k) (i := 1) (by omega) hfq (by omega), pmem,
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega), readW_writeW_self]
  have hC : s₂.vg.mem.readW (wa fp (k + 9)) 64 = (BitVec.ofBool c).setWidth 64 := by
    rw [show wa fp (k + 9) = wa (wa fp 1) (k + 8) by rw [wa1],
      hI2.agree.twF (k := k) (i := k) (by omega) (le_refl _) hfq, pmem,
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega),
      readW_wa_ne (L := k + 9) _ hfq (by omega) (by omega) (by omega), readW_writeW_self]
  obtain ⟨cA, cN, cf, h14, h15', hcf, hlt, hsum⟩ := hI2.sum
  obtain ⟨s₃, hx3, oax, osi, odi, o10, o14, obp, ocf, omem, oF⟩ :=
    outerTail_ok s₂ k ap np tp rp argp fp cA cN X (wa tp (32 * i + 48)) (wa tp (32 * k + 16))
      ((BitVec.ofBool c).setWidth 64) cf (ar.frameX ((hF.trans (gF.mono (by decide))).trans (FrameX.of (pF.trans (F2.mono (by decide)))))) hk8
      ((F2.gpr .rsp (by decide)).trans ((pF.gpr .rsp (by decide)).trans ((gF.gpr .rsp (by decide)).trans
        ((g .rsp (by decide)).trans hrsp))))
      (by rw [hI2.rbx, wa1, show k - 1 + 9 + 1 = k + 9 by omega]) ((F2.gpr .rbp (by decide)).trans p_bp)
      (by rw [hI2.rdi, show (k - 1 - (k - 1)) / 4 = 0 by omega]; rfl)
      (by rw [hI2.rsi, show k - 1 + 1 = k by omega]) (by rw [hXv]; exact wa_neg8k0 ap k hk) h14 h15' hcf
      (by have := sk2 0 (by omega) (by omega); rw [Nat.zero_add] at this; rw [this, cx.s1]) h2
      (by rw [sk2 2 (by omega) (by omega), cx.s3]) hC
  rw [show wa fp (k + 8) = wa (wa fp 1) (k - 1 + 8) by rw [wa1, show k - 1 + 8 + 1 = k + 8 by omega]] at omem
  have eR : (wa tp (32 * i + 48)).toNat = tp.toNat + 8 * (32 * i + 48) := by simp only [wa]; bv_omega
  have eE : (wa tp (32 * k + 16)).toNat = tp.toNat + 8 * (32 * k + 16) := by simp only [wa]; bv_omega
  refine ⟨s₃, Exec.seq (Exec.block hxg) (Exec.seq (Exec.block hx1) (Exec.seq hx2 (Exec.block hx3))), ?_,
    ⟨(hF.trans (gF.mono (by decide))).trans (FrameX.of (pF.trans ((F2.mono (by decide)).trans (oF.mono (by decide))))), oax,
      ?_, osi, ?_, ?_, ?_, ⟨_, obp, ?_⟩, by rw [o14, omem]; simp only [tw, readW_writeW_self]⟩⟩
  · rw [eval_b ocf, eR, eE]; simp only [Option.some.injEq, decide_eq_decide]; omega
  · rw [odi]; congr 1
  · rw [oF.gpr .rcx (by decide), hI2.rcx, show k - 1 + 1 = k by omega]
  · rw [oF.gpr .rbx (by decide), hI2.rbx, wa1, show k - 1 + 9 + 1 = k + 9 by omega]
  · rw [omem]; exact keep2.writeT _ (by omega)
  -- The pass's arithmetic.
  have TV := tail_val (M := s₂.vg.mem) (fp := wa fp 1) (K := k - 1) (by omega)
    (topT cA cN ((BitVec.ofBool c).setWidth 64) cf).1
  rw [show k - 1 + 1 = k by omega, ← omem] at TV
  have TN := topTi_nat cA cN cf c hlt
  have H := tail_sum _ _ _ _ _ _ _ _ _ c.toNat (k - 1) hsum TN
  rw [show k - 1 + 1 = k by omega, ← TV] at H
  obtain ⟨m1, m2⟩ := mont_step (val a k) (val n k) _ _ (val b i) Q (b i).toNat q.toNat i (b i).isLt q.isLt
    H hV hQ
  exact ⟨m1, _, m2⟩

/-- The loop of outer passes' trace. -/
def outerTrace (ap np tp fp : Addr) (k : Nat) : List Leak := loopTrace (passTrace ap np tp fp k) 1 1 (k - 2)

/-- The loop of outer passes, from pass 1 to pass `k - 1`. -/
theorem outer_ok (s₀ : S) (k : Nat) (ap np tp rp argp fp X n0' : Addr) (a b n : Nat → BitVec 64)
    (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (hk : k < 2 ^ 29) (ar : MArr s₀ k ap np tp rp argp fp)
    (al : (fp.toNat + 8) % 16 = 0) (alT : tp.toNat % 16 = 0) (hrsp : s₀.vg.gpr .rsp = fp)
    (hA : ∀ i < k, s₀.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s₀.vg.mem.readW (wa np i) 64 = n i)
    (cx : Ctx s₀.vg.mem k tp fp X n0' b) (hXv : X = BitVec.ofNat 64 (2 ^ 64 - 8 * k))
    (hn0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0) (s₁ : S) (hI : OInv s₀ s₁ k ap np tp fp X a b n 1) :
    ∃ s', Exec I (.loop Rind.X86_64.Mulx4xInternal.pass (Rind.X86_64.Cond.vg .b)) s₁ (outerTrace ap np tp fp k) s' ∧
      OInv s₀ s' k ap np tp fp X a b n k := by
  obtain ⟨s', hx, hI'⟩ := loop_ok (body := Rind.X86_64.Mulx4xInternal.pass) (c := Rind.X86_64.Cond.vg .b)
    (fun i s => OInv s₀ s k ap np tp fp X a b n i) (fun i => i < k) (fun i => decide (i + 1 < k))
    (passTrace ap np tp fp k) 1
    (fun i s hI hi => outer_step s₀ k ap np tp rp argp fp X n0' a b n hk8 hk0 hk ar al alT hrsp hA hN cx hXv hn0
      i s hI hi)
    (k - 2) 1 s₁ hI (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  rw [show 1 + 1 * (k - 2 + 1) = k by omega] at hI'
  exact ⟨s', hx, hI'⟩

end rind.x86_64.mulx4xi
