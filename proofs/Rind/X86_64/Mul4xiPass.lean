module
public import Rind.X86_64.Mul4xiMul
public import Rind.X86_64.Mul4xOuter
public import Rind.X86_64.Mulx4xiProof
@[expose] public section

/-! # bn_mul4x_internal's passes, whole

The passes keep `bn_mul4x_mont`'s words (`f0`, `f1`, `passOut0`, `passOut`) and identity (`pass0_nat`, `pass_nat`,
`mont_step`), with `t` at the frame's word 9 (`T`). The first pass is `body0`, its loop of `first`, and `firstTail`,
storing each word as it comes (`CInv`); each later pass gathers its row's entry, then runs `outerHead`, its loop of
`inner`, and `outerTail`, each block storing the word the block before left in `rdi` (`DInv`). A pass leaves `t`'s
words below `k` in memory, its top bit in `rdi`, and its top word in `r13` (`PassInv`); the next pass stores that bit
over `t`'s top word. Memory past the routine's first block changes only in `t` (`Agree` at `k + 1`). -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x

set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 512

namespace rind.x86_64.mul4xi

/-! ## Offsets and addresses -/

/-- What `r15` holds before word `m` of a pass: `8m - 8k`, from `a`'s end to its word `m`. -/
def nOff (k m : Nat) : BitVec 64 := BitVec.ofNat 64 (18446744073709551616 - 8 * (k - m))

theorem wa_nOff (p : Addr) (k m : Nat) (hm : m ≤ k) (hk : k < 2 ^ 29) : wa p k + nOff k m * 1#64 = wa p m := by
  simp only [wa, nOff]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem nOff_add (k m : Nat) (h : m + 4 ≤ k) (hk : k < 2 ^ 29) : nOff k m + 32 = nOff k (m + 4) := by
  apply BitVec.eq_of_toNat_eq; simp [nOff]; omega

theorem nOff_self (k : Nat) : nOff k k = 0 := by
  apply BitVec.eq_of_toNat_eq; simp [nOff]

theorem nOff_ne (k m : Nat) (hm : m ≤ k) (hk : k < 2 ^ 29) : (!(nOff k m == 0)) = decide (m < k) := by
  by_cases h : m = k
  · subst h; simp [nOff_self]
  · have hne : nOff k m ≠ 0 := by
      intro e; have := congrArg BitVec.toNat e; simp [nOff] at this; omega
    have h1 : (nOff k m == 0) = false := by simpa using hne
    rw [h1, Bool.not_false]; exact (decide_eq_true (by omega)).symm

theorem nOff4 (k : Nat) (hk : k < 2 ^ 29) (hk8 : 8 ≤ k) :
    BitVec.ofNat 64 (18446744073709551616 - 8 * k) + BitVec.ofNat 64 32 = nOff k 4 := by
  apply BitVec.eq_of_toNat_eq; simp [nOff]; omega

theorem w9' (fp : Addr) (i c : Nat) (h : c = i + 9) : wa fp c = wa (wa fp 9) i := by
  subst h; simp only [wa]; bv_omega

/-! ## Memory -/

/-- A frame slot below `t` keeps its value while only `t` changes. -/
theorem _root_.rind.x86_64.mul4x.Agree.slot9 {M₀ M : Mem} {fp : Addr} {j k i : Nat} (h : Agree M₀ M (wa fp 9) j) (hj : j ≤ k + 1)
    (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64) (hi : i < 9) : M.readW (wa fp i) 64 = M₀.readW (wa fp i) 64 :=
  readW_agree h fun b hb => by simp only [wa]; bv_omega

theorem _root_.rind.x86_64.mul4x.Agree.read128 {M₀ M : Mem} {tp x : Addr} {j : Nat} (h : Agree M₀ M tp j)
    (hx : ∀ c < 16, 8 * j ≤ (x + BitVec.ofNat 64 c - tp).toNat) : M.readW x 128 = M₀.readW x 128 := by
  simp only [Mem.readW]; congr 1; apply read_congr; intro c hc; exact h _ (hx c (by omega))

/-- A row's entry's 16 bytes lie past `t`. -/
theorem row_away9 (tp fp : Addr) (k i m c : Nat) (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64)
    (oT1 : tp.toNat + 256 * k ≤ 2 ^ 64) (oT2 : tp.toNat + 256 * k ≤ fp.toNat ∨ fp.toNat + (8 * k + 344) ≤ tp.toNat)
    (hi : i < k) (hm : m < 16) (hc : c < 16) :
    8 * (k + 1) ≤ (wa tp (32 * i + 2 * m) + BitVec.ofNat 64 c - wa fp 9).toNat := by
  have e1 : (wa tp (32 * i + 2 * m) + BitVec.ofNat 64 c).toNat = tp.toNat + 8 * (32 * i + 2 * m) + c := by
    simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have e3 : (wa fp 9).toNat = fp.toNat + 72 := by
    simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  simp only [BitVec.toNat_sub, e1, e3]; omega

/-- A mask's 16 bytes lie past `t`. -/
theorem mask_away9 (fp : Addr) (k m c : Nat) (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64) (hm : m < 16)
    (hc : c < 16) : 8 * (k + 1) ≤ (wa fp (k + 11 + 2 * m) + BitVec.ofNat 64 c - wa fp 9).toNat := by
  have e1 : (wa fp (k + 11 + 2 * m) + BitVec.ofNat 64 c).toNat = fp.toNat + 8 * (k + 11 + 2 * m) + c := by
    simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have e3 : (wa fp 9).toNat = fp.toNat + 72 := by
    simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  simp only [BitVec.toNat_sub, e1, e3]; omega

/-- A read keeps its value past a word's write its bytes miss. -/
theorem readW_skip {M : Mem} {a x : Addr} {w : Nat} (v : BitVec 64)
    (h : ∀ c < w / 8, 8 ≤ (x + BitVec.ofNat 64 c - a).toNat) : (M.writeW a v).readW x w = M.readW x w := by
  simp only [Mem.readW]; congr 1; apply read_congr; intro c hc
  exact mulx4xi.writeW_other _ _ _ _ (by simp only [Nat.reduceDiv]; exact h c hc)

/-- A byte of an array apart from the frame lies apart from its slot `sl`. -/
theorem away_bytes {x p fp : Addr} {k len sl o : Nat} (hx : x.toNat = p.toNat + o) (hp : p.toNat + len ≤ 2 ^ 64)
    (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64)
    (sep : p.toNat + len ≤ fp.toNat ∨ fp.toNat + (8 * k + 344) ≤ p.toNat) (hs : sl ≤ k + 42) (c : Nat)
    (hc : o + c < len) : 8 ≤ (x + BitVec.ofNat 64 c - wa fp sl).toNat := by
  have e := mulx4xi.wa_toNat fp sl (by omega)
  have ex : (x + BitVec.ofNat 64 c).toNat = p.toNat + o + c := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hx]; omega
  simp only [BitVec.toNat_sub, ex, e]; omega

/-- A byte of the frame's word `i` lies apart from its slot `sl`. -/
theorem frame_bytes {fp : Addr} {k i sl c : Nat} (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64)
    (hi : 8 * i + c < 8 * k + 344) (hs : sl ≤ k + 42) (hne : 8 * sl + 8 ≤ 8 * i ∨ 8 * i + c + 8 ≤ 8 * sl) :
    8 ≤ (wa fp i + BitVec.ofNat 64 c - wa fp sl).toNat := by
  have e := mulx4xi.wa_toNat fp sl (by omega)
  have ex : (wa fp i + BitVec.ofNat 64 c).toNat = fp.toNat + 8 * i + c := by
    simp only [wa, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  simp only [BitVec.toNat_sub, ex, e]; omega

/-- The writes past four words of `t` stored from word `j`, as the chain's words. -/
theorem words4 {M : Mem} {T : Addr} {k j : Nat} {g : Nat → BitVec 64} (htp : T.toNat + 8 * (k + 3) ≤ 2 ^ 64)
    (hj : j + 4 ≤ k + 3) (hst : ∀ i < j, M.readW (wa T i) 64 = g i) :
    ∀ i < j + 4, ((((M.writeW (wa T j) (g j)).writeW (wa T (j + 1)) (g (j + 1))).writeW (wa T (j + 2))
      (g (j + 2))).writeW (wa T (j + 3)) (g (j + 3))).readW (wa T i) 64 = g i := by
  intro i hi
  rcases (by omega : i < j ∨ i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 3) with h | rfl | rfl | rfl | rfl
  · rw [readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_tp_ne _ htp (by omega) (by omega) (by omega),
      readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_tp_ne _ htp (by omega) (by omega) (by omega)]
    exact hst i h
  · rw [readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_tp_ne _ htp (by omega) (by omega) (by omega),
      readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_writeW_self]
  · rw [readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_tp_ne _ htp (by omega) (by omega) (by omega),
      readW_writeW_self]
  · rw [readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_writeW_self]
  · rw [readW_writeW_self]

theorem agree4 (M : Mem) (T : Addr) (j : Nat) (w0 w1 w2 w3 : BitVec 64) :
    Agree M ((((M.writeW (wa T j) w0).writeW (wa T (j + 1)) w1).writeW (wa T (j + 2)) w2).writeW
      (wa T (j + 3)) w3) T (j + 4) :=
  ((((Agree.refl M T j).writeW w0).writeW w1).writeW w2).writeW w3

theorem t9_bounds {fp : Addr} {k : Nat} (hfp : fp.toNat + (8 * k + 344) ≤ 2 ^ 64) :
    (wa fp 9).toNat = fp.toNat + 72 ∧ (wa fp 9).toNat + 8 * (k + 3) ≤ 2 ^ 64 := by
  have e := mulx4xi.wa_toNat fp 9 (by omega)
  exact ⟨e, by omega⟩

/-! ## The first pass's loop -/

/-- The first pass's loop before its block at word `j`: the carries in, the words stored below `j`, and memory from
`j` on as `s₁` left it. -/
structure CInv (s₁ s : S) (k : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (f : Nat → C → BitVec 64 × C)
    (c₀ : C) (j : Nat) : Prop where
  j1 : 1 ≤ j
  frame : Frame s₁ s [.rax, .rdx, .rdi, .rcx, .r10, .r11, .r13, .r14, .r15]
  r15 : s.vg.gpr .r15 = nOff k (j + 3)
  rcx : s.vg.gpr .rcx = wa np (j + 3)
  r14 : s.vg.gpr .r14 = wa fp (j + 8)
  r10 : s.vg.gpr .r10 = (carries f c₀ j).1
  r13 : s.vg.gpr .r13 = (carries f c₀ j).2
  rax : s.vg.gpr .rax = a (j + 1)
  agree : Agree s₁.vg.mem s.vg.mem (wa fp 9) j
  words : ∀ i < j, s.vg.mem.readW (wa (wa fp 9) i) 64 = stored f c₀ i

set_option maxHeartbeats 4000000 in
theorem first_iter (s₁ : S) (k : Nat) (ap np tp rp argp fp b q : Addr) (a n : Nat → BitVec 64) (c₀ : C)
    (hk : k < 2 ^ 29) (ar : mulx4xi.MArr s₁ k ap np tp rp argp fp)
    (hrsi : s₁.vg.gpr .rsi = wa ap k) (hrbx : s₁.vg.gpr .rbx = b) (hrbp : s₁.vg.gpr .rbp = q)
    (hA : ∀ i < k, s₁.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s₁.vg.mem.readW (wa np i) 64 = n i)
    (j : Nat) (s : S) (hI : CInv s₁ s k ap np fp a (f0 a n b q) c₀ j) (hR : j + 7 ≤ k) :
    ∃ s', Exec I (.block Rind.X86_64.Mul4xInternal.first) s (mul4xi.firstTrace ap np fp j) s' ∧
      I.eval (Rind.X86_64.Cond.vg .ne) s' = some (decide (j + 7 < k)) ∧
      CInv s₁ s' k ap np fp a (f0 a n b q) c₀ (j + 4) := by
  have hF := hI.frame
  have hfp := ar.hfp
  obtain ⟨oA1, oA2⟩ := ar.oA
  obtain ⟨oN1, oN2⟩ := ar.oN
  obtain ⟨e9, htp⟩ := t9_bounds (k := k) hfp
  have sA : ap.toNat + 8 * k ≤ (wa fp 9).toNat ∨ (wa fp 9).toNat + 8 * (k + 3) ≤ ap.toNat := by omega
  have sN : np.toNat + 8 * k ≤ (wa fp 9).toNat ∨ (wa fp 9).toNat + 8 * (k + 3) ≤ np.toNat := by omega
  obtain ⟨s', hx, o10, o13, oax, odi, ocx, o14, o15, ozf, omem, oF⟩ :=
    mul4xi.first_ok s j k ap np tp rp argp fp b q _ _ (nOff k (j + 3)) a n hR (ar.frameX (FrameX.of hF))
      ((hF.gpr .rsi (by decide)).trans hrsi) (wa_nOff ap k (j + 3) (by omega) hk) hI.r15 hI.rcx hI.r14
      ((hF.gpr .rbx (by decide)).trans hrbx) ((hF.gpr .rbp (by decide)).trans hrbp) hI.r10 hI.r13 hI.rax
      (fun i hi => (hI.agree.arr (by omega) htp oA1 sA hi).trans (hA i hi))
      (fun i hi => (hI.agree.arr (by omega) htp oN1 sN hi).trans (hN i hi))
  rw [nOff_add k (j + 3) (by omega) hk] at o15 ozf
  rw [w9' fp j (j + 9) rfl, w9' fp (j + 1) (j + 10) (by omega), w9' fp (j + 2) (j + 11) (by omega),
    w9' fp (j + 3) (j + 12) (by omega)] at omem
  refine ⟨s', Exec.block hx, ?_, ⟨by omega, hF.trans oF, o15, ocx, o14, o10, o13, oax, ?_, ?_⟩⟩
  · rw [eval_ne ozf, nOff_ne k (j + 3 + 4) (by omega) hk]
  · rw [omem]; exact hI.agree.trans (agree4 _ _ _ _ _ _ _) (by omega)
  · rw [omem]; exact words4 (g := stored (f0 a n b q) c₀) htp (by omega) hI.words

/-! ## An outer pass's loop -/

/-- An outer pass's loop before its block at word `i + 1`: the carries in, the word `i` the last block left in
`rdi`, the words stored below `i`, and memory from `i` on as `s₁` left it. -/
structure DInv (s₁ s : S) (k : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (f : Nat → C → BitVec 64 × C)
    (c₀ : C) (i : Nat) : Prop where
  frame : Frame s₁ s [.rax, .rdx, .rdi, .rcx, .r10, .r11, .r13, .r14, .r15]
  r15 : s.vg.gpr .r15 = nOff k (i + 4)
  rcx : s.vg.gpr .rcx = wa np (i + 4)
  r14 : s.vg.gpr .r14 = wa fp (i + 9)
  r10 : s.vg.gpr .r10 = (carries f c₀ (i + 1)).1
  r13 : s.vg.gpr .r13 = (carries f c₀ (i + 1)).2
  rax : s.vg.gpr .rax = a (i + 2)
  rdi : s.vg.gpr .rdi = stored f c₀ i
  agree : Agree s₁.vg.mem s.vg.mem (wa fp 9) i
  words : ∀ m < i, s.vg.mem.readW (wa (wa fp 9) m) 64 = stored f c₀ m

set_option maxHeartbeats 4000000 in
theorem inner_iter (s₁ : S) (k : Nat) (ap np tp rp argp fp b q : Addr) (a n t : Nat → BitVec 64) (c₀ : C)
    (hk : k < 2 ^ 29) (ar : mulx4xi.MArr s₁ k ap np tp rp argp fp)
    (hrsi : s₁.vg.gpr .rsi = wa ap k) (hrbx : s₁.vg.gpr .rbx = b) (hrbp : s₁.vg.gpr .rbp = q)
    (hA : ∀ i < k, s₁.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s₁.vg.mem.readW (wa np i) 64 = n i)
    (hT : ∀ i < k, s₁.vg.mem.readW (wa (wa fp 9) i) 64 = t i)
    (i : Nat) (s : S) (hI : DInv s₁ s k ap np fp a (f1 a n t b q) c₀ i) (hR : i + 8 ≤ k) :
    ∃ s', Exec I (.block Rind.X86_64.Mul4xInternal.inner) s (mul4xi.innerTrace ap np fp (i + 1)) s' ∧
      I.eval (Rind.X86_64.Cond.vg .ne) s' = some (decide (i + 8 < k)) ∧
      DInv s₁ s' k ap np fp a (f1 a n t b q) c₀ (i + 4) := by
  have hF := hI.frame
  have hfp := ar.hfp
  obtain ⟨oA1, oA2⟩ := ar.oA
  obtain ⟨oN1, oN2⟩ := ar.oN
  obtain ⟨e9, htp⟩ := t9_bounds (k := k) hfp
  have sA : ap.toNat + 8 * k ≤ (wa fp 9).toNat ∨ (wa fp 9).toNat + 8 * (k + 3) ≤ ap.toNat := by omega
  have sN : np.toNat + 8 * k ≤ (wa fp 9).toNat ∨ (wa fp 9).toNat + 8 * (k + 3) ≤ np.toNat := by omega
  have rT : ∀ m, i ≤ m → m < k → s.vg.mem.readW (wa (wa fp 9) m) 64 = t m := fun m h1 h2 =>
    (hI.agree.tp (k := k) h1 (by omega) htp).trans (hT m h2)
  obtain ⟨s', hx, o10, o13, oax, odi, ocx, o14, o15, ozf, omem, oF⟩ :=
    mul4xi.inner_ok s (i + 1) k ap np tp rp argp fp b q _ _ (nOff k (i + 4)) _ (t (i + 2)) (t (i + 3)) (t (i + 4))
      (t (i + 5)) a n (by omega) (ar.frameX (FrameX.of hF))
      ((hF.gpr .rsi (by decide)).trans hrsi) (wa_nOff ap k (i + 4) (by omega) hk) hI.r15 hI.rcx hI.r14
      ((hF.gpr .rbx (by decide)).trans hrbx) ((hF.gpr .rbp (by decide)).trans hrbp) hI.rdi hI.r10 hI.r13 hI.rax
      (fun m hm => (hI.agree.arr (by omega) htp oA1 sA hm).trans (hA m hm))
      (fun m hm => (hI.agree.arr (by omega) htp oN1 sN hm).trans (hN m hm))
      (by rw [w9' fp (i + 2) (i + 1 + 10) (by omega)]; exact rT _ (by omega) (by omega))
      (by rw [w9' fp (i + 3) (i + 1 + 11) (by omega)]; exact rT _ (by omega) (by omega))
      (by rw [w9' fp (i + 4) (i + 1 + 12) (by omega)]; exact rT _ (by omega) (by omega))
      (by rw [w9' fp (i + 5) (i + 1 + 13) (by omega)]; exact rT _ (by omega) (by omega))
  rw [nOff_add k (i + 4) (by omega) hk] at o15 ozf
  rw [w9' fp i (i + 1 + 8) (by omega), w9' fp (i + 1) (i + 1 + 9) (by omega),
    w9' fp (i + 2) (i + 1 + 10) (by omega), w9' fp (i + 3) (i + 1 + 11) (by omega)] at omem
  refine ⟨s', Exec.block hx, ?_, ⟨hF.trans oF, o15, ocx, o14, o10, o13, oax, odi, ?_, ?_⟩⟩
  · rw [eval_ne ozf, nOff_ne k (i + 4 + 4) (by omega) hk]
  · rw [omem]; exact hI.agree.trans (agree4 _ _ _ _ _ _ _) (by omega)
  · rw [omem]; exact words4 (g := stored (f1 a n t b q) c₀) htp (by omega) hI.words

/-! ## The passes -/

/-- What the passes read, as the routine's first block leaves memory: `a`, `n`, the slots, and each row's entry
gathered by the masks. -/
structure Reads (M : Mem) (k : Nat) (ap np tp rp fp : Addr) (a b n : Nat → BitVec 64) : Prop where
  hA : ∀ i < k, M.readW (wa ap i) 64 = a i
  hN : ∀ i < k, M.readW (wa np i) 64 = n i
  s3 : M.readW (wa fp 3) 64 = wa tp (32 * k + 16)
  s8 : M.readW (wa fp 8) 64 = rp
  hG : ∀ i < k, mulx4xi.gsel (mulx4xi.rowR M tp (32 * i)) (mulx4xi.maskK M fp k) = b i

/-- The passes before pass `i`, from the state `sb` the first block leaves: the words `t` the passes so far left,
`t`'s top bit in `rdi` and its top word in `r13`, with their bound and value, and the row pointer at row `i`. -/
structure PassInv (sb s : S) (k : Nat) (ap np tp fp : Addr) (a b n : Nat → BitVec 64) (i : Nat) : Prop where
  frame : FrameX sb s [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15]
  rax : s.vg.gpr .rax = a 0
  rcx : s.vg.gpr .rcx = np
  r14 : s.vg.gpr .r14 = wa fp (k + 9)
  r12 : s.vg.gpr .r12 = wa tp (32 * i + 16)
  r15 : s.vg.gpr .r15 = 0
  rbp : 2 ≤ i → s.vg.gpr .rbp = n (k - 1)
  agree : Agree sb.vg.mem s.vg.mem (wa fp 9) (k + 1)
  words : ∃ t : Nat → BitVec 64, (∀ j < k, s.vg.mem.readW (wa (wa fp 9) j) 64 = t j) ∧ s.vg.gpr .rdi = t k ∧
    s.vg.gpr .r13 = t (k - 1) ∧ val t (k + 1) < val a k + val n k ∧
    ∃ Q, 2 ^ (64 * i) * val t (k + 1) = val a k * val b i + Q * val n k

theorem pass0_arith (a b n : Nat → BitVec 64) (n0' q : BitVec 64) (k : Nat) (hk : 1 ≤ k)
    (hq : q = n0' * (mulLo (a 0) (b 0), mulHi (a 0) (b 0)).1)
    (hn0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0) (hpos : 0 < val a k + val n k) :
    val (passOut0 (f0 a n (b 0) q) ((mulLo (a 0) (b 0), mulHi (a 0) (b 0)).2,
        (mac (n 0) q (mulLo (a 0) (b 0), mulHi (a 0) (b 0)).1).2) k) (k + 1) < val a k + val n k ∧
      ∃ Q, 2 ^ (64 * 1) * val (passOut0 (f0 a n (b 0) q) ((mulLo (a 0) (b 0), mulHi (a 0) (b 0)).2,
        (mac (n 0) q (mulLo (a 0) (b 0), mulHi (a 0) (b 0)).1).2) k) (k + 1) = val a k * val b 1 + Q * val n k := by
  subst hq
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hP := pass0_nat a n (b 0) (n0' * (mulLo (a 0) (b 0), mulHi (a 0) (b 0)).1) K
    (mac_q (n 0) n0' (mulLo (a 0) (b 0), mulHi (a 0) (b 0)).1 hn0)
  rw [← Nat.zero_add (val a (K + 1) * _)] at hP
  obtain ⟨m1, m2⟩ := mont_step (val a (K + 1)) (val n (K + 1)) 0 _ 0 0 (b 0).toNat _ 0
    (b 0).isLt (BitVec.isLt _) hP hpos (by simp)
  exact ⟨m1, _, m2⟩

theorem outer_arith (a b n t : Nat → BitVec 64) (n0' q : BitVec 64) (k i : Nat) (hk : 1 ≤ k)
    (hq : q = n0' * (mac (a 0) (b i) (t 0)).1)
    (hn0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0) (hV : val t (k + 1) < val a k + val n k)
    (hQ : ∃ Q, 2 ^ (64 * i) * val t (k + 1) = val a k * val b i + Q * val n k) :
    val (passOut (f1 a n t (b i) q) ((mac (a 0) (b i) (t 0)).2, (mac (n 0) q (mac (a 0) (b i) (t 0)).1).2) k (t k))
        (k + 1) < val a k + val n k ∧
      ∃ Q, 2 ^ (64 * (i + 1)) * val (passOut (f1 a n t (b i) q) ((mac (a 0) (b i) (t 0)).2,
        (mac (n 0) q (mac (a 0) (b i) (t 0)).1).2) k (t k)) (k + 1) = val a k * val b (i + 1) + Q * val n k := by
  subst hq
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hP := pass_nat a n t (b i) (n0' * (mac (a 0) (b i) (t 0)).1) K (mac_q (n 0) n0' (mac (a 0) (b i) (t 0)).1 hn0)
  obtain ⟨h1, h2⟩ := mont_step (val a (K + 1)) (val n (K + 1)) (val t (K + 1 + 1)) _ (val b i)
    Q (b i).toNat _ i (b i).isLt (BitVec.isLt _) hP hV hQ
  exact ⟨h1, _, by rw [h2]; rfl⟩

def firstLoopTrace (ap np fp : Addr) (k : Nat) : List Leak := loopTrace (mul4xi.firstTrace ap np fp) 4 1 ((k - 8) / 4)

set_option maxHeartbeats 4000000 in
/-- The first pass: `body0`, its loop of `first`, and `firstTail`. -/
theorem pass0_run (s : S) (k : Nat) (ap np tp rp argp fp E n0' : Addr) (a b n : Nat → BitVec 64)
    (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (hk : k < 2 ^ 29) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hrsi : s.vg.gpr .rsi = ap) (hrbx : s.vg.gpr .rbx = b 0) (hrcx : s.vg.gpr .rcx = np)
    (hrsp : s.vg.gpr .rsp = fp) (hrdi : s.vg.gpr .rdi = rp) (hr8 : s.vg.gpr .r8 = wa fp 5)
    (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k)) (hr13 : s.vg.gpr .r13 = E) (hr12 : s.vg.gpr .r12 = wa tp 48)
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (h5 : s.vg.mem.readW (wa fp 5) 64 = n0')
    (hn0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0) (hpos : 0 < val a k + val n k) :
    ∃ sb s₂ s₃, Exec I (.block Rind.X86_64.Mul4xInternal.body0) s (mul4xi.body0Trace ap np fp) sb ∧
      Exec I (.loop (.block Rind.X86_64.Mul4xInternal.first) (Rind.X86_64.Cond.vg .ne)) sb
        (firstLoopTrace ap np fp k) s₂ ∧
      Exec I (.block Rind.X86_64.Mul4xInternal.firstTail) s₂ (mul4xi.firstTailTrace ap np fp (k - 3)) s₃ ∧
      (∃ w : BitVec 64, sb.vg.mem = ((s.vg.mem.writeW (wa fp 3) E).writeW (wa fp 8) rp).writeW (wa fp 9) w) ∧
      Frame s sb [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] ∧
      sb.vg.gpr .rsi = wa ap k ∧ sb.vg.gpr .r9 = BitVec.ofNat 64 (18446744073709551616 - 8 * k) ∧
      sb.vg.gpr .r8 = n0' ∧ PassInv sb s₃ k ap np tp fp a b n 1 := by
  have hfp := ar.hfp
  obtain ⟨oA1, oA2⟩ := ar.oA
  obtain ⟨oN1, oN2⟩ := ar.oN
  obtain ⟨e9, htp⟩ := t9_bounds (k := k) hfp
  have sA : ap.toNat + 8 * k ≤ (wa fp 9).toNat ∨ (wa fp 9).toNat + 8 * (k + 3) ≤ ap.toNat := by omega
  have sN : np.toNat + 8 * k ≤ (wa fp 9).toNat ∨ (wa fp 9).toNat + 8 * (k + 3) ≤ np.toNat := by omega
  have hA0 : s.vg.mem.readW ap 64 = a 0 := by have := hA 0 (by omega); rwa [wa_zero] at this
  have hN0 : s.vg.mem.readW np 64 = n 0 := by have := hN 0 (by omega); rwa [wa_zero] at this
  obtain ⟨sb, hx1, p10, p13, pax, pdi, psi, p9, p15, pcx, p14, pbx, pbp, p8, pmem, pF⟩ :=
    mul4xi.body0_ok s k ap np tp rp argp fp E n0' a n (b 0) ar hk hk8 hrsi hrbx hrcx hrsp hrdi hr8 hr9 hr13 hA hN
      hA0 hN0 h5
  let q : BitVec 64 := n0' * (mulLo (a 0) (b 0), mulHi (a 0) (b 0)).1
  let c₀ : C := ((mulLo (a 0) (b 0), mulHi (a 0) (b 0)).2, (mac (n 0) q (mulLo (a 0) (b 0), mulHi (a 0) (b 0)).1).2)
  let f := f0 a n (b 0) q
  have ar1 := ar.frameX (FrameX.of pF)
  have skip : ∀ (M : Mem) (p : Addr) (sl i : Nat) (v : BitVec 64), p.toNat + 8 * k ≤ 2 ^ 64 →
      (p.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + (8 * k + 344) ≤ p.toNat) → sl ≤ 9 → i < k →
      (M.writeW (wa fp sl) v).readW (wa p i) 64 = M.readW (wa p i) 64 := fun M p sl i v o1 o2 hs hi =>
    readW_skip v fun c hc => away_bytes (sl := sl) (mulx4xi.wa_toNat p i (by omega)) o1 hfp o2 (by omega) c (by omega)
  have hAb : ∀ i < k, sb.vg.mem.readW (wa ap i) 64 = a i := fun i hi => by
    rw [pmem, skip _ _ 9 i _ oA1 oA2 (by omega) hi, skip _ _ 8 i _ oA1 oA2 (by omega) hi,
      skip _ _ 3 i _ oA1 oA2 (by omega) hi]
    exact hA i hi
  have hNb : ∀ i < k, sb.vg.mem.readW (wa np i) 64 = n i := fun i hi => by
    rw [pmem, skip _ _ 9 i _ oN1 oN2 (by omega) hi, skip _ _ 8 i _ oN1 oN2 (by omega) hi,
      skip _ _ 3 i _ oN1 oN2 (by omega) hi]
    exact hN i hi
  have hI1 : CInv sb sb k ap np fp a f c₀ 1 := by
    refine ⟨le_refl _, Frame.refl _ _, p15, pcx, p14, p10, p13, pax, Agree.refl _ _ _, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [wa_zero, pmem, readW_writeW_self]; rfl
  obtain ⟨s₂, hx2, hI2⟩ := loop_ok (body := .block Rind.X86_64.Mul4xInternal.first)
    (c := Rind.X86_64.Cond.vg .ne)
    (fun j s => CInv sb s k ap np fp a f c₀ j) (fun j => j + 7 ≤ k) (fun j => decide (j + 7 < k))
    (mul4xi.firstTrace ap np fp) 4
    (fun j s' hI hR => first_iter sb k ap np tp rp argp fp (b 0) q a n c₀ hk ar1 psi pbx pbp hAb hNb j s' hI hR)
    ((k - 8) / 4) 1 sb hI1 (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  rw [show 1 + 4 * ((k - 8) / 4 + 1) = k - 3 by omega] at hI2
  have F2 := hI2.frame
  have ar2 := ar1.frameX (FrameX.of F2)
  have hX : wa ap (k - 3 + 3) + BitVec.ofNat 64 (18446744073709551616 - 8 * k) * 1#64 = ap := by
    rw [show k - 3 + 3 = k by omega]; exact mulx4xi.wa_neg8k0 ap k hk
  have hXn : wa np (k - 3 + 3) + BitVec.ofNat 64 (18446744073709551616 - 8 * k) * 1#64 = np := by
    rw [show k - 3 + 3 = k by omega]; exact mulx4xi.wa_neg8k0 np k hk
  obtain ⟨s₃, hx3, oax, odi, o13, ocx, o14, omem, oF⟩ :=
    mul4xi.firstTail_ok s₂ (k - 3) k ap np tp rp argp fp (b 0) q _ _ _ a n (by omega) (by omega) ar2
      (by rw [F2.gpr .rsi (by decide), psi, show k - 3 + 3 = k by omega]) ((F2.gpr .r9 (by decide)).trans p9) hX
      hXn hI2.rcx hI2.r14 ((F2.gpr .rbx (by decide)).trans pbx) ((F2.gpr .rbp (by decide)).trans pbp) hI2.r10
      hI2.r13 hI2.rax (fun i hi => (hI2.agree.arr (by omega) htp oA1 sA hi).trans (hAb i hi))
      (fun i hi => (hI2.agree.arr (by omega) htp oN1 sN hi).trans (hNb i hi))
      (by have := (hI2.agree.arr (by omega) htp oA1 sA (i := 0) (by omega)).trans (hAb 0 (by omega))
          rwa [wa_zero] at this)
  rw [w9' fp (k - 3) (k - 3 + 9) rfl, w9' fp (k - 3 + 1) (k - 3 + 10) (by omega),
    w9' fp (k - 3 + 2) (k - 3 + 11) (by omega)] at omem
  have PA := pass0_arith a b n n0' q k (by omega) rfl hn0 hpos
  refine ⟨sb, s₂, s₃, Exec.block hx1, hx2, Exec.block hx3, ⟨_, pmem⟩, pF, psi, p9, p8,
    ⟨FrameX.of ((F2.mono (by decide)).trans (oF.mono (by decide))), oax, ocx, ?_, ?_, ?_, fun h => absurd h (by omega),
      ?_, ⟨passOut0 f c₀ k, ?_, ?_, ?_, PA⟩⟩⟩
  · rw [o14, show k - 3 + 12 = k + 9 by omega]
  · rw [oF.gpr .r12 (by decide), F2.gpr .r12 (by decide), pF.gpr .r12 (by decide), hr12]
  · rw [oF.gpr .r15 (by decide), hI2.r15, show k - 3 + 3 = k by omega, nOff_self]
  · rw [omem]
    exact (hI2.agree.mono (by omega)).trans ((((Agree.refl _ _ (k + 1)).writeW_below _ (by omega)).writeW_below _
      (by omega)).writeW_below _ (by omega)) (le_refl _)
  · intro i hi
    rw [omem]
    rcases (by omega : i < k - 3 ∨ i = k - 3 ∨ i = k - 3 + 1 ∨ i = k - 3 + 2) with h | rfl | rfl | rfl
    · rw [readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_tp_ne _ htp (by omega) (by omega) (by omega),
        readW_tp_ne _ htp (by omega) (by omega) (by omega), hI2.words i h]
      simp only [passOut0, show i + 1 < k by omega, ↓reduceIte]
    · rw [readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_tp_ne _ htp (by omega) (by omega) (by omega),
        readW_writeW_self]
      simp only [passOut0, show k - 3 + 1 < k by omega, ↓reduceIte]; rfl
    · rw [readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_writeW_self]
      simp only [passOut0, show k - 3 + 1 + 1 < k by omega, ↓reduceIte]; rfl
    · rw [readW_writeW_self]
      simp only [passOut0, show ¬ k - 3 + 2 + 1 < k by omega, show k - 3 + 2 + 1 = k by omega, Nat.lt_irrefl, ↓reduceIte,
        show k - 1 = k - 3 + 1 + 1 by omega]; rfl
  · rw [odi]
    simp only [passOut0, show ¬ k + 1 < k by omega, show ¬ k + 1 = k by omega, ↓reduceIte,
      show k - 1 = k - 3 + 1 + 1 by omega]; rfl
  · rw [o13]
    simp only [passOut0, show k - 1 = k - 3 + 1 + 1 by omega, show ¬ k - 3 + 1 + 1 + 1 < k by omega,
      show k - 3 + 1 + 1 + 1 = k by omega, Nat.lt_irrefl, ↓reduceIte]; rfl

/-- An outer pass's trace. -/
def passTrace (ap np tp fp : Addr) (k i : Nat) : List Leak :=
  mul4xi.gatherTrace tp fp k i ++ (mul4xi.outerHeadTrace ap np fp k ++
    (loopTrace (fun j => mul4xi.innerTrace ap np fp (j + 1)) 4 0 ((k - 8) / 4) ++
      mul4xi.outerTailTrace ap np fp (k - 4 + 1)))

set_option maxHeartbeats 8000000 in
/-- Outer pass `i`: the gather, `outerHead`, its loop of `inner`, and `outerTail`. -/
theorem outer_iter (sb : S) (k : Nat) (ap np tp rp argp fp n0' : Addr) (a b n : Nat → BitVec 64)
    (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (hk : k < 2 ^ 29) (ar : mulx4xi.MArr sb k ap np tp rp argp fp)
    (al : (fp.toNat + 8) % 16 = 0) (alT : tp.toNat % 16 = 0)
    (hrsi : sb.vg.gpr .rsi = wa ap k) (hr9 : sb.vg.gpr .r9 = BitVec.ofNat 64 (18446744073709551616 - 8 * k))
    (hr8 : sb.vg.gpr .r8 = n0') (hrsp : sb.vg.gpr .rsp = fp) (cx : Reads sb.vg.mem k ap np tp rp fp a b n)
    (hn0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0)
    (i : Nat) (s : S) (hI : PassInv sb s k ap np tp fp a b n i) (hi : i < k) :
    ∃ s', Exec I Rind.X86_64.Mul4xInternal.pass s (passTrace ap np tp fp k i) s' ∧
      I.eval (Rind.X86_64.Cond.vg .b) s' = some (decide (i + 1 < k)) ∧
      PassInv sb s' k ap np tp fp a b n (i + 1) := by
  obtain ⟨hF, hax, hcx, h14, h12, -, -, hag, t, ht, hdi, -, hV, hQ⟩ := hI
  have hfp := ar.hfp
  obtain ⟨oA1, oA2⟩ := ar.oA
  obtain ⟨oN1, oN2⟩ := ar.oN
  obtain ⟨oT1, oT2⟩ := ar.oT
  obtain ⟨e9, htp⟩ := t9_bounds (k := k) hfp
  have sA : ap.toNat + 8 * k ≤ (wa fp 9).toNat ∨ (wa fp 9).toNat + 8 * (k + 3) ≤ ap.toNat := by omega
  have sN : np.toNat + 8 * k ≤ (wa fp 9).toNat ∨ (wa fp 9).toNat + 8 * (k + 3) ≤ np.toNat := by omega
  have ar' := ar.frameX hF
  have g : ∀ r, r ∉ [Reg.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] →
      s.vg.gpr r = sb.vg.gpr r := hF.gpr
  -- The gather.
  obtain ⟨sg, hxg, g_bx, g_12, g_mem, gF⟩ :=
    mul4xi.gather_ok s k i ap np tp rp argp fp ar' hk hk8 hk0 hi al alT h14 h12
  have hb : sg.vg.gpr .rbx = b i := by
    rw [g_bx, ← cx.hG i hi]
    apply mulx4xi.gsel_congr
    · intro m hm
      exact hag.read128 fun c hc => row_away9 tp fp k i m c hfp oT1 oT2 hi hm hc
    · intro m hm
      exact hag.read128 fun c hc => mask_away9 fp k m c hfp hm hc
  have gg : ∀ r, r ∉ [Reg.rbx, .rdx, .r12] → sg.vg.gpr r = s.vg.gpr r := gF.gpr
  -- `outerHead`.
  obtain ⟨s₁, hx1, p10, p13, pax, pdi, pbp, p14, p15, pcx, pmem, pF⟩ :=
    mul4xi.outerHead_ok sg k ap np tp rp argp fp n0' (b i) (t k) _ (t 0) (t 1) a n (ar'.frameX gF) hk8
      ((gg .rsi (by decide)).trans ((g .rsi (by decide)).trans hrsi))
      ((gg .r9 (by decide)).trans ((g .r9 (by decide)).trans hr9)) (mulx4xi.wa_neg8k0 ap k hk)
      (mulx4xi.wa_neg8k fp k 9 hk) ((gg .rcx (by decide)).trans hcx) ((gg .r14 (by decide)).trans h14) hb
      ((gg .r8 (by decide)).trans ((g .r8 (by decide)).trans hr8)) ((gg .rax (by decide)).trans hax)
      ((gg .rdi (by decide)).trans hdi)
      (fun m hm => by rw [g_mem]; exact (hag.arr (by omega) htp oA1 sA hm).trans (cx.hA m hm))
      (fun m hm => by rw [g_mem]; exact (hag.arr (by omega) htp oN1 sN hm).trans (cx.hN m hm))
      (by rw [g_mem]; have := (hag.arr (by omega) htp oN1 sN (i := 0) (by omega)).trans (cx.hN 0 (by omega))
          rwa [wa_zero] at this)
      (by rw [g_mem]; have := ht 0 (by omega); rwa [wa_zero] at this)
      (by rw [g_mem, w9' fp 1 10 rfl]; exact ht 1 (by omega))
  rw [w9' fp k (k + 9) rfl, g_mem] at pmem
  let q : BitVec 64 := n0' * (mac (a 0) (b i) (t 0)).1
  let c₀ : C := ((mac (a 0) (b i) (t 0)).2, (mac (n 0) q (mac (a 0) (b i) (t 0)).1).2)
  let f := f1 a n t (b i) q
  have ar1 := (ar'.frameX gF).frameX (FrameX.of pF)
  have ag1 : Agree sb.vg.mem s₁.vg.mem (wa fp 9) (k + 1) := by
    rw [pmem]; exact hag.writeW_below _ (by omega)
  have hA1 : ∀ m < k, s₁.vg.mem.readW (wa ap m) 64 = a m := fun m hm =>
    (ag1.arr (by omega) htp oA1 sA hm).trans (cx.hA m hm)
  have hN1 : ∀ m < k, s₁.vg.mem.readW (wa np m) 64 = n m := fun m hm =>
    (ag1.arr (by omega) htp oN1 sN hm).trans (cx.hN m hm)
  have hT1 : ∀ m < k, s₁.vg.mem.readW (wa (wa fp 9) m) 64 = t m := fun m hm => by
    rw [pmem, readW_tp_ne _ htp (by omega) (by omega) (by omega)]; exact ht m hm
  have g1 : ∀ r, r ∉ [Reg.rax, .rcx, .rdx, .rdi, .rbp, .r10, .r11, .r13, .r14, .r15] →
      s₁.vg.gpr r = sg.vg.gpr r := pF.gpr
  have hI1 : DInv s₁ s₁ k ap np fp a f c₀ 0 :=
    ⟨Frame.refl _ _, p15.trans (nOff4 k hk hk8), pcx, p14, p10, p13, pax, pdi, Agree.refl _ _ _,
      fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  -- The loop of `inner`.
  obtain ⟨s₂, hx2, hI2⟩ := loop_ok (body := .block Rind.X86_64.Mul4xInternal.inner)
    (c := Rind.X86_64.Cond.vg .ne)
    (fun j s' => DInv s₁ s' k ap np fp a f c₀ j) (fun j => j + 8 ≤ k) (fun j => decide (j + 8 < k))
    (fun j => mul4xi.innerTrace ap np fp (j + 1)) 4
    (fun j s' hI hR => inner_iter s₁ k ap np tp rp argp fp (b i) q a n t c₀ hk ar1
      ((g1 .rsi (by decide)).trans ((gg .rsi (by decide)).trans ((g .rsi (by decide)).trans hrsi)))
      ((g1 .rbx (by decide)).trans hb) pbp hA1 hN1 hT1 j s' hI hR)
    ((k - 8) / 4) 0 s₁ hI1 (fun m hm => by omega) (fun m hm => by simp; omega) (by simp; omega)
  rw [show 0 + 4 * ((k - 8) / 4 + 1) = k - 4 by omega] at hI2
  have F2 := hI2.frame
  have ar2 := ar1.frameX (FrameX.of F2)
  have ag2 : Agree sb.vg.mem s₂.vg.mem (wa fp 9) (k + 1) := ag1.trans (hI2.agree.mono (by omega)) (le_refl _)
  have rT2 : ∀ m, k - 4 ≤ m → m < k → s₂.vg.mem.readW (wa (wa fp 9) m) 64 = t m := fun m h1 h2 =>
    (hI2.agree.tp (k := k) h1 (by omega) htp).trans (hT1 m h2)
  have hR : s₂.vg.gpr .r12 = wa tp (32 * i + 48) := by
    rw [F2.gpr .r12 (by decide), g1 .r12 (by decide), g_12]
  -- `outerTail`.
  obtain ⟨s₃, hx3, oax, odi, o13, obp, ocx, o14, ocf, omem, oF⟩ :=
    mul4xi.outerTail_ok s₂ (k - 4 + 1) k ap np tp rp argp fp (b i) q _ _ _ _ (t (k - 4 + 2)) (t (k - 4 + 3)) (t k)
      (wa tp (32 * i + 48)) (wa tp (32 * k + 16)) a n (by omega) (by omega) ar2
      (by rw [F2.gpr .rsi (by decide), g1 .rsi (by decide), gg .rsi (by decide), g .rsi (by decide), hrsi,
        show k - 4 + 1 + 3 = k by omega])
      ((F2.gpr .r9 (by decide)).trans ((g1 .r9 (by decide)).trans ((gg .r9 (by decide)).trans
        ((g .r9 (by decide)).trans hr9))))
      (by rw [show k - 4 + 1 + 3 = k by omega]; exact mulx4xi.wa_neg8k0 ap k hk)
      (by rw [show k - 4 + 1 + 3 = k by omega]; exact mulx4xi.wa_neg8k0 np k hk)
      ((F2.gpr .rsp (by decide)).trans ((g1 .rsp (by decide)).trans ((gg .rsp (by decide)).trans
        ((g .rsp (by decide)).trans hrsp))))
      hI2.rcx hI2.r14 ((F2.gpr .rbx (by decide)).trans ((g1 .rbx (by decide)).trans hb))
      ((F2.gpr .rbp (by decide)).trans pbp) hI2.rdi hR hI2.r10 hI2.r13 hI2.rax
      (fun m hm => (ag2.arr (by omega) htp oA1 sA hm).trans (cx.hA m hm))
      (fun m hm => (ag2.arr (by omega) htp oN1 sN hm).trans (cx.hN m hm))
      (by have := (ag2.arr (by omega) htp oA1 sA (i := 0) (by omega)).trans (cx.hA 0 (by omega))
          rwa [wa_zero] at this)
      (by rw [w9' fp (k - 4 + 2) (k - 4 + 1 + 10) (by omega)]; exact rT2 _ (by omega) (by omega))
      (by rw [w9' fp (k - 4 + 3) (k - 4 + 1 + 11) (by omega)]; exact rT2 _ (by omega) (by omega))
      (by rw [w9' fp k (k - 4 + 1 + 12) (by omega), hI2.agree.tp (k := k) (i := k) (by omega) (by omega) htp, pmem,
            readW_writeW_self])
      ((ag2.slot9 (by omega) hfp (by omega)).trans cx.s3)
  rw [w9' fp (k - 4) (k - 4 + 1 + 8) (by omega), w9' fp (k - 4 + 1) (k - 4 + 1 + 9) (by omega),
    w9' fp (k - 4 + 2) (k - 4 + 1 + 10) (by omega), w9' fp (k - 4 + 3) (k - 4 + 1 + 11) (by omega)] at omem
  have OA := outer_arith a b n t n0' q k i (by omega) rfl hn0 hV hQ
  have eR : (wa tp (32 * i + 48)).toNat = tp.toNat + 8 * (32 * i + 48) := mulx4xi.wa_toNat _ _ (by
    have := ar.htp; omega)
  have eE : (wa tp (32 * k + 16)).toNat = tp.toNat + 8 * (32 * k + 16) := mulx4xi.wa_toNat _ _ (by
    have := ar.htp; omega)
  refine ⟨s₃, Exec.seq (Exec.block hxg) (Exec.seq (Exec.block hx1) (Exec.seq hx2 (Exec.block hx3))), ?_,
    ⟨hF.trans ((gF.mono (by decide)).trans (FrameX.of ((pF.mono (by decide)).trans ((F2.mono (by decide)).trans
      (oF.mono (by decide)))))), oax, ocx, ?_, ?_, ?_, fun _ => by rw [obp, show k - 4 + 1 + 2 = k - 1 by omega], ?_,
      ⟨passOut f c₀ k (t k), ?_, ?_, ?_, OA⟩⟩⟩
  · rw [mulx4xi.eval_b ocf, eR, eE]; simp only [Option.some.injEq, decide_eq_decide]; omega
  · rw [o14, show k - 4 + 1 + 12 = k + 9 by omega]
  · rw [oF.gpr .r12 (by decide), hR, show 32 * (i + 1) + 16 = 32 * i + 48 by omega]
  · rw [oF.gpr .r15 (by decide), hI2.r15, show k - 4 + 4 = k by omega, nOff_self]
  · rw [omem]
    exact ag2.trans (((((Agree.refl _ _ (k + 1)).writeW_below _ (by omega)).writeW_below _ (by omega)).writeW_below _
      (by omega)).writeW_below _ (by omega)) (le_refl _)
  · intro j hj
    rw [omem]
    rcases (by omega : j < k - 4 ∨ j = k - 4 ∨ j = k - 4 + 1 ∨ j = k - 4 + 2 ∨ j = k - 4 + 3) with
      h | rfl | rfl | rfl | rfl
    · rw [readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_tp_ne _ htp (by omega) (by omega) (by omega),
        readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_tp_ne _ htp (by omega) (by omega) (by omega),
        hI2.words j h]
      simp only [passOut, show j + 1 < k by omega, ↓reduceIte]
    · rw [readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_tp_ne _ htp (by omega) (by omega) (by omega),
        readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_writeW_self]
      simp only [passOut, show k - 4 + 1 < k by omega, ↓reduceIte]
    · rw [readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_tp_ne _ htp (by omega) (by omega) (by omega),
        readW_writeW_self]
      simp only [passOut, show k - 4 + 1 + 1 < k by omega, ↓reduceIte]; rfl
    · rw [readW_tp_ne _ htp (by omega) (by omega) (by omega), readW_writeW_self]
      simp only [passOut, show k - 4 + 2 + 1 < k by omega, ↓reduceIte]; rfl
    · rw [readW_writeW_self]
      simp only [passOut, show ¬ k - 4 + 3 + 1 < k by omega, show k - 4 + 3 + 1 = k by omega, Nat.lt_irrefl, ↓reduceIte,
        show k - 1 = k - 4 + 1 + 1 + 1 by omega]; rfl
  · rw [odi]
    simp only [passOut, show ¬ k + 1 < k by omega, show ¬ k + 1 = k by omega, ↓reduceIte,
      show k - 1 = k - 4 + 1 + 1 + 1 by omega]; rfl
  · rw [o13]
    simp only [passOut, show k - 1 = k - 4 + 1 + 1 + 1 by omega, show ¬ k - 4 + 1 + 1 + 1 + 1 < k by omega,
      show k - 4 + 1 + 1 + 1 + 1 = k by omega, Nat.lt_irrefl, ↓reduceIte]; rfl

/-- The loop of outer passes' trace. -/
def outerTrace (ap np tp fp : Addr) (k : Nat) : List Leak := loopTrace (passTrace ap np tp fp k) 1 1 (k - 2)

/-- The loop of outer passes, from pass 1 to pass `k - 1`. -/
theorem outer_run (sb : S) (k : Nat) (ap np tp rp argp fp n0' : Addr) (a b n : Nat → BitVec 64)
    (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (hk : k < 2 ^ 29) (ar : mulx4xi.MArr sb k ap np tp rp argp fp)
    (al : (fp.toNat + 8) % 16 = 0) (alT : tp.toNat % 16 = 0)
    (hrsi : sb.vg.gpr .rsi = wa ap k) (hr9 : sb.vg.gpr .r9 = BitVec.ofNat 64 (18446744073709551616 - 8 * k))
    (hr8 : sb.vg.gpr .r8 = n0') (hrsp : sb.vg.gpr .rsp = fp) (cx : Reads sb.vg.mem k ap np tp rp fp a b n)
    (hn0 : ((n 0).toNat * n0'.toNat + 1) % 2 ^ 64 = 0) (s₁ : S) (hI : PassInv sb s₁ k ap np tp fp a b n 1) :
    ∃ s', Exec I (.loop Rind.X86_64.Mul4xInternal.pass (Rind.X86_64.Cond.vg .b)) s₁ (outerTrace ap np tp fp k) s' ∧
      PassInv sb s' k ap np tp fp a b n k := by
  obtain ⟨s', hx, hI'⟩ := loop_ok (body := Rind.X86_64.Mul4xInternal.pass) (c := Rind.X86_64.Cond.vg .b)
    (fun i s => PassInv sb s k ap np tp fp a b n i) (fun i => i < k) (fun i => decide (i + 1 < k))
    (passTrace ap np tp fp k) 1
    (fun i s hI hi => outer_iter sb k ap np tp rp argp fp n0' a b n hk8 hk0 hk ar al alT hrsi hr9 hr8 hrsp cx hn0
      i s hI hi)
    (k - 2) 1 s₁ hI (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  rw [show 1 + 1 * (k - 2 + 1) = k by omega] at hI'
  exact ⟨s', hx, hI'⟩

end rind.x86_64.mul4xi
