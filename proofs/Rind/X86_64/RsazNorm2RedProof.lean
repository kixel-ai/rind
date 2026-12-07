module
public import RindIsa.X86_64.RsazNorm2Red
public import Rind.X86_64.RsazAsm
@[expose] public section

/-!
# aws-lc's `rsaz_1024_norm2red_avx2`, proven

`rsaz_1024_norm2red_avx2_correct`: the routine `RindIsa/X86_64/RsazNorm2Red.lean` gives as `prog`, which
`admin/prove lean` checks is the machine code of rind's naked function
`low::x86_64::rsaz::rsaz_1024_norm2red_avx2` as rind's Linux release build emits it, run in rind's extension of
VG's x86_64 model from a state `Pre` holds of, terminates in one `Post` relates it to, on the trace `trace` of its
pointers alone. It splits `norm`'s 1024 bits `A` into RSAZ's 29-bit limbs: `red`'s word `k` of the 40 becomes
bits `29 k` to `29 k + 28` of `A` (`lb`), zero from word 36 on; no other byte changes.

`constant_time`: its trace depends only on its pointers.

The proof runs the block symbolically (`run_ok`): each load reads `norm`'s word as `A`'s 64 bits, since no
store reaches `norm`, and each limb is `within` one word or `straddle`s two.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_norm2red

/-- The limb mask `2^29 - 1`. -/
def mask : BitVec 64 := 0x1fffffff

theorem getLsbD_mask (i : Nat) : mask.getLsbD i = decide (i < 29) := by
  rw [show mask = BitVec.ofNat 64 (2 ^ 29 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 29 <;> simp [h]; omega

/-- The 29 bits of `A` from bit `b`, as a word. -/
def lb (A : BitVec 1024) (b : Nat) : BitVec 64 := (A.extractLsb' b 29).setWidth 64

/-- A limb within one word, or in the top word, above which `A` is zero. -/
theorem within (A : BitVec 1024) (b c : Nat) (h : c + 29 ≤ 64 ∨ 1024 ≤ b + 64) :
    (A.extractLsb' b 64 >>> c) &&& mask = lb A (b + c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lb, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    getLsbD_mask]
  by_cases h29 : i < 29
  · by_cases hc : c + i < 64
    · simp [h29, hc, hi, Nat.add_assoc]
    · simp only [hc, h29, decide_false, decide_true, Bool.false_and, Bool.and_true, Bool.true_and, hi]
      rw [BitVec.getLsbD_of_ge A _ (by omega)]
  · simp [h29]

/-- A limb across two words. -/
theorem straddle (A : BitVec 1024) (b c d : Nat) (hd : c + d = 64) (h : 64 < c + 29) :
    ((A.extractLsb' b 64 >>> c) ||| (A.extractLsb' (b + 64) 64 <<< d)) &&& mask = lb A (b + c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lb, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, getLsbD_mask]
  by_cases h29 : i < 29
  · by_cases hc : c + i < 64
    · simp [h29, hc, hi, Nat.add_assoc, show i < d → True from fun _ => trivial]
      intro hdi; omega
    · simp only [hc, h29, decide_false, decide_true, Bool.false_and, Bool.and_true, Bool.true_and, hi, Bool.false_or,
        show ¬ i < d by omega, Bool.not_false, show i - d < 64 by omega]
      rw [show b + 64 + (i - d) = b + c + i by omega]
  · simp [h29]

theorem within0 (A : BitVec 1024) : A.extractLsb' 0 64 &&& mask = lb A 0 := by
  simpa using within A 0 0 (by omega)

theorem zero_shl (n : Nat) : (0 : BitVec 64) <<< n = 0 := BitVec.zero_shiftLeft n

theorem or_zero' (x : BitVec 64) : x ||| 0 = x := BitVec.or_zero

theorem lb_hi (A : BitVec 1024) (b : Nat) (h : 1024 ≤ b) : lb A b = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lb, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  rw [BitVec.getLsbD_of_ge A _ (by omega)]; simp

/-- `m` with the 40 limbs of `A` written from `R`, a word each. -/
def limbMem (m : Mem) (R : Addr) (A : BitVec 1024) : Nat → Mem
  | 0 => m
  | k + 1 => (limbMem m R A k).writeW (R + BitVec.ofNat 64 (8 * k)) (lb A (29 * k))

/-- The routine's trace: its loads of `norm` and stores to `red`, in order. -/
def trace (R N : Addr) : List Leak :=
  [.addr N,
    .addr (N + 8#64),
    .addr R,
    .addr (R + 8#64),
    .addr (R + 16#64),
    .addr (N + 16#64),
    .addr (R + 24#64),
    .addr (R + 32#64),
    .addr (N + 24#64),
    .addr (R + 40#64),
    .addr (R + 48#64),
    .addr (N + 32#64),
    .addr (R + 56#64),
    .addr (R + 64#64),
    .addr (N + 40#64),
    .addr (R + 72#64),
    .addr (R + 80#64),
    .addr (R + 88#64),
    .addr (N + 48#64),
    .addr (R + 96#64),
    .addr (R + 104#64),
    .addr (N + 56#64),
    .addr (R + 112#64),
    .addr (R + 120#64),
    .addr (N + 64#64),
    .addr (R + 128#64),
    .addr (R + 136#64),
    .addr (N + 72#64),
    .addr (R + 144#64),
    .addr (R + 152#64),
    .addr (N + 80#64),
    .addr (R + 160#64),
    .addr (R + 168#64),
    .addr (R + 176#64),
    .addr (N + 88#64),
    .addr (R + 184#64),
    .addr (R + 192#64),
    .addr (N + 96#64),
    .addr (R + 200#64),
    .addr (R + 208#64),
    .addr (N + 104#64),
    .addr (R + 216#64),
    .addr (R + 224#64),
    .addr (N + 112#64),
    .addr (R + 232#64),
    .addr (R + 240#64),
    .addr (N + 120#64),
    .addr (R + 248#64),
    .addr (R + 256#64),
    .addr (R + 264#64),
    .addr (R + 272#64),
    .addr (R + 280#64),
    .addr (R + 288#64),
    .addr (R + 296#64),
    .addr (R + 304#64),
    .addr (R + 312#64)]

macro "n2r_disch" : tactic =>
  `(tactic| ((try simp only [wr_setReg, rd_setReg, wr_setMem, rd_setMem, wr_arithFlags, rd_arithFlags, wr_setFlags,
    rd_setFlags]) <;> first | assumption | norm_num))

theorem signExtend_m128 : (-128 : BitVec 32).signExtend 64 = BitVec.ofNat 64 18446744073709551488 := by decide

theorem sub_m128 (x : BitVec 64) : x - BitVec.ofNat 64 18446744073709551488 = x + 128#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

theorem mask_eq : (0x1fffffff : BitVec 32).setWidth 64 = mask := by decide

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
theorem run_ok (s : S) (R N : Addr) (A : BitVec 1024) (hrdi : s.vg.gpr .rdi = R) (hrsi : s.vg.gpr .rsi = N)
    (wR : ∀ c, c + 8 ≤ 320 → InRegions s.vg.wr (R + BitVec.ofNat 64 c) 8)
    (rN : ∀ c, c + 8 ≤ 128 → InRegions (s.vg.rd ++ s.vg.wr) (N + BitVec.ofNat 64 c) 8)
    (hx : ∀ j < 16, s.vg.mem.readW (N + BitVec.ofNat 64 (8 * j)) 64 = A.extractLsb' (64 * j) 64)
    (far : ∀ (m : Mem) (a b : Nat) (v : BitVec 64), a + 8 ≤ 128 → b + 8 ≤ 320 →
      (m.writeW (R + BitVec.ofNat 64 b) v).readW (N + BitVec.ofNat 64 a) 64 = m.readW (N + BitVec.ofNat 64 a) 64)
    (far0 : ∀ (m : Mem) (a : Nat) (v : BitVec 64), a + 8 ≤ 128 →
      (m.writeW R v).readW (N + BitVec.ofNat 64 a) 64 = m.readW (N + BitVec.ofNat 64 a) 64) :
    ∃ s', execBlock I Rind.X86_64.RsazNorm2Red.body s = some (s', trace R N) ∧
      s'.vg.mem = limbMem s.vg.mem R A 40 ∧
      (∀ g, g ∉ [.rax, .rdi, .r8, .r9, .r10, .r11] → s'.vg.gpr g = s.vg.gpr g) ∧
      s'.vg.rd = s.vg.rd ∧ s'.vg.wr = s.vg.wr ∧ s'.lo = s.lo := by
  have w0 : InRegions s.vg.wr R 8 := by simpa using wR 0 (by norm_num)
  have w8 : InRegions s.vg.wr (R + 8#64) 8 := by simpa using wR 8 (by norm_num)
  have w16 : InRegions s.vg.wr (R + 16#64) 8 := by simpa using wR 16 (by norm_num)
  have w24 : InRegions s.vg.wr (R + 24#64) 8 := by simpa using wR 24 (by norm_num)
  have w32 : InRegions s.vg.wr (R + 32#64) 8 := by simpa using wR 32 (by norm_num)
  have w40 : InRegions s.vg.wr (R + 40#64) 8 := by simpa using wR 40 (by norm_num)
  have w48 : InRegions s.vg.wr (R + 48#64) 8 := by simpa using wR 48 (by norm_num)
  have w56 : InRegions s.vg.wr (R + 56#64) 8 := by simpa using wR 56 (by norm_num)
  have w64 : InRegions s.vg.wr (R + 64#64) 8 := by simpa using wR 64 (by norm_num)
  have w72 : InRegions s.vg.wr (R + 72#64) 8 := by simpa using wR 72 (by norm_num)
  have w80 : InRegions s.vg.wr (R + 80#64) 8 := by simpa using wR 80 (by norm_num)
  have w88 : InRegions s.vg.wr (R + 88#64) 8 := by simpa using wR 88 (by norm_num)
  have w96 : InRegions s.vg.wr (R + 96#64) 8 := by simpa using wR 96 (by norm_num)
  have w104 : InRegions s.vg.wr (R + 104#64) 8 := by simpa using wR 104 (by norm_num)
  have w112 : InRegions s.vg.wr (R + 112#64) 8 := by simpa using wR 112 (by norm_num)
  have w120 : InRegions s.vg.wr (R + 120#64) 8 := by simpa using wR 120 (by norm_num)
  have w128 : InRegions s.vg.wr (R + 128#64) 8 := by simpa using wR 128 (by norm_num)
  have w136 : InRegions s.vg.wr (R + 136#64) 8 := by simpa using wR 136 (by norm_num)
  have w144 : InRegions s.vg.wr (R + 144#64) 8 := by simpa using wR 144 (by norm_num)
  have w152 : InRegions s.vg.wr (R + 152#64) 8 := by simpa using wR 152 (by norm_num)
  have w160 : InRegions s.vg.wr (R + 160#64) 8 := by simpa using wR 160 (by norm_num)
  have w168 : InRegions s.vg.wr (R + 168#64) 8 := by simpa using wR 168 (by norm_num)
  have w176 : InRegions s.vg.wr (R + 176#64) 8 := by simpa using wR 176 (by norm_num)
  have w184 : InRegions s.vg.wr (R + 184#64) 8 := by simpa using wR 184 (by norm_num)
  have w192 : InRegions s.vg.wr (R + 192#64) 8 := by simpa using wR 192 (by norm_num)
  have w200 : InRegions s.vg.wr (R + 200#64) 8 := by simpa using wR 200 (by norm_num)
  have w208 : InRegions s.vg.wr (R + 208#64) 8 := by simpa using wR 208 (by norm_num)
  have w216 : InRegions s.vg.wr (R + 216#64) 8 := by simpa using wR 216 (by norm_num)
  have w224 : InRegions s.vg.wr (R + 224#64) 8 := by simpa using wR 224 (by norm_num)
  have w232 : InRegions s.vg.wr (R + 232#64) 8 := by simpa using wR 232 (by norm_num)
  have w240 : InRegions s.vg.wr (R + 240#64) 8 := by simpa using wR 240 (by norm_num)
  have w248 : InRegions s.vg.wr (R + 248#64) 8 := by simpa using wR 248 (by norm_num)
  have w256 : InRegions s.vg.wr (R + 256#64) 8 := by simpa using wR 256 (by norm_num)
  have w264 : InRegions s.vg.wr (R + 264#64) 8 := by simpa using wR 264 (by norm_num)
  have w272 : InRegions s.vg.wr (R + 272#64) 8 := by simpa using wR 272 (by norm_num)
  have w280 : InRegions s.vg.wr (R + 280#64) 8 := by simpa using wR 280 (by norm_num)
  have w288 : InRegions s.vg.wr (R + 288#64) 8 := by simpa using wR 288 (by norm_num)
  have w296 : InRegions s.vg.wr (R + 296#64) 8 := by simpa using wR 296 (by norm_num)
  have w304 : InRegions s.vg.wr (R + 304#64) 8 := by simpa using wR 304 (by norm_num)
  have w312 : InRegions s.vg.wr (R + 312#64) 8 := by simpa using wR 312 (by norm_num)
  have r0 : InRegions (s.vg.rd ++ s.vg.wr) N 8 := by simpa using rN 0 (by norm_num)
  have r8 : InRegions (s.vg.rd ++ s.vg.wr) (N + 8#64) 8 := by simpa using rN 8 (by norm_num)
  have r16 : InRegions (s.vg.rd ++ s.vg.wr) (N + 16#64) 8 := by simpa using rN 16 (by norm_num)
  have r24 : InRegions (s.vg.rd ++ s.vg.wr) (N + 24#64) 8 := by simpa using rN 24 (by norm_num)
  have r32 : InRegions (s.vg.rd ++ s.vg.wr) (N + 32#64) 8 := by simpa using rN 32 (by norm_num)
  have r40 : InRegions (s.vg.rd ++ s.vg.wr) (N + 40#64) 8 := by simpa using rN 40 (by norm_num)
  have r48 : InRegions (s.vg.rd ++ s.vg.wr) (N + 48#64) 8 := by simpa using rN 48 (by norm_num)
  have r56 : InRegions (s.vg.rd ++ s.vg.wr) (N + 56#64) 8 := by simpa using rN 56 (by norm_num)
  have r64 : InRegions (s.vg.rd ++ s.vg.wr) (N + 64#64) 8 := by simpa using rN 64 (by norm_num)
  have r72 : InRegions (s.vg.rd ++ s.vg.wr) (N + 72#64) 8 := by simpa using rN 72 (by norm_num)
  have r80 : InRegions (s.vg.rd ++ s.vg.wr) (N + 80#64) 8 := by simpa using rN 80 (by norm_num)
  have r88 : InRegions (s.vg.rd ++ s.vg.wr) (N + 88#64) 8 := by simpa using rN 88 (by norm_num)
  have r96 : InRegions (s.vg.rd ++ s.vg.wr) (N + 96#64) 8 := by simpa using rN 96 (by norm_num)
  have r104 : InRegions (s.vg.rd ++ s.vg.wr) (N + 104#64) 8 := by simpa using rN 104 (by norm_num)
  have r112 : InRegions (s.vg.rd ++ s.vg.wr) (N + 112#64) 8 := by simpa using rN 112 (by norm_num)
  have r120 : InRegions (s.vg.rd ++ s.vg.wr) (N + 120#64) 8 := by simpa using rN 120 (by norm_num)
  have x0 : s.vg.mem.readW N 64 = A.extractLsb' 0 64 := by simpa using hx 0 (by norm_num)
  have x1 : s.vg.mem.readW (N + 8#64) 64 = A.extractLsb' 64 64 := by simpa using hx 1 (by norm_num)
  have x2 : s.vg.mem.readW (N + 16#64) 64 = A.extractLsb' 128 64 := by simpa using hx 2 (by norm_num)
  have x3 : s.vg.mem.readW (N + 24#64) 64 = A.extractLsb' 192 64 := by simpa using hx 3 (by norm_num)
  have x4 : s.vg.mem.readW (N + 32#64) 64 = A.extractLsb' 256 64 := by simpa using hx 4 (by norm_num)
  have x5 : s.vg.mem.readW (N + 40#64) 64 = A.extractLsb' 320 64 := by simpa using hx 5 (by norm_num)
  have x6 : s.vg.mem.readW (N + 48#64) 64 = A.extractLsb' 384 64 := by simpa using hx 6 (by norm_num)
  have x7 : s.vg.mem.readW (N + 56#64) 64 = A.extractLsb' 448 64 := by simpa using hx 7 (by norm_num)
  have x8 : s.vg.mem.readW (N + 64#64) 64 = A.extractLsb' 512 64 := by simpa using hx 8 (by norm_num)
  have x9 : s.vg.mem.readW (N + 72#64) 64 = A.extractLsb' 576 64 := by simpa using hx 9 (by norm_num)
  have x10 : s.vg.mem.readW (N + 80#64) 64 = A.extractLsb' 640 64 := by simpa using hx 10 (by norm_num)
  have x11 : s.vg.mem.readW (N + 88#64) 64 = A.extractLsb' 704 64 := by simpa using hx 11 (by norm_num)
  have x12 : s.vg.mem.readW (N + 96#64) 64 = A.extractLsb' 768 64 := by simpa using hx 12 (by norm_num)
  have x13 : s.vg.mem.readW (N + 104#64) 64 = A.extractLsb' 832 64 := by simpa using hx 13 (by norm_num)
  have x14 : s.vg.mem.readW (N + 112#64) 64 = A.extractLsb' 896 64 := by simpa using hx 14 (by norm_num)
  have x15 : s.vg.mem.readW (N + 120#64) 64 = A.extractLsb' 960 64 := by simpa using hx 15 (by norm_num)
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (config := { maxSteps := 40000000 }) (disch := n2r_disch) only [Rind.X86_64.RsazNorm2Red.body, execAcc_cons, execAcc_nil, Rind.X86_64.exec,
      Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu,
      execShift, readSrc, readSrc32, VG.X86_64.State.setReg32, signExtend_m128, sub_m128, mask_eq, BitVec.xor_self,
      Nat.reduceSub, Nat.reduceLeDiff, and_self,
      Rind.X86_64.RsazNorm2Red.m, State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg,
      Int.reduceToNat, hrsi, hrdi, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, add_zero', ofNat_zero,
      gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags, mem_setFlags, gpr_arithFlags, mem_arithFlags,
      setReg32_eq, load64_of, store64_of, far, far0, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd,
      List.map_nil, List.append_nil]
    rfl
  · simp only [trace, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · simp only [mem_setReg, mem_setMem, mem_setFlags, mem_arithFlags, limbMem, Nat.reduceMul, ofNat_zero,
        add_zero']
      simp (disch := decide) only [within, within0, straddle, lb_hi, Nat.reduceAdd, zero_shl, or_zero']
      rfl
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

/-- `limbMem`'s word `k`, below `n`, is limb `k`. -/
theorem limbMem_read (m : Mem) (R : Addr) (A : BitVec 1024) (hR : R.toNat + 320 ≤ 2 ^ 64) :
    ∀ n ≤ 40, ∀ k < n, (limbMem m R A n).readW (R + BitVec.ofNat 64 (8 * k)) 64 = lb A (29 * k) := by
  intro n hn
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    simp only [limbMem]
    by_cases e : k = n
    · subst e; exact readW_writeW_self _ _ _
    · rw [readW_writeW_disj _ _ _ _ _ ?_, ih (by omega) k (by omega)]
      rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_off _ _ (by omega), toNat_off _ _ (by omega)]
      constructor <;> omega

/-- `limbMem` keeps every byte past its 320. -/
theorem limbMem_other (m : Mem) (R : Addr) (A : BitVec 1024) (hR : R.toNat + 320 ≤ 2 ^ 64) (y : Addr)
    (hy : 320 ≤ (y - R).toNat) :
    ∀ n ≤ 40, limbMem m R A n y = m y := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [limbMem]
    rw [writeW_other _ _ _ _ ?_, ih (by omega)]
    rw [BitVec.toNat_sub, toNat_off _ _ (by omega)]
    rw [BitVec.toNat_sub] at hy
    have := y.isLt; omega

/-- The routine's precondition: `rdi` points to `red`'s 40 writable words and `rsi` to `norm`'s 16 readable
ones, apart. -/
structure Pre (s : S) (red norm : Addr) : Prop where
  rdi : s.vg.gpr .rdi = red
  rsi : s.vg.gpr .rsi = norm
  hred : red.toNat + 320 ≤ 2 ^ 64
  hnorm : norm.toNat + 128 ≤ 2 ^ 64
  sep : red.toNat + 320 ≤ norm.toNat ∨ norm.toNat + 128 ≤ red.toNat
  rR : ⟨red, 320⟩ ∈ s.vg.wr
  rN : ⟨norm, 128⟩ ∈ s.vg.rd ++ s.vg.wr

/-- The routine's result: `red`'s word `k` holds bits `29 k` to `29 k + 28` of `norm`'s 1024 (`lb`), which are
zero from word 36 on; the rest of memory is as it was; and the rest of the state but `rax`, `rdi`, `r8` to
`r11`, and the flags is as it was. -/
structure Post (s s' : S) (red norm : Addr) : Prop where
  out : ∀ k < 40, s'.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = lb (s.vg.mem.readW norm 1024) (29 * k)
  keeps : ∀ y, 320 ≤ (y - red).toNat → s'.vg.mem y = s.vg.mem y
  gpr : ∀ g, g ∉ [.rax, .rdi, .r8, .r9, .r10, .r11] → s'.vg.gpr g = s.vg.gpr g
  rd : s'.vg.rd = s.vg.rd
  wr : s'.vg.wr = s.vg.wr
  lo : s'.lo = s.lo

theorem rsaz_1024_norm2red_avx2_correct (s : S) (red norm : Addr) (h : Pre s red norm) :
    ∃ s', Exec I Rind.X86_64.RsazNorm2Red.prog s (trace red norm) s' ∧ Post s s' red norm := by
  have hR := h.hred; have hN := h.hnorm; have hs := h.sep
  have wR : ∀ c, c + 8 ≤ 320 → InRegions s.vg.wr (red + BitVec.ofNat 64 c) 8 := by
    intro c hc; refine inR h.rR ?_; simp only [add_sub_left, BitVec.toNat_ofNat]; omega
  have rN : ∀ c, c + 8 ≤ 128 → InRegions (s.vg.rd ++ s.vg.wr) (norm + BitVec.ofNat 64 c) 8 := by
    intro c hc; refine inR h.rN ?_; simp only [add_sub_left, BitVec.toNat_ofNat]; omega
  have hx : ∀ j < 16, s.vg.mem.readW (norm + BitVec.ofNat 64 (8 * j)) 64 =
      (s.vg.mem.readW norm 1024).extractLsb' (64 * j) 64 := by
    intro j hj
    have e := readW_extract s.vg.mem norm 1024 (8 * j) 8 (by norm_num) (by omega)
    rw [show 8 * (8 * j) = 64 * j by omega] at e
    exact e.symm
  have far : ∀ (m : Mem) (a b : Nat) (v : BitVec 64), a + 8 ≤ 128 → b + 8 ≤ 320 →
      (m.writeW (red + BitVec.ofNat 64 b) v).readW (norm + BitVec.ofNat 64 a) 64 =
        m.readW (norm + BitVec.ofNat 64 a) 64 := by
    intro m a b v ha hb
    apply readW_writeW_disj
    rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_off _ _ (by omega), toNat_off _ _ (by omega)]
    constructor <;> omega
  have far0 : ∀ (m : Mem) (a : Nat) (v : BitVec 64), a + 8 ≤ 128 →
      (m.writeW red v).readW (norm + BitVec.ofNat 64 a) 64 = m.readW (norm + BitVec.ofNat 64 a) 64 := by
    intro m a v ha
    have := far m a 0 v ha (by omega)
    simpa only [ofNat_zero, add_zero'] using this
  obtain ⟨s', hx', hM, hg, hrd, hwr, hlo⟩ := run_ok s red norm _ h.rdi h.rsi wR rN hx far far0
  refine ⟨s', Exec.block hx', fun k hk => ?_, fun y hy => ?_, hg, hrd, hwr, hlo⟩
  · rw [hM]; exact limbMem_read _ _ _ hR 40 le_rfl k hk
  · rw [hM]; exact limbMem_other _ _ _ hR y hy 40 le_rfl

/-- Some destination and source the routine's contract holds of. -/
def PreAny (s : S) : Prop := ∃ red norm, Pre s red norm

/-- The routine's public inputs: its pointers. -/
def Pub (s₁ s₂ : S) : Prop := s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧ s₁.vg.gpr .rsi = s₂.vg.gpr .rsi

/-- The routine's trace depends only on its pointers, not on `norm`'s words. -/
theorem constant_time : ConstantTime I PreAny Pub Rind.X86_64.RsazNorm2Red.prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨r₁, n₁, h₁⟩ ⟨r₂, n₂, h₂⟩ ⟨edi, esi⟩ x₁ x₂
  obtain ⟨_, y₁, -⟩ := rsaz_1024_norm2red_avx2_correct s₁ r₁ n₁ h₁
  obtain ⟨_, y₂, -⟩ := rsaz_1024_norm2red_avx2_correct s₂ r₂ n₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1, ← h₁.rdi, ← h₂.rdi, ← h₁.rsi, ← h₂.rsi, edi, esi]

end rind.x86_64.rsaz_norm2red

/-- info: 'rind.x86_64.rsaz_norm2red.rsaz_1024_norm2red_avx2_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_norm2red.rsaz_1024_norm2red_avx2_correct

/-- info: 'rind.x86_64.rsaz_norm2red.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_norm2red.constant_time
