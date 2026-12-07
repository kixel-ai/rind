module
public import RindIsa.X86_64.RsazRed2Norm
public import Rind.X86_64.RsazAsm
@[expose] public section

/-!
# aws-lc's `rsaz_1024_red2norm_avx2`, proven

`rsaz_1024_red2norm_avx2_correct`: the routine `RindIsa/X86_64/RsazRed2Norm.lean` gives as `prog`, which
`admin/prove lean` checks is the machine code of rind's naked function
`low::x86_64::rsaz::rsaz_1024_red2norm_avx2` as rind's Linux release build emits it, run in rind's extension of
VG's x86_64 model from a state `Pre` holds of, terminates in one `Post` relates it to, on the trace `trace` of its
pointers alone. It sums RSAZ's 36 29-bit limbs of `red`, limb `k` weighted `2^(29 k)` (`val`), into `norm`'s
1024 bits, modulo `2^1024`; no other byte changes.

The routine keeps only each word's last addition's carry, so it is exact only for limbs below `2^30 - 1`;
`Pre` asks for limbs below `3 · 2^28`, a margin over the `2^29` of a normalized limb, which the products'
proofs are to show their results meet.

`constant_time`: its trace depends only on its pointers.

The proof runs each word's block (`word0_ok` to `word15_ok`) symbolically and shows by `omega` that the word
and the carry it leaves in `rax` sum the carry before it and the word's limbs (`WordPost`); the 16 sums
telescope to `val`.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_red2norm

macro "r2n_disch" : tactic =>
  `(tactic| ((try simp only [wr_setReg, rd_setReg, wr_setMem, rd_setMem, wr_arithFlags, rd_arithFlags, wr_setFlags,
    rd_setFlags]) <;> first | assumption | norm_num))

theorem sub_m128 (x : BitVec 64) : x - BitVec.ofNat 64 18446744073709551488 = x + 128#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

theorem signExtend_m128 : (-128 : BitVec 32).signExtend 64 = BitVec.ofNat 64 18446744073709551488 := by decide

/-- An addition's carry, as `adc` adds it. -/
theorem toNat_carry (x y : BitVec 64) :
    ((BitVec.ofBool (decide (2 ^ 64 ≤ x.toNat + y.toNat))).setWidth 64).toNat = (x.toNat + y.toNat) / 2 ^ 64 := by
  have := x.isLt; have := y.isLt
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat
  · rw [decide_eq_true h]; simp; omega
  · rw [decide_eq_false h]; simp; omega

macro "r2n_proj" : tactic =>
  `(tactic| simp only [gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags, mem_setFlags, gpr_arithFlags,
    mem_arithFlags, reduceCtorEq, ↓reduceIte])

/-- `adc`'s sum of `h` and an addition's carry. -/
theorem toNat_adc (h x y : BitVec 64) :
    (h + (BitVec.ofBool (decide (2 ^ 64 ≤ x.toNat + y.toNat))).setWidth 64).toNat =
      (h.toNat + (x.toNat + y.toNat) / 2 ^ 64) % 2 ^ 64 := by
  rw [BitVec.toNat_add, toNat_carry]

/-- `BitVec.toNat_shiftLeft` as a product, proven so that `simp` does not check it by unfolding the product. -/
theorem toNat_shl (x : BitVec 64) (n : Nat) : (x <<< n).toNat = x.toNat * 2 ^ n % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem zero_add' (x : BitVec 64) : 0 + x = x := BitVec.zero_add x

theorem toNat_zero' : (0 : BitVec 64).toNat = 0 := by simp

macro "r2n_nat" : tactic =>
  `(tactic| (simp only [zero_add', toNat_adc] at *; simp only [BitVec.toNat_add, toNat_shl,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_zero'] at *))

/-- What a word's block leaves: `norm`'s word `j` and the carry into the next, `rax`, together `a + v`, from
the carry in `a` and the word's limbs `v`; `rax` below `2^30`; and the rest as it was. -/
structure WordPost (s s' : S) (N R : Addr) (j a v : Nat) : Prop where
  mem : ∃ W : BitVec 64, s'.vg.mem = s.vg.mem.writeW (N + BitVec.ofNat 64 (8 * j)) W ∧
    W.toNat + 2 ^ 64 * (s'.vg.gpr .rax).toNat = a + v
  hi : (s'.vg.gpr .rax).toNat < 2 ^ 30
  rdi : s'.vg.gpr .rdi = N
  rsi : s'.vg.gpr .rsi = R + 128#64
  gpr : ∀ g, g ∉ [.rax, .rsi, .r8, .r9, .r10, .r11] → s'.vg.gpr g = s.vg.gpr g
  rd : s'.vg.rd = s.vg.rd
  wr : s'.vg.wr = s.vg.wr
  lo : s'.lo = s.lo

/-- Word 0's trace. -/
def tr0 (N R : Addr) : List Leak := [.addr R, .addr (R + 8#64), .addr (R + 16#64), .addr N]

/-- Word 1's trace. -/
def tr1 (N R : Addr) : List Leak := [.addr (R + 24#64), .addr (R + 32#64), .addr (N + 8#64)]

/-- Word 2's trace. -/
def tr2 (N R : Addr) : List Leak := [.addr (R + 40#64), .addr (R + 48#64), .addr (N + 16#64)]

/-- Word 3's trace. -/
def tr3 (N R : Addr) : List Leak := [.addr (R + 56#64), .addr (R + 64#64), .addr (N + 24#64)]

/-- Word 4's trace. -/
def tr4 (N R : Addr) : List Leak := [.addr (R + 72#64), .addr (R + 80#64), .addr (R + 88#64), .addr (N + 32#64)]

/-- Word 5's trace. -/
def tr5 (N R : Addr) : List Leak := [.addr (R + 96#64), .addr (R + 104#64), .addr (N + 40#64)]

/-- Word 6's trace. -/
def tr6 (N R : Addr) : List Leak := [.addr (R + 112#64), .addr (R + 120#64), .addr (N + 48#64)]

/-- Word 7's trace. -/
def tr7 (N R : Addr) : List Leak := [.addr (R + 128#64), .addr (R + 136#64), .addr (N + 56#64)]

/-- Word 8's trace. -/
def tr8 (N R : Addr) : List Leak := [.addr (R + 144#64), .addr (R + 152#64), .addr (N + 64#64)]

/-- Word 9's trace. -/
def tr9 (N R : Addr) : List Leak := [.addr (R + 160#64), .addr (R + 168#64), .addr (R + 176#64), .addr (N + 72#64)]

/-- Word 10's trace. -/
def tr10 (N R : Addr) : List Leak := [.addr (R + 184#64), .addr (R + 192#64), .addr (N + 80#64)]

/-- Word 11's trace. -/
def tr11 (N R : Addr) : List Leak := [.addr (R + 200#64), .addr (R + 208#64), .addr (N + 88#64)]

/-- Word 12's trace. -/
def tr12 (N R : Addr) : List Leak := [.addr (R + 216#64), .addr (R + 224#64), .addr (N + 96#64)]

/-- Word 13's trace. -/
def tr13 (N R : Addr) : List Leak := [.addr (R + 232#64), .addr (R + 240#64), .addr (N + 104#64)]

/-- Word 14's trace. -/
def tr14 (N R : Addr) : List Leak := [.addr (R + 248#64), .addr (R + 256#64), .addr (R + 264#64), .addr (N + 112#64)]

/-- Word 15's trace. -/
def tr15 (N R : Addr) : List Leak := [.addr (R + 272#64), .addr (R + 280#64), .addr (N + 120#64)]

set_option maxHeartbeats 4000000 in
theorem word0_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr N 8)
    (r0 : InRegions (s.vg.rd ++ s.vg.wr) R 8) (l0 : s.vg.mem.readW R 64 = L 0)
    (r1 : InRegions (s.vg.rd ++ s.vg.wr) (R + 8#64) 8) (l1 : s.vg.mem.readW (R + 8#64) 64 = L 1)
    (r2 : InRegions (s.vg.rd ++ s.vg.wr) (R + 16#64) 8) (l2 : s.vg.mem.readW (R + 16#64) 64 = L 2) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w0 s = some (s', tr0 N R) ∧
      WordPost s s' N R 0 (0) ((L 0).toNat * 2 ^ 0 + (L 1).toNat * 2 ^ 29 + (L 2).toNat * 2 ^ 58) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w0, hrsi, hrdi, l0, l1, l2,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr0, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 0 (by omega); have := hL 1 (by omega); have := hL 2 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word1_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 8#64) 8)
    (r3 : InRegions (s.vg.rd ++ s.vg.wr) (R + 24#64) 8) (l3 : s.vg.mem.readW (R + 24#64) 64 = L 3)
    (r4 : InRegions (s.vg.rd ++ s.vg.wr) (R + 32#64) 8) (l4 : s.vg.mem.readW (R + 32#64) 64 = L 4) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w1 s = some (s', tr1 N R) ∧
      WordPost s s' N R 1 ((s.vg.gpr .rax).toNat) ((L 3).toNat * 2 ^ 23 + (L 4).toNat * 2 ^ 52) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w1, hrsi, hrdi, l3, l4,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr1, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 3 (by omega); have := hL 4 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word2_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 16#64) 8)
    (r5 : InRegions (s.vg.rd ++ s.vg.wr) (R + 40#64) 8) (l5 : s.vg.mem.readW (R + 40#64) 64 = L 5)
    (r6 : InRegions (s.vg.rd ++ s.vg.wr) (R + 48#64) 8) (l6 : s.vg.mem.readW (R + 48#64) 64 = L 6) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w2 s = some (s', tr2 N R) ∧
      WordPost s s' N R 2 ((s.vg.gpr .rax).toNat) ((L 5).toNat * 2 ^ 17 + (L 6).toNat * 2 ^ 46) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w2, hrsi, hrdi, l5, l6,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr2, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 5 (by omega); have := hL 6 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word3_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 24#64) 8)
    (r7 : InRegions (s.vg.rd ++ s.vg.wr) (R + 56#64) 8) (l7 : s.vg.mem.readW (R + 56#64) 64 = L 7)
    (r8 : InRegions (s.vg.rd ++ s.vg.wr) (R + 64#64) 8) (l8 : s.vg.mem.readW (R + 64#64) 64 = L 8) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w3 s = some (s', tr3 N R) ∧
      WordPost s s' N R 3 ((s.vg.gpr .rax).toNat) ((L 7).toNat * 2 ^ 11 + (L 8).toNat * 2 ^ 40) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w3, hrsi, hrdi, l7, l8,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr3, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 7 (by omega); have := hL 8 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word4_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 32#64) 8)
    (r9 : InRegions (s.vg.rd ++ s.vg.wr) (R + 72#64) 8) (l9 : s.vg.mem.readW (R + 72#64) 64 = L 9)
    (r10 : InRegions (s.vg.rd ++ s.vg.wr) (R + 80#64) 8) (l10 : s.vg.mem.readW (R + 80#64) 64 = L 10)
    (r11 : InRegions (s.vg.rd ++ s.vg.wr) (R + 88#64) 8) (l11 : s.vg.mem.readW (R + 88#64) 64 = L 11) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w4 s = some (s', tr4 N R) ∧
      WordPost s s' N R 4 ((s.vg.gpr .rax).toNat) ((L 9).toNat * 2 ^ 5 + (L 10).toNat * 2 ^ 34 + (L 11).toNat * 2 ^ 63) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w4, hrsi, hrdi, l9, l10, l11,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr4, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 9 (by omega); have := hL 10 (by omega); have := hL 11 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word5_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 40#64) 8)
    (r12 : InRegions (s.vg.rd ++ s.vg.wr) (R + 96#64) 8) (l12 : s.vg.mem.readW (R + 96#64) 64 = L 12)
    (r13 : InRegions (s.vg.rd ++ s.vg.wr) (R + 104#64) 8) (l13 : s.vg.mem.readW (R + 104#64) 64 = L 13) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w5 s = some (s', tr5 N R) ∧
      WordPost s s' N R 5 ((s.vg.gpr .rax).toNat) ((L 12).toNat * 2 ^ 28 + (L 13).toNat * 2 ^ 57) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w5, hrsi, hrdi, l12, l13,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr5, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 12 (by omega); have := hL 13 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word6_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 48#64) 8)
    (r14 : InRegions (s.vg.rd ++ s.vg.wr) (R + 112#64) 8) (l14 : s.vg.mem.readW (R + 112#64) 64 = L 14)
    (r15 : InRegions (s.vg.rd ++ s.vg.wr) (R + 120#64) 8) (l15 : s.vg.mem.readW (R + 120#64) 64 = L 15) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w6 s = some (s', tr6 N R) ∧
      WordPost s s' N R 6 ((s.vg.gpr .rax).toNat) ((L 14).toNat * 2 ^ 22 + (L 15).toNat * 2 ^ 51) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w6, hrsi, hrdi, l14, l15,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr6, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 14 (by omega); have := hL 15 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word7_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 56#64) 8)
    (r16 : InRegions (s.vg.rd ++ s.vg.wr) (R + 128#64) 8) (l16 : s.vg.mem.readW (R + 128#64) 64 = L 16)
    (r17 : InRegions (s.vg.rd ++ s.vg.wr) (R + 136#64) 8) (l17 : s.vg.mem.readW (R + 136#64) 64 = L 17) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w7 s = some (s', tr7 N R) ∧
      WordPost s s' N R 7 ((s.vg.gpr .rax).toNat) ((L 16).toNat * 2 ^ 16 + (L 17).toNat * 2 ^ 45) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w7, hrsi, hrdi, l16, l17,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr7, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 16 (by omega); have := hL 17 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word8_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 64#64) 8)
    (r18 : InRegions (s.vg.rd ++ s.vg.wr) (R + 144#64) 8) (l18 : s.vg.mem.readW (R + 144#64) 64 = L 18)
    (r19 : InRegions (s.vg.rd ++ s.vg.wr) (R + 152#64) 8) (l19 : s.vg.mem.readW (R + 152#64) 64 = L 19) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w8 s = some (s', tr8 N R) ∧
      WordPost s s' N R 8 ((s.vg.gpr .rax).toNat) ((L 18).toNat * 2 ^ 10 + (L 19).toNat * 2 ^ 39) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w8, hrsi, hrdi, l18, l19,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr8, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 18 (by omega); have := hL 19 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word9_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 72#64) 8)
    (r20 : InRegions (s.vg.rd ++ s.vg.wr) (R + 160#64) 8) (l20 : s.vg.mem.readW (R + 160#64) 64 = L 20)
    (r21 : InRegions (s.vg.rd ++ s.vg.wr) (R + 168#64) 8) (l21 : s.vg.mem.readW (R + 168#64) 64 = L 21)
    (r22 : InRegions (s.vg.rd ++ s.vg.wr) (R + 176#64) 8) (l22 : s.vg.mem.readW (R + 176#64) 64 = L 22) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w9 s = some (s', tr9 N R) ∧
      WordPost s s' N R 9 ((s.vg.gpr .rax).toNat) ((L 20).toNat * 2 ^ 4 + (L 21).toNat * 2 ^ 33 + (L 22).toNat * 2 ^ 62) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w9, hrsi, hrdi, l20, l21, l22,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr9, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 20 (by omega); have := hL 21 (by omega); have := hL 22 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word10_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 80#64) 8)
    (r23 : InRegions (s.vg.rd ++ s.vg.wr) (R + 184#64) 8) (l23 : s.vg.mem.readW (R + 184#64) 64 = L 23)
    (r24 : InRegions (s.vg.rd ++ s.vg.wr) (R + 192#64) 8) (l24 : s.vg.mem.readW (R + 192#64) 64 = L 24) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w10 s = some (s', tr10 N R) ∧
      WordPost s s' N R 10 ((s.vg.gpr .rax).toNat) ((L 23).toNat * 2 ^ 27 + (L 24).toNat * 2 ^ 56) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w10, hrsi, hrdi, l23, l24,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr10, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 23 (by omega); have := hL 24 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word11_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 88#64) 8)
    (r25 : InRegions (s.vg.rd ++ s.vg.wr) (R + 200#64) 8) (l25 : s.vg.mem.readW (R + 200#64) 64 = L 25)
    (r26 : InRegions (s.vg.rd ++ s.vg.wr) (R + 208#64) 8) (l26 : s.vg.mem.readW (R + 208#64) 64 = L 26) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w11 s = some (s', tr11 N R) ∧
      WordPost s s' N R 11 ((s.vg.gpr .rax).toNat) ((L 25).toNat * 2 ^ 21 + (L 26).toNat * 2 ^ 50) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w11, hrsi, hrdi, l25, l26,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr11, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 25 (by omega); have := hL 26 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word12_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 96#64) 8)
    (r27 : InRegions (s.vg.rd ++ s.vg.wr) (R + 216#64) 8) (l27 : s.vg.mem.readW (R + 216#64) 64 = L 27)
    (r28 : InRegions (s.vg.rd ++ s.vg.wr) (R + 224#64) 8) (l28 : s.vg.mem.readW (R + 224#64) 64 = L 28) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w12 s = some (s', tr12 N R) ∧
      WordPost s s' N R 12 ((s.vg.gpr .rax).toNat) ((L 27).toNat * 2 ^ 15 + (L 28).toNat * 2 ^ 44) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w12, hrsi, hrdi, l27, l28,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr12, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 27 (by omega); have := hL 28 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word13_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 104#64) 8)
    (r29 : InRegions (s.vg.rd ++ s.vg.wr) (R + 232#64) 8) (l29 : s.vg.mem.readW (R + 232#64) 64 = L 29)
    (r30 : InRegions (s.vg.rd ++ s.vg.wr) (R + 240#64) 8) (l30 : s.vg.mem.readW (R + 240#64) 64 = L 30) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w13 s = some (s', tr13 N R) ∧
      WordPost s s' N R 13 ((s.vg.gpr .rax).toNat) ((L 29).toNat * 2 ^ 9 + (L 30).toNat * 2 ^ 38) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w13, hrsi, hrdi, l29, l30,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr13, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 29 (by omega); have := hL 30 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word14_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 112#64) 8)
    (r31 : InRegions (s.vg.rd ++ s.vg.wr) (R + 248#64) 8) (l31 : s.vg.mem.readW (R + 248#64) 64 = L 31)
    (r32 : InRegions (s.vg.rd ++ s.vg.wr) (R + 256#64) 8) (l32 : s.vg.mem.readW (R + 256#64) 64 = L 32)
    (r33 : InRegions (s.vg.rd ++ s.vg.wr) (R + 264#64) 8) (l33 : s.vg.mem.readW (R + 264#64) 64 = L 33) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w14 s = some (s', tr14 N R) ∧
      WordPost s s' N R 14 ((s.vg.gpr .rax).toNat) ((L 31).toNat * 2 ^ 3 + (L 32).toNat * 2 ^ 32 + (L 33).toNat * 2 ^ 61) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w14, hrsi, hrdi, l31, l32, l33,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr14, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 31 (by omega); have := hL 32 (by omega); have := hL 33 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp

set_option maxHeartbeats 4000000 in
theorem word15_ok (s : S) (N R : Addr) (L : Nat → BitVec 64) (hrdi : s.vg.gpr .rdi = N)
    (hrsi : s.vg.gpr .rsi = R + 128#64) (hacc : (s.vg.gpr .rax).toNat < 2 ^ 30) (hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28)
    (wN : InRegions s.vg.wr (N + 120#64) 8)
    (r34 : InRegions (s.vg.rd ++ s.vg.wr) (R + 272#64) 8) (l34 : s.vg.mem.readW (R + 272#64) 64 = L 34)
    (r35 : InRegions (s.vg.rd ++ s.vg.wr) (R + 280#64) 8) (l35 : s.vg.mem.readW (R + 280#64) 64 = L 35) :
    ∃ s', execBlock I Rind.X86_64.RsazRed2Norm.w15 s = some (s', tr15 N R) ∧
      WordPost s s' N R 15 ((s.vg.gpr .rax).toNat) ((L 34).toNat * 2 ^ 26 + (L 35).toNat * 2 ^ 55) := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := r2n_disch) only [Rind.X86_64.RsazRed2Norm.w15, hrsi, hrdi, l34, l35,
      execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec,
      VG.X86_64.addrs, Option.map_some, Option.bind_some, srcAddrs, execAlu, execShift, readSrc, readSrc32,
      VG.X86_64.State.setReg32, signExtend_m128, signExtend_zero, signExtend_zero', sub_m128, BitVec.xor_self,
      BitVec.zero_add, BitVec.add_zero, Nat.reduceSub, Nat.reduceLeDiff, and_self, Rind.X86_64.RsazRed2Norm.m,
      State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg, Int.reduceToNat, BitVec.add_assoc,
      BitVec.reduceAdd, add_zero', ofNat_zero, gpr_setReg, mem_setReg, gpr_setMem, mem_setMem, gpr_setFlags,
      mem_setFlags, gpr_arithFlags, mem_arithFlags, cf_setReg, cf_arithFlags, cf_setMem, cf_setFlags, load64_of,
      store64_of, reduceCtorEq, ↓reduceIte, Nat.reduceMod, Nat.reduceAdd, List.map_nil, List.append_nil]
    rfl
  · simp only [tr15, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · have := hL 34 (by omega); have := hL 35 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · r2n_proj
      simp only [Nat.reduceMul, ofNat_zero, add_zero']
      refine ⟨_, rfl, ?_⟩
      r2n_nat
      omega
    · r2n_proj
      r2n_nat
      omega
    · r2n_proj
      exact hrdi
    · r2n_proj
      exact hrsi
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      simp [hg]
    · simp
    · simp


/-- The routine's trace. -/
def trace (N R : Addr) : List Leak :=
  tr0 N R ++ tr1 N R ++ tr2 N R ++ tr3 N R ++ tr4 N R ++ tr5 N R ++ tr6 N R ++ tr7 N R ++ tr8 N R ++ tr9 N R ++ tr10 N R ++ tr11 N R ++ tr12 N R ++ tr13 N R ++ tr14 N R ++ tr15 N R

theorem app_of {a b : List Ins} {s s₁ s₂ : S} {t₁ t₂ : List Leak} (h₁ : execBlock I a s = some (s₁, t₁))
    (h₂ : execBlock I b s₁ = some (s₂, t₂)) : execBlock I (a ++ b) s = some (s₂, t₁ ++ t₂) := by
  rw [execBlock_append, h₁]; simp [h₂]

/-- `m`'s first `n` words from `a`, as one number. -/
def words (m : Mem) (a : Addr) : Nat → Nat
  | 0 => 0
  | n + 1 => words m a n + (m.readW (a + BitVec.ofNat 64 (8 * n)) 64).toNat * 2 ^ (64 * n)

theorem readW_words (m : Mem) (a : Addr) : ∀ n ≤ 16, (m.readW a 1024).toNat % 2 ^ (64 * n) = words m a n := by
  intro n hn
  induction n with
  | zero => simp [words, Nat.mod_one]
  | succ n ih =>
    rw [words, ← ih (by omega), show 64 * (n + 1) = 64 * n + 64 by omega, Nat.pow_add, Nat.mod_mul]
    have e := readW_extract m a 1024 (8 * n) 8 (by norm_num) (by omega)
    rw [show 8 * (8 * n) = 64 * n by omega] at e
    rw [← e, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    ring

/-- The value of `red`'s first `k` limbs, limb `i` weighted `2^(29 i)`. -/
def val (m : Mem) (red : Addr) : Nat → Nat
  | 0 => 0
  | k + 1 => val m red k + (m.readW (red + BitVec.ofNat 64 (8 * k)) 64).toNat * 2 ^ (29 * k)

/-- The routine's precondition: `rdi` points to `norm`'s 16 writable words and `rsi` to `red`'s 36 readable
limbs, apart, each limb below `3 · 2^28`. -/
structure Pre (s : S) (norm red : Addr) : Prop where
  rdi : s.vg.gpr .rdi = norm
  rsi : s.vg.gpr .rsi = red
  hnorm : norm.toNat + 128 ≤ 2 ^ 64
  hred : red.toNat + 288 ≤ 2 ^ 64
  sep : norm.toNat + 128 ≤ red.toNat ∨ red.toNat + 288 ≤ norm.toNat
  rN : ⟨norm, 128⟩ ∈ s.vg.wr
  rR : ⟨red, 288⟩ ∈ s.vg.rd ++ s.vg.wr
  limbs : ∀ k < 36, (s.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64).toNat < 3 * 2 ^ 28

/-- The routine's result: `norm`'s 1024 bits are the limbs' value (`val`) modulo `2^1024`; the rest of memory
is as it was; and the rest of the state but `rax`, `rsi`, `r8` to `r11`, and the flags is as it was. -/
structure Post (s s' : S) (norm red : Addr) : Prop where
  out : (s'.vg.mem.readW norm 1024).toNat = val s.vg.mem red 36 % 2 ^ 1024
  keeps : ∀ y, 128 ≤ (y - norm).toNat → s'.vg.mem y = s.vg.mem y
  gpr : ∀ g, g ∉ [.rax, .rsi, .r8, .r9, .r10, .r11] → s'.vg.gpr g = s.vg.gpr g
  rd : s'.vg.rd = s.vg.rd
  wr : s'.vg.wr = s.vg.wr
  lo : s'.lo = s.lo

set_option maxHeartbeats 4000000 in
theorem rsaz_1024_red2norm_avx2_correct (s : S) (norm red : Addr) (h : Pre s norm red) :
    ∃ s', Exec I Rind.X86_64.RsazRed2Norm.prog s (trace norm red) s' ∧ Post s s' norm red := by
  have hN := h.hnorm; have hR := h.hred; have hs := h.sep
  set L : Nat → BitVec 64 := fun k => s.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 with hLdef
  have hL : ∀ k < 36, (L k).toNat < 3 * 2 ^ 28 := h.limbs
  have WW : ∀ g : S, g.vg.wr = s.vg.wr → ∀ c, c + 8 ≤ 128 → InRegions g.vg.wr (norm + BitVec.ofNat 64 c) 8 := by
    intro g hg c hc; rw [hg]; refine inR h.rN ?_; simp only [add_sub_left, BitVec.toNat_ofNat]; omega
  have RR : ∀ g : S, g.vg.rd = s.vg.rd → g.vg.wr = s.vg.wr → ∀ c, c + 8 ≤ 288 →
      InRegions (g.vg.rd ++ g.vg.wr) (red + BitVec.ofNat 64 c) 8 := by
    intro g h1 h2 c hc; rw [h1, h2]; refine inR h.rR ?_; simp only [add_sub_left, BitVec.toNat_ofNat]; omega
  have far : ∀ (m : Mem) (a b : Nat) (v : BitVec 64), a + 8 ≤ 288 → b + 8 ≤ 128 →
      (m.writeW (norm + BitVec.ofNat 64 b) v).readW (red + BitVec.ofNat 64 a) 64 =
        m.readW (red + BitVec.ofNat 64 a) 64 := by
    intro m a b v ha hb
    apply readW_writeW_disj
    rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_off _ _ (by omega), toNat_off _ _ (by omega)]
    constructor <;> omega
  have farN : ∀ (m : Mem) (a b : Nat) (v : BitVec 64), a + 8 ≤ b ∨ b + 8 ≤ a → a + 8 ≤ 128 → b + 8 ≤ 128 →
      (m.writeW (norm + BitVec.ofNat 64 b) v).readW (norm + BitVec.ofNat 64 a) 64 =
        m.readW (norm + BitVec.ofNat 64 a) 64 := by
    intro m a b v hab ha hb
    apply readW_writeW_disj
    rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_off _ _ (by omega), toNat_off _ _ (by omega)]
    constructor <;> omega
  have hm0 : ∀ k < 36, s.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := fun _ _ => rfl

  obtain ⟨s1, x0, ⟨W0, m0, e0⟩, h0, d0, i0, g0, rd0, wr0, lo0⟩ :=
    word0_ok s norm red L h.rdi h.rsi hL (by simpa using WW s rfl 0 (by norm_num))
      (by simpa using RR s rfl rfl 0 (by norm_num)) (by simpa using hm0 0 (by norm_num))
      (RR s rfl rfl 8 (by norm_num)) (by simpa using hm0 1 (by norm_num))
      (RR s rfl rfl 16 (by norm_num)) (by simpa using hm0 2 (by norm_num))
  have RD1 : s1.vg.rd = s.vg.rd := rd0
  have WR1 : s1.vg.wr = s.vg.wr := wr0
  have hm1 : ∀ k < 36, s1.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m0, far _ _ _ _ (by omega) (by omega)]
  obtain ⟨s2, x1, ⟨W1, m1, e1⟩, h1, d1, i1, g1, rd1, wr1, lo1⟩ :=
    word1_ok s1 norm red L d0 i0 h0 hL (WW s1 WR1 8 (by norm_num))
      (RR s1 RD1 WR1 24 (by norm_num)) (by simpa using hm1 3 (by norm_num))
      (RR s1 RD1 WR1 32 (by norm_num)) (by simpa using hm1 4 (by norm_num))
  have RD2 : s2.vg.rd = s.vg.rd := rd1.trans RD1
  have WR2 : s2.vg.wr = s.vg.wr := wr1.trans WR1
  have hm2 : ∀ k < 36, s2.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m1, far _ _ _ _ (by omega) (by omega)]; exact hm1 k hk
  obtain ⟨s3, x2, ⟨W2, m2, e2⟩, h2, d2, i2, g2, rd2, wr2, lo2⟩ :=
    word2_ok s2 norm red L d1 i1 h1 hL (WW s2 WR2 16 (by norm_num))
      (RR s2 RD2 WR2 40 (by norm_num)) (by simpa using hm2 5 (by norm_num))
      (RR s2 RD2 WR2 48 (by norm_num)) (by simpa using hm2 6 (by norm_num))
  have RD3 : s3.vg.rd = s.vg.rd := rd2.trans RD2
  have WR3 : s3.vg.wr = s.vg.wr := wr2.trans WR2
  have hm3 : ∀ k < 36, s3.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m2, far _ _ _ _ (by omega) (by omega)]; exact hm2 k hk
  obtain ⟨s4, x3, ⟨W3, m3, e3⟩, h3, d3, i3, g3, rd3, wr3, lo3⟩ :=
    word3_ok s3 norm red L d2 i2 h2 hL (WW s3 WR3 24 (by norm_num))
      (RR s3 RD3 WR3 56 (by norm_num)) (by simpa using hm3 7 (by norm_num))
      (RR s3 RD3 WR3 64 (by norm_num)) (by simpa using hm3 8 (by norm_num))
  have RD4 : s4.vg.rd = s.vg.rd := rd3.trans RD3
  have WR4 : s4.vg.wr = s.vg.wr := wr3.trans WR3
  have hm4 : ∀ k < 36, s4.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m3, far _ _ _ _ (by omega) (by omega)]; exact hm3 k hk
  obtain ⟨s5, x4, ⟨W4, m4, e4⟩, h4, d4, i4, g4, rd4, wr4, lo4⟩ :=
    word4_ok s4 norm red L d3 i3 h3 hL (WW s4 WR4 32 (by norm_num))
      (RR s4 RD4 WR4 72 (by norm_num)) (by simpa using hm4 9 (by norm_num))
      (RR s4 RD4 WR4 80 (by norm_num)) (by simpa using hm4 10 (by norm_num))
      (RR s4 RD4 WR4 88 (by norm_num)) (by simpa using hm4 11 (by norm_num))
  have RD5 : s5.vg.rd = s.vg.rd := rd4.trans RD4
  have WR5 : s5.vg.wr = s.vg.wr := wr4.trans WR4
  have hm5 : ∀ k < 36, s5.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m4, far _ _ _ _ (by omega) (by omega)]; exact hm4 k hk
  obtain ⟨s6, x5, ⟨W5, m5, e5⟩, h5, d5, i5, g5, rd5, wr5, lo5⟩ :=
    word5_ok s5 norm red L d4 i4 h4 hL (WW s5 WR5 40 (by norm_num))
      (RR s5 RD5 WR5 96 (by norm_num)) (by simpa using hm5 12 (by norm_num))
      (RR s5 RD5 WR5 104 (by norm_num)) (by simpa using hm5 13 (by norm_num))
  have RD6 : s6.vg.rd = s.vg.rd := rd5.trans RD5
  have WR6 : s6.vg.wr = s.vg.wr := wr5.trans WR5
  have hm6 : ∀ k < 36, s6.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m5, far _ _ _ _ (by omega) (by omega)]; exact hm5 k hk
  obtain ⟨s7, x6, ⟨W6, m6, e6⟩, h6, d6, i6, g6, rd6, wr6, lo6⟩ :=
    word6_ok s6 norm red L d5 i5 h5 hL (WW s6 WR6 48 (by norm_num))
      (RR s6 RD6 WR6 112 (by norm_num)) (by simpa using hm6 14 (by norm_num))
      (RR s6 RD6 WR6 120 (by norm_num)) (by simpa using hm6 15 (by norm_num))
  have RD7 : s7.vg.rd = s.vg.rd := rd6.trans RD6
  have WR7 : s7.vg.wr = s.vg.wr := wr6.trans WR6
  have hm7 : ∀ k < 36, s7.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m6, far _ _ _ _ (by omega) (by omega)]; exact hm6 k hk
  obtain ⟨s8, x7, ⟨W7, m7, e7⟩, h7, d7, i7, g7, rd7, wr7, lo7⟩ :=
    word7_ok s7 norm red L d6 i6 h6 hL (WW s7 WR7 56 (by norm_num))
      (RR s7 RD7 WR7 128 (by norm_num)) (by simpa using hm7 16 (by norm_num))
      (RR s7 RD7 WR7 136 (by norm_num)) (by simpa using hm7 17 (by norm_num))
  have RD8 : s8.vg.rd = s.vg.rd := rd7.trans RD7
  have WR8 : s8.vg.wr = s.vg.wr := wr7.trans WR7
  have hm8 : ∀ k < 36, s8.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m7, far _ _ _ _ (by omega) (by omega)]; exact hm7 k hk
  obtain ⟨s9, x8, ⟨W8, m8, e8⟩, h8, d8, i8, g8, rd8, wr8, lo8⟩ :=
    word8_ok s8 norm red L d7 i7 h7 hL (WW s8 WR8 64 (by norm_num))
      (RR s8 RD8 WR8 144 (by norm_num)) (by simpa using hm8 18 (by norm_num))
      (RR s8 RD8 WR8 152 (by norm_num)) (by simpa using hm8 19 (by norm_num))
  have RD9 : s9.vg.rd = s.vg.rd := rd8.trans RD8
  have WR9 : s9.vg.wr = s.vg.wr := wr8.trans WR8
  have hm9 : ∀ k < 36, s9.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m8, far _ _ _ _ (by omega) (by omega)]; exact hm8 k hk
  obtain ⟨s10, x9, ⟨W9, m9, e9⟩, h9, d9, i9, g9, rd9, wr9, lo9⟩ :=
    word9_ok s9 norm red L d8 i8 h8 hL (WW s9 WR9 72 (by norm_num))
      (RR s9 RD9 WR9 160 (by norm_num)) (by simpa using hm9 20 (by norm_num))
      (RR s9 RD9 WR9 168 (by norm_num)) (by simpa using hm9 21 (by norm_num))
      (RR s9 RD9 WR9 176 (by norm_num)) (by simpa using hm9 22 (by norm_num))
  have RD10 : s10.vg.rd = s.vg.rd := rd9.trans RD9
  have WR10 : s10.vg.wr = s.vg.wr := wr9.trans WR9
  have hm10 : ∀ k < 36, s10.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m9, far _ _ _ _ (by omega) (by omega)]; exact hm9 k hk
  obtain ⟨s11, x10, ⟨W10, m10, e10⟩, h10, d10, i10, g10, rd10, wr10, lo10⟩ :=
    word10_ok s10 norm red L d9 i9 h9 hL (WW s10 WR10 80 (by norm_num))
      (RR s10 RD10 WR10 184 (by norm_num)) (by simpa using hm10 23 (by norm_num))
      (RR s10 RD10 WR10 192 (by norm_num)) (by simpa using hm10 24 (by norm_num))
  have RD11 : s11.vg.rd = s.vg.rd := rd10.trans RD10
  have WR11 : s11.vg.wr = s.vg.wr := wr10.trans WR10
  have hm11 : ∀ k < 36, s11.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m10, far _ _ _ _ (by omega) (by omega)]; exact hm10 k hk
  obtain ⟨s12, x11, ⟨W11, m11, e11⟩, h11, d11, i11, g11, rd11, wr11, lo11⟩ :=
    word11_ok s11 norm red L d10 i10 h10 hL (WW s11 WR11 88 (by norm_num))
      (RR s11 RD11 WR11 200 (by norm_num)) (by simpa using hm11 25 (by norm_num))
      (RR s11 RD11 WR11 208 (by norm_num)) (by simpa using hm11 26 (by norm_num))
  have RD12 : s12.vg.rd = s.vg.rd := rd11.trans RD11
  have WR12 : s12.vg.wr = s.vg.wr := wr11.trans WR11
  have hm12 : ∀ k < 36, s12.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m11, far _ _ _ _ (by omega) (by omega)]; exact hm11 k hk
  obtain ⟨s13, x12, ⟨W12, m12, e12⟩, h12, d12, i12, g12, rd12, wr12, lo12⟩ :=
    word12_ok s12 norm red L d11 i11 h11 hL (WW s12 WR12 96 (by norm_num))
      (RR s12 RD12 WR12 216 (by norm_num)) (by simpa using hm12 27 (by norm_num))
      (RR s12 RD12 WR12 224 (by norm_num)) (by simpa using hm12 28 (by norm_num))
  have RD13 : s13.vg.rd = s.vg.rd := rd12.trans RD12
  have WR13 : s13.vg.wr = s.vg.wr := wr12.trans WR12
  have hm13 : ∀ k < 36, s13.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m12, far _ _ _ _ (by omega) (by omega)]; exact hm12 k hk
  obtain ⟨s14, x13, ⟨W13, m13, e13⟩, h13, d13, i13, g13, rd13, wr13, lo13⟩ :=
    word13_ok s13 norm red L d12 i12 h12 hL (WW s13 WR13 104 (by norm_num))
      (RR s13 RD13 WR13 232 (by norm_num)) (by simpa using hm13 29 (by norm_num))
      (RR s13 RD13 WR13 240 (by norm_num)) (by simpa using hm13 30 (by norm_num))
  have RD14 : s14.vg.rd = s.vg.rd := rd13.trans RD13
  have WR14 : s14.vg.wr = s.vg.wr := wr13.trans WR13
  have hm14 : ∀ k < 36, s14.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m13, far _ _ _ _ (by omega) (by omega)]; exact hm13 k hk
  obtain ⟨s15, x14, ⟨W14, m14, e14⟩, h14, d14, i14, g14, rd14, wr14, lo14⟩ :=
    word14_ok s14 norm red L d13 i13 h13 hL (WW s14 WR14 112 (by norm_num))
      (RR s14 RD14 WR14 248 (by norm_num)) (by simpa using hm14 31 (by norm_num))
      (RR s14 RD14 WR14 256 (by norm_num)) (by simpa using hm14 32 (by norm_num))
      (RR s14 RD14 WR14 264 (by norm_num)) (by simpa using hm14 33 (by norm_num))
  have RD15 : s15.vg.rd = s.vg.rd := rd14.trans RD14
  have WR15 : s15.vg.wr = s.vg.wr := wr14.trans WR14
  have hm15 : ∀ k < 36, s15.vg.mem.readW (red + BitVec.ofNat 64 (8 * k)) 64 = L k := by
    intro k hk; rw [m14, far _ _ _ _ (by omega) (by omega)]; exact hm14 k hk
  obtain ⟨s16, x15, ⟨W15, m15, e15⟩, h15, d15, i15, g15, rd15, wr15, lo15⟩ :=
    word15_ok s15 norm red L d14 i14 h14 hL (WW s15 WR15 120 (by norm_num))
      (RR s15 RD15 WR15 272 (by norm_num)) (by simpa using hm15 34 (by norm_num))
      (RR s15 RD15 WR15 280 (by norm_num)) (by simpa using hm15 35 (by norm_num))
  refine ⟨s16, Exec.block (app_of (app_of (app_of (app_of (app_of (app_of (app_of (app_of (app_of (app_of (app_of (app_of (app_of (app_of (app_of x0 x1) x2) x3) x4) x5) x6) x7) x8) x9) x10) x11) x12) x13) x14) x15), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hw := readW_words s16.vg.mem norm 16 le_rfl
    have hx := (s16.vg.mem.readW norm 1024).isLt
    simp only [words, m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0, Nat.reduceMul, readW_writeW_self] at hw
    simp (disch := omega) only [farN, readW_writeW_self] at hw
    simp only [val, hLdef, Nat.reduceMul] at *
    rw [m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0] at hx ⊢
    omega
  · intro y hy
    have farY : ∀ (m : Mem) (b : Nat) (v : BitVec 64), b + 8 ≤ 128 → (m.writeW (norm + BitVec.ofNat 64 b) v) y = m y := by
      intro m b v hb
      apply writeW_other
      rw [BitVec.toNat_sub, toNat_off _ _ (by omega)]
      rw [BitVec.toNat_sub] at hy
      have := y.isLt; omega
    simp (disch := omega) only [m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0, farY]
  · intro g hg
    rw [g15 g hg, g14 g hg, g13 g hg, g12 g hg, g11 g hg, g10 g hg, g9 g hg, g8 g hg, g7 g hg, g6 g hg, g5 g hg, g4 g hg, g3 g hg, g2 g hg, g1 g hg, g0 g hg]
  · rw [rd15, rd14, rd13, rd12, rd11, rd10, rd9, rd8, rd7, rd6, rd5, rd4, rd3, rd2, rd1, rd0]
  · rw [wr15, wr14, wr13, wr12, wr11, wr10, wr9, wr8, wr7, wr6, wr5, wr4, wr3, wr2, wr1, wr0]
  · rw [lo15, lo14, lo13, lo12, lo11, lo10, lo9, lo8, lo7, lo6, lo5, lo4, lo3, lo2, lo1, lo0]


/-- Some destination and source the routine's contract holds of. -/
def PreAny (s : S) : Prop := ∃ norm red, Pre s norm red

/-- The routine's public inputs: its pointers. -/
def Pub (s₁ s₂ : S) : Prop := s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧ s₁.vg.gpr .rsi = s₂.vg.gpr .rsi

/-- The routine's trace depends only on its pointers, not on the limbs. -/
theorem constant_time : ConstantTime I PreAny Pub Rind.X86_64.RsazRed2Norm.prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨n₁, r₁, h₁⟩ ⟨n₂, r₂, h₂⟩ ⟨edi, esi⟩ x₁ x₂
  obtain ⟨_, y₁, -⟩ := rsaz_1024_red2norm_avx2_correct s₁ n₁ r₁ h₁
  obtain ⟨_, y₂, -⟩ := rsaz_1024_red2norm_avx2_correct s₂ n₂ r₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1, ← h₁.rdi, ← h₂.rdi, ← h₁.rsi, ← h₂.rsi, edi, esi]

end rind.x86_64.rsaz_red2norm

/-- info: 'rind.x86_64.rsaz_red2norm.rsaz_1024_red2norm_avx2_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_red2norm.rsaz_1024_red2norm_avx2_correct

/-- info: 'rind.x86_64.rsaz_red2norm.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_red2norm.constant_time
