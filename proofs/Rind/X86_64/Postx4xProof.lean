module
public import RindIsa.X86_64.Postx4x
public import Rind.X86_64.Sqrx8xMontTail
public import Rind.X86_64.Mulx4xLoop
@[expose] public section

/-!
# rind's `bn_postx4x_internal`, proven

`bn_postx4x_internal_correct`: the routine `RindIsa/X86_64/Postx4x.lean` gives as `prog`, which `admin/prove lean`
checks is the machine code of rind's naked function `low::x86_64::mont_exp::bn_postx4x_internal` as rind's Linux
release build emits it, run in rind's extension of VG's x86_64 model from a state `Pre` holds of, terminates in one
`Post` relates it to, on the trace `trace` of its width and pointers alone. With `t`'s `k` words at `tp` and the
bit `c` in `rax`, it writes `(t + c·(2^(64k) - n)) mod 2^(64k)` into `rp`, `k` words, for an `n` whose first word
is not zero, as an odd `n`'s is.

`constant_time`: its trace depends only on `rcx` and the pointers. `post_mont`: run after `bn_sqrx8x_internal`,
on what `Sqrx8xSpec.InPost` says it leaves, its result is `a²·2^(-64k)` modulo `n`, below `2^(64k)` but not
necessarily below `n`, which `bn_powerx5`'s next square takes as its input.

The proof runs each block symbolically: the setup, which loads `n`'s first four words, the first less one; the
first pass's tail; and the loop's passes, each the loads and that tail, whose invariant (`Inv`) is the sum of the
words written so far and the carry. Each pass adds `t`'s next four words and `n`'s complements, masked by `-c`.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.postx4x

/-- What the routine reaches: `n`'s and `t`'s `k` words, which it reads, and `rp`'s, which it writes; `rp`'s
overlap neither of the others, and none wraps. `t` may lie inside a larger region, as in its caller's frame. -/
structure Arr (s : S) (k : Nat) (np tp rp : Addr) : Prop where
  k29 : k < 2 ^ 29
  hnp : np.toNat + 8 * k ≤ 2 ^ 64
  htp : tp.toNat + 8 * k ≤ 2 ^ 64
  hrp : rp.toNat + 8 * k ≤ 2 ^ 64
  sepN : rp.toNat + 8 * k ≤ np.toNat ∨ np.toNat + 8 * k ≤ rp.toNat
  sepT : rp.toNat + 8 * k ≤ tp.toNat ∨ tp.toNat + 8 * k ≤ rp.toNat
  rN : ⟨np, 8 * k⟩ ∈ s.vg.rd ++ s.vg.wr
  rT : ∃ b L, ⟨b, L⟩ ∈ s.vg.rd ++ s.vg.wr ∧ b.toNat ≤ tp.toNat ∧ tp.toNat + 8 * k ≤ b.toNat + L
  rP : ⟨rp, 8 * k⟩ ∈ s.vg.wr

theorem Arr.frame {s s' : S} {k : Nat} {np tp rp : Addr} {gs : List Reg} (ar : Arr s k np tp rp)
    (h : Frame s s' gs) : Arr s' k np tp rp := by
  obtain ⟨hk, hnp, htp, hrp, sepN, sepT, rN, ⟨b, L, rT, hb, hL⟩, rP⟩ := ar
  rw [← h.rd, ← h.wr] at rN rT
  rw [← h.wr] at rP
  exact ⟨hk, hnp, htp, hrp, sepN, sepT, rN, ⟨b, L, rT, hb, hL⟩, rP⟩

set_option hygiene false in
/-- Discharges the side conditions of a block's run: regions, accesses apart, and index bounds. -/
macro "px_disch" : tactic => `(tactic| no_recover first
  | decide
  | (try simp only [rd_setReg, wr_setReg, rd_arithFlags, wr_arithFlags, rd_setFlags, wr_setFlags, rd_setMem,
        wr_setMem]) <;>
     first
      | (refine inR rP ?_; simp only; bv_omega)
      | (refine inR rN ?_; simp only; bv_omega)
      | (refine inR rT ?_; simp only; bv_omega)
      | (unfold Apart; constructor <;> bv_omega)
      | (constructor <;> bv_omega)
      | omega)

/-- Runs a block with `px_disch`. -/
syntax "px_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| px_run [$xs,*]) => `(tactic|
    simp (config := { maxSteps := 4000000 }) (disch := px_disch) only [$xs,*, execAcc_cons, execAcc_nil,
      load64_of, store64_of, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs, VG.X86_64.exec,
      execAlu, execAndn, readSrc, Option.map_some, Option.bind_some, State.ea, Rind.X86_64.Mul4x.m,
      Rind.X86_64.Mul4x.mx, ofInt_lit, Int.reduceNeg, Int.reduceMod, Int.reduceToNat, Int.reducePow, ea_pos,
      disp_pos, ea_comb, ofNat_add_add, BitVec.sub_self, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reducePow,
      Nat.reduceMod, Nat.add_zero, ofNat_zero, BitVec.add_zero, add_zero', signExtend_zero, signExtend_zero',
      ofNat_add_pos, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, cf_setReg, gpr_arithFlags, mem_arithFlags,
      rd_arithFlags, wr_arithFlags, cf_arithFlags, gpr_setFlags, mem_setFlags, rd_setFlags, wr_setFlags,
      cf_setFlags, gpr_setMem, mem_setMem, rd_setMem, wr_setMem, cf_setMem, xmm_setReg, xmm_arithFlags,
      xmm_setFlags, xmm_setMem, reduceCtorEq, ↓reduceIte, List.map_nil, List.map_cons, List.append_nil,
      List.nil_append, List.cons_append])

/-! ## The words -/

/-- `n`'s words as the routine complements them: the first less one. -/
def nw (n : Nat → BitVec 64) (i : Nat) : BitVec 64 := if i = 0 then n 0 - 1 else n i

/-- The words the routine adds to `t`: `nw`'s complements, masked by `mk`. -/
def nm (n : Nat → BitVec 64) (mk : BitVec 64) (i : Nat) : BitVec 64 := ~~~(nw n i) &&& mk

/-- A carry as the routine keeps it in `r8`: its negation. -/
abbrev neg (c : Bool) : BitVec 64 := 0 - (BitVec.ofBool c).setWidth 64

theorem neg_ne (c : Bool) : decide (neg c ≠ 0) = c := by cases c <;> decide

/-- `adc`'s sum and carry. -/
theorem adc_toNat (a b : BitVec 64) (c : Bool) :
    (a + b + (BitVec.ofBool c).setWidth 64).toNat + 2 ^ 64 * (decide (2 ^ 64 ≤ a.toNat + b.toNat + c.toNat)).toNat =
      a.toNat + b.toNat + c.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  rw [BitVec.toNat_add, BitVec.toNat_add, ofBool_toNat]
  by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat + c.toNat
  · simp only [h, decide_true, Bool.toNat_true]; omega
  · simp only [h, decide_false, Bool.toNat_false]; omega

theorem gsum_not (f : Nat → BitVec 64) (m : Nat) :
    val (fun i => ~~~(f i)) m + val f m + 1 = 2 ^ (64 * m) := by
  induction m with
  | zero => simp [val, gsum]
  | succ m ih =>
    simp only [val, gsum] at ih ⊢
    have h := (f m).isLt
    have e : 2 ^ (64 * (m + 1)) = 2 ^ (64 * m) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
    rw [BitVec.toNat_not, e]
    generalize 2 ^ (64 * m) = P at ih ⊢
    have e2 : (2 ^ 64 - 1 - (f m).toNat) * P + (f m).toNat * P = (2 ^ 64 - 1) * P := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    generalize (2 ^ 64 - 1 - (f m).toNat) * P = X at e2 ⊢
    generalize (f m).toNat * P = Y at e2 ⊢
    omega

theorem val_nw (n : Nat → BitVec 64) (m : Nat) (hm : 0 < m) (h0 : n 0 ≠ 0) : val (nw n) m + 1 = val n m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [val, gsum_succ]
  have e : gsum (fun i => (nw n (i + 1)).toNat) m = gsum (fun i => (n (i + 1)).toNat) m :=
    gsum_congr fun i _ => by simp [nw]
  rw [e]
  have h1 : (n 0 - 1).toNat + 1 = (n 0).toNat := by
    have : (n 0).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
    rw [BitVec.toNat_sub]; simp; omega
  simp only [nw, ↓reduceIte]
  omega

/-- The words the routine adds sum to `2^(64m) - n` under the full mask, and to zero under none. -/
theorem val_nm (n : Nat → BitVec 64) (m : Nat) (hm : 0 < m) (h0 : n 0 ≠ 0) (c : Bool) :
    val (nm n (neg c)) m = c.toNat * (2 ^ (64 * m) - val n m) := by
  cases c
  · have : nm n (neg false) = fun _ => 0 := by funext i; simp [nm, neg]
    rw [this, val_zero]; simp
  · have : nm n (neg true) = fun i => ~~~(nw n i) := by
      funext i
      simp only [nm, neg]
      rw [show (0 : BitVec 64) - (BitVec.ofBool true).setWidth 64 = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
    rw [this]
    have h1 := gsum_not (nw n) m
    have h2 := val_nw n m hm h0
    simp only [Bool.toNat_true, Nat.one_mul]
    omega

/-! ## The blocks -/

def setupTrace (np : Addr) : List Leak :=
  [.addr np, .addr (wa np 1), .addr (wa np 2), .addr (wa np 3)]

theorem sar_neg8k (k : Nat) (hk8 : 8 ≤ k) (hk : k < 2 ^ 29) (h8 : k % 8 = 0) :
    (BitVec.ofNat 64 (18446744073709551616 - 8 * k)).sshiftRight 5 = BitVec.ofNat 64 (2 ^ 64 - k / 4) :=
  sqrx8xmont.sar5 k hk8 hk h8

set_option maxHeartbeats 4000000 in
theorem setup_ok (s : S) (k : Nat) (np tp rp : Addr) (c : Bool) (ar : Arr s k np tp rp)
    (hk8 : 8 ≤ k) (h8 : k % 8 = 0)
    (hrbp : s.vg.gpr .rbp = np) (hrcx : s.vg.gpr .rcx = BitVec.ofNat 64 (2 ^ 64 - 8 * k))
    (hrax : s.vg.gpr .rax = (BitVec.ofBool c).setWidth 64) (hx1 : sqrx8x.xlo s .xmm1 = rp) :
    ∃ s', execBlock I Rind.X86_64.Postx4x.setup s = some (s', setupTrace np) ∧
      s'.vg.gpr .r12 = s.vg.mem.readW np 64 - 1 ∧ s'.vg.gpr .r13 = s.vg.mem.readW (wa np 1) 64 ∧
      s'.vg.gpr .r14 = s.vg.mem.readW (wa np 2) 64 ∧ s'.vg.gpr .r15 = s.vg.mem.readW (wa np 3) 64 ∧
      s'.vg.gpr .rax = neg c ∧ s'.vg.gpr .r8 = neg false ∧
      s'.vg.gpr .rcx = BitVec.ofNat 64 (2 ^ 64 - k / 4) ∧
      s'.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k) ∧ s'.vg.gpr .r10 = BitVec.ofNat 64 (2 ^ 64 - 8 * k) ∧
      s'.vg.gpr .rdx = rp ∧ s'.vg.gpr .rsi = rp ∧ s'.vg.gpr .rbp = np ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hnp, htp, hrp, sepN, sepT, rN, ⟨bT, LT, rT, hbT, hLT⟩, rP⟩ := ar
  simp only [sqrx8x.xlo] at hx1
  apply ex_of_eq
  · rw [execBlock_acc]
    px_run [Rind.X86_64.Postx4x.setup, hrbp, hrcx, hrax, hx1, sqrx8x.extract_lo, sar_neg8k k hk8 hk h8,
      sqrx8xmont.lsb4 k hk8 hk h8, Nat.reduceLeDiff, and_self, wa_zero, BitVec.xor_self]
    rfl
  · rfl
  · wt_close

def loadsTrace (np : Addr) (j : Nat) : List Leak :=
  [.addr (wa np j), .addr (wa np (j + 1)), .addr (wa np (j + 2)), .addr (wa np (j + 3))]

set_option maxHeartbeats 4000000 in
theorem loads_ok (s : S) (j k : Nat) (np tp rp : Addr) (hjk : j + 4 ≤ k) (ar : Arr s k np tp rp)
    (hrbp : s.vg.gpr .rbp = wa np j) :
    ∃ s', execBlock I Rind.X86_64.Postx4x.loads s = some (s', loadsTrace np j) ∧
      s'.vg.gpr .r12 = s.vg.mem.readW (wa np j) 64 ∧ s'.vg.gpr .r13 = s.vg.mem.readW (wa np (j + 1)) 64 ∧
      s'.vg.gpr .r14 = s.vg.mem.readW (wa np (j + 2)) 64 ∧ s'.vg.gpr .r15 = s.vg.mem.readW (wa np (j + 3)) 64 ∧
      s'.vg.mem = s.vg.mem ∧ s'.vg.cf = s.vg.cf ∧ Frame s s' [.r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hnp, htp, hrp, sepN, sepT, rN, ⟨bT, LT, rT, hbT, hLT⟩, rP⟩ := ar
  apply ex_of_eq
  · rw [execBlock_acc]
    px_run [Rind.X86_64.Postx4x.loads, hrbp]
    rfl
  · rfl
  · wt_close

def bodyTrace (tp rp : Addr) (j : Nat) : List Leak :=
  [.addr (wa tp j), .addr (wa tp (j + 1)), .addr (wa tp (j + 2)), .addr (wa tp (j + 3)),
   .addr (wa rp j), .addr (wa rp (j + 1)), .addr (wa rp (j + 2)), .addr (wa rp (j + 3))]

set_option maxHeartbeats 8000000 in
theorem body_ok (s : S) (j k : Nat) (np tp rp x mk w0 w1 w2 w3 : BitVec 64) (c : Bool) (T : Nat → BitVec 64)
    (hjk : j + 4 ≤ k) (ar : Arr s k np tp rp)
    (hrbp : s.vg.gpr .rbp = wa np j) (hrdi : s.vg.gpr .rdi = wa tp j) (hrdx : s.vg.gpr .rdx = wa rp j)
    (hrcx : s.vg.gpr .rcx = x) (hrax : s.vg.gpr .rax = mk) (hr8 : s.vg.gpr .r8 = neg c)
    (h12 : s.vg.gpr .r12 = w0) (h13 : s.vg.gpr .r13 = w1) (h14 : s.vg.gpr .r14 = w2)
    (h15 : s.vg.gpr .r15 = w3)
    (hT : ∀ i, j ≤ i → i < j + 4 → s.vg.mem.readW (wa tp i) 64 = T i) :
    let a0 := ~~~w0 &&& mk
    let a1 := ~~~w1 &&& mk
    let a2 := ~~~w2 &&& mk
    let a3 := ~~~w3 &&& mk
    let y0 := a0 + T j + (BitVec.ofBool c).setWidth 64
    let c1 := decide (2 ^ 64 ≤ a0.toNat + (T j).toNat + c.toNat)
    let y1 := a1 + T (j + 1) + (BitVec.ofBool c1).setWidth 64
    let c2 := decide (2 ^ 64 ≤ a1.toNat + (T (j + 1)).toNat + c1.toNat)
    let y2 := a2 + T (j + 2) + (BitVec.ofBool c2).setWidth 64
    let c3 := decide (2 ^ 64 ≤ a2.toNat + (T (j + 2)).toNat + c2.toNat)
    let y3 := a3 + T (j + 3) + (BitVec.ofBool c3).setWidth 64
    let c4 := decide (2 ^ 64 ≤ a3.toNat + (T (j + 3)).toNat + c3.toNat)
    ∃ s', execBlock I Rind.X86_64.Postx4x.body s = some (s', bodyTrace tp rp j) ∧
      s'.vg.gpr .rbp = wa np (j + 4) ∧ s'.vg.gpr .rdi = wa tp (j + 4) ∧ s'.vg.gpr .rdx = wa rp (j + 4) ∧
      s'.vg.gpr .rcx = x + 1 ∧ s'.vg.zf = some (x + 1 == 0) ∧ s'.vg.gpr .r8 = neg c4 ∧
      s'.vg.mem = (((s.vg.mem.writeW (wa rp j) y0).writeW (wa rp (j + 1)) y1).writeW (wa rp (j + 2)) y2).writeW
        (wa rp (j + 3)) y3 ∧
      Frame s s' [.rbp, .rdi, .rdx, .rcx, .r8, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hnp, htp, hrp, sepN, sepT, rN, ⟨bT, LT, rT, hbT, hLT⟩, rP⟩ := ar
  intro a0 a1 a2 a3 y0 c1 y1 c2 y2 c3 y3 c4
  apply ex_of_eq
  · rw [execBlock_acc]
    px_run [Rind.X86_64.Postx4x.body, hrbp, hrdi, hrdx, hrcx, hrax, hr8, h12, h13, h14, h15, hT, neg_ne,
      sqrx8xmont.exec_inc]
    rfl
  · rfl
  · wt_close

/-! ## The loop -/

/-- The state before the pass from word `j`: the pointers and count `j` words on, the words of `rp` below `j`
and the carry the sum of `t`'s and the masked complements', memory as it was outside `rp`, and `n`'s and `t`'s
words where they were. -/
structure Inv (s₀ s : S) (k : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (mk : BitVec 64) (j : Nat) :
    Prop where
  rbp : s.vg.gpr .rbp = wa np j
  rdi : s.vg.gpr .rdi = wa tp j
  rdx : s.vg.gpr .rdx = wa rp j
  rcx : s.vg.gpr .rcx = BitVec.ofNat 64 (2 ^ 64 - k / 4 + j / 4)
  rax : s.vg.gpr .rax = mk
  sum : ∃ c : Bool, s.vg.gpr .r8 = neg c ∧
    val (fun i => s.vg.mem.readW (wa rp i) 64) j + c.toNat * 2 ^ (64 * j) = val T j + val (nm n mk) j
  hT : ∀ i < k, s.vg.mem.readW (wa tp i) 64 = T i
  hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i
  keeps : ∀ y, 8 * k ≤ (y - rp).toNat → s.vg.mem y = s₀.vg.mem y
  frame : Frame s₀ s [.rax, .rcx, .rdx, .rdi, .rbp, .r8, .r12, .r13, .r14, .r15]

theorem keeps_write (M : Mem) (rp y : Addr) (k i : Nat) (v : BitVec 64) (hi : i < k)
    (hy : 8 * k ≤ (y - rp).toNat) : M.writeW (wa rp i) v y = M y := by
  simp only [Mem.writeW]
  apply write_other
  simp only [wa]
  bv_omega

theorem apart_words (p q : Addr) (k i i' : Nat) (hi : i < k) (hi' : i' < k) (hp : p.toNat + 8 * k ≤ 2 ^ 64)
    (hq : q.toNat + 8 * k ≤ 2 ^ 64) (h : p.toNat + 8 * k ≤ q.toNat ∨ q.toNat + 8 * k ≤ p.toNat) :
    Apart (wa p i) (wa q i') := by
  unfold Apart; simp only [wa]; constructor <;> bv_omega

theorem apart_self (p : Addr) (k i i' : Nat) (hi : i < k) (hi' : i' < k) (hne : i ≠ i')
    (hp : p.toNat + 8 * k ≤ 2 ^ 64) : Apart (wa p i) (wa p i') := by
  unfold Apart; simp only [wa]; constructor <;> bv_omega

/-- Four words written at `rp` from `j` keep every other word's read. -/
theorem read4 (M : Mem) (rp a : Addr) (j : Nat) (y0 y1 y2 y3 : BitVec 64)
    (h0 : Apart (wa rp j) a) (h1 : Apart (wa rp (j + 1)) a) (h2 : Apart (wa rp (j + 2)) a)
    (h3 : Apart (wa rp (j + 3)) a) :
    ((((M.writeW (wa rp j) y0).writeW (wa rp (j + 1)) y1).writeW (wa rp (j + 2)) y2).writeW (wa rp (j + 3)) y3).readW
      a 64 = M.readW a 64 := by
  rw [readW_writeW_sep _ _ _ _ h3, readW_writeW_sep _ _ _ _ h2, readW_writeW_sep _ _ _ _ h1,
    readW_writeW_sep _ _ _ _ h0]

theorem v4_chain (a0 a1 a2 a3 t0 t1 t2 t3 : BitVec 64) (c : Bool) :
    let y0 := a0 + t0 + (BitVec.ofBool c).setWidth 64
    let c1 := decide (2 ^ 64 ≤ a0.toNat + t0.toNat + c.toNat)
    let y1 := a1 + t1 + (BitVec.ofBool c1).setWidth 64
    let c2 := decide (2 ^ 64 ≤ a1.toNat + t1.toNat + c1.toNat)
    let y2 := a2 + t2 + (BitVec.ofBool c2).setWidth 64
    let c3 := decide (2 ^ 64 ≤ a2.toNat + t2.toNat + c2.toNat)
    let y3 := a3 + t3 + (BitVec.ofBool c3).setWidth 64
    let c4 := decide (2 ^ 64 ≤ a3.toNat + t3.toNat + c3.toNat)
    v4 y0 y1 y2 y3 + 2 ^ 256 * c4.toNat = v4 t0 t1 t2 t3 + v4 a0 a1 a2 a3 + c.toNat := by
  dsimp only
  have e0 := adc_toNat a0 t0 c
  have e1 := adc_toNat a1 t1 (decide (2 ^ 64 ≤ a0.toNat + t0.toNat + c.toNat))
  have e2 := adc_toNat a2 t2 (decide (2 ^ 64 ≤ a1.toNat + t1.toNat +
    (decide (2 ^ 64 ≤ a0.toNat + t0.toNat + c.toNat)).toNat))
  have e3 := adc_toNat a3 t3 (decide (2 ^ 64 ≤ a2.toNat + t2.toNat + (decide (2 ^ 64 ≤ a1.toNat + t1.toNat +
    (decide (2 ^ 64 ≤ a0.toNat + t0.toNat + c.toNat)).toNat)).toNat))
  simp only [v4]
  omega

/-- A pass from word `j`, its loads already run: `body`'s run keeps the invariant at `j + 4`. -/
theorem body_inv (s₀ s : S) (k j : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (mk x : BitVec 64)
    (hjk : j + 4 ≤ k) (ar : Arr s k np tp rp) (hI : Inv s₀ s k np tp rp T n mk j)
    (h12 : s.vg.gpr .r12 = nw n j) (h13 : s.vg.gpr .r13 = nw n (j + 1)) (h14 : s.vg.gpr .r14 = nw n (j + 2))
    (h15 : s.vg.gpr .r15 = nw n (j + 3)) (hrcx : s.vg.gpr .rcx = x) :
    ∃ s', execBlock I Rind.X86_64.Postx4x.body s = some (s', bodyTrace tp rp j) ∧ s'.vg.zf = some (x + 1 == 0) ∧
      s'.vg.gpr .rcx = x + 1 ∧
      (∀ y, 8 * k ≤ (y - rp).toNat → s'.vg.mem y = s₀.vg.mem y) ∧
      (∀ i < k, s'.vg.mem.readW (wa tp i) 64 = T i) ∧ (∀ i < k, s'.vg.mem.readW (wa np i) 64 = n i) ∧
      (∃ c : Bool, s'.vg.gpr .r8 = neg c ∧
        val (fun i => s'.vg.mem.readW (wa rp i) 64) (j + 4) + c.toNat * 2 ^ (64 * (j + 4)) =
          val T (j + 4) + val (nm n mk) (j + 4)) ∧
      s'.vg.gpr .rbp = wa np (j + 4) ∧ s'.vg.gpr .rdi = wa tp (j + 4) ∧ s'.vg.gpr .rdx = wa rp (j + 4) ∧
      Frame s s' [.rbp, .rdi, .rdx, .rcx, .r8, .r12, .r13, .r14, .r15] ∧
      Frame s₀ s' [.rax, .rcx, .rdx, .rdi, .rbp, .r8, .r12, .r13, .r14, .r15] := by
  obtain ⟨c, hr8, hsum⟩ := hI.sum
  have hk := ar.k29; have hrp := ar.hrp; have htp := ar.htp; have hnp := ar.hnp
  obtain ⟨s', hx, hbp, hdi, hdx, hcx, hzf, h8', hM, hF⟩ :=
    body_ok s j k np tp rp x mk _ _ _ _ c T hjk ar hI.rbp hI.rdi hI.rdx hrcx hI.rax hr8 h12 h13 h14 h15
      (fun i _ hi => hI.hT i (by omega))
  refine ⟨s', hx, hzf, hcx, ?_, ?_, ?_, ⟨_, h8', ?_⟩, hbp, hdi, hdx, hF, ?_⟩
  · intro y hy
    rw [hM, keeps_write _ _ _ k _ _ (by omega) hy, keeps_write _ _ _ k _ _ (by omega) hy,
      keeps_write _ _ _ k _ _ (by omega) hy, keeps_write _ _ _ k _ _ (by omega) hy]
    exact hI.keeps y hy
  · intro i hi
    rw [hM, read4 _ _ _ _ _ _ _ _ (apart_words _ _ k _ _ (by omega) hi hrp htp ar.sepT)
      (apart_words _ _ k _ _ (by omega) hi hrp htp ar.sepT) (apart_words _ _ k _ _ (by omega) hi hrp htp ar.sepT)
      (apart_words _ _ k _ _ (by omega) hi hrp htp ar.sepT)]
    exact hI.hT i hi
  · intro i hi
    rw [hM, read4 _ _ _ _ _ _ _ _ (apart_words _ _ k _ _ (by omega) hi hrp hnp ar.sepN)
      (apart_words _ _ k _ _ (by omega) hi hrp hnp ar.sepN) (apart_words _ _ k _ _ (by omega) hi hrp hnp ar.sepN)
      (apart_words _ _ k _ _ (by omega) hi hrp hnp ar.sepN)]
    exact hI.hN i hi
  · rw [val_add4, val_add4 T, val_add4 (nm n mk)]
    have hlow : val (fun i => s'.vg.mem.readW (wa rp i) 64) j = val (fun i => s.vg.mem.readW (wa rp i) 64) j :=
      val_congr fun i hi => by
        rw [hM, read4 _ _ _ _ _ _ _ _ (apart_self _ k _ _ (by omega) (by omega) (by omega) hrp)
          (apart_self _ k _ _ (by omega) (by omega) (by omega) hrp)
          (apart_self _ k _ _ (by omega) (by omega) (by omega) hrp)
          (apart_self _ k _ _ (by omega) (by omega) (by omega) hrp)]
    rw [hlow, hM]
    rw [readW_writeW_sep _ _ _ _ (apart_self _ k _ _ (by omega) (by omega) (by omega) hrp),
      readW_writeW_sep _ _ _ _ (apart_self _ k _ _ (by omega) (by omega) (by omega) hrp),
      readW_writeW_sep _ _ _ _ (apart_self _ k _ _ (by omega) (by omega) (by omega) hrp),
      readW_writeW_self]
    rw [readW_writeW_sep _ _ _ _ (apart_self _ k _ _ (by omega) (by omega) (by omega) hrp),
      readW_writeW_sep _ _ _ _ (apart_self _ k _ _ (by omega) (by omega) (by omega) hrp),
      readW_writeW_self]
    rw [readW_writeW_sep _ _ _ _ (apart_self _ k _ _ (by omega) (by omega) (by omega) hrp), readW_writeW_self]
    rw [readW_writeW_self]
    have hc := v4_chain (~~~(nw n j) &&& mk) (~~~(nw n (j + 1)) &&& mk) (~~~(nw n (j + 2)) &&& mk)
      (~~~(nw n (j + 3)) &&& mk) (T j) (T (j + 1)) (T (j + 2)) (T (j + 3)) c
    simp only [nm]
    have e : 2 ^ (64 * (j + 4)) = 2 ^ (64 * j) * 2 ^ 256 := by
      rw [show 64 * (j + 4) = 64 * j + 256 by ring, Nat.pow_add]
    rw [e]
    dsimp only at hc
    have h2 : 2 ^ (64 * j) * _ = 2 ^ (64 * j) * _ := congrArg (2 ^ (64 * j) * ·) hc
    linarith [hsum, h2]
  · refine hI.frame.trans (hF.mono fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ## The routine -/

/-- The routine's entry, as `bn_sqrx8x_internal` leaves it: `rbp` at `n`, `rdi` at `t`, `rcx` `-8k`, the carry
bit `c` in `rax`, and `rp` in `xmm1`; `k` a multiple of eight from eight; `n` odd, so its first word is not
zero. -/
structure Pre (s : S) (k : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (c : Bool) : Prop where
  k8 : 8 ≤ k
  k0 : k % 8 = 0
  ar : Arr s k np tp rp
  rbp : s.vg.gpr .rbp = np
  rdi : s.vg.gpr .rdi = tp
  rcx : s.vg.gpr .rcx = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  rax : s.vg.gpr .rax = (BitVec.ofBool c).setWidth 64
  x1 : sqrx8x.xlo s .xmm1 = rp
  hT : ∀ i < k, s.vg.mem.readW (wa tp i) 64 = T i
  hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i
  n0 : n 0 ≠ 0

/-- The routine's result: `rp`'s `k` words are `t + c·(2^(64k) - n)` modulo `2^(64k)`; `rsi` is `rp` and `r9`
`8k`, as the next square takes them, and `r10` `-8k`, which `bn_powerx5` passes its multiplication; memory is as
it was outside `rp`; and the rest of the state but the registers it names and the flags is as it was. -/
structure Post (s s' : S) (k : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (c : Bool) : Prop where
  out : val (fun i => s'.vg.mem.readW (wa rp i) 64) k =
    (val T k + c.toNat * (2 ^ (64 * k) - val n k)) % 2 ^ (64 * k)
  rsi : s'.vg.gpr .rsi = rp
  r9 : s'.vg.gpr .r9 = BitVec.ofNat 64 (8 * k)
  r10 : s'.vg.gpr .r10 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  keeps : ∀ y, 8 * k ≤ (y - rp).toNat → s'.vg.mem y = s.vg.mem y
  frame : Frame s s' [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r13, .r14, .r15]

def passTrace (np tp rp : Addr) (j : Nat) : List Leak := [] ++ (loadsTrace np j ++ bodyTrace tp rp j)

/-- The routine's trace, of its width and pointers alone. -/
def trace (k : Nat) (np tp rp : Addr) : List Leak :=
  setupTrace np ++ (bodyTrace tp rp 0 ++ ((.branch false :: loopTrace (passTrace np tp rp) 4 4 (k / 4 - 2)) ++ []))

theorem rcx_succ (k j : Nat) :
    BitVec.ofNat 64 (2 ^ 64 - k / 4 + j / 4) + 1 = BitVec.ofNat 64 (2 ^ 64 - k / 4 + (j + 4) / 4) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem rcx_zero (k j : Nat) (hk : k < 2 ^ 29) (hj : j + 4 ≤ k) (h4 : j % 4 = 0) (hk4 : k % 4 = 0) :
    (BitVec.ofNat 64 (2 ^ 64 - k / 4 + j / 4) + 1 == 0) = decide (j + 4 = k) := by
  rw [rcx_succ k j]
  by_cases h : j + 4 = k
  · subst h; simp only [decide_true]
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp only [h, decide_false]
    rw [beq_eq_false_iff_ne]; intro he
    have := congrArg BitVec.toNat he
    simp at this; omega

theorem align_ok (s : S) : execBlock I [Rind.X86_64.Instr.align 16] s = some (s, []) := rfl

theorem frame_sub {s s' : S} {gs gs' : List Reg} (h : Frame s s' gs) (hg : ∀ r ∈ gs, r ∈ gs') :
    Frame s s' gs' := h.mono hg

set_option maxHeartbeats 1000000 in
theorem neg_r9_ok (s : S) (k : Nat) (hk : k < 2 ^ 29) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)) :
    ∃ s', execBlock I [Rind.X86_64.Instr.neg .r9] s = some (s', []) ∧
      s'.vg.gpr .r9 = BitVec.ofNat 64 (8 * k) ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' [.r9] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    px_run [hr9]
    rfl
  · rfl
  · refine ⟨?_, rfl, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    · simp only [gpr_setReg, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; simp; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [gpr_setReg, gpr_arithFlags, hr, ↓reduceIte]

/-- A pass from word `j ≥ 4`: the loads, then `body`. -/
theorem pass_ok (s₀ s : S) (k j : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (mk : BitVec 64)
    (hjk : j + 4 ≤ k) (hj4 : 4 ≤ j) (hj : j % 4 = 0) (hk4 : k % 4 = 0) (ar : Arr s₀ k np tp rp)
    (hI : Inv s₀ s k np tp rp T n mk j) :
    ∃ s', Exec I Rind.X86_64.Postx4x.pass s (passTrace np tp rp j) s' ∧
      I.eval (.vg .ne) s' = some (!decide (j + 4 = k)) ∧ Inv s₀ s' k np tp rp T n mk (j + 4) := by
  have ar' := ar.frame hI.frame
  have hk := ar.k29
  obtain ⟨s₁, hx₁, h12, h13, h14, h15, hM₁, -, hF₁⟩ := loads_ok s j k np tp rp hjk ar' hI.rbp
  have hI₁ : Inv s₀ s₁ k np tp rp T n mk j := by
    obtain ⟨c, hr8, hsum⟩ := hI.sum
    refine ⟨(hF₁.gpr _ (by simp)).trans hI.rbp, (hF₁.gpr _ (by simp)).trans hI.rdi,
      (hF₁.gpr _ (by simp)).trans hI.rdx, (hF₁.gpr _ (by simp)).trans hI.rcx, (hF₁.gpr _ (by simp)).trans hI.rax,
      ⟨c, (hF₁.gpr _ (by simp)).trans hr8, by rw [hM₁]; exact hsum⟩, by rw [hM₁]; exact hI.hT,
      by rw [hM₁]; exact hI.hN, by rw [hM₁]; exact hI.keeps, hI.frame.trans (hF₁.mono ?_)⟩
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  have hn : ∀ i < 4, s.vg.mem.readW (wa np (j + i)) 64 = nw n (j + i) := fun i hi => by
    rw [hI.hN _ (by omega)]; simp only [nw, show j + i ≠ 0 by omega, ↓reduceIte]
  obtain ⟨s', hx, hzf, hcx, hkeep, hT', hN', hsum', hbp, hdi, hdx, hF', hF⟩ :=
    body_inv s₀ s₁ k j np tp rp T n mk _ hjk (ar.frame hI₁.frame) hI₁
      (h12.trans (by simpa using hn 0 (by omega))) (h13.trans (hn 1 (by omega)))
      (h14.trans (hn 2 (by omega))) (h15.trans (hn 3 (by omega))) hI₁.rcx
  refine ⟨s', Exec.seq (Exec.block (align_ok s)) (Exec.seq (Exec.block hx₁) (Exec.block hx)), ?_, ?_⟩
  · simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, hzf, Option.map_some,
      rcx_zero k j hk hjk hj hk4]
  · refine ⟨hbp, hdi, hdx, ?_, (hF'.gpr .rax (by simp)).trans hI₁.rax, hsum', hT', hN', hkeep, hF⟩
    rw [hcx, rcx_succ k j]

/-- The trace of `prog`'s branch past the first pass. -/
def loopPart (k : Nat) (np tp rp : Addr) : List Leak :=
  .branch false :: loopTrace (passTrace np tp rp) 4 4 (k / 4 - 2)

set_option maxHeartbeats 4000000 in
/-- From what `setup` leaves, as `bn_mulx4x_internal`'s last block also leaves it: the first pass, `body`, then the
loop of the others, which leave `(t + c·(2^(64k) - n)) mod 2^(64k)` in `rp`. -/
theorem main_ok (s₁ : S) (k : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (c : Bool)
    (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (ar : Arr s₁ k np tp rp)
    (h12 : s₁.vg.gpr .r12 = n 0 - 1) (h13 : s₁.vg.gpr .r13 = n 1) (h14 : s₁.vg.gpr .r14 = n 2)
    (h15 : s₁.vg.gpr .r15 = n 3) (hax : s₁.vg.gpr .rax = neg c) (hr8 : s₁.vg.gpr .r8 = neg false)
    (hcx : s₁.vg.gpr .rcx = BitVec.ofNat 64 (2 ^ 64 - k / 4)) (hdx : s₁.vg.gpr .rdx = rp)
    (hbp : s₁.vg.gpr .rbp = np) (hdi : s₁.vg.gpr .rdi = tp)
    (hT : ∀ i < k, s₁.vg.mem.readW (wa tp i) 64 = T i) (hN : ∀ i < k, s₁.vg.mem.readW (wa np i) 64 = n i)
    (hn0 : n 0 ≠ 0) :
    ∃ s₂ s₃, Exec I (.block Rind.X86_64.Postx4x.body) s₁ (bodyTrace tp rp 0) s₂ ∧
      Exec I (.ite (.vg .e) (.block []) (.loop Rind.X86_64.Postx4x.pass (.vg .ne))) s₂ (loopPart k np tp rp) s₃ ∧
      val (fun i => s₃.vg.mem.readW (wa rp i) 64) k =
        (val T k + c.toNat * (2 ^ (64 * k) - val n k)) % 2 ^ (64 * k) ∧
      (∀ y, 8 * k ≤ (y - rp).toNat → s₃.vg.mem y = s₁.vg.mem y) ∧
      Frame s₁ s₃ [.rax, .rcx, .rdx, .rdi, .rbp, .r8, .r12, .r13, .r14, .r15] := by
  have hk := ar.k29
  have hI₀ : Inv s₁ s₁ k np tp rp T n (neg c) 0 :=
    ⟨by rw [hbp, wa_zero], by rw [hdi, wa_zero], by rw [hdx, wa_zero], by rw [hcx]; simp, hax,
      ⟨false, hr8, by simp [val, gsum]⟩, hT, hN, fun y _ => rfl, Frame.refl _ _⟩
  obtain ⟨s₂, hx₂, hzf₂, hcx₂, hkeep₂, hT₂, hN₂, hsum₂, hbp₂, hdi₂, hdx₂, hB₂, hF₂⟩ :=
    body_inv s₁ s₁ k 0 np tp rp T n (neg c) _ (by omega) ar hI₀ (by rw [h12]; simp [nw]) (by rw [h13]; simp [nw])
      (by rw [h14]; simp [nw]) (by rw [h15]; simp [nw]) hcx
  have hI₂ : Inv s₁ s₂ k np tp rp T n (neg c) 4 :=
    ⟨hbp₂, hdi₂, hdx₂, by rw [hcx₂]; simpa using rcx_succ k 0, (hB₂.gpr .rax (by simp)).trans hax, hsum₂, hT₂,
      hN₂, hkeep₂, hF₂⟩
  have hk4 : k % 4 = 0 := by omega
  obtain ⟨s₃, hx₃, hI₃⟩ := loop_ok (fun j s' => Inv s₁ s' k np tp rp T n (neg c) j)
    (fun j => j + 4 ≤ k ∧ 4 ≤ j ∧ j % 4 = 0) (fun j => !decide (j + 4 = k)) (passTrace np tp rp) 4
    (fun j s' hI hR => pass_ok s₁ s' k j np tp rp T n (neg c) hR.1 hR.2.1 hR.2.2 hk4 ar hI)
    (k / 4 - 2) 4 s₂ hI₂ (fun i hi => ⟨by omega, by omega, by omega⟩)
    (fun i hi => by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega)
    (by simp only [Bool.not_eq_false', decide_eq_true_eq]; omega)
  rw [show 4 + 4 * (k / 4 - 2 + 1) = k by omega] at hI₃
  have hzf : I.eval (.vg .e) s₂ = some false := by
    simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, hzf₂, rcx_zero k 0 hk (by omega) rfl hk4]
    simp
    (intro he; have := congrArg BitVec.toNat he; simp at this; omega)
  obtain ⟨c', -, hsum⟩ := hI₃.sum
  have hnm := val_nm n k (by omega) hn0 c
  have hlt := val_lt (fun i => s₃.vg.mem.readW (wa rp i) 64) k
  refine ⟨s₂, s₃, Exec.block hx₂, Exec.iteF hzf hx₃, ?_, hI₃.keeps, hI₃.frame⟩
  rw [← hnm, ← hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

set_option maxHeartbeats 4000000 in
/-- `bn_postx4x_internal` meets its contract, on `trace`. -/
theorem bn_postx4x_internal_correct (s : S) (k : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (c : Bool)
    (h : Pre s k np tp rp T n c) :
    ∃ s', Exec I Rind.X86_64.Postx4x.prog s (trace k np tp rp) s' ∧ Post s s' k np tp rp T n c := by
  have ar := h.ar
  have hk := ar.k29; have hk8 := h.k8; have hk0 := h.k0
  obtain ⟨s₁, hx₁, h12, h13, h14, h15, hax, hr8, hcx, hr9, hr10, hdx, hsi, hbp, hM₁, hF₁⟩ :=
    setup_ok s k np tp rp c ar hk8 hk0 h.rbp h.rcx h.rax h.x1
  have hn : ∀ i < 4, s.vg.mem.readW (wa np i) 64 = n i := fun i hi => h.hN i (by omega)
  obtain ⟨s₂, s₃, hx₂, hx₃, hout, hkeep, hF₃⟩ :=
    main_ok s₁ k np tp rp T n c hk8 hk0 (ar.frame hF₁) (by rw [h12, ← wa_zero np, hn 0 (by omega)])
      (by rw [h13, hn 1 (by omega)]) (by rw [h14, hn 2 (by omega)]) (by rw [h15, hn 3 (by omega)]) hax hr8 hcx
      hdx hbp ((hF₁.gpr .rdi (by simp)).trans h.rdi) (by rw [hM₁]; exact h.hT) (by rw [hM₁]; exact h.hN) h.n0
  obtain ⟨s₄, hx₄, hr9₄, hM₄, hF₄⟩ := neg_r9_ok s₃ k hk (by rw [hF₃.gpr .r9 (by simp), hr9])
  refine ⟨s₄, Exec.seq (Exec.block hx₁) (Exec.seq hx₂ (Exec.seq hx₃ (Exec.block hx₄))), ?_⟩
  refine ⟨by rw [hM₄]; exact hout, (hF₄.gpr .rsi (by simp)).trans ((hF₃.gpr .rsi (by simp)).trans hsi), hr9₄,
    (hF₄.gpr .r10 (by simp)).trans ((hF₃.gpr .r10 (by simp)).trans hr10),
    fun y hy => by rw [hM₄, hkeep y hy, hM₁], (hF₁.mono ?_).trans ((hF₃.mono ?_).trans (hF₄.mono ?_))⟩
  all_goals intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  all_goals rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Some width, pointers, and words the routine's contract holds of. -/
def PreAny (s : S) : Prop := ∃ k np tp rp T n c, Pre s k np tp rp T n c

/-- The routine's public inputs: `rcx`, which gives the width, and the pointers in `rbp`, `rdi`, and `xmm1`. -/
def Pub (s₁ s₂ : S) : Prop :=
  s₁.vg.gpr .rcx = s₂.vg.gpr .rcx ∧ s₁.vg.gpr .rbp = s₂.vg.gpr .rbp ∧ s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧
    sqrx8x.xlo s₁ .xmm1 = sqrx8x.xlo s₂ .xmm1

/-- The routine's trace depends only on its public inputs. -/
theorem constant_time : ConstantTime I PreAny Pub Rind.X86_64.Postx4x.prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨k₁, np₁, tp₁, rp₁, T₁, n₁, c₁, h₁⟩ ⟨k₂, np₂, tp₂, rp₂, T₂, n₂, c₂, h₂⟩
    ⟨ecx, ebp, edi, ex1⟩ x₁ x₂
  obtain ⟨_, y₁, -⟩ := bn_postx4x_internal_correct s₁ k₁ np₁ tp₁ rp₁ T₁ n₁ c₁ h₁
  obtain ⟨_, y₂, -⟩ := bn_postx4x_internal_correct s₂ k₂ np₂ tp₂ rp₂ T₂ n₂ c₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1]
  have hk : k₁ = k₂ := by
    have e := congrArg BitVec.toNat (h₁.rcx.symm.trans (ecx.trans h₂.rcx))
    have := h₁.ar.k29; have := h₂.ar.k29
    simp only [BitVec.toNat_ofNat] at e; omega
  rw [hk, ← h₁.rbp, ← h₂.rbp, ← h₁.rdi, ← h₂.rdi, ← h₁.x1, ← h₂.x1, ebp, edi, ex1]

/-- After a square, the routine's result is the Montgomery square, almost reduced: if `bn_sqrx8x_internal`
left `t` and `c` with `(t + c·2^(64k))·2^(64k) = A + Q·n` for `A < 2^(128k)` and `Q < 2^(64k)`, as
`Sqrx8xSpec.InPost` says with `A = a²`, then the routine's `k` words `r` meet `(r + c·n)·2^(64k) = A + Q·n`, so
`r·2^(64k) ≡ A (mod n)` and `r < 2^(64k)`. -/
theorem post_mont (t N A Q R r : Nat) (c : Bool) (hN : N < R) (ht : t < R) (hA : A < R * R)
    (hQ : Q < R) (hm : (t + c.toNat * R) * R = A + Q * N) (hr : r = (t + c.toNat * (R - N)) % R) :
    (r + c.toNat * N) * R = A + Q * N := by
  cases c
  · simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hm hr ⊢
    rw [hr, Nat.mod_eq_of_lt ht, hm]
  · simp only [Bool.toNat_true, Nat.one_mul] at hm hr ⊢
    -- `t < N`, as `(t + R)·R = A + Q·N < R·R + R·N`
    have hQN : Q * N ≤ R * N := Nat.mul_le_mul_right N hQ.le
    have htN : t < N := by
      by_contra h
      have : (N + R) * R ≤ (t + R) * R := Nat.mul_le_mul_right R (by omega)
      have : (N + R) * R = R * R + R * N := by ring
      omega
    rw [hr, Nat.mod_eq_of_lt (by omega), show t + (R - N) + N = t + R by omega, hm]

end rind.x86_64.postx4x

/-- info: 'rind.x86_64.postx4x.bn_postx4x_internal_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.postx4x.bn_postx4x_internal_correct

/-- info: 'rind.x86_64.postx4x.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.postx4x.constant_time
