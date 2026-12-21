module
public import RindIsa.X86_64.Post4x
public import Rind.X86_64.Postx4xProof
@[expose] public section

/-!
# rind's `bn_post4x_internal`, proven

`bn_post4x_internal_correct`: the routine `RindIsa/X86_64/Post4x.lean` gives as `prog`, which `admin/prove lean`
checks is the machine code of rind's naked function `low::x86_64::mont_exp::bn_post4x_internal` as rind's Linux
release build emits it, run in rind's extension of VG's x86_64 model from a state `Pre` holds of, terminates in one
`Post` relates it to, on the trace `trace` of its width and pointers alone. With `t`'s `k` words at `tp` and the
bit `c` in `rax`, it writes `(t + c·(2^(64k) - n)) mod 2^(64k)` into `rp`, `k` words, for an `n` whose first word
is not zero, as an odd `n`'s is: `bn_postx4x_internal`'s result (`Postx4xProof`), by `not` and `and` rather than
BMI1's `andn`, from `t`'s end rather than its start.

`constant_time`: its trace depends only on `r9` and the pointers. `Postx4xProof.post_mont` gives its result's
meaning after a square, as it does `bn_postx4x_internal`'s.

The proof runs each block symbolically, as `Postx4xProof`'s does, on its invariant (`Inv`) and word lemmas, with
`t`'s pointer in `rbx`, `rp`'s in `rdi`, and the carry in `r10`.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.postx4x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.post4x

/-! ## The blocks -/

theorem tp_back (tp : Addr) (k : Nat) (hk : k < 2 ^ 29) :
    wa tp k + BitVec.ofNat 64 (2 ^ 64 - 8 * k) = tp := by
  simp only [wa]; bv_omega

set_option maxHeartbeats 4000000 in
theorem setup_ok (s : S) (k : Nat) (np tp rp : Addr) (c : Bool) (ar : Arr s k np tp rp)
    (hk8 : 8 ≤ k) (h8 : k % 8 = 0)
    (hrbp : s.vg.gpr .rbp = np) (hrdi : s.vg.gpr .rdi = wa tp k)
    (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k))
    (hrax : s.vg.gpr .rax = (BitVec.ofBool c).setWidth 64) (hx1 : sqrx8x.xlo s .xmm1 = rp) :
    ∃ s', execBlock I Rind.X86_64.Post4x.setup s = some (s', postx4x.setupTrace np) ∧
      s'.vg.gpr .r12 = s.vg.mem.readW np 64 - 1 ∧ s'.vg.gpr .r13 = s.vg.mem.readW (wa np 1) 64 ∧
      s'.vg.gpr .r14 = s.vg.mem.readW (wa np 2) 64 ∧ s'.vg.gpr .r15 = s.vg.mem.readW (wa np 3) 64 ∧
      s'.vg.gpr .rax = neg c ∧ s'.vg.gpr .r10 = neg false ∧
      s'.vg.gpr .rcx = BitVec.ofNat 64 (2 ^ 64 - k / 4) ∧
      s'.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k) ∧ s'.vg.gpr .rbx = tp ∧
      s'.vg.gpr .rdi = rp ∧ s'.vg.gpr .rsi = rp ∧ s'.vg.gpr .rbp = np ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.rax, .rbx, .rcx, .rsi, .rdi, .r10, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hnp, htp, hrp, sepN, sepT, rN, ⟨bT, LT, rT, hbT, hLT⟩, rP⟩ := ar
  simp only [sqrx8x.xlo] at hx1
  apply ex_of_eq
  · rw [execBlock_acc]
    px_run [Rind.X86_64.Post4x.setup, hrbp, hrdi, hr9, hrax, hx1, sqrx8x.extract_lo, sar_neg8k k hk8 hk h8,
      sqrx8xmont.lsb4 k hk8 hk h8, Nat.reduceLeDiff, and_self, wa_zero, BitVec.xor_self, BitVec.mul_one,
      tp_back tp k hk]
    rfl
  · rfl
  · wt_close
    exact tp_back tp k hk

set_option maxHeartbeats 8000000 in
theorem body_ok (s : S) (j k : Nat) (np tp rp x mk w0 w1 w2 w3 : BitVec 64) (c : Bool) (T : Nat → BitVec 64)
    (hjk : j + 4 ≤ k) (ar : Arr s k np tp rp)
    (hrbp : s.vg.gpr .rbp = wa np j) (hrbx : s.vg.gpr .rbx = wa tp j) (hrdi : s.vg.gpr .rdi = wa rp j)
    (hrcx : s.vg.gpr .rcx = x) (hrax : s.vg.gpr .rax = mk) (hr10 : s.vg.gpr .r10 = neg c)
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
    ∃ s', execBlock I Rind.X86_64.Post4x.body s = some (s', bodyTrace tp rp j) ∧
      s'.vg.gpr .rbp = wa np (j + 4) ∧ s'.vg.gpr .rbx = wa tp (j + 4) ∧ s'.vg.gpr .rdi = wa rp (j + 4) ∧
      s'.vg.gpr .rcx = x + 1 ∧ s'.vg.zf = some (x + 1 == 0) ∧ s'.vg.gpr .r10 = neg c4 ∧
      s'.vg.mem = (((s.vg.mem.writeW (wa rp j) y0).writeW (wa rp (j + 1)) y1).writeW (wa rp (j + 2)) y2).writeW
        (wa rp (j + 3)) y3 ∧
      Frame s s' [.rbp, .rbx, .rdi, .rcx, .r10, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hnp, htp, hrp, sepN, sepT, rN, ⟨bT, LT, rT, hbT, hLT⟩, rP⟩ := ar
  intro a0 a1 a2 a3 y0 c1 y1 c2 y2 c3 y3 c4
  apply ex_of_eq
  · rw [execBlock_acc]
    px_run [Rind.X86_64.Post4x.body, hrbp, hrbx, hrdi, hrcx, hrax, hr10, h12, h13, h14, h15, hT, neg_ne, ne_eq, not_false_eq_true,
      sqrx8xmont.exec_inc]
    rfl
  · rfl
  · wt_close

/-! ## The loop -/

/-- `Postx4xProof.Inv` with `t`'s pointer in `rbx`, `rp`'s in `rdi`, and the carry in `r10`. -/
structure Inv (s₀ s : S) (k : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (mk : BitVec 64) (j : Nat) :
    Prop where
  rbp : s.vg.gpr .rbp = wa np j
  rbx : s.vg.gpr .rbx = wa tp j
  rdi : s.vg.gpr .rdi = wa rp j
  rcx : s.vg.gpr .rcx = BitVec.ofNat 64 (2 ^ 64 - k / 4 + j / 4)
  rax : s.vg.gpr .rax = mk
  sum : ∃ c : Bool, s.vg.gpr .r10 = neg c ∧
    val (fun i => s.vg.mem.readW (wa rp i) 64) j + c.toNat * 2 ^ (64 * j) = val T j + val (nm n mk) j
  hT : ∀ i < k, s.vg.mem.readW (wa tp i) 64 = T i
  hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i
  keeps : ∀ y, 8 * k ≤ (y - rp).toNat → s.vg.mem y = s₀.vg.mem y
  frame : Frame s₀ s [.rax, .rbx, .rcx, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15]

/-- A pass from word `j`, its loads already run: `body`'s run keeps the invariant at `j + 4`. -/
theorem body_inv (s₀ s : S) (k j : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (mk x : BitVec 64)
    (hjk : j + 4 ≤ k) (ar : Arr s k np tp rp) (hI : Inv s₀ s k np tp rp T n mk j)
    (h12 : s.vg.gpr .r12 = nw n j) (h13 : s.vg.gpr .r13 = nw n (j + 1)) (h14 : s.vg.gpr .r14 = nw n (j + 2))
    (h15 : s.vg.gpr .r15 = nw n (j + 3)) (hrcx : s.vg.gpr .rcx = x) :
    ∃ s', execBlock I Rind.X86_64.Post4x.body s = some (s', bodyTrace tp rp j) ∧ s'.vg.zf = some (x + 1 == 0) ∧
      s'.vg.gpr .rcx = x + 1 ∧
      (∀ y, 8 * k ≤ (y - rp).toNat → s'.vg.mem y = s₀.vg.mem y) ∧
      (∀ i < k, s'.vg.mem.readW (wa tp i) 64 = T i) ∧ (∀ i < k, s'.vg.mem.readW (wa np i) 64 = n i) ∧
      (∃ c : Bool, s'.vg.gpr .r10 = neg c ∧
        val (fun i => s'.vg.mem.readW (wa rp i) 64) (j + 4) + c.toNat * 2 ^ (64 * (j + 4)) =
          val T (j + 4) + val (nm n mk) (j + 4)) ∧
      s'.vg.gpr .rbp = wa np (j + 4) ∧ s'.vg.gpr .rbx = wa tp (j + 4) ∧ s'.vg.gpr .rdi = wa rp (j + 4) ∧
      Frame s s' [.rbp, .rbx, .rdi, .rcx, .r10, .r12, .r13, .r14, .r15] ∧
      Frame s₀ s' [.rax, .rbx, .rcx, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15] := by
  obtain ⟨c, hr10, hsum⟩ := hI.sum
  have hk := ar.k29; have hrp := ar.hrp; have htp := ar.htp; have hnp := ar.hnp
  obtain ⟨s', hx, hbp, hbx, hdi, hcx, hzf, h10', hM, hF⟩ :=
    body_ok s j k np tp rp x mk _ _ _ _ c T hjk ar hI.rbp hI.rbx hI.rdi hrcx hI.rax hr10 h12 h13 h14 h15
      (fun i _ hi => hI.hT i (by omega))
  refine ⟨s', hx, hzf, hcx, ?_, ?_, ?_, ⟨_, h10', ?_⟩, hbp, hbx, hdi, hF, ?_⟩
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

/-- The routine's entry, as `bn_sqr8x_internal` leaves it: `rbp` at `n`, `rdi` at `t`'s end, `r9` `-8k`, the
carry bit `c` in `rax`, and `rp` in `xmm1`; `k` a multiple of eight from eight; `n` odd, so its first word is not
zero. -/
structure Pre (s : S) (k : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (c : Bool) : Prop where
  k8 : 8 ≤ k
  k0 : k % 8 = 0
  ar : Arr s k np tp rp
  rbp : s.vg.gpr .rbp = np
  rdi : s.vg.gpr .rdi = wa tp k
  r9 : s.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  rax : s.vg.gpr .rax = (BitVec.ofBool c).setWidth 64
  x1 : sqrx8x.xlo s .xmm1 = rp
  hT : ∀ i < k, s.vg.mem.readW (wa tp i) 64 = T i
  hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i
  n0 : n 0 ≠ 0

/-- The routine's result: `rp`'s `k` words are `t + c·(2^(64k) - n)` modulo `2^(64k)`; `rsi` is `rp`, `r9` `8k`,
and `r10` `-8k`, as the next square takes them; memory is as it was outside `rp`; and the rest of the state but
the registers it names and the flags is as it was. -/
structure Post (s s' : S) (k : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (c : Bool) : Prop where
  out : val (fun i => s'.vg.mem.readW (wa rp i) 64) k =
    (val T k + c.toNat * (2 ^ (64 * k) - val n k)) % 2 ^ (64 * k)
  rsi : s'.vg.gpr .rsi = rp
  r9 : s'.vg.gpr .r9 = BitVec.ofNat 64 (8 * k)
  r10 : s'.vg.gpr .r10 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)
  keeps : ∀ y, 8 * k ≤ (y - rp).toNat → s'.vg.mem y = s.vg.mem y
  frame : Frame s s' [.rax, .rbx, .rcx, .rsi, .rdi, .rbp, .r9, .r10, .r12, .r13, .r14, .r15]

def passTrace (np tp rp : Addr) (j : Nat) : List Leak := [] ++ (loadsTrace np j ++ bodyTrace tp rp j)

/-- The trace of `prog`'s branch past the first pass. -/
def loopPart (k : Nat) (np tp rp : Addr) : List Leak :=
  .branch false :: loopTrace (passTrace np tp rp) 4 4 (k / 4 - 2)

/-- The routine's trace, of its width and pointers alone. -/
def trace (k : Nat) (np tp rp : Addr) : List Leak :=
  postx4x.setupTrace np ++ (bodyTrace tp rp 0 ++ (loopPart k np tp rp ++ []))

/-- A pass from word `j ≥ 4`: the loads, then `body`. -/
theorem pass_ok (s₀ s : S) (k j : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (mk : BitVec 64)
    (hjk : j + 4 ≤ k) (hj4 : 4 ≤ j) (hj : j % 4 = 0) (hk4 : k % 4 = 0) (ar : Arr s₀ k np tp rp)
    (hI : Inv s₀ s k np tp rp T n mk j) :
    ∃ s', Exec I Rind.X86_64.Post4x.pass s (passTrace np tp rp j) s' ∧
      I.eval (.vg .ne) s' = some (!decide (j + 4 = k)) ∧ Inv s₀ s' k np tp rp T n mk (j + 4) := by
  have ar' := ar.frame hI.frame
  have hk := ar.k29
  obtain ⟨s₁, hx₁, h12, h13, h14, h15, hM₁, -, hF₁⟩ := loads_ok s j k np tp rp hjk ar' hI.rbp
  have hI₁ : Inv s₀ s₁ k np tp rp T n mk j := by
    obtain ⟨c, hr10, hsum⟩ := hI.sum
    refine ⟨(hF₁.gpr _ (by simp)).trans hI.rbp, (hF₁.gpr _ (by simp)).trans hI.rbx,
      (hF₁.gpr _ (by simp)).trans hI.rdi, (hF₁.gpr _ (by simp)).trans hI.rcx, (hF₁.gpr _ (by simp)).trans hI.rax,
      ⟨c, (hF₁.gpr _ (by simp)).trans hr10, by rw [hM₁]; exact hsum⟩, by rw [hM₁]; exact hI.hT,
      by rw [hM₁]; exact hI.hN, by rw [hM₁]; exact hI.keeps, hI.frame.trans (hF₁.mono ?_)⟩
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  have hn : ∀ i < 4, s.vg.mem.readW (wa np (j + i)) 64 = nw n (j + i) := fun i hi => by
    rw [hI.hN _ (by omega)]; simp only [nw, show j + i ≠ 0 by omega, ↓reduceIte]
  obtain ⟨s', hx, hzf, hcx, hkeep, hT', hN', hsum', hbp, hbx, hdi, hF', hF⟩ :=
    body_inv s₀ s₁ k j np tp rp T n mk _ hjk (ar.frame hI₁.frame) hI₁
      (h12.trans (by simpa using hn 0 (by omega))) (h13.trans (hn 1 (by omega)))
      (h14.trans (hn 2 (by omega))) (h15.trans (hn 3 (by omega))) hI₁.rcx
  refine ⟨s', Exec.seq (Exec.block (align_ok s)) (Exec.seq (Exec.block hx₁) (Exec.block hx)), ?_, ?_⟩
  · simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, hzf, Option.map_some,
      rcx_zero k j hk hjk hj hk4]
  · refine ⟨hbp, hbx, hdi, ?_, (hF'.gpr .rax (by simp)).trans hI₁.rax, hsum', hT', hN', hkeep, hF⟩
    rw [hcx, rcx_succ k j]

set_option maxHeartbeats 4000000 in
/-- From what `setup` leaves, as `bn_mul4x_internal`'s last block also leaves it: the first pass, `body`, then the
loop of the others, which leave `(t + c·(2^(64k) - n)) mod 2^(64k)` in `rp`. -/
theorem main_ok (s₁ : S) (k : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (c : Bool)
    (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (ar : Arr s₁ k np tp rp)
    (h12 : s₁.vg.gpr .r12 = n 0 - 1) (h13 : s₁.vg.gpr .r13 = n 1) (h14 : s₁.vg.gpr .r14 = n 2)
    (h15 : s₁.vg.gpr .r15 = n 3) (hax : s₁.vg.gpr .rax = neg c) (hr10 : s₁.vg.gpr .r10 = neg false)
    (hcx : s₁.vg.gpr .rcx = BitVec.ofNat 64 (2 ^ 64 - k / 4)) (hdi : s₁.vg.gpr .rdi = rp)
    (hbp : s₁.vg.gpr .rbp = np) (hbx : s₁.vg.gpr .rbx = tp)
    (hT : ∀ i < k, s₁.vg.mem.readW (wa tp i) 64 = T i) (hN : ∀ i < k, s₁.vg.mem.readW (wa np i) 64 = n i)
    (hn0 : n 0 ≠ 0) :
    ∃ s₂ s₃, Exec I (.block Rind.X86_64.Post4x.body) s₁ (bodyTrace tp rp 0) s₂ ∧
      Exec I (.ite (.vg .e) (.block []) (.loop Rind.X86_64.Post4x.pass (.vg .ne))) s₂ (loopPart k np tp rp) s₃ ∧
      val (fun i => s₃.vg.mem.readW (wa rp i) 64) k =
        (val T k + c.toNat * (2 ^ (64 * k) - val n k)) % 2 ^ (64 * k) ∧
      (∀ y, 8 * k ≤ (y - rp).toNat → s₃.vg.mem y = s₁.vg.mem y) ∧
      Frame s₁ s₃ [.rax, .rbx, .rcx, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15] := by
  have hk := ar.k29
  have hI₀ : Inv s₁ s₁ k np tp rp T n (neg c) 0 :=
    ⟨by rw [hbp, wa_zero], by rw [hbx, wa_zero], by rw [hdi, wa_zero], by rw [hcx]; simp, hax,
      ⟨false, hr10, by simp [val, gsum]⟩, hT, hN, fun y _ => rfl, Frame.refl _ _⟩
  obtain ⟨s₂, hx₂, hzf₂, hcx₂, hkeep₂, hT₂, hN₂, hsum₂, hbp₂, hbx₂, hdi₂, hB₂, hF₂⟩ :=
    body_inv s₁ s₁ k 0 np tp rp T n (neg c) _ (by omega) ar hI₀ (by rw [h12]; simp [nw]) (by rw [h13]; simp [nw])
      (by rw [h14]; simp [nw]) (by rw [h15]; simp [nw]) hcx
  have hI₂ : Inv s₁ s₂ k np tp rp T n (neg c) 4 :=
    ⟨hbp₂, hbx₂, hdi₂, by rw [hcx₂]; simpa using rcx_succ k 0, (hB₂.gpr .rax (by simp)).trans hax, hsum₂, hT₂,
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

set_option maxHeartbeats 1000000 in
theorem tail_ok (s : S) (k : Nat) (hk : k < 2 ^ 29) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k)) :
    ∃ s', execBlock I Rind.X86_64.Post4x.tail s = some (s', []) ∧
      s'.vg.gpr .r9 = BitVec.ofNat 64 (8 * k) ∧ s'.vg.gpr .r10 = BitVec.ofNat 64 (2 ^ 64 - 8 * k) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.r9, .r10] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    px_run [Rind.X86_64.Post4x.tail, hr9]
    rfl
  · rfl
  · refine ⟨?_, ?_, rfl, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    · simp only [gpr_setReg, ↓reduceIte, reduceCtorEq]
      apply BitVec.eq_of_toNat_eq; simp; omega
    · simp [gpr_setReg, gpr_arithFlags]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_setReg, gpr_arithFlags, hr.1, hr.2, ↓reduceIte]

set_option maxHeartbeats 4000000 in
/-- `bn_post4x_internal` meets its contract, on `trace`. -/
theorem bn_post4x_internal_correct (s : S) (k : Nat) (np tp rp : Addr) (T n : Nat → BitVec 64) (c : Bool)
    (h : Pre s k np tp rp T n c) :
    ∃ s', Exec I Rind.X86_64.Post4x.prog s (trace k np tp rp) s' ∧ Post s s' k np tp rp T n c := by
  have ar := h.ar
  have hk := ar.k29; have hk8 := h.k8; have hk0 := h.k0
  obtain ⟨s₁, hx₁, h12, h13, h14, h15, hax, hr10, hcx, hr9, hbx, hdi, hsi, hbp, hM₁, hF₁⟩ :=
    setup_ok s k np tp rp c ar hk8 hk0 h.rbp h.rdi h.r9 h.rax h.x1
  have hn : ∀ i < 4, s.vg.mem.readW (wa np i) 64 = n i := fun i hi => h.hN i (by omega)
  obtain ⟨s₂, s₃, hx₂, hx₃, hout, hkeep, hF₃⟩ :=
    main_ok s₁ k np tp rp T n c hk8 hk0 (ar.frame hF₁) (by rw [h12, ← wa_zero np, hn 0 (by omega)])
      (by rw [h13, hn 1 (by omega)]) (by rw [h14, hn 2 (by omega)]) (by rw [h15, hn 3 (by omega)]) hax hr10 hcx
      hdi hbp hbx (by rw [hM₁]; exact h.hT) (by rw [hM₁]; exact h.hN) h.n0
  obtain ⟨s₄, hx₄, hr9₄, hr10₄, hM₄, hF₄⟩ := tail_ok s₃ k hk (by rw [hF₃.gpr .r9 (by simp), hr9])
  refine ⟨s₄, Exec.seq (Exec.block hx₁) (Exec.seq hx₂ (Exec.seq hx₃ (Exec.block hx₄))), ?_⟩
  refine ⟨by rw [hM₄]; exact hout, (hF₄.gpr .rsi (by simp)).trans ((hF₃.gpr .rsi (by simp)).trans hsi), hr9₄,
    hr10₄, fun y hy => by rw [hM₄, hkeep y hy, hM₁], (hF₁.mono ?_).trans ((hF₃.mono ?_).trans (hF₄.mono ?_))⟩
  all_goals intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  all_goals rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Some width, pointers, and words the routine's contract holds of. -/
def PreAny (s : S) : Prop := ∃ k np tp rp T n c, Pre s k np tp rp T n c

/-- The routine's public inputs: `r9`, which gives the width, and the pointers in `rbp`, `rdi`, and `xmm1`. -/
def Pub (s₁ s₂ : S) : Prop :=
  s₁.vg.gpr .r9 = s₂.vg.gpr .r9 ∧ s₁.vg.gpr .rbp = s₂.vg.gpr .rbp ∧ s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧
    sqrx8x.xlo s₁ .xmm1 = sqrx8x.xlo s₂ .xmm1

/-- The routine's trace depends only on its public inputs. -/
theorem constant_time : ConstantTime I PreAny Pub Rind.X86_64.Post4x.prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨k₁, np₁, tp₁, rp₁, T₁, n₁, c₁, h₁⟩ ⟨k₂, np₂, tp₂, rp₂, T₂, n₂, c₂, h₂⟩
    ⟨e9, ebp, edi, ex1⟩ x₁ x₂
  obtain ⟨_, y₁, -⟩ := bn_post4x_internal_correct s₁ k₁ np₁ tp₁ rp₁ T₁ n₁ c₁ h₁
  obtain ⟨_, y₂, -⟩ := bn_post4x_internal_correct s₂ k₂ np₂ tp₂ rp₂ T₂ n₂ c₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1]
  have hk : k₁ = k₂ := by
    have e := congrArg BitVec.toNat (h₁.r9.symm.trans (e9.trans h₂.r9))
    have := h₁.ar.k29; have := h₂.ar.k29
    simp only [BitVec.toNat_ofNat] at e; omega
  subst hk
  have htp : tp₁ = tp₂ := by
    have e := h₁.rdi.symm.trans (edi.trans h₂.rdi)
    have := h₁.ar.htp; have := h₂.ar.htp; have := h₁.ar.k29
    simp only [wa] at e; bv_omega
  rw [htp, ← h₁.rbp, ← h₂.rbp, ← h₁.x1, ← h₂.x1, ebp, ex1]

end rind.x86_64.post4x

/-- info: 'rind.x86_64.post4x.bn_post4x_internal_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.post4x.bn_post4x_internal_correct

/-- info: 'rind.x86_64.post4x.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.post4x.constant_time
