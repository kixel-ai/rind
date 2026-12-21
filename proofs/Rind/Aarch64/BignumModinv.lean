module
public import Rind.Aarch64.BignumLoops
public import RindIsa.AArch64.BignumModinv
@[expose] public section

open VG VG.AArch64 Rind.AArch64 rind.aarch64.asm rind.aarch64.bignum

namespace rind.aarch64.bignumModinv
open BignumModinv

/-! X2 counts bits left in the outer loop. X5 limits the shrinking cross
products to the occupied limbs. Congruence and reduction still use all k.
None of the bounds depend on values loaded from memory. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def Buffers (k : Nat) (s : S) :=
  num s .x0 = k ∧ Write s .x1 k ∧ Read s .x2 k ∧ Read s .x3 k ∧ Write s .x4 (3*k)

/-- The scratch pointer covers three consecutive k-limb buffers. Even a
zero-length call saves X19–X22 in the 32 bytes below the aligned SP. -/
def Pre (s : S) :=
  num s .x0 < 2^57 ∧ Buffers (num s .x0) s ∧ s.vg.sp.toNat % 16 = 0 ∧
    32 ≤ s.vg.sp.toNat ∧ InRegions s.vg.wr (s.vg.sp - 32) 32

private def Saved (s : S) :=
  s.vg.sp.toNat % 16 = 0 ∧ InRegions s.vg.wr s.vg.sp 32

private def Work (k : Nat) (s : S) :=
  num s .x0 = k ∧ Read s .x3 k ∧ Write s .x1 k ∧ Write s .x4 k ∧
    Write s .x21 k ∧ Write s .x22 k ∧ Saved s

private def Live (k n l : Nat) (s : S) :=
  Work k s ∧ num s .x2 = n ∧ num s .x5 = l

private def Scan (k n l j : Nat) (s : S) := Live k n l s ∧ num s .x10 = j

variable {s : S} {k n l : Nat}

private theorem Work.modulus (p : Work k s) : Read s .x3 k := p.2.1
private theorem Work.output (p : Work k s) : Write s .x1 k := p.2.2.1
private theorem Work.temp (p : Work k s) : Write s .x4 k := p.2.2.2.1
private theorem Work.left (p : Work k s) : Write s .x21 k := p.2.2.2.2.1
private theorem Work.right (p : Work k s) : Write s .x22 k := p.2.2.2.2.2.1
private theorem Work.saved (p : Work k s) : Saved s := p.2.2.2.2.2.2

private theorem copy (hk : 0 < k) (h : Work k s) (a : Read s .x2 k) :
    WP I copyLoop s (Work k) := by
  apply WP.seq
  limb_block
  refine walkTo (fun j t => Work k t ∧ Read t .x2 k ∧ num t .x10 = j) hk ?_ ?_ (fun _ p => p.1)
  · exact ⟨h, a, rfl⟩
  rintro j t hj ⟨p, src, idx⟩
  have ix := idx.trans_lt hj
  have x := src.scaled ix
  have y := p.modulus.scaled ix
  have z := p.output.scaled ix
  have u := p.temp.scaled ix
  have v := p.left.scaled ix
  have w := p.right.scaled ix
  obtain ⟨inc, back, _⟩ := more idx p.1 hj
  limb_block
  exact ⟨⟨p, src, inc⟩, back⟩

private theorem top (hl : 0 < l) (le : l ≤ k) (h : Live k n l s) :
    WP I topLoop s (Live k n l) := by
  apply WP.seq
  limb_block
  refine walkTo (Scan k n l) hl ?_ ?_ (fun _ p => p.1)
  · exact ⟨h, rfl⟩
  rintro j t hj ⟨p, idx⟩
  have ix := idx.trans_lt (lt_of_lt_of_le hj le)
  have x := p.1.left.read.scaled ix
  have y := p.1.right.read.scaled ix
  obtain ⟨inc, back, _⟩ := more idx p.2.2 hj
  limb_block
  exact ⟨⟨p, inc⟩, back⟩

private theorem inner (h : Live k n l s) : WP I innerLoop s (Live k n l) := by
  apply WP.seq
  limb_block
  refine walkTo (fun j => Scan k n l (58-j)) (show 0 < 58 by decide) ?_ ?_ (fun _ p => p.1)
  · exact ⟨h, rfl⟩
  rintro j t hj ⟨p, cnt⟩
  have sub := dec cnt hj
  cases hz : t.vg.zf <;> (
    apply straight
    · rw [execBlock_acc]
      a64_run [CondCode.holds, zf_write, hz, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Nat.reducePow]
      rfl
    exact ⟨⟨p, sub⟩, latch _ sub⟩)

private theorem congruence (hk : 0 < k) (h : Live k n l s) :
    WP I congruenceLoop s (Live k n l) := by
  apply WP.seq
  limb_block
  refine walkTo (Scan k n l) hk ?_ ?_ (fun _ p => p.1)
  · exact ⟨h, rfl⟩
  rintro j t hj ⟨p, idx⟩
  have ix := idx.trans_lt hj
  have x := p.1.output.read.scaled ix
  have y := p.1.temp.read.scaled ix
  have z := p.1.output.scaled ix
  have w := p.1.temp.scaled ix
  obtain ⟨inc, back, _⟩ := more idx p.1.1 hj
  limb_block
  exact ⟨⟨p, inc⟩, back⟩

private theorem cross (hl : 0 < l) (le : l ≤ k) (h : Live k n l s) :
    WP I crossLoop s (Live k n l) := by
  apply WP.seq
  limb_block
  refine walkTo (Scan k n l) hl ?_ ?_ (fun _ p => p.1)
  · exact ⟨h, rfl⟩
  rintro j t hj ⟨p, idx⟩
  have ix := idx.trans_lt (lt_of_lt_of_le hj le)
  have x := p.1.left.read.scaled ix
  have y := p.1.right.read.scaled ix
  have z := p.1.left.scaled ix
  have w := p.1.right.scaled ix
  obtain ⟨inc, back, _⟩ := more idx p.2.2 hj
  limb_block
  exact ⟨⟨p, inc⟩, back⟩

-- The same loops run once for each half of the update, with different
-- literal buffer, high-word and sign registers in the emitted instructions.
private inductive Side | first | second

private def Side.dst : Side → Reg | .first => .x4 | .second => .x1
private def Side.tmp : Side → Reg | .first => .x21 | .second => .x22
private def Side.hi : Side → Reg | .first => .x13 | .second => .x14
private def Side.sign : Side → Reg | .first => .x17 | .second => .x19

private theorem Side.output (d : Side) (p : Live k n l s) : Write s d.dst k := by
  cases d
  · exact p.1.temp
  · exact p.1.output

private theorem Side.scratch (d : Side) (p : Live k n l s) : Write s d.tmp k := by
  cases d
  · exact p.1.left
  · exact p.1.right

private theorem reduce (d : Side) (hk : 0 < k) (h : Live k n l s) :
    WP I (montLoop d.dst d.hi) s (Live k n l) := by
  have a := (d.output h).read.base hk
  have b := h.1.modulus.base hk
  have dst : ∀ {t}, Live k n l t → Write t d.dst k := fun p => d.output p
  cases d
  all_goals
    simp only [Side.dst, Side.hi] at a dst ⊢
    apply WP.seq
    limb_block
    apply WP.seq
    refine WP.mono (skipOne (Scan k n l) hk ?_ h.1.1 ?_ ?_) ?_
    · rfl
    · exact ⟨h, rfl⟩
    · rintro j t lo hj ⟨p, idx⟩
      have ix := idx.trans_lt hj
      have z := (dst p).read.scaled ix
      have m := p.1.modulus.scaled ix
      have w := (dst p).scaled (previous idx lo hj.le)
      obtain ⟨inc, _, back⟩ := more idx p.1.1 hj
      limb_block
      exact ⟨⟨p, inc⟩, back⟩
    rintro u ⟨p, idx⟩
    have w := (dst p).scaled (previous idx hk le_rfl)
    limb_block
    exact p

private theorem correct (d : Side) (hk : 0 < k) (h : Live k n l s) :
    WP I (correction d.dst d.hi) s (Live k n l) := by
  have dst : ∀ {t}, Live k n l t → Write t d.dst k := fun p => d.output p
  cases d
  all_goals
    simp only [Side.dst, Side.hi] at dst ⊢
    apply WP.seq
    limb_block
    apply WP.seq
    refine walkTo (Scan k n l) hk ?_ ?_ ?_
    · exact ⟨h, rfl⟩
    · rintro j t hj ⟨p, idx⟩
      have z := (dst p).read.scaled (idx.trans_lt hj)
      have m := p.1.modulus.scaled (idx.trans_lt hj)
      obtain ⟨inc, _, back⟩ := more idx p.1.1 hj
      limb_block
      exact ⟨⟨p, inc⟩, back⟩
    rintro u ⟨q, _⟩
    apply WP.seq
    apply borrow
    intro ones
    limb_block
    refine walkTo (Scan k n l) hk ?_ ?_ (fun _ p => p.1)
    · exact ⟨q, rfl⟩
    rintro j t hj ⟨p, idx⟩
    have z := (dst p).read.scaled (idx.trans_lt hj)
    have m := p.1.modulus.scaled (idx.trans_lt hj)
    have w := (dst p).scaled (idx.trans_lt hj)
    obtain ⟨inc, _, back⟩ := more idx p.1.1 hj
    limb_block
    exact ⟨⟨p, inc⟩, back⟩

private theorem flip (d : Side) (hk : 0 < k) (h : Live k n l s) :
    WP I (flipLoop d.dst d.sign) s (Live k n l) := by
  have dst : ∀ {t}, Live k n l t → Write t d.dst k := fun p => d.output p
  cases d
  all_goals
    simp only [Side.dst, Side.sign] at dst ⊢
    apply WP.seq
    limb_block
    refine walkTo (Scan k n l) hk ?_ ?_ (fun _ p => p.1)
    · exact ⟨h, rfl⟩
    rintro j t hj ⟨p, idx⟩
    have z := (dst p).read.scaled (idx.trans_lt hj)
    have m := p.1.modulus.scaled (idx.trans_lt hj)
    have w := (dst p).scaled (idx.trans_lt hj)
    obtain ⟨inc, _, back⟩ := more idx p.1.1 hj
    limb_block
    exact ⟨⟨p, inc⟩, back⟩

-- At byte offset 8*j the lookahead reads j+1. There are l-1 iterations
-- followed by one final store, including when l = 1.
private theorem shift (d : Side) (hl : 0 < l) (le : l ≤ k) (h : Live k n l s) :
    WP I (negShift d.tmp d.hi d.sign) s (Live k n l) := by
  have tmp : ∀ {t}, Live k n l t → Write t d.tmp k := fun p => d.scratch p
  have a := (d.scratch h).read.base (lt_of_lt_of_le hl le)
  have cnt : (s.vg.gpr .x5 - 1).toNat = l-1 := by
    have eq := h.2.2
    unfold num at eq; bv_omega
  cases d
  all_goals
    simp only [Side.tmp, Side.hi, Side.sign] at tmp a ⊢
    apply WP.seq
    limb_block
    apply WP.seq
    refine WP.mono (Q := fun (u : S) => Live k n l u ∧
        u.vg.gpr .x10 = BitVec.ofNat 64 (8*(l-1))) ?_ ?_
    · refine WP.ite (decide (l-1 = 0)) ?_ ?_ ?_
      · change some (decide ((s.vg.gpr .x5 - 1).toNat = 0)) = _
        rw [cnt]
      · intro e
        rw [of_decide_eq_true e]
        exact .block_nil ⟨h, rfl⟩
      intro ne
      have pos : 0 < l-1 := by simp at ne; omega
      refine walkTo (fun j t => Live k n l t ∧
          t.vg.gpr .x10 = BitVec.ofNat 64 (8*j) ∧ num t .x6 = l-1-j)
        pos ?_ ?_ (fun _ p => ⟨p.1, p.2.1⟩)
      · exact ⟨h, rfl, cnt⟩
      rintro j t hj ⟨p, off, rem⟩
      have x := (tmp p).read.offset (bump off) (by omega)
      have y := (tmp p).offset off (by omega)
      have sub := dec rem hj
      limb_block
      exact ⟨⟨p, bump off, sub⟩, latch _ sub⟩
    rintro u ⟨p, off⟩
    have w := (tmp p).offset off (by omega)
    limb_block
    exact p

-- k < 2^57 leaves room for adding 63 before dividing the remaining
-- bit count by 64. A taken B.HI strictly decreases that count by 58.
private def Count (k n : Nat) (s : S) :=
  Work k s ∧ num s .x2 = n ∧ 0 < n ∧ n ≤ 2^64 - 128

private def Next (k n : Nat) (s : S) :=
  (I.eval (.flags .hi) s = some false ∧ Saved s) ∨
  (I.eval (.flags .hi) s = some true ∧ ∃ m < n, Count k m s)

private theorem tick (h : Live k n l s) (bound : n ≤ 2^64 - 128) :
    WP I (.block [.subsImm .x2 .x2 58]) s (Next k n) := by
  suffices ∀ y : Addr, y.toNat = 58 →
      Next k n {s with vg := s.vg.addWithCarry .x .x2 (s.vg.gpr .x2) (~~~y) true} from
    ⟨_, _, .block rfl, this 58 rfl⟩
  intro y hy
  let x := s.vg.gpr .x2
  have hx : x.toNat = n := h.2.1
  have d : adcV x (~~~y) true = x-y := by
    change x + ~~~y + 1#64 = x-y
    bv_omega
  have test : (carry x (~~~y) true && !decide (adcV x (~~~y) true = 0)) = decide (58 < n) := by
    rw [d]
    apply Bool.eq_iff_iff.mpr
    simp [carry]; bv_omega
  by_cases more : 58 < n
  · refine .inr ⟨congrArg some (test.trans (decide_eq_true more)), n-58, by omega, h.1, ?_,
        by omega, by omega⟩
    change (adcV x (~~~y) true).toNat = n-58
    rw [d]; bv_omega
  exact .inl ⟨congrArg some (test.trans (decide_eq_false more)), h.1.saved⟩

private theorem bind {a b : Prog I} {P Q : S → Prop}
    (first : WP I a s P) (rest : ∀ t, P t → WP I b t Q) : WP I (.seq a b) s Q :=
  WP.seq (first.mono rest)

private theorem post (hl : 0 < l) (le : l ≤ k) (bound : n ≤ 2^64 - 128)
    (h : Live k n l s) : WP I postLoop s (Next k n) := by
  have hk := lt_of_lt_of_le hl le
  refine bind (congruence hk h) fun u p => ?_
  apply WP.seq
  limb_block
  refine bind (reduce .first (n := n) (l := l) hk ?_) fun _ q => ?_
  · exact p
  refine bind (correct .first hk q) fun _ q => ?_
  refine bind (reduce .second hk q) fun _ q => ?_
  refine bind (correct .second hk q) fun _ q => ?_
  refine bind (cross hl le q) fun _ q => ?_
  refine bind (shift .first hl le q) fun _ q => ?_
  refine bind (shift .second hl le q) fun _ q => ?_
  refine bind (flip .first hk q) fun _ q => ?_
  apply WP.seq
  limb_block
  apply WP.seq
  refine WP.mono (flip .second (n := n) (l := l) hk ?_) ?_
  · exact q
  exact fun _ v => tick v bound

private theorem selectLength (x y : Addr) (hx : x.toNat = n) (hy : y.toNat = k)
    (hk : 0 < k) (pos : 0 < n) (bound : n ≤ 2^64 - 128) :
    let a := (x + 63) >>> 6
    let b := if carry a (~~~y) true then y else a
    0 < b.toNat ∧ b.toNat ≤ k := by
  have val : ((x + 63) >>> 6).toNat = (n+63)/64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    bv_omega
  dsimp only
  split
  · exact ⟨hy ▸ hk, hy.le⟩
  · next h =>
    simp [carry] at h
    constructor <;> bv_omega

private theorem outer (hk : 0 < k) (h : Count k n s) : WP I outerBody s (Next k n) := by
  have limit := selectLength _ _ h.2.1 h.1.1 hk h.2.2.1 h.2.2.2
  apply WP.seq
  limb_block
  apply WP.seq
  refine WP.mono (top (n := n) limit.1 limit.2 ?_) ?_
  · exact ⟨h.1, h.2.1, rfl⟩
  intro t p
  have a := p.1.left.read.base hk
  have b := p.1.right.read.base hk
  apply WP.seq
  limb_block
  apply WP.seq
  refine WP.mono (inner (k := k) (n := n) (l := num t .x5) ?_) ?_
  · exact ⟨p.1, p.2.1, rfl⟩
  intro u q
  exact post (by rw [p.2.2]; exact limit.1) (by rw [p.2.2]; exact limit.2) h.2.2.2 q

private theorem part {rs : List Region} {a : Addr} (h : Limbs rs a (3*k))
    (i : Nat) (hi : i+k ≤ 3*k) : Limbs rs (a + BitVec.ofNat 64 (8*i)) k := by
  have fit := h.2.1
  refine ⟨?_, by bv_omega, ?_⟩
  · intro pos
    have align := h.1 (by omega)
    bv_omega
  intro j hj
  rw [add_ofNat, ← Nat.mul_add]
  exact h.2.2 (i+j) (by omega)

private theorem body (hk : 0 < k) (small : k < 2^57) (h : Buffers k s) (sp : Saved s) :
    WP I progBody s Saved := by
  have off : s.vg.gpr .x0 <<< 3 = BitVec.ofNat 64 (8*k) := by
    have len := h.1
    unfold num at len; bv_omega
  have start := h.2.2.2.2
  have a : Write s .x4 k := by simpa using part start 0 (by omega)
  have b : Limbs s.vg.wr (s.vg.gpr .x4 + (s.vg.gpr .x0 <<< 3)) k := by
    rw [off]; exact part start k (by omega)
  have c : Limbs s.vg.wr (s.vg.gpr .x4 + (s.vg.gpr .x0 <<< 3) + (s.vg.gpr .x0 <<< 3)) k := by
    rw [off, add_ofNat, ← Nat.mul_add]
    exact part start (k+k) (by omega)
  apply WP.seq
  limb_block
  apply WP.seq
  refine WP.mono (copy hk ?_ ?_) ?_
  · exact ⟨h.1, h.2.2.2.1, h.2.1, a, b, c, sp⟩
  · exact h.2.2.1
  intro t p
  have r := p.temp.read.base hk
  have w := p.temp.base hk
  have bits : (t.vg.gpr .x0 <<< 7).toNat = 128*k := by
    have len := p.1
    unfold num at len; bv_omega
  apply WP.seq
  simp only [inverse, List.cons_append, List.nil_append]
  limb_block
  refine WP.loop (M := I) (Count k) (fun _ _ => outer hk) (128*k) _ ?_
  exact ⟨p, bits, by omega, by omega⟩

private theorem save (h : Pre s) :
    WP I (.block [.savePair .x19 .x20, .savePair .x21 .x22]) s
      (fun t => Saved t ∧ Buffers (num s .x0) t) := by
  obtain ⟨_, buf, align, room, frame⟩ := h
  have aligned : (s.vg.sp - 16).toNat % 16 = 0 := by bv_omega
  have base : s.vg.sp - 16 - 16 = s.vg.sp - 32 := by bv_omega
  have w0 : InRegions s.vg.wr (s.vg.sp - 32) 8 := by
    simpa using InRegions.sub frame 0 8 (by decide)
  have w1 : InRegions s.vg.wr (s.vg.sp - 32 + 8) 8 := InRegions.sub frame 8 8 (by decide)
  have w2 : InRegions s.vg.wr (s.vg.sp - 16) 8 := by
    rw [show s.vg.sp - 16 = s.vg.sp - 32 + 16 by bv_omega]
    exact InRegions.sub frame 16 8 (by decide)
  have w3 : InRegions s.vg.wr (s.vg.sp - 16 + 8) 8 := by
    rw [show s.vg.sp - 16 + 8 = s.vg.sp - 32 + 24 by bv_omega]
    exact InRegions.sub frame 24 8 (by decide)
  apply straight
  · rw [execBlock_acc]
    a64_run [align, aligned, base]
    rfl
  exact ⟨⟨show (s.vg.sp - 32).toNat % 16 = 0 by bv_omega, frame⟩, buf⟩

private theorem restore (sp : Saved s) :
    WP I (.block [.restorePair .x21 .x22, .restorePair .x19 .x20]) s (fun _ => True) := by
  obtain ⟨align, frame⟩ := sp
  have aligned : (s.vg.sp + 16).toNat % 16 = 0 := by bv_omega
  have rd : InRegions (s.vg.rd ++ s.vg.wr) s.vg.sp 32 := by
    obtain ⟨r, mem, ok⟩ := frame
    exact ⟨r, List.mem_append_right _ mem, ok⟩
  have r0 : InRegions (s.vg.rd ++ s.vg.wr) s.vg.sp 8 := by
    simpa using InRegions.sub rd 0 8 (by decide)
  have r1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 8) 8 := InRegions.sub rd 8 8 (by decide)
  have r2 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 16) 8 := InRegions.sub rd 16 8 (by decide)
  have r3 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.sp + 16 + 8) 8 := by
    rw [show s.vg.sp + 16 + 8 = s.vg.sp + 24 by bv_omega]
    exact InRegions.sub rd 24 8 (by decide)
  apply straight
  · rw [execBlock_acc]
    a64_run [align, aligned]
    rfl
  trivial

theorem wp (s : S) (h : Pre s) : WP I prog s (fun _ => True) := by
  apply WP.seq
  apply (save h).mono
  rintro t ⟨sp, buf⟩
  apply WP.seq
  refine WP.mono (Q := Saved) ?_ (fun _ => restore)
  refine WP.ite _ (zero t .x0) (fun _ => .block_nil sp) ?_
  intro ne
  simp only [decide_eq_false_iff_not, buf.1] at ne
  exact body (Nat.pos_of_ne_zero ne) h.1 buf sp

end rind.aarch64.bignumModinv
