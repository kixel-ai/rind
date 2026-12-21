module
public import Rind.Aarch64.BignumLoops
public import RindIsa.AArch64.BignumMontmul
public import RindIsa.AArch64.BignumDemont
@[expose] public section

open VG VG.AArch64 Rind.AArch64 rind.aarch64.asm rind.aarch64.bignum

namespace rind.aarch64

/-! Each outer row keeps its index through the complete inner reduction.
The inner loop reads limb i and writes i-1, leaving the last store to the tail. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace bignumDemont
open BignumDemont

def Buffers (k : Nat) (s : S) :=
  num s .x0 = k ∧ Write s .x1 k ∧ Read s .x2 k ∧ Read s .x3 k

def Pre (s : S) := Buffers (num s .x0) s

variable {s : S} {k row : Nat}

private def Row (k row : Nat) (s : S) := Buffers k s ∧ num s .x5 = row

private theorem reduceRow (hk : 0 < k) (h : Row k row s) : WP I montLoop s (Row k row) := by
  have a := h.1.2.1.read.base hk
  have b := h.1.2.2.2.base hk
  apply WP.seq
  limb_block
  apply WP.seq
  refine WP.mono (skipOne (fun i t => Row k row t ∧ num t .x6 = i) hk
    ?_ h.1.1 ?_ ?_) ?_
  · rfl
  · exact ⟨h, rfl⟩
  · rintro l t lo hi ⟨p, idx⟩
    have ix : num t .x6 < k := idx.trans_lt hi
    have z := p.1.2.1.read.scaled ix
    have m := p.1.2.2.2.scaled ix
    have w := p.1.2.1.scaled (previous idx lo hi.le)
    obtain ⟨inc, _, back⟩ := more idx p.1.1 hi
    limb_block
    exact ⟨⟨p, inc⟩, back⟩
  rintro u ⟨p, idx⟩
  have w := p.1.2.1.scaled (previous idx hk le_rfl)
  limb_block
  exact p

private theorem correct (hk : 0 < k) (h : Buffers k s) : WP I correction s (fun _ => True) := by
  apply WP.seq
  limb_block
  apply WP.seq
  refine walkTo (fun i t => Buffers k t ∧ num t .x6 = i) hk ?_ ?_ ?_
  · exact ⟨h, rfl⟩
  · rintro l t hi ⟨p, idx⟩
    have z := p.2.1.read.scaled (idx.trans_lt hi)
    have m := p.2.2.2.scaled (idx.trans_lt hi)
    obtain ⟨inc, _, back⟩ := more idx p.1 hi
    limb_block
    exact ⟨⟨p, inc⟩, back⟩
  rintro u ⟨q, _⟩
  apply WP.seq
  limb_block
  refine walkTo (fun i t => Buffers k t ∧ num t .x6 = i) hk ?_ ?_ (fun _ _ => trivial)
  · exact ⟨q, rfl⟩
  rintro l t hi ⟨p, idx⟩
  have z := p.2.1.read.scaled (idx.trans_lt hi)
  have m := p.2.2.2.scaled (idx.trans_lt hi)
  have w := p.2.1.scaled (idx.trans_lt hi)
  obtain ⟨inc, _, back⟩ := more idx p.1 hi
  limb_block
  exact ⟨⟨p, inc⟩, back⟩

theorem wp (s : S) (h : Pre s) : WP I prog s (fun _ => True) := by
  let k := num s .x0
  refine WP.ite _ (zero s .x0) (fun _ => .block_nil trivial) ?_
  intro ne
  have hk : 0 < k := by simp at ne; omega
  have m := h.2.2.2.base hk
  apply WP.seq
  unfold inverse
  limb_block
  apply WP.seq
  apply WP.seq
  limb_block
  refine walkTo (Row k) hk ?_ ?_ ?_
  · exact ⟨h, rfl⟩
  · rintro l t hi ⟨p, idx⟩
    have x := p.2.2.1.scaled (idx.trans_lt hi)
    have w := p.2.1.scaled (idx.trans_lt hi)
    obtain ⟨inc, back, _⟩ := more idx p.1 hi
    limb_block
    exact ⟨⟨p, inc⟩, back⟩
  rintro u ⟨q, _⟩
  apply WP.seq
  apply WP.seq
  limb_block
  refine walkTo (Row k) hk ?_ ?_ (fun _ final => correct hk final.1)
  · exact ⟨q, rfl⟩
  intro l t hi p
  apply WP.seq
  apply (reduceRow hk p).mono
  rintro v ⟨a, idx⟩
  obtain ⟨inc, back, _⟩ := more idx a.1 hi
  limb_block
  exact ⟨⟨a, inc⟩, back⟩

end bignumDemont

namespace bignumMontmul
open BignumMontmul

abbrev Buffers := Four

def Pre (s : S) := Buffers (num s .x0) s

variable {s : S} {k row : Nat}

private def Row (k row : Nat) (s : S) := Buffers k s ∧ num s .x8 = row

private theorem reduceRow (hk : 0 < k) (h : Row k row s) : WP I montLoop s (Row k row) := by
  have a := h.1.2.1.read.base hk
  have b := h.1.2.2.2.2.base hk
  apply WP.seq
  limb_block
  apply WP.seq
  refine WP.mono (skipOne (fun i t => Row k row t ∧ num t .x10 = i) hk
    ?_ h.1.1 ?_ ?_) ?_
  · rfl
  · exact ⟨h, rfl⟩
  · rintro l t lo hi ⟨p, idx⟩
    have ix : num t .x10 < k := idx.trans_lt hi
    have z := p.1.2.1.read.scaled ix
    have m := p.1.2.2.2.2.scaled ix
    have w := p.1.2.1.scaled (previous idx lo hi.le)
    obtain ⟨inc, _, back⟩ := more idx p.1.1 hi
    limb_block
    exact ⟨⟨p, inc⟩, back⟩
  rintro u ⟨p, idx⟩
  have w := p.1.2.1.scaled (previous idx hk le_rfl)
  limb_block
  exact p

private theorem multiplyRow (hk : 0 < k) (hr : row < k) (h : Row k row s) :
    WP I maddLoop s (Row k row) := by
  have x := h.1.2.2.1.scaled (h.2.trans_lt hr)
  apply WP.seq
  limb_block
  apply WP.seq
  refine walkTo (fun i t => Row k row t ∧ num t .x10 = i) hk ?_ ?_ ?_
  · exact ⟨h, rfl⟩
  · rintro l t hi ⟨p, idx⟩
    have y := p.1.2.2.2.1.scaled (idx.trans_lt hi)
    have z := p.1.2.1.read.scaled (idx.trans_lt hi)
    have w := p.1.2.1.scaled (idx.trans_lt hi)
    obtain ⟨inc, _, back⟩ := more idx p.1.1 hi
    limb_block
    exact ⟨⟨p, inc⟩, back⟩
  rintro t ⟨p, _⟩
  limb_block
  exact p

private theorem correct (hk : 0 < k) (h : Buffers k s) : WP I correction s (fun _ => True) := by
  apply WP.seq
  limb_block
  apply WP.seq
  refine walkTo (fun i t => Buffers k t ∧ num t .x10 = i) hk ?_ ?_ ?_
  · exact ⟨h, rfl⟩
  · rintro l t hi ⟨p, idx⟩
    have z := p.2.1.read.scaled (idx.trans_lt hi)
    have m := p.2.2.2.2.scaled (idx.trans_lt hi)
    obtain ⟨inc, _, back⟩ := more idx p.1 hi
    limb_block
    exact ⟨⟨p, inc⟩, back⟩
  rintro u ⟨q, _⟩
  apply WP.seq
  apply borrow
  intro ones
  limb_block
  refine walkTo (fun i t => Buffers k t ∧ num t .x10 = i) hk ?_ ?_ (fun _ _ => trivial)
  · exact ⟨q, rfl⟩
  rintro l t hi ⟨p, idx⟩
  have z := p.2.1.read.scaled (idx.trans_lt hi)
  have m := p.2.2.2.2.scaled (idx.trans_lt hi)
  have w := p.2.1.scaled (idx.trans_lt hi)
  obtain ⟨inc, _, back⟩ := more idx p.1 hi
  limb_block
  exact ⟨⟨p, inc⟩, back⟩

theorem wp (s : S) (h : Pre s) : WP I prog s (fun _ => True) := by
  let k := num s .x0
  refine WP.ite _ (zero s .x0) (fun _ => .block_nil trivial) ?_
  intro ne
  have hk : 0 < k := by simp at ne; omega
  have m := h.2.2.2.2.base hk
  apply WP.seq
  unfold inverse
  limb_block
  apply WP.seq
  apply WP.seq
  limb_block
  refine walkTo (Row k) hk ?_ ?_ ?_
  · exact ⟨h, rfl⟩
  · rintro l t hi ⟨p, idx⟩
    have w := p.2.1.scaled (idx.trans_lt hi)
    obtain ⟨inc, back, _⟩ := more idx p.1 hi
    limb_block
    exact ⟨⟨p, inc⟩, back⟩
  rintro u ⟨q, _⟩
  apply WP.seq
  apply WP.seq
  limb_block
  refine walkTo (Row k) hk ?_ ?_ (fun _ final => correct hk final.1)
  · exact ⟨q, rfl⟩
  intro l t hi p
  apply WP.seq
  apply (multiplyRow hk hi p).mono
  intro v pv
  apply WP.seq
  apply (reduceRow hk pv).mono
  rintro v ⟨a, idx⟩
  obtain ⟨inc, back, _⟩ := more idx a.1 hi
  limb_block
  exact ⟨⟨a, inc⟩, back⟩

end bignumMontmul

end rind.aarch64
