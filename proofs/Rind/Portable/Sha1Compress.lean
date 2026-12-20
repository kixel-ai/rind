module
public import Rind.Portable.Blockwise
public import Rind.Sha2Rounds
public import Rind.HolSha1
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# The portable backend's SHA-1 block function

`low::generic::sha1` computes FIPS 180-4's compression, `sha1.compress`, of
each whole block in turn: `generic_sha1_compress_blocks_spec`.

Its body loads the block's sixteen words into a window of the message
schedule, then runs four loops of twenty rounds, one per round function, five
rounds an iteration with the working variables renamed rather than moved.
Every round is a call to `round`, whose `round_spec` takes the rounds folded so
far, as `Rind.HolSha1`'s `compressRounds` folds them, and gives one more; every
schedule word comes from `word`, whose `word_spec` keeps `Window`, which says
which schedule word each slot of the window holds. `Rind.HolSha1`'s
`block_words` then equates the 80 rounds with `sha1.compress`.
`admin/prove` writes the microcontrollers' copy, `Rind.Mcu.Sha1Compress`, from
this file by renaming the namespace.
-/

namespace rind.portable.sha1_blocks
open rind.spec.holSha1

theorem rotl_bv (x s : U32) : (core.num.U32.rotate_left x s).bv = x.bv.rotateLeft s.val := rfl

/-! ## Rounds -/

theorem ch_spec (t : Nat) (ht : t < 20) (x y z : U32) :
    low.generic.sha1.ch x y z ⦃ r => r.bv = f t x.bv y.bv z.bv ⦄ := by
  unfold low.generic.sha1.ch
  simp only [lift, bind_ok, WP.spec_ok, UScalar.bv_xor, UScalar.bv_and, f, ht, ite_true, s2n.choose]
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases x.bv[i] <;> cases y.bv[i] <;> cases z.bv[i] <;> rfl

theorem parity_spec (t : Nat) (ht : 20 ≤ t ∧ t < 40 ∨ 60 ≤ t) (x y z : U32) :
    low.generic.sha1.parity x y z ⦃ r => r.bv = f t x.bv y.bv z.bv ⦄ := by
  unfold low.generic.sha1.parity
  simp only [lift, bind_ok, WP.spec_ok, UScalar.bv_xor, f, show ¬ t < 20 by omega,
    show ¬ (40 ≤ t ∧ t < 60) by omega, ite_false, BitVec.xor_assoc]

theorem maj_spec (t : Nat) (ht : 40 ≤ t ∧ t < 60) (x y z : U32) :
    low.generic.sha1.maj x y z ⦃ r => r.bv = f t x.bv y.bv z.bv ⦄ := by
  unfold low.generic.sha1.maj
  rw [f, ite_eq_right (c := t < 20) (by omega), ite_eq_left ht]
  simp only [lift, bind_ok, WP.spec_ok, UScalar.bv_or, UScalar.bv_and, s2n.maj]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and]
  cases x.bv[i] <;> cases y.bv[i] <;> cases z.bv[i] <;> rfl

/-- One round, given the working variables after rounds `0` to `t - 1`: its
new `e`, with the caller's rotation of `b`, gives the variables after round
`t`. -/
theorem round_spec (M H : List (BitVec 32)) (t : Nat) (a b c d e fv k w : U32)
    (hs : [a.bv, b.bv, c.bv, d.bv, e.bv] = compressRounds M H t)
    (hf : fv.bv = f t b.bv c.bv d.bv) (hk : k.bv = holSha1.k t) (hw : w.bv = msgSchedule M t) :
    low.generic.sha1.round a e fv k w ⦃ e' => ∀ b' : U32, b'.bv = b.bv.rotateLeft 30 →
      [e'.bv, a.bv, b'.bv, c.bv, d.bv] = compressRounds M H (t + 1) ⦄ := by
  unfold low.generic.sha1.round
  simp only [lift, bind_ok, WP.spec_ok]
  intro b' hb'
  rw [compressRounds, ← hs]
  simp only [workingStep, core.num.U32.wrapping_add_bv_eq, rotl_bv, ← hf, ← hk, ← hw, hb',
    List.getElem!_cons_succ, List.getElem!_cons_zero, List.cons.injEq, and_true]
  ac_rfl

/-! ## The message schedule's window -/

/-- The window `x` of the schedule of the block words `M` before round `t`:
slot `m` holds the last word before `t` whose index is `m` mod 16, or the
block's word `m` while `t` is at most 16. -/
def Window (M : List (BitVec 32)) (t : Nat) (x : Std.Array U32 16#usize) : Prop :=
  ∀ m < 16, x.val[m]!.bv = msgSchedule M (m + 16 * ((t - 1 - m) / 16))

theorem window_get (M : List (BitVec 32)) (x : Std.Array U32 16#usize) (t : Nat)
    (hx : Window M t x) (ht : 16 ≤ t) (d : Nat) (hd : d < 16) (i : Usize) (hi : i.val = (t + d) % 16)
    (h : i.val < x.val.length) :
    (x.val[i.val]'h).bv = msgSchedule M (t - 16 + d) := by
  rw [← getElem!_pos, hx _ (by omega)]
  congr 1
  omega

theorem window_set (M : List (BitVec 32)) (x : Std.Array U32 16#usize) (t : Nat)
    (hx : Window M t x) (ht : 16 ≤ t) (i : Usize) (hi : i.val = t % 16) (v : U32)
    (hv : v.bv = msgSchedule M t) : Window M (t + 1) (x.set i v) := by
  intro m hm
  rw [Array.set_val_eq]
  by_cases h : m = i.val
  · subst h
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hv]
    congr 1
    omega
  · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (by omega),
      ← getElem!_pos _ _ (by simp; omega), hx m hm]
    congr 1
    omega

/-- The schedule word for round `t`, and the window before round `t + 1`. -/
theorem word_spec (M : List (BitVec 32)) (x : Std.Array U32 16#usize) (t : Usize)
    (ht : t.val < 80) (hx : Window M t.val x) :
    low.generic.sha1.word x t ⦃ r => r.1.bv = msgSchedule M t.val ∧ Window M (t.val + 1) r.2 ⦄ := by
  unfold low.generic.sha1.word
  split
  · rename_i h16
    have h16' : 16 ≤ t.val := by scalar_tac
    step as ⟨j13, hj13⟩
    step as ⟨s13, hs13⟩
    step as ⟨w13, hw13⟩
    step as ⟨j8, hj8⟩
    step as ⟨s8, hs8⟩
    step as ⟨w8, hw8⟩
    step as ⟨y1, _, hy1⟩
    step as ⟨j2, hj2⟩
    step as ⟨s2, hs2⟩
    step as ⟨w2, hw2⟩
    step as ⟨y2, _, hy2⟩
    step as ⟨s0, hs0⟩
    step as ⟨w0, hw0⟩
    step as ⟨y3, _, hy3⟩
    step as ⟨v, hv⟩
    step as ⟨x', hx'⟩
    step as ⟨i, hi⟩
    step as ⟨r, hr⟩
    have hvW : v.bv = msgSchedule M t.val := by
      have e := msgSchedule_add16 M (t.val - 16)
      rw [show t.val - 16 + 16 = t.val by omega] at e
      rw [e, hv, rotl_bv]
      simp only [hy3, hy2, hy1, hw13, hw8, hw2, hw0,
        window_get M x t.val hx h16' 13 (by omega) s13 (by omega),
        window_get M x t.val hx h16' 8 (by omega) s8 (by omega),
        window_get M x t.val hx h16' 2 (by omega) s2 (by omega),
        window_get M x t.val hx h16' 0 (by omega) s0 (by omega)]
      rfl
    refine ⟨?_, by rw [hx']; exact window_set M x t.val hx h16' s0 (by omega) v hvW⟩
    subst hr hx'
    simp only [Array.set_val_eq, show i.val = s0.val by omega, List.getElem_set_self, hvW]
  · rename_i h16
    have h16' : t.val < 16 := by scalar_tac
    step*
    refine ⟨?_, ?_⟩
    · rw [i1_post, ← getElem!_pos, hx _ (by omega)]
      congr 1
      omega
    · intro m hm
      rw [hx m hm]
      congr 1
      omega

/-! ## The block's words -/

/-- The block's word `m`, FIPS 180-4 section 5.2.1. -/
theorem words_get (b : List U8) (hb : b.length = 64) (m : Nat) (hm : m < 16) :
    (rind.spec.words (bv b))[m]! =
      be32 b[4 * m]!.bv b[4 * m + 1]!.bv b[4 * m + 2]!.bv b[4 * m + 3]!.bv := by
  have hg : ∀ n < 64, (bv b)[n]! = b[n]!.bv := fun n hn => by
    rw [getElem!_pos _ n (by simp [bv_length]; omega), getElem!_pos _ n (by omega)]
    simp [bv]
  rw [rind.spec.words, getElem!_pos _ m (by simp [bv_length, hb]; omega), List.getElem_map,
    List.getElem_range, hg _ (by omega), hg _ (by omega), hg _ (by omega), hg _ (by omega)]

/-- Loads the block's words `iter.start` to 15 into `x`, which holds the earlier ones. -/
theorem load_spec (block : Slice U8) (hb : block.length = 64) (iter : core.ops.range.Range Usize)
    (x : Std.Array U32 16#usize) (hs : iter.start.val ≤ 16) (he : iter.end.val = 16)
    (hx : ∀ m < iter.start.val, x.val[m]!.bv = (rind.spec.words (bv block.val))[m]!) :
    low.generic.sha1.sha1_compress_blocks_loop0_loop0 iter block x ⦃ r =>
      ∀ m < 16, r.val[m]!.bv = (rind.spec.words (bv block.val))[m]! ⦄ := by
  unfold low.generic.sha1.sha1_compress_blocks_loop0_loop0
  apply loop.spec_decr_nat (fun p => 16 - p.1.start.val)
    (fun p => p.1.start.val ≤ 16 ∧ p.1.end.val = 16 ∧
      ∀ m < p.1.start.val, p.2.val[m]!.bv = (rind.spec.words (bv block.val))[m]!)
  · rintro ⟨it, y⟩ ⟨hs, he, hy⟩
    simp only at hs he hy ⊢
    unfold low.generic.sha1.sha1_compress_blocks_loop0_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step*
      refine ⟨by omega, by rw [hen]; exact he, ?_, by omega⟩
      intro m hm
      rw [a_post, Array.set_val_eq]
      by_cases h : m = it.start.val
      · subst h
        have hbl : block.val.length = 64 := by simpa [Slice.length] using hb
        have g : ∀ (n : Nat) (u : U8) (k : Usize) (hk : k.val < block.val.length)
            (hu : u = block.val[k.val]) (hn : k.val = n), block.val[n]! = u := by
          intro n u k hk hu hn; subst hn; rw [hu, getElem!_pos]
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, i8_post,
          words_get _ hbl _ (by omega),
          g _ i1 i (by omega) i1_post (by omega), g _ i3 i2 (by omega) i3_post (by omega),
          g _ i5 i4 (by omega) i5_post (by omega), g _ i7 i6 (by omega) i7_post (by omega)]
        rfl
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (by omega),
          ← getElem!_pos _ _ (by simp; omega)]
        exact hy m (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      intro m hm; exact hy m (by omega)
  · exact ⟨hs, he, hx⟩

/-! ## The four loops of twenty rounds -/

/-- What each loop of rounds keeps: rounds `lo` to `t - 1` are done, five at
a time, the window is the one before round `t`, and the working variables
are those after round `t - 1`. -/
def Inv (M H : List (BitVec 32)) (lo hi : Nat)
    (p : Std.Array U32 16#usize × U32 × U32 × U32 × U32 × U32 × Usize) : Prop :=
  match p with
  | (x, a, b, c, d, e, t) =>
    lo ≤ t.val ∧ t.val ≤ hi ∧ t.val % 5 = 0 ∧ Window M t.val x ∧
      [a.bv, b.bv, c.bv, d.bv, e.bv] = compressRounds M H t.val

theorem k_ch (t : Nat) (ht : t < 20) : (1518500249#u32).bv = holSha1.k t := by
  simp [holSha1.k, ht]

theorem k_parity1 (t : Nat) (ht : 20 ≤ t ∧ t < 40) : (1859775393#u32).bv = holSha1.k t := by
  simp [holSha1.k, show ¬ t < 20 by omega, show t < 40 by omega]

theorem k_maj (t : Nat) (ht : 40 ≤ t ∧ t < 60) : (2400959708#u32).bv = holSha1.k t := by
  simp [holSha1.k, show ¬ t < 20 by omega, show ¬ t < 40 by omega, show t < 60 by omega]

theorem k_parity2 (t : Nat) (ht : 60 ≤ t) : (3395469782#u32).bv = holSha1.k t := by
  simp [holSha1.k, show ¬ t < 20 by omega, show ¬ t < 40 by omega, show ¬ t < 60 by omega]

set_option hygiene false in
/-- Five rounds of a loop's body from round `t`, each `fspec` and `kspec`
giving the round's function and constant: the variables and window after them,
named as the body names them. -/
local macro "five_rounds" fspec:ident kspec:ident : tactic => `(tactic| (
  have hmax : t.val + 5 ≤ Usize.max := by scalar_tac
  step with $fspec t.val (by omega) b c d as ⟨f0, hf0⟩
  step with word_spec M x t (by omega) hx as ⟨w0, x1, hw0, hx1⟩
  step with round_spec M H t.val a b c d e f0 _ w0 hs hf0 ($kspec _ (by omega)) hw0 as ⟨e1, hs1⟩
  step as ⟨b1, hb1⟩
  have hs1' := hs1 b1 (by rw [hb1]; rfl)
  step with $fspec (t.val + 1) (by omega) a b1 c as ⟨f1, hf1⟩
  step as ⟨t1, ht1⟩
  step with word_spec M x1 t1 (by omega) (by rw [ht1]; exact hx1) as ⟨w1, x2, hw1, hx2⟩
  step with round_spec M H (t.val + 1) e1 a b1 c d f1 _ w1 hs1' hf1 ($kspec _ (by omega))
    (by rw [hw1, ht1]) as ⟨d1, hs2⟩
  step as ⟨a1, ha1⟩
  have hs2' := hs2 a1 (by rw [ha1]; rfl)
  step with $fspec (t.val + 2) (by omega) e1 a1 b1 as ⟨f2, hf2⟩
  step as ⟨t2, ht2⟩
  step with word_spec M x2 t2 (by omega) (by rw [ht2, show t.val + 2 = t1.val + 1 by omega]; exact hx2) as ⟨w2, x3, hw2, hx3⟩
  step with round_spec M H (t.val + 2) d1 e1 a1 b1 c f2 _ w2 hs2' hf2 ($kspec _ (by omega))
    (by rw [hw2, ht2]) as ⟨c1, hs3⟩
  step as ⟨e2, he2⟩
  have hs3' := hs3 e2 (by rw [he2]; rfl)
  step with $fspec (t.val + 3) (by omega) d1 e2 a1 as ⟨f3, hf3⟩
  step as ⟨t3, ht3⟩
  step with word_spec M x3 t3 (by omega) (by rw [ht3, show t.val + 3 = t2.val + 1 by omega]; exact hx3) as ⟨w3, x4, hw3, hx4⟩
  step with round_spec M H (t.val + 3) c1 d1 e2 a1 b1 f3 _ w3 hs3' hf3 ($kspec _ (by omega))
    (by rw [hw3, ht3]) as ⟨b2, hs4⟩
  step as ⟨d2, hd2⟩
  have hs4' := hs4 d2 (by rw [hd2]; rfl)
  step with $fspec (t.val + 4) (by omega) c1 d2 e2 as ⟨f4, hf4⟩
  step as ⟨t4, ht4⟩
  step with word_spec M x4 t4 (by omega) (by rw [ht4, show t.val + 4 = t3.val + 1 by omega]; exact hx4) as ⟨w4, x5, hw4, hx5⟩
  step with round_spec M H (t.val + 4) b2 c1 d2 e2 a1 f4 _ w4 hs4' hf4 ($kspec _ (by omega))
    (by rw [hw4, ht4]) as ⟨a2, hs5⟩
  step as ⟨c2, hc2⟩
  have hs5' := hs5 c2 (by rw [hc2]; rfl)
  step as ⟨t5, ht5⟩
  refine ⟨⟨by omega, by omega, by omega,
    by rw [ht5, show t.val + 5 = t4.val + 1 by omega]; exact hx5,
    by rw [ht5, show t.val + 5 = t.val + 4 + 1 by omega]; exact hs5'⟩, by omega⟩))

/-- Rounds 0 to 19, on Ch. -/
theorem rounds1_spec (M H : List (BitVec 32)) (x : Std.Array U32 16#usize) (a b c d e : U32)
    (t : Usize) (hinv : Inv M H 0 20 (x, a, b, c, d, e, t)) :
    low.generic.sha1.sha1_compress_blocks_loop0_loop1 x a b c d e t ⦃ r => Inv M H 20 20 r ⦄ := by
  unfold low.generic.sha1.sha1_compress_blocks_loop0_loop1
  apply loop.spec_decr_nat (fun p => 20 - p.2.2.2.2.2.2.val) (Inv M H 0 20)
  · rintro ⟨x, a, b, c, d, e, t⟩ ⟨hlo, hhi, h5, hx, hs⟩
    unfold low.generic.sha1.sha1_compress_blocks_loop0_loop1.body
    dsimp only
    split
    · have : t.val < 20 := by scalar_tac
      have ht : t.val + 5 ≤ 20 := by omega
      five_rounds ch_spec k_ch
    · simp only [WP.spec_ok]
      refine ⟨by scalar_tac, by scalar_tac, h5, hx, hs⟩
  · exact hinv

/-- Rounds 20 to 39, on Parity. -/
theorem rounds2_spec (M H : List (BitVec 32)) (x : Std.Array U32 16#usize) (a b c d e : U32)
    (t : Usize) (hinv : Inv M H 20 40 (x, a, b, c, d, e, t)) :
    low.generic.sha1.sha1_compress_blocks_loop0_loop2 x a b c d e t ⦃ r => Inv M H 40 40 r ⦄ := by
  unfold low.generic.sha1.sha1_compress_blocks_loop0_loop2
  apply loop.spec_decr_nat (fun p => 40 - p.2.2.2.2.2.2.val) (Inv M H 20 40)
  · rintro ⟨x, a, b, c, d, e, t⟩ ⟨hlo, hhi, h5, hx, hs⟩
    unfold low.generic.sha1.sha1_compress_blocks_loop0_loop2.body
    dsimp only
    split
    · have : t.val < 40 := by scalar_tac
      have ht : t.val + 5 ≤ 40 := by omega
      five_rounds parity_spec k_parity1
    · simp only [WP.spec_ok]
      refine ⟨by scalar_tac, by scalar_tac, h5, hx, hs⟩
  · exact hinv

/-- Rounds 40 to 59, on Maj. -/
theorem rounds3_spec (M H : List (BitVec 32)) (x : Std.Array U32 16#usize) (a b c d e : U32)
    (t : Usize) (hinv : Inv M H 40 60 (x, a, b, c, d, e, t)) :
    low.generic.sha1.sha1_compress_blocks_loop0_loop3 x a b c d e t ⦃ r => Inv M H 60 60 r ⦄ := by
  unfold low.generic.sha1.sha1_compress_blocks_loop0_loop3
  apply loop.spec_decr_nat (fun p => 60 - p.2.2.2.2.2.2.val) (Inv M H 40 60)
  · rintro ⟨x, a, b, c, d, e, t⟩ ⟨hlo, hhi, h5, hx, hs⟩
    unfold low.generic.sha1.sha1_compress_blocks_loop0_loop3.body
    dsimp only
    split
    · have : t.val < 60 := by scalar_tac
      have ht : t.val + 5 ≤ 60 := by omega
      five_rounds maj_spec k_maj
    · simp only [WP.spec_ok]
      refine ⟨by scalar_tac, by scalar_tac, h5, hx, hs⟩
  · exact hinv

/-- Rounds 60 to 79, on Parity: the variables after all 80. -/
theorem rounds4_spec (M H : List (BitVec 32)) (x : Std.Array U32 16#usize) (a b c d e : U32)
    (t : Usize) (hinv : Inv M H 60 80 (x, a, b, c, d, e, t)) :
    low.generic.sha1.sha1_compress_blocks_loop0_loop4 x a b c d e t ⦃ r =>
      [r.1.bv, r.2.1.bv, r.2.2.1.bv, r.2.2.2.1.bv, r.2.2.2.2.bv] = compressRounds M H 80 ⦄ := by
  unfold low.generic.sha1.sha1_compress_blocks_loop0_loop4
  apply loop.spec_decr_nat (fun p => 80 - p.2.2.2.2.2.2.val) (Inv M H 60 80)
  · rintro ⟨x, a, b, c, d, e, t⟩ ⟨hlo, hhi, h5, hx, hs⟩
    unfold low.generic.sha1.sha1_compress_blocks_loop0_loop4.body
    dsimp only
    split
    · have : t.val < 80 := by scalar_tac
      have ht : t.val + 5 ≤ 80 := by omega
      five_rounds parity_spec k_parity2
    · simp only [WP.spec_ok]
      rw [show (80 : Nat) = t.val by scalar_tac]
      exact hs
  · exact hinv

theorem arr5 (st : Std.Array U32 5#usize) : ∃ s0 s1 s2 s3 s4, st.val = [s0, s1, s2, s3, s4] := by
  have h5 : st.val.length = 5 := by simp
  generalize st.val = l at h5 ⊢
  rcases l with _|⟨s0,_|⟨s1,_|⟨s2,_|⟨s3,_|⟨s4,_|⟨s5,l⟩⟩⟩⟩⟩⟩ <;>
    first | exact ⟨_, _, _, _, _, rfl⟩ | simp at h5

/-! ## Whole blocks -/

set_option maxHeartbeats 1000000 in
/-- One block at `off`, given the blocks before it compressed into `state`. -/
theorem block_spec (H0 : List (BitVec 32)) (blocks : Slice U8) (hb : blocks.length % 64 = 0)
    (state : Std.Array U32 5#usize) (s0 s1 s2 s3 s4 : U32)
    (hst : state.val = [s0, s1, s2, s3, s4]) (off : Usize) (hoff : off.val % 64 = 0)
    (hlt : off.val < blocks.length)
    (hs : words [s0, s1, s2, s3, s4] =
      (rind.spec.blocks 64 (bv (blocks.val.take off.val))).foldl sha1.compress H0) :
    low.generic.sha1.sha1_compress_blocks_loop0.body blocks state off
      ⦃ r => ∃ st off', r = .cont (st, off') ∧ off'.val = off.val + 64 ∧
        words st.val = (rind.spec.blocks 64 (bv (blocks.val.take off'.val))).foldl sha1.compress H0 ⦄ := by
  unfold low.generic.sha1.sha1_compress_blocks_loop0.body
  dsimp only
  split
  swap
  · rename_i h; exfalso; simp [Slice.len] at h; scalar_tac
  step as ⟨off', hoff'⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨block, hblk, hblen⟩
  have hbl : block.length = 64 := by rw [hblen]; scalar_tac
  step with load_spec block hbl { start := 0#usize, «end» := 16#usize } (Array.repeat 16#usize 0#u32)
    (by simp) (by simp) (by simp) as ⟨x1, hx1⟩
  set M := rind.spec.words (bv block.val) with hM_def
  set H : List (BitVec 32) := [s0.bv, s1.bv, s2.bv, s3.bv, s4.bv]
  step as ⟨a, ra⟩
  step as ⟨b, rb⟩
  step as ⟨c, rc⟩
  step as ⟨d, rd⟩
  step as ⟨e, re⟩
  simp only [hst, List.getElem_cons_zero, List.getElem_cons_succ] at ra rb rc rd re
  subst ra rb rc rd re
  have hx0 : Window M 0 x1 := by
    intro m hm
    rw [hx1 m hm, show m + 16 * ((0 - 1 - m) / 16) = m by omega, msgSchedule_lt M hm]
  step with rounds1_spec M H x1 a b c d e 0#usize
    ⟨by simp, by simp, by simp, by simpa using hx0, by simp [H, compressRounds]⟩
    as ⟨x2, a1, b1, c1, d1, e1, t1, h1⟩
  obtain ⟨_, h1b, h1c, h1d, h1e⟩ := h1
  step with rounds2_spec M H x2 a1 b1 c1 d1 e1 t1 ⟨by omega, by omega, h1c, h1d, h1e⟩
    as ⟨x3, a2, b2, c2, d2, e2, t2, h2⟩
  obtain ⟨_, h2b, h2c, h2d, h2e⟩ := h2
  step with rounds3_spec M H x3 a2 b2 c2 d2 e2 t2 ⟨by omega, by omega, h2c, h2d, h2e⟩
    as ⟨x4, a3, b3, c3, d3, e3, t3, h3⟩
  obtain ⟨_, h3b, h3c, h3d, h3e⟩ := h3
  step with rounds4_spec M H x4 a3 b3 c3 d3 e3 t3 ⟨by omega, by omega, h3c, h3d, h3e⟩
    as ⟨a4, b4, c4, d4, e4, hr⟩
  step as ⟨i0, hi0⟩
  step as ⟨v0, hv0⟩
  step as ⟨st1, hst1⟩
  step as ⟨i1, hi1⟩
  step as ⟨v1, hv1⟩
  step as ⟨st2, hst2⟩
  step as ⟨i2, hi2⟩
  step as ⟨v2, hv2⟩
  step as ⟨st3, hst3⟩
  step as ⟨i3, hi3⟩
  step as ⟨v3, hv3⟩
  step as ⟨st4, hst4⟩
  step as ⟨i4, hi4⟩
  step as ⟨v4, hv4⟩
  step as ⟨st5, hst5⟩
  step as ⟨off1, hoff1⟩
  refine ⟨st5, off1, rfl, hoff1, ?_⟩
  have hst5' : words st5.val = [a.bv + a4.bv, b.bv + b4.bv, c.bv + c4.bv, d.bv + d4.bv, e.bv + e4.bv] := by
    simp only [hst5, hst4, hst3, hst2, hst1, hv4, hv3, hv2, hv1, hv0, hi4, hi3, hi2, hi1, hi0,
      Array.set_val_eq, hst]
    simp [words]
  have hblock : block.val = (blocks.val.drop off.val).take 64 := by
    rw [hblk, List.slice, hoff']; congr 1; omega
  have htake : (bv (blocks.val.take off.val)).length % 64 = 0 := by
    rw [bv_length, List.length_take]; simp only [Slice.length] at hlt; rw [Nat.min_eq_left (by omega)]
    exact hoff
  have hblv : (bv block.val).length = 64 := by rw [bv_length]; exact hbl
  rw [hst5', hoff1, List.take_add, bv, List.map_append, ← bv, ← bv, ← hblock,
    blocks_append (by omega) _ _ htake, rind.sha256_rounds.blocks_single (bv block.val) hblv,
    List.foldl_append, ← hs, List.foldl_cons, List.foldl_nil,
    show words [a, b, c, d, e] = H by rfl, ← block_words H _ rfl hblv, holSha1.block, ← hr]
  simp [H, BitVec.add_comm]

end rind.portable.sha1_blocks

namespace rind.portable
open sha1_blocks

/-- `generic::sha1`'s block function computes FIPS 180-4's compression of
each whole block in turn. -/
theorem generic_sha1_compress_blocks_spec :
    Compresses sha1.compress low.generic.sha1.sha1_compress_blocks := by
  intro h0 bs hl
  unfold low.generic.sha1.sha1_compress_blocks
  step*
  unfold low.generic.sha1.sha1_compress_blocks_loop0
  apply loop.spec_decr_nat (fun p => bs.length - p.2.val)
    (fun p => p.2.val ≤ bs.length ∧ p.2.val % 64 = 0 ∧
      words p.1.val = (rind.spec.blocks 64 (bv (bs.val.take p.2.val))).foldl sha1.compress (words h0.val))
  · rintro ⟨st, off⟩ ⟨hle, hoff, hs⟩
    simp only at hle hoff hs ⊢
    by_cases hlt : off.val < bs.length
    · obtain ⟨s0, s1, s2, s3, s4, hst⟩ := arr5 st
      apply WP.spec_mono (block_spec (words h0.val) bs hl st s0 s1 s2 s3 s4 hst off hoff hlt
        (by rw [← hst]; exact hs))
      rintro r ⟨st', off', rfl, ho, hw⟩
      have hlen : off.val + 64 ≤ bs.length := by simp only [Slice.length] at hlt hl hoff ⊢; omega
      dsimp only
      exact ⟨⟨by omega, by omega, hw⟩, by omega⟩
    · unfold low.generic.sha1.sha1_compress_blocks_loop0.body
      dsimp only
      split
      · rename_i h; exfalso; simp [Slice.len] at h; scalar_tac
      simp only [WP.spec_ok]
      rw [hs, List.take_of_length_le (by simp only [Slice.length] at hlt; omega)]
  · refine ⟨by simp, by simp, ?_⟩
    simp [bv, blocks_nil]

end rind.portable
