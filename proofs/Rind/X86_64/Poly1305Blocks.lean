module
public import Rind.X86_64.Poly1305Scalar
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `low::generic::poly1305`'s `add_bytes_by` on x86_64

`add_bytes_by` is `add_bytes` with its loop over the whole blocks after the
buffered bytes replaced by a closure, which `aead::Sealer`'s Poly1305 passes
pyca/verified-garbage's update (`Rind.X86_64.Poly1305Unbounded`). The
closure receives the accumulator reduced modulo `p` (`canonical_spec`),
the clamped `r`, and the blocks. If it extends the accumulator over the
blocks from that of the whole blocks hashed so far, `add_bytes_by` keeps
`Streaming`, as `update_spec` does for `add_bytes`.
-/

namespace rind.x86_64.poly_scalar
open rind.x86_64.chacha20
open rind.spec.poly1305 (leNum padBlocks)
open low.generic.poly1305 (Poly1305)

/-- `canonical`'s limbs: `h - p` where that does not borrow, else `h`. -/
theorem canonical_limbs (h0 h1 h2 g0 g1 g2 b0 b1 n : Nat) (hn : n ≤ 1)
    (g0l : g0 < 2 ^ 64) (g1l : g1 < 2 ^ 64) (g2l : g2 < 2 ^ 64)
    (e0 : g0 + (2 ^ 64 - 5) + 0 = h0 + 2 ^ 64 * b0) (e1 : g1 + (2 ^ 64 - 1) + b0 = h1 + 2 ^ 64 * b1)
    (e2 : g2 + 3 + b1 = h2 + 2 ^ 64 * n) (hH : h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 < 5 * 2 ^ 128) :
    (if n = 1 then h0 else g0) + 2 ^ 64 * (if n = 1 then h1 else g1) +
      2 ^ 128 * (if n = 1 then h2 else g2) = (h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2) % poly1305.p := by
  have hp : poly1305.p = 2 ^ 130 - 5 := rfl
  by_cases h1' : n = 1
  · subst h1'
    simp only [ite_true]
    rw [Nat.mod_eq_of_lt (by omega)]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [show (0 : Nat) ≠ 1 by decide, ite_false]
    have hge : poly1305.p ≤ h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

/-- `canonical` reduces the accumulator modulo `p` in all three limbs. -/
@[step]
theorem canonical_spec (h : Std.Array U64 3#usize) (hh : hv h < 5 * 2 ^ 128) :
    low.generic.poly1305.canonical h ⦃ h' => hv h' = hv h % poly1305.p ⦄ := by
  unfold low.generic.poly1305.canonical
  have hl : (↑h : List U64).length = 3 := h.property
  have g0 : (↑h : List U64)[0]! = (↑h : List U64)[0]'(by omega) := getElem!_pos _ _ _
  have g1 : (↑h : List U64)[1]! = (↑h : List U64)[1]'(by omega) := getElem!_pos _ _ _
  have g2 : (↑h : List U64)[2]! = (↑h : List U64)[2]'(by omega) := getElem!_pos _ _ _
  unfold hv at hh ⊢
  rw [g0, g1, g2] at hh ⊢
  step*
  simp only [opaque64, bind_ok]
  step*
  show i7.val + 2 ^ 64 * i10.val + 2 ^ 128 * i13.val = _
  have hi1 : i1.val = 2 ^ 64 - 5 := by rw [i1_post]; rfl
  have hmax : U64.rMax = 2 ^ 64 - 1 := rfl
  have hm : i4.bv = negative.bv - 1#64 := by rw [i4_post]; simp
  have v7 : i7.val = if negative.val = 1 then i.val else g0.val := by
    rw [← UScalar.bv_toNat, i7_post1, i5_post1, i6_post1, negative_mask_post, UScalar.bv_not]
    simp only [hm]
    exact rind.spec.poly1305.mask_select negative i g0 g2_post1
  have v10 : i10.val = if negative.val = 1 then i2.val else g1.val := by
    rw [← UScalar.bv_toNat, i10_post1, i8_post1, i9_post1, negative_mask_post, UScalar.bv_not]
    simp only [hm]
    exact rind.spec.poly1305.mask_select negative i2 g1 g2_post1
  have v13 : i13.val = if negative.val = 1 then i3.val else g2.val := by
    rw [← UScalar.bv_toNat, i13_post1, i11_post1, i12_post1, negative_mask_post, UScalar.bv_not]
    simp only [hm]
    exact rind.spec.poly1305.mask_select negative i3 g2 g2_post1
  rw [v7, v10, v13, ← i_post, ← i2_post, ← i3_post]
  rw [← i_post, ← i2_post, ← i3_post] at hh
  exact canonical_limbs _ _ _ _ _ _ _ _ _ g2_post1 g0_post2 g1_post2 g2_post2
    (by rw [← hi1]; exact g0_post) (by rw [← hmax]; exact g1_post) g2_post hh

/-- `add_leading` empties no buffer and fills only a nonempty one. -/
theorem leading_used_spec (b : Buffer) (s : Slice U8) (hu : b.used.val < 16) :
    chacha20.low.generic.blockwise.Blockwise.add_leading b s ⦃ _ b' =>
      b.used.val ≤ b'.used.val ∧ (b.used.val = 0 → b'.used.val = 0) ⦄ := by
  unfold chacha20.low.generic.blockwise.Blockwise.add_leading
  split
  · rename_i hz
    simp [hz]
  · rename_i hz
    have hpos : b.used.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
    step as ⟨space, hspace⟩
    have min_spec (a b : Usize) : core.cmp.min core.cmp.OrdUsize a b ⦃ t =>
        t.val = min a.val b.val ⦄ := by
      simp
    step with min_spec s.len space as ⟨n, hn⟩
    rw [Slice.len_val] at hn
    step with core.slice.Slice.split_at.spec s n (by scalar_tac) as ⟨t,r,ht,hr,h1,h2⟩
    step*
    all_goals try (simp only [s_post1, i1_post, ht]; omega)

private theorem length_flat (l : List (Std.Array U8 16#usize)) : (l.flatMap (·.val)).length = 16 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, a.property]; ring

/-- `add_bytes_by` takes a slice of at least a block, completing the buffered
block first, if `blocks` extends the accumulator over the whole blocks after
it from that of the message's first `16 * ⌈msg.length / 16⌉` bytes. -/
theorem add_bytes_by_spec {F : Type}
    (inst : core.ops.function.FnOnce F ((Std.Array U64 3#usize) × (Std.Array U64 2#usize) ×
      (Slice (Std.Array U8 16#usize))) (Std.Array U64 3#usize))
    (f : F) (p : Poly1305) (key msg : List (BitVec 8)) (s : Slice U8)
    (hs : Streaming key msg p) (hlen : 16 ≤ s.length)
    (hf : ∀ (head : List (BitVec 8)) (h : Std.Array U64 3#usize) (blocks : Slice (Std.Array U8 16#usize)),
      head.length = 16 * ((msg.length + 15) / 16) → hv h = padBlocks (wv p.r) 0 head →
      16 * blocks.length ≤ s.length →
      inst.call_once f (h, p.r, blocks) ⦃ h' =>
        Acc (wv p.r) h' (head ++ bvs (blocks.val.flatMap (·.val))) ⦄) :
    p.add_bytes_by inst s f ⦃ out => Streaming key (msg ++ bvs s.val) out ⦄ := by
  obtain ⟨hr, hrk, hsk, pre, hl, hacc, hu, rfl⟩ := hs
  have hbl : p.bw.buffer.val.length = 16 := p.bw.buffer.property
  have hpp : (pending p.bw).length = p.bw.used.val := by simp [pending, hbl]; omega
  have hml : (pre ++ bvs (pending p.bw)).length = pre.length + p.bw.used.val := by
    rw [List.length_append, length_bvs, hpp]
  unfold Poly1305.add_bytes_by
  apply WP.spec_bind (WP.spec_and (leading_spec _ _ hu) (leading_used_spec _ _ hu))
  rintro ⟨rest, b⟩ ⟨⟨hb, hz, hinput⟩, hmono, hzero⟩
  simp only [uncurry_apply_pair, chacha20.low.generic.blockwise.Blockwise.take]
  have hbb : b.buffer.val.length = 16 := b.buffer.property
  have hpb : (pending b).length = b.used.val := by simp [pending, hbb]; omega
  have hsum : b.used.val + rest.length = p.bw.used.val + s.length := by
    have := congrArg List.length hinput
    simp only [List.length_append, hpb, hpp] at this
    exact this
  have hrest : 16 * (rest.length / 16) ≤ s.length := by omega
  have hmsg : pre ++ bvs (pending p.bw) ++ bvs s.val = pre ++ bvs (pending b) ++ bvs rest.val := by
    simp only [bvs, List.append_assoc, ← List.map_append, hinput]
  let flush : Result Poly1305 := do
    let (o, b1) ← chacha20.low.generic.blockwise.Blockwise.take b
    match o with
    | none => ok {p with bw := b1}
    | some block => Poly1305.process_whole_block {p with bw := b1} block
  have hflush : flush ⦃ q => ∃ head : List (BitVec 8),
      head.length = 16 * (((pre ++ bvs (pending p.bw)).length + 15) / 16) ∧ Acc (wv p.r) q.h head ∧
      q.r = p.r ∧ q.s = p.s ∧ q.bw.used.val = 0 ∧
      pre ++ bvs (pending p.bw) ++ bvs s.val = head ++ bvs rest.val ⦄ := by
    unfold flush chacha20.low.generic.blockwise.Blockwise.take
    split
    · rename_i hfull
      have h16 : b.used.val = 16 := by rw [hfull]; rfl
      have hpos : p.bw.used.val ≠ 0 := fun h => by have := hzero h; omega
      simp only [bind_ok, uncurry_apply_pair]
      apply WP.spec_mono (process_whole_block_spec { p with bw := { b with used := 0#usize } } b.buffer pre hl hr hacc)
      rintro q ⟨hqr, hqs, hqb, hqh⟩
      refine ⟨pre ++ bvs b.buffer.val, ?_, hqh, hqr, hqs, ?_, ?_⟩
      · rw [hml, List.length_append, length_bvs, hbb]
        omega
      · rw [hqb]; rfl
      · rw [hmsg]
        simp [pending, hfull, bvs]
    · rename_i hpartial
      have hne : b.used.val ≠ 16 := fun he => hpartial (UScalar.eq_of_val_eq he)
      have hb0 : b.used.val = 0 := by omega
      have hp0 : p.bw.used.val = 0 := by omega
      simp only [bind_ok, uncurry_apply_pair]
      apply (WP.spec_ok _).2
      refine ⟨pre, by rw [hml]; omega, hacc, rfl, rfl, hb0, ?_⟩
      rw [hmsg]
      simp [pending, hb0, bvs]
  let finishUpdate (q : Poly1305) : Result Poly1305 := do
    let (full_blocks, remainder) ← core.slice.Slice.as_chunks 16#usize rest
    let a ← low.generic.poly1305.canonical q.h
    let a1 ← inst.call_once f (a, q.r, full_blocks)
    let b2 ← chacha20.low.generic.blockwise.Blockwise.add_trailing q.bw remainder
    ok {q with h := a1, bw := b2}
  suffices (Aeneas.Std.bind flush finishUpdate) ⦃ out =>
      Streaming key (pre ++ bvs (pending p.bw) ++ bvs s.val) out ⦄ by
    unfold flush chacha20.low.generic.blockwise.Blockwise.take finishUpdate at this
    split <;> rename_i hcase <;>
      simp only [hcase, ↓reduceIte, bind_ok, uncurry_apply_pair] at this ⊢ <;> exact this
  apply WP.spec_bind hflush
  rintro q ⟨head, hhl, hq, hqr, hqs, hqu, hm⟩
  unfold finishUpdate
  apply WP.spec_bind (as_chunks_spec 16#usize (by decide) rest)
  rintro ⟨blocks, tail⟩ ⟨heq, htail⟩
  have ht : tail.length = rest.length % 16 := htail
  have hbk : 16 * blocks.length = 16 * (rest.length / 16) := by
    have hlen := congrArg List.length heq
    simp only [List.length_append, length_flat] at hlen
    unfold Slice.length at ht ⊢
    omega
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (canonical_spec q.h hq.1)
  intro a ha
  rw [hqr]
  apply WP.spec_bind (hf head a blocks hhl (ha.trans hq.2) (by omega))
  intro h' hh'
  apply WP.spec_bind (trailing_spec _ tail (by rw [hqu]; omega) (by omega) (Or.inl hqu))
  rintro bw ⟨hbw, hbwv⟩
  apply (WP.spec_ok _).2
  have hnil : pending q.bw = [] := by simp [pending, hqu]
  refine ⟨hr, hrk, by rw [hqs]; exact hsk, head ++ bvs (blocks.val.flatMap (·.val)), ?_, hh', hbw, ?_⟩
  · rw [List.length_append, length_bvs, length_flat]
    omega
  · rw [hm, hbwv, hnil, List.nil_append, ← heq]
    simp [bvs]
