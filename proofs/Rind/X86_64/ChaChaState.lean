module
public import Rind.X86_64.ChaChaKeyed
public import Rind.X86_64.Poly1305Unbounded
public import Rind.ChaChaCursor
public import Rind.X86_64.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.cursor

/-!
# ChaCha20-Poly1305 from separate passes

Aeneas translates `mid::chacha20poly1305`'s `State` and the steps over it,
which take the key as an argument. `Sealing` says what the state holds after
any pieces: `Rind.ChaChaCursor`'s cursor, whose unused keystream is the rest of
`block`, and Poly1305 over the ciphertext so far. This file proves how a state
starts and ends, and what sealing and opening a whole message with associated
data in parts do between. `ChaChaSealer` proves the pieces.
-/

namespace rind.x86_64
open rind.x86_64.chacha20
open poly_simd (Unbounded)

/-! ## The state between pieces -/

/-- The cursor `st` holds: the keystream left of the block it is inside. -/
def sealCursor (st : mid.chacha20poly1305.State) : Cursor :=
  ⟨st.counter.bv, if st.len.val % 64 = 0 then [] else (bvs st.block.val).drop (st.len.val % 64)⟩

/-- A seal under `k`, `n` and `aad` that has encrypted `plain` to `ct`. -/
structure Sealing (k n aad plain ct : Bytes) (st : mid.chacha20poly1305.State) : Prop where
  nonce : bvs st.nonce.val = n
  aad_len : st.aad_len.val = aad.length
  len : st.len.val = plain.length
  limit : plain.length ≤ limit
  valid : Valid k n plain ct (sealCursor st)
  poly : Unbounded.Tracks (chacha20poly1305.otk k n) (aad ++ chacha20poly1305.pad16 aad ++ ct) st.poly

private theorem add_padding_spec (polys : poly_simd.RunsPoly) {key m : Bytes} {p : Unbounded}
    (hp : Unbounded.Tracks key m p) (len : U64) :
    mid.chacha20poly1305.add_padding p len ⦃ q =>
      Unbounded.Tracks key (m ++ List.replicate ((16 - len.val % 16) % 16) 0) q ⦄ := by
  unfold mid.chacha20poly1305.add_padding
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have h2 : i2.val = (16 - len.val % 16) % 16 := by rw [hi2, hi1, hi]
  simp only [lift, bind_ok]
  have h3 : (UScalar.cast .Usize i2).val = i2.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  step as ⟨s, hs, _⟩
  apply WP.spec_mono (Unbounded.update_spec polys hp s)
  intro q hq
  have hsv : bvs s.val = List.replicate ((16 - len.val % 16) % 16) 0 := by
    rw [hs]
    simp only [List.slice, Std.Array.to_slice, Slice.from_val, Std.Array.repeat_val, List.drop_zero,
      Nat.sub_zero, List.take_replicate, h3, h2, bvs, List.map_replicate]
    exact congrArg (List.replicate · _) (Nat.min_eq_left (by simp; omega))
  rw [← hsv]
  exact hq

private theorem usize_lt (x : Usize) : x.val < 2 ^ 64 := by
  have := x.hmax
  rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.Usize_numBits_eq]
  omega

theorem cast_len (x : Slice U8) : (UScalar.cast .U64 (Slice.len x)).val = x.length := by
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (usize_lt _), Slice.len_val]

/-- `add_parts` hashes the `n` parts from `i` on. -/
theorem add_parts_spec (polys : poly_simd.RunsPoly) {key : Bytes} (parts : Slice (Slice U8)) (k : Nat) :
    ∀ (m : Bytes) (p : Unbounded) (i n : Usize), Unbounded.Tracks key m p → n.val = k →
      i.val + n.val ≤ parts.val.length →
      mid.chacha20poly1305.add_parts p parts i n ⦃ q =>
        Unbounded.Tracks key (m ++ bvs (joinedRange parts i.val n.val)) q ⦄ := by
  have hpl : parts.val.length ≤ Usize.max := parts.property
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m p i n hp hk hn
  rw [mid.chacha20poly1305.add_parts]
  by_cases h1 : n > 1#usize
  · rw [ite_eq_left h1]
    have h1 : 1 < n.val := by scalar_tac
    step as ⟨half, hh⟩
    have hj := joinedRange_add parts i.val half.val (n.val - half.val)
    rw [show half.val + (n.val - half.val) = n.val by omega] at hj
    apply WP.spec_bind (ih half.val (by omega) m p i half hp rfl (by omega))
    intro p1 hp1
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2 : i2.val = n.val - half.val := by omega
    apply WP.spec_mono (ih i2.val (by omega) _ p1 i1 i2 hp1 rfl (by omega))
    intro q hq
    rw [hi1, hi2, List.append_assoc, bvs, bvs, ← List.map_append, ← hj] at hq
    exact hq
  · rw [ite_eq_right h1]
    by_cases h2 : n = 1#usize
    · subst h2
      have hi : i.val < parts.val.length := by have : (1#usize).val = 1 := rfl; omega
      rw [show (1#usize).val = 1 from rfl, joinedRange_one parts i.val hi, ite_eq_left rfl]
      step as ⟨s, hs⟩
      rw [← hs]
      exact Unbounded.update_spec polys hp s
    · have h0 : n.val = 0 := by scalar_tac
      rw [ite_eq_right h2, h0, joinedRange_zero]
      exact (WP.spec_ok _).2 (by simpa [bvs] using hp)

theorem state_new_spec (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher)
    (g : mid.chacha20poly1305.ChaCha20Poly1305) (nonce : Std.Array U8 12#usize)
    (aad : Slice (Slice U8)) :
    mid.chacha20poly1305.State.new g nonce aad ⦃ r =>
      if Usize.max < (joined aad).length then r = .Err .WrongLength
      else ∃ st, r = .Ok st ∧ Sealing (bvs g.key.val) (bvs nonce.val) (bvs (joined aad)) [] [] st ∧ st.counter = 1#u32 ⦄ := by
  have hk : (bvs g.key.val).length = 32 := by rw [bvs, List.length_map]; exact g.key.property
  have hn : (bvs nonce.val).length = 12 := by rw [bvs, List.length_map]; exact nonce.property
  obtain ⟨e, he⟩ := runs.1
  unfold mid.chacha20poly1305.State.new
  apply WP.spec_bind (total_len_spec aad)
  intro r hr
  by_cases hm : Usize.max < (joined aad).length
  · rw [ite_eq_left hm] at hr
    subst hr
    simp only [hm, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  rw [ite_eq_right hm] at hr
  obtain ⟨n, rfl, hnl⟩ := hr
  simp only [hm, ite_false, core.result.Result.Insts.CoreOpsTry.branch, he, lift, bind_ok]
  apply WP.spec_bind (chacha20_spec runs g nonce 0#u32)
  intro cc hcc
  simp only [lift, Std.Array.to_slice_mut, bind_ok]
  have hz : (Std.Array.repeat 32#usize 0#u8).to_slice.length = 32 := by simp [Std.Array.to_slice, Slice.length]
  apply WP.spec_bind (hcc.encrypts streams runs _ /- armv7: (by rw [hz]; decide) -/ (by rw [hz]; decide))
  rintro ⟨_, s1⟩ ⟨h1, h1l⟩
  dsimp only at h1 h1l ⊢
  have hv : (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) s1).val = s1.val :=
    Std.Array.from_slice_val _ _ (h1l.trans hz)
  have hkey : bvs s1.val = chacha20poly1305.otk (bvs g.key.val) (bvs nonce.val) := by
    have z : bvs (Std.Array.repeat 32#usize 0#u8).to_slice.val = List.replicate 32 0 := by
      simp only [Std.Array.to_slice, Slice.from_val, Std.Array.repeat_val, bvs, List.map_replicate]; rfl
    rw [h1, z, short _ _ _ _ (by simp), zeros]
    rfl
  apply WP.spec_bind (Unbounded.new_spec /- armv7: polys -/ _)
  intro p hp
  rw [show spec.bvs _ = _ from (congrArg bvs hv).trans hkey] at hp
  have hcast : (UScalar.cast .U64 n).val = (joined aad).length := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (usize_lt _), hnl]
  have hal : (Slice.len aad).val = aad.val.length := Slice.len_val aad
  apply WP.spec_bind (add_parts_spec polys aad _ [] p 0#usize (Slice.len aad) hp rfl (by rw [hal]; simp))
  intro q hq
  rw [show (0#usize).val = 0 from rfl, hal, joinedRange_all] at hq
  apply WP.spec_bind (add_padding_spec polys hq _)
  intro q1 hq1
  rw [hcast] at hq1
  refine (WP.spec_ok _).2 ⟨_, rfl, ⟨rfl, ?_, rfl, by simp [limit], start _ _, ?_⟩, rfl⟩
  · rw [hcast]; simp [bvs]
  · have hq1 : Unbounded.Tracks _ (([] ++ bvs (joined aad)) ++ _) q1 := hq1
    simpa only [List.append_nil, List.nil_append, chacha20poly1305.pad16, bvs, List.length_map] using hq1

/-- The tag pads the ciphertext and hashes the lengths: RFC 8439's MAC over
the AAD and the ciphertext the state holds. -/
theorem state_tag_spec (polys : poly_simd.RunsPoly) {key aad ct : Bytes} {st : mid.chacha20poly1305.State}
    (hp : Unbounded.Tracks key (aad ++ chacha20poly1305.pad16 aad ++ ct) st.poly)
    (ha : st.aad_len.val = aad.length) (hl : st.len.val = ct.length) :
    mid.chacha20poly1305.State.tag st ⦃ r =>
      bvs r.1.val = poly1305.mac key (chacha20poly1305.macData aad ct) ⦄ := by
  have le (x : U64) : spec.bvs (core.num.U64.to_le_bytes x).to_slice.val = (BitVec.ofNat 64 x.val).toLEBytes := by
    rw [show BitVec.ofNat 64 x.val = x.bv by rw [← UScalar.bv_toNat]; simp]
    simp [Std.Array.to_slice, spec.bvs, core.num.U64.to_le_bytes, Function.comp_def]
  unfold mid.chacha20poly1305.State.tag
  simp only [lift, bind_ok]
  apply WP.spec_bind (add_padding_spec polys hp _)
  intro p1 h1
  apply WP.spec_bind (Unbounded.update_spec polys h1 _)
  intro p2 h2
  apply WP.spec_bind (Unbounded.update_spec polys h2 _)
  intro p3 h3
  apply WP.spec_bind (Unbounded.new_spec /- armv7: polys -/ _)
  intro p4 _
  simp only [core.mem.replace]
  apply WP.spec_bind (Unbounded.finish_spec h3)
  intro tag ht
  refine (WP.spec_ok _).2 ?_
  dsimp only
  rw [show bvs tag.val = _ from ht, le, le, hl, ha]
  simp only [chacha20poly1305.macData, rind.exec.bytesLE_eq, chacha20poly1305.pad16]

/-- `finish` returns the tag `state_tag_spec` states. -/
theorem state_finish_tag_spec (polys : poly_simd.RunsPoly) (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {key aad ct : Bytes} {st : mid.chacha20poly1305.State}
    (hp : Unbounded.Tracks key (aad ++ chacha20poly1305.pad16 aad ++ ct) st.poly)
    (ha : st.aad_len.val = aad.length) (hl : st.len.val = ct.length) :
    mid.chacha20poly1305.State.finish st ⦃ r =>
      bvs r.1.val = poly1305.mac key (chacha20poly1305.macData aad ct) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.chacha20poly1305.State.finish
  simp only [he, bind_ok, lift]
  apply WP.spec_bind (state_tag_spec polys hp ha hl)
  rintro ⟨tag, _⟩ ht
  simp only [Std.Array.to_slice_mut, low.ct.public_slice, bind_ok]
  refine (WP.spec_ok _).2 ?_
  dsimp only at ht ⊢
  rw [Std.Array.from_slice_val _ _ (by simp [Std.Array.to_slice])]
  simp only [Std.Array.to_slice, Slice.from_val]
  exact ht

/-! ## A whole message, with associated data in parts -/

/-- `seal_parts` seals under the concatenation of `aad`'s parts as RFC 8439
does. It refuses, leaving the message as it is, one past 2^38 - 64 bytes, or
parts whose total length overflows. -/
theorem seal_parts_spec (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher)
    (g : mid.chacha20poly1305.ChaCha20Poly1305) (nonce : Std.Array U8 12#usize) (aad : Slice (Slice U8))
    (inout : Slice U8) /- armv7: (hin : inout.length < 2 ^ 32) -/ (tag : Std.Array U8 16#usize) :
    mid.chacha20poly1305.seal_parts g nonce aad inout tag ⦃ r =>
      if Usize.max < (joined aad).length ∨ 2 ^ 38 - 64 < inout.length then r.1 = .Err .WrongLength ∧ r.2.1 = inout
      else r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ (bvs r.2.1.val, bvs r.2.2.val) =
        chacha20poly1305.seal (bvs g.key.val) (bvs nonce.val) (bvs (joined aad)) (bvs inout.val) ⦄ := by
  obtain ⟨e, he⟩ := runs.1
  unfold mid.chacha20poly1305.seal_parts
  simp only [he, bind_ok]
  apply WP.spec_bind (chacha20_check_counter_spec _)
  rintro r rfl
  rw [Slice.len_val]
  by_cases hb : inout.length ≤ 2 ^ 38 - 64
  swap
  · simp only [hb, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_left (by omega)]
    exact ⟨rfl, rfl⟩
  simp only [hb, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (state_new_spec streams polys runs g nonce aad)
  intro r hr
  by_cases hm : Usize.max < (joined aad).length
  · rw [ite_eq_left hm] at hr
    subst hr
    simp only [bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_left (Or.inl hm)]
    exact ⟨rfl, rfl⟩
  rw [ite_eq_right hm] at hr
  obtain ⟨st, rfl, hs, hc⟩ := hr
  simp only [bind_ok]
  unfold mid.chacha20poly1305.State.encrypt
  simp only [Std.bind_assoc]
  apply WP.spec_bind (chacha20_spec runs g st.nonce st.counter)
  intro cc hcc
  rw [hs.nonce, hc] at hcc
  change Keyed _ _ 1 cc at hcc
  apply WP.spec_bind (hcc.encrypts streams runs inout /- armv7: hin -/ (by
    rw [show (1 : BitVec 32).toNat = 1 by decide]; omega))
  rintro ⟨_, out⟩ ⟨ho, hol⟩
  dsimp only at ho hol
  simp only [uncurry_apply_pair, Std.bind_assoc]
  apply WP.spec_bind (Unbounded.update_spec polys hs.poly out)
  intro p hp
  simp only [lift, bind_ok, uncurry_apply_pair]
  apply WP.spec_bind (state_finish_tag_spec polys runs.1 (ct := bvs out.val)
    (st := {st with poly := p, len := UScalar.cast .U64 (Slice.len out)}) (by
      have hp : Unbounded.Tracks _ ((bvs (joined aad) ++ chacha20poly1305.pad16 (bvs (joined aad)) ++ []) ++
        bvs out.val) p := hp
      rwa [List.append_nil] at hp) hs.aad_len (by rw [cast_len]; simp [bvs, Slice.length]))
  rintro ⟨t, _⟩ ht
  dsimp only at ht
  simp only [uncurry_apply_pair, low.ct.public_slice, bind_ok]
  refine (WP.spec_ok _).2 ?_
  rw [ite_eq_right (by omega)]
  refine ⟨rfl, hol, ?_⟩
  dsimp only
  rw [ht, chacha20poly1305.seal, ho]

/-- `open_parts` opens what `seal_parts` seals, or refuses it. It succeeds
exactly when RFC 8439's tag is `tag`, and otherwise fails, leaving zeros. -/
theorem open_parts_spec (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher)
    (hheld : low.entry.Entry.assert_held = ok ())
    (g : mid.chacha20poly1305.ChaCha20Poly1305) (nonce : Std.Array U8 12#usize) (aad : Slice (Slice U8))
    (inout : Slice U8) /- armv7: (hin : inout.length < 2 ^ 32) -/ (tag : Std.Array U8 16#usize) :
    mid.chacha20poly1305.open_parts g nonce aad inout tag ⦃ r =>
      let out := chacha20poly1305.open (bvs g.key.val) (bvs nonce.val) (bvs (joined aad)) (bvs inout.val)
        (bvs tag.val)
      if Usize.max < (joined aad).length ∨ 2 ^ 38 - 64 < inout.length then r.1 = .Err .WrongLength ∧ r.2 = inout
      else if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
      else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨e, he⟩ := runs.1
  unfold mid.chacha20poly1305.open_parts
  simp only [he, bind_ok]
  apply WP.spec_bind (chacha20_check_counter_spec _)
  rintro r rfl
  rw [Slice.len_val]
  by_cases hb : inout.length ≤ 2 ^ 38 - 64
  swap
  · simp only [hb, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    refine (WP.spec_ok _).2 ?_
    dsimp only
    rw [ite_eq_left (by omega)]
    exact ⟨rfl, rfl⟩
  simp only [hb, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (state_new_spec streams polys runs g nonce aad)
  intro r hr
  by_cases hm : Usize.max < (joined aad).length
  · rw [ite_eq_left hm] at hr
    subst hr
    simp only [bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    refine (WP.spec_ok _).2 ?_
    dsimp only
    rw [ite_eq_left (Or.inl hm)]
    exact ⟨rfl, rfl⟩
  rw [ite_eq_right hm] at hr
  obtain ⟨st, rfl, hs, hc⟩ := hr
  simp only [bind_ok]
  unfold mid.chacha20poly1305.State.decrypt
  simp only [Std.bind_assoc]
  apply WP.spec_bind (Unbounded.update_spec polys hs.poly inout)
  intro p hp
  apply WP.spec_bind (chacha20_spec runs g st.nonce st.counter)
  intro cc hcc
  rw [hs.nonce, hc] at hcc
  change Keyed _ _ 1 cc at hcc
  apply WP.spec_bind (hcc.encrypts streams runs inout /- armv7: hin -/ (by
    rw [show (1 : BitVec 32).toNat = 1 by decide]; omega))
  rintro ⟨_, out⟩ ⟨ho, hol⟩
  dsimp only at ho hol
  simp only [uncurry_apply_pair, lift, bind_ok]
  apply WP.spec_bind (state_tag_spec polys (ct := bvs inout.val)
    (st := {st with poly := p, len := UScalar.cast .U64 (Slice.len out)}) (by
      have hp : Unbounded.Tracks _ ((bvs (joined aad) ++ chacha20poly1305.pad16 (bvs (joined aad)) ++ []) ++
        bvs inout.val) p := hp
      rwa [List.append_nil] at hp) hs.aad_len (by rw [cast_len, hol]; simp [bvs, Slice.length]))
  rintro ⟨want, _⟩ hw
  dsimp only at hw ⊢
  apply WP.spec_bind (ct_equal_spec hheld _ _ /- armv7: (by simp [Std.Array.to_slice, Slice.length]) -/)
  rintro b rfl
  have h2 : (chacha20poly1305.open (bvs g.key.val) (bvs nonce.val) (bvs (joined aad)) (bvs inout.val)
      (bvs tag.val)).2 = decide (want.to_slice.val = tag.to_slice.val) := by
    simp only [chacha20poly1305.open, ← hw, Std.Array.to_slice, Slice.from_val]
    by_cases hv : want.val = tag.val
    · simp [hv]
    · have hb : (bvs want.val == bvs tag.val) = false := by
        rw [Bool.eq_false_iff]; intro hb; exact hv ((bvs_inj _ _).1 (beq_iff_eq.1 hb))
      simp [hv, hb]
  have hR : ¬ (Usize.max < (joined aad).length ∨ 2 ^ 38 - 64 < inout.length) := by omega
  simp only [low.ct.into_public, bind_ok, hR, ite_false, h2]
  split
  · simp only [low.ct.public_slice, bind_ok]
    refine (WP.spec_ok _).2 ⟨rfl, ?_⟩
    exact ho
  · have hc : core.clone.CloneU8.clone 0#u8 ⦃ fun v' => v' = 0#u8 ⦄ := (WP.spec_ok _).2 rfl
    apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8 out 0#u8 hc)
    rintro s ⟨-, hs⟩
    exact (WP.spec_ok _).2 ⟨rfl, by rw [hs, ← hol]⟩

end rind.x86_64
