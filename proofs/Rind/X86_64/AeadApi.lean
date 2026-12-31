module
public import Rind.Exec.Vale
public import Rind.X86_64.AeadVec
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# `aead::Key`'s methods over any algorithm

What the generic seal and open methods make of the algorithm's own `seal` and
`open`, whose results each theorem takes as a hypothesis. `R` is what the
algorithm refuses. `GcmAlgorithm` names the AES-GCM ones. `Rind.X86_64.AesGcmApi` and
`Rind.X86_64.ChaCha20Poly1305Api` apply them to one algorithm each, so neither
rests on the other's cipher.
-/

namespace rind.x86_64
open rind.x86_64.symmetric

abbrev Bytes8 := List (BitVec 8)

/-- The bytes of a `[u8]`. Each cipher's specification has its own `bvs`, which this unfolds to. -/
abbrev bv8 (l : List U8) : Bytes8 := l.map (·.bv)

/-- What a sealing leaves: a refusal, or the ciphertext and tag `out`. -/
abbrev CipherSeals (R : Prop) [Decidable R] (out : Bytes8 × Bytes8) (m : Slice U8)
    (r : core.result.Result Unit error.Error × Slice U8 × Std.Array U8 16#usize) : Prop :=
  if R then r.1 = .Err .WrongLength ∧ r.2.1 = m
  else r.1 = .Ok () ∧ r.2.1.length = m.length ∧ (bv8 r.2.1.val, bv8 r.2.2.val) = out

/-- What an opening leaves: a refusal, the plaintext `out.1` where the tag
verifies, `out.2`, or zeros. -/
abbrev CipherOpens (R : Prop) [Decidable R] (out : Bytes8 × Bool) (m : Slice U8)
    (r : core.result.Result Unit error.Error × Slice U8) : Prop :=
  if R then r.1 = .Err .WrongLength ∧ r.2 = m
  else if out.2 then r.1 = .Ok () ∧ bv8 r.2.val = out.1
  else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate m.length 0#u8

variable {A KeyBytes Inner State : Type} (I : aead.Algorithm A KeyBytes Inner State)

/-- `Key::seal_in_place_separate_tag` returns the tag its cipher wrote. -/
theorem key_seal {R : Prop} [Decidable R] {out : Bytes8 × Bytes8} (k : aead.Key A KeyBytes Inner State)
    (nonce : aead.Nonce) (aad : Slice (Slice U8)) (m : Slice U8)
    (h : I.sealedCipherInst.seal k nonce aad m (Std.Array.repeat 16#usize 0#u8) ⦃ CipherSeals R out m ⦄) :
    aead.Key.seal_in_place_separate_tag I k nonce aad m ⦃ r =>
      if R then r.1 = .Err .WrongLength ∧ r.2 = m
      else ∃ tag : aead.Tag, r.1 = .Ok tag ∧ r.2.length = m.length ∧ (bv8 r.2.val, bv8 tag.val) = out ⦄ := by
  unfold aead.Key.seal_in_place_separate_tag
  simp only [core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref, bind_ok]
  apply WP.spec_bind h
  rintro ⟨r, ct, tag⟩ hr
  by_cases hR : R
  · simp only [CipherSeals, hR, ite_true] at hr ⊢
    obtain ⟨rfl, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · simp only [CipherSeals, hR, ite_false] at hr ⊢
    obtain ⟨rfl, hl, ho⟩ := hr
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact (WP.spec_ok _).2 ⟨tag, rfl, hl, ho⟩

/-- Lending the opened buffer out: what the caller writes there is what the buffer then holds. -/
theorem opened_in_place {R : Prop} [Decidable R] {out : Bytes8 × Bool} {m p : Slice U8}
    {r : core.result.Result Unit error.Error} (hr : CipherOpens R out m (r, p)) :
    (match (generalizing := false) r with
      | .Ok _ => ok (core.result.Result.Ok p, fun r1 => match r1 with | .Ok s => s | _ => p)
      | .Err e => ok (core.result.Result.Err e, fun _ => p) :
        Result (core.result.Result (Slice U8) error.Error × (core.result.Result (Slice U8) error.Error → Slice U8))) ⦃ r =>
      if R then r.1 = .Err .WrongLength ∧ r.2 r.1 = m
      else if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bv8 p.val = out.1 ∧ ∀ s, r.2 (.Ok s) = s
      else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate m.length 0#u8 ⦄ := by
  by_cases hR : R
  · simp only [CipherOpens, hR, ite_true] at hr ⊢
    obtain ⟨rfl, rfl⟩ := hr
    exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
  · simp only [CipherOpens, hR, ite_false] at hr ⊢
    by_cases ho : out.2
    · simp only [ho, ite_true] at hr ⊢
      obtain ⟨rfl, hp⟩ := hr
      exact (WP.spec_ok _).2 ⟨p, rfl, hp, fun _ => rfl⟩
    · simp only [ho, Bool.false_eq_true, ite_false] at hr ⊢
      obtain ⟨rfl, hp⟩ := hr
      exact (WP.spec_ok _).2 ⟨rfl, hp⟩

/-- `Key::open_in_place_separate_tag` returns the buffer its cipher opened,
and what the caller writes there is what the buffer then holds. -/
theorem key_open_separate {R : Prop} [Decidable R] {out : Bytes8 × Bool} (k : aead.Key A KeyBytes Inner State)
    (nonce : aead.Nonce) (aad : Slice (Slice U8)) (tag : aead.Tag) (m : Slice U8)
    (h : I.sealedCipherInst.open k nonce aad m tag ⦃ CipherOpens R out m ⦄) :
    aead.Key.open_in_place_separate_tag I k nonce aad tag m ⦃ r =>
      if R then r.1 = .Err .WrongLength ∧ r.2 r.1 = m
      else if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bv8 p.val = out.1 ∧ ∀ s, r.2 (.Ok s) = s
      else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate m.length 0#u8 ⦄ := by
  unfold aead.Key.open_in_place_separate_tag
  simp only [core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref, bind_ok]
  apply WP.spec_bind h
  rintro ⟨r, p⟩ hr
  have := opened_in_place hr
  cases r <;> exact this

/-- `split_tag` splits the last 16 bytes off, as a tag of its own. -/
theorem split_tag_spec (in_out : Slice U8) :
    aead.split_tag in_out ⦃ r =>
      if in_out.length < 16 then r.1 = .Err .DecryptFailed ∧ ∀ x, r.2 x = in_out
      else ∃ (body : Slice U8) (tag : aead.Tag), r.1 = .Ok (body, tag) ∧
        body.length = in_out.length - 16 ∧ body.val = in_out.val.take (in_out.length - 16) ∧
        tag.val = in_out.val.drop (in_out.length - 16) ∧
        ∀ (s : Slice U8) t, s.length = in_out.length - 16 →
          (r.2 (.Ok (s, t))).val = s.val ++ in_out.val.drop (in_out.length - 16) ⦄ := by
  unfold aead.split_tag
  have hT : aead.TAG_LEN.val = 16 := by simp [aead.TAG_LEN]
  have hc := Usize.checked_sub_bv_spec in_out.len aead.TAG_LEN
  simp only [lift, bind_ok]
  cases ho : Usize.checked_sub in_out.len aead.TAG_LEN with
  | none =>
    rw [ho] at hc
    simp only at hc
    rw [hT, Slice.len_val] at hc
    simp only [hc, ite_true]
    exact (WP.spec_ok _).2 ⟨rfl, fun _ => rfl⟩
  | some n =>
    rw [ho] at hc
    have hs : ¬ in_out.length < 16 := by
      have := hc.1; rw [hT, Slice.len_val] at this; omega
    have hn : n.val = in_out.length - 16 := by
      have := hc.2.1; rw [hT, Slice.len_val] at this; omega
    simp only [hs, ite_false]
    apply WP.spec_bind (core.slice.Slice.split_at_mut.spec in_out n (by omega))
    rintro ⟨⟨body, rest⟩, back⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    have h16 : rest.length = 16 := by omega
    apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 _ rest
      (by simp [Slice.len, h16]))
    intro s' hs'
    refine (WP.spec_ok _).2 ⟨body, _, rfl, by rw [h1, hn], by rw [h3, hn], ?_, fun s t hsl => ?_⟩
    · rw [hs', Array.from_slice_val _ _ (by simpa using h16), h4, hn]
    · dsimp only
      rw [(h5 s rest (by rw [hsl, hn]) h2).1, h4, hn]

/-- Opening the bytes before the last 16 against them, as `open_in_place`
does with its key's `open_in_place_separate_tag`, `f`. -/
theorem open_split {R : Prop} [Decidable R] {out : Bytes8 → Bytes8 → Bytes8 × Bool}
    (f : aead.Tag → Slice U8 → Result (core.result.Result (Slice U8) error.Error ×
      (core.result.Result (Slice U8) error.Error → Slice U8))) (in_out : Slice U8)
    (h : ∀ (m : Slice U8) (tag : aead.Tag), m.length = in_out.length - 16 → f tag m ⦃ r =>
      if R then r.1 = .Err .WrongLength ∧ r.2 r.1 = m
      else if (out (bv8 m.val) (bv8 tag.val)).2 then
        ∃ p : Slice U8, r.1 = .Ok p ∧ bv8 p.val = (out (bv8 m.val) (bv8 tag.val)).1 ∧ ∀ s, r.2 (.Ok s) = s
      else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate m.length 0#u8 ⦄) :
    (do
      let (r, split_tag_back) ← aead.split_tag in_out
      match r with
      | .Ok p =>
        let (in_out1, tag) := p
        let (r1, back1) ← f tag in_out1
        ok (r1, fun r2 => split_tag_back (.Ok (back1 r2, tag)))
      | .Err e => ok (.Err e, fun _ => split_tag_back r)) ⦃ r =>
      let n := in_out.length - 16
      let o := out (bv8 (in_out.val.take n)) (bv8 (in_out.val.drop n))
      if in_out.length < 16 then r.1 = .Err .DecryptFailed ∧ r.2 r.1 = in_out
      else if R then r.1 = .Err .WrongLength ∧ (r.2 r.1).val = in_out.val
      else if o.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bv8 p.val = o.1 ∧
        ∀ s : Slice U8, s.length = n → (r.2 (.Ok s)).val = s.val ++ in_out.val.drop n
      else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate n 0#u8 ++ in_out.val.drop n ⦄ := by
  apply WP.spec_bind (split_tag_spec in_out)
  rintro ⟨r, back⟩ hr
  dsimp only at hr ⊢
  by_cases hs : in_out.length < 16
  · simp only [hs, ite_true] at hr ⊢
    obtain ⟨rfl, hb⟩ := hr
    exact (WP.spec_ok _).2 ⟨rfl, hb _⟩
  simp only [hs, ite_false] at hr ⊢
  obtain ⟨body, tag, rfl, hbl, hbv, htv, hb⟩ := hr
  apply WP.spec_bind (h body tag hbl)
  rintro ⟨r1, back1⟩ hr1
  dsimp only at hr1
  refine (WP.spec_ok _).2 ?_
  dsimp only
  rw [hbv, htv] at hr1
  by_cases hR : R
  · simp only [hR, ite_true] at hr1 ⊢
    obtain ⟨rfl, hm⟩ := hr1
    refine ⟨rfl, ?_⟩
    rw [hm, hb _ _ hbl, hbv, List.take_append_drop]
  · simp only [hR, ite_false] at hr1 ⊢
    split at hr1
    · rename_i ho
      rw [ite_eq_left ho]
      obtain ⟨p, rfl, hp, hbk⟩ := hr1
      exact ⟨p, rfl, hp, fun s hsl => by rw [hbk, hb _ _ hsl]⟩
    · rename_i ho
      rw [ite_eq_right ho]
      obtain ⟨rfl, hz⟩ := hr1
      refine ⟨rfl, ?_⟩
      rw [hb _ _ (by simp [Slice.length, hz] at hbl ⊢; omega), hz, hbl]

/-- `Key::open_in_place` opens the bytes before the last 16 against them. -/
theorem key_open {R : Prop} [Decidable R] {out : Bytes8 → Bytes8 → Bytes8 × Bool}
    (k : aead.Key A KeyBytes Inner State) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (in_out : Slice U8)
    (h : ∀ (m : Slice U8) (tag : aead.Tag), m.length = in_out.length - 16 →
      I.sealedCipherInst.open k nonce aad m tag ⦃ CipherOpens R (out (bv8 m.val) (bv8 tag.val)) m ⦄) :
    aead.Key.open_in_place I k nonce aad in_out ⦃ r =>
      let n := in_out.length - 16
      let o := out (bv8 (in_out.val.take n)) (bv8 (in_out.val.drop n))
      if in_out.length < 16 then r.1 = .Err .DecryptFailed ∧ r.2 r.1 = in_out
      else if R then r.1 = .Err .WrongLength ∧ (r.2 r.1).val = in_out.val
      else if o.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bv8 p.val = o.1 ∧
        ∀ s : Slice U8, s.length = n → (r.2 (.Ok s)).val = s.val ++ in_out.val.drop n
      else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate n 0#u8 ++ in_out.val.drop n ⦄ := by
  exact open_split (aead.Key.open_in_place_separate_tag I k nonce aad) in_out
    fun m tag hm => key_open_separate I k nonce aad tag m (h m tag hm)

/-! ## Sealing in pieces -/

/-- What a `Sealer` does over any partition of the message into `pieces`,
after `plain` became `cipher`. A rejected piece leaves both arguments as they
were, so the caller can go on, and only accepted pieces contribute to the
one-shot ciphertext and tag `out`. -/
def SealsPieces (out : Bytes8 → Bytes8 × Bytes8) (cap : Nat) (s : aead.Sealer A KeyBytes Inner State)
    (plain cipher : Bytes8) : List (Slice U8) → Prop
  | [] => aead.Sealer.finish I s ⦃ tag => (cipher, bv8 tag.val) = out plain ⦄
  | input :: rest => aead.Sealer.update I s input ⦃ r =>
      if cap < plain.length + input.length then
        r = (.Err .WrongLength, s, input) ∧ SealsPieces out cap s plain cipher rest
      else r.1 = .Ok () ∧ r.2.2.length = input.length ∧
        SealsPieces out cap r.2.1 (plain ++ bv8 input.val) (cipher ++ bv8 r.2.2.val) rest ⦄

/-- A `Sealer` seals as its cipher's state does, whose invariant `Inv` relates
it to the bytes so far. -/
theorem key_sealer {R : Prop} [Decidable R] {out : Bytes8 → Bytes8 × Bytes8} {cap : Nat}
    {Inv : State → Bytes8 → Bytes8 → Prop} (k : aead.Key A KeyBytes Inner State) (nonce : aead.Nonce)
    (aad : Slice (Slice U8))
    (hnew : I.sealedCipherInst.SealStateInst.new k nonce aad ⦃ r =>
      if R then r = .Err .WrongLength else ∃ st, r = .Ok st ∧ Inv st [] [] ⦄)
    (hupdate : ∀ st p c (input : Slice U8), Inv st p c → I.sealedCipherInst.SealStateInst.update st k input ⦃ r =>
      if cap < p.length + input.length then r = (.Err .WrongLength, st, input)
      else r.1 = .Ok () ∧ r.2.2.length = input.length ∧ Inv r.2.1 (p ++ bv8 input.val) (c ++ bv8 r.2.2.val) ⦄)
    (hfinish : ∀ st p c, Inv st p c →
      I.sealedCipherInst.SealStateInst.finish st k ⦃ r => (c, bv8 r.1.val) = out p ⦄)
    (pieces : List (Slice U8)) :
    aead.Sealer.new I k nonce aad ⦃ started =>
      if R then started = .Err .WrongLength
      else ∃ s, started = .Ok s ∧ SealsPieces I out cap s [] [] pieces ⦄ := by
  have updates : ∀ st p c, Inv st p c → SealsPieces I out cap ⟨some k, st⟩ p c pieces := by
    induction pieces with
    | nil =>
      intro st p c h
      simp only [SealsPieces, aead.Sealer.finish, low.generic.zeroise.ZeroableBorrow.get, core.option.Option.expect, ofOption, bind_ok]
      apply WP.spec_bind (hfinish st p c h)
      rintro ⟨tag, st'⟩ ht
      exact (WP.spec_ok _).2 ht
    | cons input rest ih =>
      intro st p c h
      simp only [SealsPieces, aead.Sealer.update, low.generic.zeroise.ZeroableBorrow.get, core.option.Option.expect, ofOption, bind_ok]
      apply WP.spec_bind (hupdate st p c input h)
      rintro ⟨r, next, o⟩ hr
      refine (WP.spec_ok _).2 ?_
      dsimp only at hr ⊢
      by_cases hc : cap < p.length + input.length
      · rw [ite_eq_left hc] at hr ⊢
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        exact ⟨rfl, ih _ p c h⟩
      · rw [ite_eq_right hc] at hr ⊢
        exact ⟨hr.1, hr.2.1, ih _ _ _ hr.2.2⟩
  unfold aead.Sealer.new
  simp only [core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref,
    low.generic.zeroise.ZeroableBorrow.new, bind_ok]
  apply WP.spec_bind hnew
  intro r hr
  by_cases hR : R
  · rw [ite_eq_left hR] at hr
    subst hr
    simp only [hR, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
  · rw [ite_eq_right hR] at hr
    obtain ⟨st, rfl, h⟩ := hr
    simp only [hR, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, updates st [] [] h⟩

/-! ## Appending the tag -/

/-- `append_tag_room` extends the buffer by `tag_len` zeros and views it
again. `Q` is what the buffer's own `extend` and `as_mut` then give. It
refuses a buffer that did not grow by that much. -/
theorem append_tag_room_spec {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (len tag_len : Usize)
    (ht : tag_len.val ≤ 16) (Q : Slice U8 → (Slice U8 → InOut) → Prop)
    (hgrow : ∀ zeros : Slice U8, zeros.val = List.replicate tag_len.val 0#u8 →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) in_out zeros ⦃ g =>
        ∃ grown back, AsMutInst.as_mut g = ok (grown, back) ∧ Q grown back ⦄) :
    aead.append_tag_room AsMutInst ExtendInst in_out len tag_len ⦃ r =>
      ∃ grown back, Q grown back ∧
        if grown.length = len.val + tag_len.val then r.1 = some grown ∧ ∀ s, r.2 (some s) = back s
        else r.1 = none ∧ r.2 none = back grown ⦄ := by
  unfold aead.append_tag_room
  step as ⟨z, hz, hzl⟩
  have hzv : z.val = List.replicate tag_len.val 0#u8 := by
    rw [hz, List.slice, Std.Array.val_to_slice, Std.Array.repeat_val, List.drop_zero, Nat.sub_zero,
      List.take_replicate, show (16#usize).val = 16 from rfl, Nat.min_eq_left ht]
  apply WP.spec_bind (hgrow z hzv)
  rintro g ⟨grown, back, hg, hQ⟩
  rw [hg, bind_ok]
  simp only [uncurry_apply_pair, lift, bind_ok]
  have hc := Usize.checked_sub_bv_spec grown.len len
  have hgl := Slice.len_val grown
  apply WP.spec_bind (core.cmp.PartialEq.ne.trait_default.spec
    (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize) _ _ (by
      cases Usize.checked_sub grown.len len <;>
        simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]))
  intro b hb
  have hiff : Usize.checked_sub grown.len len = some tag_len ↔ grown.length = len.val + tag_len.val := by
    cases ho : Usize.checked_sub grown.len len with
    | none =>
      rw [ho] at hc
      have hlt : grown.len.val < len.val := hc
      simp only [reduceCtorEq, false_iff]
      omega
    | some n =>
      rw [ho] at hc
      obtain ⟨h1, h2, -⟩ := hc
      rw [Option.some_inj, UScalar.eq_equiv]
      omega
  rw [ne_eq, hiff] at hb
  by_cases hl : grown.length = len.val + tag_len.val
  · have hb' : b = false := by simpa [hl] using hb
    simp only [hb', Bool.false_eq_true, ite_false]
    refine (WP.spec_ok _).2 ⟨grown, back, hQ, ?_⟩
    rw [ite_eq_left hl]
    exact ⟨rfl, fun _ => rfl⟩
  · have hb' : b = true := hb.2 hl
    simp only [hb', ite_true]
    refine (WP.spec_ok _).2 ⟨grown, back, hQ, ?_⟩
    rw [ite_eq_right hl]
    exact ⟨rfl, rfl⟩

/-- Splitting the view at the message leaves `tag_len` bytes of room, and the
tag written there follows the ciphertext. -/
theorem split_room_spec (grown : Slice U8) (len : Usize) (tag_len : Nat) (h : grown.length = len.val + tag_len) :
    core.slice.Slice.split_at_mut grown len ⦃ r =>
      r.1.1.length = len.val ∧ r.1.1.val = grown.val.take len.val ∧ r.1.2.length = tag_len ∧
        ∀ ct tag : Slice U8, ct.length = len.val → tag.length = tag_len →
          (r.2 (ct, tag)).val = ct.val ++ tag.val ⦄ := by
  apply WP.spec_mono (core.slice.Slice.split_at_mut.spec grown len (by omega))
  rintro ⟨⟨body, rest⟩, back⟩ ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h3, by rw [h2]; omega, fun ct tag hc ht => (h5 ct tag hc (by rw [ht]; omega)).1⟩

/-- `Key::seal_in_place_append_tag` through any buffer: it refuses `R` before
it grows the buffer, and a buffer that did not grow by the tag, and otherwise
leaves the view's ciphertext and tag, one after the other. `Q` is the view the
buffer's own `extend` and `as_mut` give once grown. -/
theorem key_seal_append {R : Prop} [Decidable R] {out : Bytes8 → Bytes8 × Bytes8}
    (k : aead.Key A KeyBytes Inner State) (nonce : aead.Nonce) (aad : Slice (Slice U8))
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back))
    (hcheck : I.sealedCipherInst.check_lengths aad view.len ⦃ r =>
      r = if R then .Err .WrongLength else .Ok () ⦄)
    (hseal : ∀ m : Slice U8, m.length = view.length →
      I.sealedCipherInst.seal k nonce aad m (Std.Array.repeat 16#usize 0#u8) ⦃ CipherSeals R (out (bv8 m.val)) m ⦄)
    (Q : Slice U8 → (Slice U8 → InOut) → Prop)
    (hgrow : ∀ zeros : Slice U8, zeros.val = List.replicate 16 0#u8 →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back view) zeros ⦃ g =>
        ∃ grown back, AsMutInst.as_mut g = ok (grown, back) ∧ Q grown back ⦄) :
    aead.Key.seal_in_place_append_tag I AsMutInst ExtendInst k nonce aad in_out ⦃ r =>
      if R then r = (.Err .WrongLength, back view)
      else ∃ grown back, Q grown back ∧
        if grown.length = view.length + 16 then
          ∃ s : Slice U8, r = (.Ok (), back s) ∧ s.length = view.length + 16 ∧
            (bv8 (s.val.take view.length), bv8 (s.val.drop view.length)) = out (bv8 (grown.val.take view.length))
        else r = (.Err .WrongLength, back grown) ⦄ := by
  have hT : aead.TAG_LEN.val = 16 := by simp [aead.TAG_LEN]
  have hvl := Slice.len_val view
  unfold aead.Key.seal_in_place_append_tag
  simp only [hview, bind_ok, uncurry_apply_pair]
  apply WP.spec_bind hcheck
  rintro _ rfl
  by_cases hR : R
  · simp [hR, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  simp only [hR, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (append_tag_room_spec AsMutInst ExtendInst _ view.len aead.TAG_LEN (by omega) Q
    (fun z hz => hgrow z (by rw [hz, hT])))
  rintro ⟨o, room⟩ ⟨grown, back', hQ, hg⟩
  rw [hvl, hT] at hg
  dsimp only at hg ⊢
  by_cases hl : grown.length = view.length + 16
  swap
  · rw [ite_eq_right hl] at hg
    obtain ⟨rfl, hb⟩ := hg
    refine (WP.spec_ok _).2 ⟨grown, back', hQ, ?_⟩
    rw [ite_eq_right hl, hb]
  rw [ite_eq_left hl] at hg
  obtain ⟨rfl, hb⟩ := hg
  apply WP.spec_bind (split_room_spec grown view.len 16 (by omega))
  rintro ⟨⟨m, rest⟩, join⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  apply WP.spec_bind (key_seal I k nonce aad m (hseal m (by omega)))
  rintro ⟨r, ct⟩ hr
  simp only [hR, ite_false] at hr
  obtain ⟨tag, rfl, hcl, henc⟩ := hr
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, aead.Tag.Insts.CoreConvertAsRefSliceU8.as_ref]
  have htl : tag.to_slice.length = 16 := by simp [Slice.length, Std.Array.to_slice]
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ rest tag.to_slice (by omega))
  rintro _ rfl
  have hj := h4 ct tag.to_slice (by omega) htl
  have hcl' : ct.val.length = view.length := by change ct.length = _; omega
  refine (WP.spec_ok _).2 ⟨grown, back', hQ, ?_⟩
  rw [ite_eq_left hl]
  refine ⟨join (ct, tag.to_slice), by rw [hb], ?_, ?_⟩
  · rw [Slice.length, hj, List.length_append, hcl']; exact congrArg _ htl
  · rw [hj, List.take_left' hcl', List.drop_left' hcl', Std.Array.val_to_slice, ← hvl, ← h2]
    exact henc

/-- `key_seal_append`'s result for a `Vec<u8>`, which grows by just the tag. -/
theorem vec_sealed {R : Prop} [Decidable R] {out : Bytes8 → Bytes8 × Bytes8} {v : alloc.vec.Vec U8}
    {r : core.result.Result Unit error.Error × alloc.vec.Vec U8}
    (h : if R then r = (.Err .WrongLength, ⟨v.slice⟩)
      else ∃ grown : Slice U8, ∃ back : Slice U8 → alloc.vec.Vec U8,
        (grown.val = v.val ++ List.replicate 16 0#u8 ∧ ∀ s, back s = ⟨s⟩) ∧
        if grown.length = v.length + 16 then
          ∃ s : Slice U8, r = (.Ok (), back s) ∧ s.length = v.length + 16 ∧
            (bv8 (s.val.take v.length), bv8 (s.val.drop v.length)) = out (bv8 (grown.val.take v.length))
        else r = (.Err .WrongLength, back grown)) :
    if R then r.1 = .Err .WrongLength ∧ r.2 = v
    else r.1 = .Ok () ∧ r.2.length = v.length + 16 ∧
      (bv8 (r.2.val.take v.length), bv8 (r.2.val.drop v.length)) = out (bv8 v.val) := by
  split at h
  · rw [ite_eq_left (by assumption)]; subst h; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (by assumption)]
    obtain ⟨grown, back, ⟨hg, hb⟩, h⟩ := h
    have hvl : v.val.length = v.length := rfl
    rw [ite_eq_left (by simp [Slice.length, hg])] at h
    obtain ⟨s, rfl, hsl, henc⟩ := h
    rw [hg, List.take_left' hvl] at henc
    rw [hb]
    exact ⟨rfl, hsl, henc⟩

/-- An algorithm of the API whose keys are AES-GCM's under `alg`. -/
structure GcmAlgorithm {A : Type} {n : Usize}
    (I : aead.Algorithm A (Std.Array U8 n) aes.mid.aes_gcm.AesGcm aes.mid.gcm_sealer.State) (alg : rind.vale.Algorithm) : Prop where
  cipher : I.sealedCipherInst = symmetric.mid.aes_gcm.AesGcm.Insts.RindAeadSealedCipherState
  bytes : I.coreconvertAsRefSelf_KeyBytesSliceU8Inst = Array.Insts.CoreConvertAsRefSlice U8 n
  len : n.val = 4 * rind.vale.nk alg

end rind.x86_64
