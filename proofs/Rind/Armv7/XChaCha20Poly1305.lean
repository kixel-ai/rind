import Rind.Armv7.ChaCha20Poly1305
open Aeneas Aeneas.Std Result rind.spec

/-!
# XChaCha20-Poly1305 on armv7, from `RandomizedNonceKey` to the AEAD glue

`mid::xchacha20poly1305` derives draft-irtf-cfrg-xchacha-03's subkey with
HACL*'s HChaCha20, which is Rust, so it is proven here, and then seals and
opens through the same `low::generic::chacha20poly1305` glue as
ChaCha20-Poly1305, which `Rind.Armv7.ChaCha20Poly1305` proves. The theorems
here compose them into `RandomizedNonceKey`'s seal and open, through the model
of its body in `Rind.Armv7.AeadDispatch`, for inputs that
`Rind.Armv7.ChaCha20Poly1305Api`'s `JointInputs` places in one 32-bit address
space. They rest on the same axioms as ChaCha20-Poly1305's.
-/

namespace rind.armv7.chacha

/-! ## HChaCha20 over HACL*'s rounds, `low::generic::chacha20` -/

/-- HChaCha20's output words: 0 to 3, then 12 to 15. -/
def hwords (st : Std.Array U32 16#usize) : List (BitVec 32) :=
  (st.val.map (·.bv)).take 4 ++ (st.val.map (·.bv)).drop 12

theorem hwords_length (st : Std.Array U32 16#usize) : (hwords st).length = 8 := by
  simp [hwords]

/-- Output word `i` is state word `i` below 4, and `i + 8` from there. -/
theorem hword_spec (st : Std.Array U32 16#usize) (i : Usize) (hi : i.val < 8) :
    (if i < 4#usize then Std.Array.index_usize st i
     else do
       let i1 ← i + 8#usize
       Std.Array.index_usize st i1) ⦃ w => (hwords st)[i.val]? = some w.bv ⦄ := by
  have hl : st.val.length = 16 := by simp
  split
  · step*
    have h4 : i.val < 4 := by scalar_tac
    rw [hwords, List.getElem?_append_left (by simp [hl]; omega)]
    simp [*]
  · step*
    have h4 : 4 ≤ i.val := by scalar_tac
    rw [hwords, List.getElem?_append_right (by simp [hl]; omega)]
    simp only [List.length_take, List.length_map, hl, List.getElem?_drop, List.getElem?_map]
    rw [show 12 + (i.val - min 4 16) = i1.val by scalar_tac]
    simp only [w_post]
    rw [List.getElem?_eq_getElem (by rw [hl]; scalar_tac)]
    rfl

theorem hchacha20_loop_spec (st : Std.Array U32 16#usize)
    (iter : core.ops.range.Range Usize) (out : Std.Array U8 32#usize) (hs : iter.start.val ≤ 8)
    (he : iter.end.val = 8)
    (ho : (out.val.map (·.bv)).take (4 * iter.start.val) =
      ((hwords st).take iter.start.val).flatMap BitVec.toLEBytes) :
    low.generic.chacha20.hchacha20_loop iter st out ⦃ r =>
      r.val.map (·.bv) = (hwords st).flatMap BitVec.toLEBytes ⦄ := by
  unfold low.generic.chacha20.hchacha20_loop
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => x.1.start.val ≤ 8 ∧ x.1.end.val = 8 ∧
      (x.2.val.map (·.bv)).take (4 * x.1.start.val) =
        ((hwords st).take x.1.start.val).flatMap BitVec.toLEBytes)
  · rintro ⟨it, out⟩ ⟨hs, he, ho⟩
    simp only at hs he ho ⊢
    unfold low.generic.chacha20.hchacha20_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      simp only
      step with hword_spec st it.start (by agrind) as ⟨w, hw⟩
      step*
      case h => simp [s_post1, s1_post, i3_post, i2_post, i1_post]; agrind
      refine ⟨by agrind, by agrind, ?_, by agrind⟩
      have ha : a.val.map (·.bv) = w.bv.toLEBytes := by
        rw [a_post, List.map_map]
        exact List.map_id _
      have ha4 : (a.val.map (·.bv)).length = 4 := by simp
      rw [s_post2, s2_post, s1_post, Array.val_to_slice, List.map_setSlice!, hst,
        show 4 * (it.start.val + 1) = i1.val + (a.val.map (·.bv)).length by rw [ha4, i1_post]; ring,
        take_setSlice! _ _ _ (by simp [i1_post]; agrind), i1_post, ho, ha, List.take_add_one,
        List.flatMap_append]
      congr 1
      simp [hw]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      have h8 : it.start.val = 8 := by agrind
      rw [h8, List.take_of_length_le (by simp), List.take_of_length_le (by rw [hwords_length])] at ho
      simpa using ho
  · exact ⟨hs, he, ho⟩

/-- HChaCha20, draft-irtf-cfrg-xchacha-03 section 2.2. -/
theorem hchacha20_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 16#usize) :
    low.generic.chacha20.hchacha20 key nonce ⦃ out =>
      bvs out.val = chacha20.hchacha20 (bvs key.val) (bvs nonce.val) ⦄ := by
  unfold low.generic.chacha20.hchacha20
  step*
  apply WP.spec_mono (hchacha20_loop_spec _ _ _ (by simp) (by simp) (by simp))
  intro out hout
  have hst : (to_slice_mut_back s1).val = s1.val := by
    rw [to_slice_mut_back_post]; simp [Std.Array.from_slice, s1_post]
  rw [bvs, hout, hwords, hst, s1_post1, s_post, st_post]
  rfl

end rind.armv7.chacha

namespace rind.armv7.chacha20poly1305

/-! ## `mid::xchacha20poly1305` -/

/-- The subkey and nonce are draft-irtf-cfrg-xchacha-03's. -/
theorem subkey_spec (k : mid.xchacha20poly1305.XChaCha20Poly1305) (nonce : Std.Array U8 24#usize) :
    mid.xchacha20poly1305.XChaCha20Poly1305.subkey k nonce ⦃ r =>
      (bvs r.1.val, bvs r.2.val) = chacha20poly1305.xKeyNonce (bvs k.key.val) (bvs nonce.val) ⦄ := by
  unfold mid.xchacha20poly1305.XChaCha20Poly1305.subkey
  step*
  simp only [core.array.TryFromSharedArraySlice.try_from]
  rw [dite_eq_left (by scalar_tac)]
  simp only [bind_ok, core.result.Result.unwrap]
  step with chacha.hchacha20_spec as ⟨a1, a1_post⟩
  have hs : s.val = nonce.val := by rw [s_post]; simp [Std.Array.to_slice]
  have ht : tail.val.length = 8 := by
    have : tail.length = 8 := by rw [head_post1]; simp [s_post]
    exact this
  refine Prod.ext ?_ ?_
  · rw [chacha20poly1305.xKeyNonce]
    dsimp only
    rw [a1_post, Std.Array.from_val, head_post2, hs]
    simp [bvs, List.map_take]
  · rw [chacha20poly1305.xKeyNonce]
    dsimp only
    rw [s1_post2, s2_post, head_post3, hs]
    rw [head_post3, hs] at ht
    simp [bvs, Std.Array.repeat, List.setSlice!, ht, List.map_drop]

/-- `XChaCha20Poly1305::encrypt`: the ciphertext in place and the tag are
draft-irtf-cfrg-xchacha-03's. -/
theorem xencrypt_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (k : mid.xchacha20poly1305.XChaCha20Poly1305) (nonce : Std.Array U8 24#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o)
    (hfit : MacFits aad inout) :
    k.encrypt nonce aad inout tag ⦃ r =>
      r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
        (bvs r.2.1.val, bvs r.2.2.val) =
          chacha20poly1305.xseal (bvs k.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.xchacha20poly1305.XChaCha20Poly1305.encrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_counter_spec aad inout hfit)
  rintro r rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (subkey_spec k nonce)
  rintro ⟨sk, sn⟩ hsk
  apply WP.spec_bind (seal_spec sk sn aad inout ho hfit)
  rintro ⟨tag', ct⟩ ⟨hl, hv⟩
  simp only [low.ct.public_slice, Array.to_slice_mut, uncurry_apply_pair, Array.from_slice_self, lift, bind_ok]
  refine (WP.spec_ok _).2 ⟨rfl, hl, ?_⟩
  rw [chacha20poly1305.xseal, ← hsk]
  exact hv

/-- `XChaCha20Poly1305::decrypt`: the call succeeds exactly when
draft-irtf-cfrg-xchacha-03's tag is `tag`, leaving the plaintext in place, and
otherwise fails, leaving zeros. -/
theorem xdecrypt_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (k : mid.xchacha20poly1305.XChaCha20Poly1305)
    (nonce : Std.Array U8 24#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o)
    (hfit : MacFits aad inout) :
    k.decrypt nonce aad inout tag ⦃ r =>
      let out := chacha20poly1305.xopen (bvs k.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
      else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.xchacha20poly1305.XChaCha20Poly1305.decrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_counter_spec aad inout hfit)
  rintro r rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (subkey_spec k nonce)
  rintro ⟨sk, sn⟩ hsk
  rw [chacha20poly1305.xopen, ← hsk]
  apply WP.spec_bind (open_spec hheld sk sn aad inout tag ho hfit)
  rintro ⟨valid, pt⟩ ⟨hlen, hv, hpt⟩
  simp only [low.ct.into_public, bind_ok]
  subst hv
  by_cases ht : (chacha20poly1305.open (bvs sk.val) (bvs sn.val) (bvs aad.val) (bvs inout.val)
      (bvs tag.val)).2 = true
  · simp only [ht, ite_true, low.ct.public_slice, bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, hpt⟩
  · rw [Bool.not_eq_true] at ht
    simp only [ht, Bool.false_eq_true, ite_false]
    have hc : core.clone.CloneU8.clone 0#u8 ⦃ fun v' => v' = 0#u8 ⦄ := (WP.spec_ok _).2 rfl
    apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8 pt 0#u8 hc)
    rintro s ⟨-, hs⟩
    refine (WP.spec_ok _).2 ⟨rfl, ?_⟩
    rw [hs, ← hlen]

/-! ## `RandomizedNonceKey`, XChaCha20-Poly1305 under a random nonce -/

/-- `RandomizedNonceKey::new` holds the key's bytes. -/
theorem randomized_nonce_key_new (key : Std.Array U8 32#usize) :
    aead.RandomizedNonceKey.new key ⦃ k => k.key.key = key ⦄ := by
  unfold aead.RandomizedNonceKey.new mid.xchacha20poly1305.XChaCha20Poly1305.new
  simp [low.ct.secret_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self, lift, WP.spec_ok]

/-- Sealing through any buffer `InOut`, when the system's random source fills
the nonce with `nonce`: the call fails if the source does, leaving the buffer,
and otherwise returns `nonce` with what the buffer's `extend` makes of the
buffer holding its `as_mut` view's ciphertext, handed the tag, both
draft-irtf-cfrg-xchacha-03's. -/
theorem randomized_nonce_key_seal_append_tag (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o)
    (k : aead.RandomizedNonceKey) (aad : Slice U8)
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back))
    (live : JointInputs aad view)
    (rr : core.result.Result Unit getrandom.error.Error) (nonce : Slice U8) (hn : nonce.length = 24)
    (hfill : getrandom.fill (Std.Array.repeat 24#usize 0#u8).to_slice = ok (rr, nonce))
    (Q : (core.result.Result aead.RandomNonce error.Error) × InOut → Prop)
    (hrng : rr ≠ .Ok () → Q (.Err .RngFailed, in_out))
    (hext : ∀ (n : aead.RandomNonce) (ct : Slice U8) (tag : Std.Array U8 16#usize), rr = .Ok () →
      n.bytes.val = nonce.val → ct.length = view.length →
      (bvs ct.val, bvs tag.val) =
        chacha20poly1305.xseal (bvs k.key.key.val) (bvs nonce.val) (bvs aad.val) (bvs view.val) →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back ct)
        tag.to_slice ⦃ out => Q (.Ok n, out) ⦄) :
    k.seal_in_place_append_tag AsMutInst ExtendInst aad in_out ⦃ Q ⦄ := by
  unfold aead.RandomizedNonceKey.seal_in_place_append_tag mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  generalize Std.Array.repeat 24#usize 0#u8 = A at hfill ⊢
  generalize Std.Array.repeat 16#usize 0#u8 = T
  have hfrom : (A.from_slice nonce).val = nonce.val := by
    simp [Std.Array.from_slice, hn]
  step with Std.Array.to_slice_mut_spec as ⟨s, back', hs, hb⟩
  have hs' : s = A.to_slice := by
    apply Slice.ext; rw [hs]; simp [Std.Array.to_slice]
  subst hs' hb
  rcases rr with ⟨⟨⟩⟩ | e
  · rw [hfill]
    simp only [core.result.Result.map_err, hview, bind_ok]
    step*
    apply WP.spec_bind (xencrypt_spec he k.key _ aad view T ho (macData_fits aad view live))
    rintro ⟨r, ct, tag⟩ ⟨rfl, hlen, henc⟩
    rw [hfrom] at henc
    exact WP.spec_bind (hext ⟨A.from_slice nonce⟩ ct tag rfl hfrom hlen henc) fun out h => (WP.spec_ok _).2 h
  · rw [hfill]
    simp only [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    step*

/-- Opening the ciphertext followed by its tag under the nonce sealing
returned: shorter than a tag is refused, and otherwise the call succeeds
exactly when draft-irtf-cfrg-xchacha-03's tag over the bytes before the tag is
the last 16, leaving the plaintext in place, and fails, leaving zeros. -/
theorem randomized_nonce_key_open (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) {o : Option low.arm.cpu.HaveNeon}
    (ho : low.arm.cpu.HaveNeon.check = ok o) (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad in_out : Slice U8) (live : JointInputs aad in_out) :
    k.open_in_place nonce aad in_out ⦃ r =>
      if in_out.length < 16 then r.1 = .Err .DecryptFailed else
        let out := chacha20poly1305.xopen (bvs k.key.key.val) (bvs nonce.bytes.val) (bvs aad.val)
          (bvs (in_out.val.take (in_out.length - 16))) (bvs (in_out.val.drop (in_out.length - 16)))
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate (in_out.length - 16) 0#u8 ⦄ := by
  unfold aead.RandomizedNonceKey.open_in_place
  by_cases hs : in_out.length < 16
  · rw [ite_eq_left hs]
    exact (WP.spec_ok _).2 (by rw [ite_eq_left hs])
  · rw [ite_eq_right hs]
    have hd : (in_out.val.drop (in_out.length - 16)).length = 16 := by simp [Slice.length] at *; omega
    rw [dite_eq_left hd]
    have hl : ∀ h, (Slice.from (List.take (in_out.length - 16) in_out.val) h).length = in_out.length - 16 := by
      intro h; rw [Slice.length, Slice.from_val, List.length_take]; simp only [Slice.length] at *; omega
    apply WP.spec_bind (xdecrypt_spec he hheld k.key nonce.bytes aad _ _ ho
      (macData_fits aad _ (live.prefix _ (by rw [hl]; omega))))
    rintro ⟨r, body⟩ hr
    simp only [Slice.from_val, Std.Array.from_val] at hr
    split at hr
    · obtain ⟨rfl, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      rw [ite_eq_right hs, ite_eq_left (by assumption)]
      simp_all
    · obtain ⟨rfl, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      rw [ite_eq_right hs, ite_eq_right (by assumption)]
      simp_all

end rind.armv7.chacha20poly1305
