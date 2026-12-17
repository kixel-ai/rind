module
public import Rind.X86_64.ChaCha20Poly1305Core
public import Rind.X86_64.AeadVec
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20-Poly1305 and XChaCha20-Poly1305, from the AEAD API to the dispatch

The `chacha20_poly1305_*` theorems state what the AEAD API's
`CHACHA20_POLY1305` keys return, and the `randomized_nonce_key_*` ones what
`RandomizedNonceKey`'s XChaCha20-Poly1305 does, against RFC 8439 and
draft-irtf-cfrg-xchacha-03 as `Rind.Spec` transliterates them, through the
dispatch `Rind.X86_64.AeadDispatch` models. HChaCha20 runs HACL*'s rounds,
proved in `ChaCha20Poly1305Core`.

Below rind's Rust, each theorem takes `Seals` or `Opens` for the supplied AAD and
message length: that the target's `seal` or `open` dispatch,
`low::<target>::chacha20poly1305`'s `seal` or `open`, computes RFC 8439's AEAD
for a message that long, whether that dispatch runs one pass or separate
ChaCha20 and Poly1305 passes. Each target's `ChaCha20Poly1305` proves them
where a proof covers the one pass. A target whose dispatch also runs the
separate passes proves those in `ChaCha20Poly1305Separate`. `admin/prove`
writes the aarch64 copy of this file from the x86_64 one, as it does the
other proofs both targets share.
-/

namespace rind.x86_64
open rind.x86_64.symmetric rind.x86_64.chacha20

/-! ## The AEAD API, through the modelled dispatch -/

/-- An AEAD key holding ChaCha20-Poly1305 for the key bytes `key`. -/
def ChaChaKeyHolds (key : List (BitVec 8)) (k : aead.Key) : Prop :=
  ∃ c : mid.chacha20poly1305.ChaCha20Poly1305, k = .ChaCha20Poly1305 c ∧ bvs c.key.val = key

/-- A ChaCha20-Poly1305 key is refused unless it is 32 bytes, and otherwise
holds them. -/
theorem chacha20_poly1305_new (key : Slice U8) :
    aead.Key.new aead.CHACHA20_POLY1305 key ⦃ r =>
      if key.length = 32 then ∃ k, r = .Ok k ∧ ChaChaKeyHolds (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
  have hlen : aead.CHACHA20_POLY1305.key_len.val = 32 := rfl
  unfold aead.Key.new
  by_cases hk : key.length = 32
  · have hne : ¬ key.len ≠ aead.CHACHA20_POLY1305.key_len := by
      intro hne; apply hne; scalar_tac
    rw [ite_eq_right hne]
    simp only [aead.CHACHA20_POLY1305, aead.Expanded.expand,
      mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.new,
      mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.inner,
      mid.chacha20poly1305.ChaCha20Poly1305.new, low.ct.secret_slice]
    step as ⟨x, hx⟩
    rcases x with a | e
    · obtain ⟨ha, -⟩ := hx
      simp only [core.result.Result.unwrap, Array.to_slice_mut,
        uncurry_apply_pair, Array.from_slice_self, bind_ok, lift]
      refine (WP.spec_ok _).2 ?_
      rw [ite_eq_left hk]
      exact ⟨_, rfl, _, rfl, by rw [ha]⟩
    · exact absurd hk hx
  · have hne : key.len ≠ aead.CHACHA20_POLY1305.key_len := by
      intro he; apply hk; rw [← hlen, ← he]; simp
    rw [ite_eq_left hne]
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_right hk]

/-- Sealing: a message past 2^38 - 64 bytes is refused, left as it is, and
otherwise the ciphertext in place and the tag are RFC 8439's. -/
theorem chacha20_poly1305_seal (key : List (BitVec 8)) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad in_out : Slice U8) (h : Seals aad in_out.length) :
    k.seal_in_place_separate_tag nonce (aead.one aad) in_out ⦃ r =>
      if in_out.length ≤ 2 ^ 38 - 64 then
        ∃ tag, r.1 = .Ok tag ∧ r.2.length = in_out.length ∧
          (bvs r.2.val, bvs tag.bytes.val) =
            chacha20poly1305.seal key (bvs nonce.bytes.val) (bvs aad.val) (bvs in_out.val)
      else r.1 = .Err .WrongLength ∧ r.2 = in_out ⦄ := by
  obtain ⟨c, rfl, rfl⟩ := hk
  unfold aead.Key.seal_in_place_separate_tag aead.Expanded.seal
  simp only [aead.single_one, mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.seal]
  apply WP.spec_bind (chacha20_poly1305_encrypt_spec c nonce.bytes aad in_out _ h)
  rintro ⟨r, out, tag⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, hlen, hout⟩ := hr
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_left (by assumption)]
    exact ⟨⟨tag⟩, rfl, hlen, hout⟩
  · obtain ⟨rfl, rfl⟩ := hr
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_right (by assumption)]
    exact ⟨rfl, rfl⟩

/-- Sealing through any buffer `InOut`: for the view its `as_mut` gives, the
call returns what its `extend` makes of the buffer holding the view's
ciphertext, handed the tag, both RFC 8439's, or refuses a view past
2^38 - 64 bytes, leaving it as it is. -/
theorem chacha20_poly1305_seal_append_tag (key : List (BitVec 8)) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8)
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back)) (h : Seals aad view.length)
    (Q : (core.result.Result Unit error.Error) × InOut → Prop)
    (hlong : 2 ^ 38 - 64 < view.length → Q (.Err .WrongLength, back view))
    (hext : ∀ (ct : Slice U8) (tag : Std.Array U8 16#usize), view.length ≤ 2 ^ 38 - 64 →
      ct.length = view.length →
      (bvs ct.val, bvs tag.val) = chacha20poly1305.seal key (bvs nonce.bytes.val) (bvs aad.val) (bvs view.val) →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back ct)
        tag.to_slice ⦃ out => Q (.Ok (), out) ⦄) :
    k.seal_in_place_append_tag AsMutInst ExtendInst nonce (aead.one aad) in_out ⦃ Q ⦄ := by
  unfold aead.Key.seal_in_place_append_tag
  simp only [hview, bind_ok]
  apply WP.spec_bind (chacha20_poly1305_seal key k hk nonce aad view h)
  rintro ⟨r, ct⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨tag, rfl, hlen, henc⟩ := hr
    exact WP.spec_bind (hext ct tag.bytes (by assumption) hlen henc) fun out h => (WP.spec_ok _).2 h
  · obtain ⟨rfl, rfl⟩ := hr
    exact (WP.spec_ok _).2 (hlong (by omega))

/-- `Vec<u8>`'s `extend` appends the tag to the ciphertext. -/
theorem vec_extend_tag (ct : Slice U8) (tag : Std.Array U8 16#usize) (n : Nat)
    (hct : ct.length = n) (hroom : n + 16 ≤ Usize.max) :
    VecExtend.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) ⟨ct⟩ tag.to_slice ⦃ out =>
      out.length = n + 16 ∧ out.val.take n = ct.val ∧ out.val.drop n = tag.val ⦄ := by
  have hct : ct.val.length = n := hct
  have htag : tag.to_slice.val = tag.val := by simp [Std.Array.to_slice]
  have htl : tag.val.length = 16 := by simp
  rw [vec_extend]
  unfold alloc.vec.Vec.extend_from_slice
  have hfit : (⟨ct⟩ : alloc.vec.Vec U8).length + tag.to_slice.length ≤ Usize.max := by
    change ct.val.length + tag.to_slice.val.length ≤ Usize.max
    rw [htag, htl, hct]; exact hroom
  rw [dite_eq_left hfit]
  apply WP.spec_bind (List.clone_spec fun _ _ => rfl)
  rintro s' ⟨hs', -⟩
  have hv : ∀ h, (alloc.vec.Vec.from ((⟨ct⟩ : alloc.vec.Vec U8).val ++ s'.val) h).val = ct.val ++ tag.val := by
    intro h; rw [alloc.vec.Vec.from_val, hs', htag]; rfl
  refine (WP.spec_ok _).2 ⟨?_, ?_, ?_⟩
  · rw [alloc.vec.Vec.length, hv, List.length_append, hct, htl]
  · rw [hv, List.take_left' hct]
  · rw [hv, List.drop_left' hct]

/-- Sealing a `Vec<u8>` with room for the tag: the vector becomes the
ciphertext followed by the tag, RFC 8439's, or a vector past 2^38 - 64 bytes
is refused, left as it is. -/
theorem chacha20_poly1305_seal_append_tag_vec (key : List (BitVec 8))
    (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8)
    (in_out : alloc.vec.Vec U8) (h : Seals aad in_out.length) (hroom : in_out.length + 16 ≤ Usize.max) :
    k.seal_in_place_append_tag VecAsMut VecExtend nonce (aead.one aad) in_out ⦃ r =>
      if in_out.length ≤ 2 ^ 38 - 64 then
        r.1 = .Ok () ∧ r.2.length = in_out.length + 16 ∧
          (bvs (r.2.val.take in_out.length), bvs (r.2.val.drop in_out.length)) =
            chacha20poly1305.seal key (bvs nonce.bytes.val) (bvs aad.val) (bvs in_out.val)
      else r.1 = .Err .WrongLength ∧ r.2 = in_out ⦄ := by
  have hl : in_out.slice.length = in_out.length := rfl
  apply chacha20_poly1305_seal_append_tag key k hk nonce aad VecAsMut VecExtend in_out in_out.slice
    (fun s => ⟨s⟩) (vec_as_mut in_out) (by rw [hl]; exact h)
  · intro hlong
    rw [hl] at hlong
    dsimp only
    rw [ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  · intro ct tag hshort hlen henc
    rw [hl] at hshort hlen
    apply WP.spec_mono (vec_extend_tag ct tag in_out.length hlen hroom)
    rintro out ⟨hol, hot, hod⟩
    dsimp only
    rw [ite_eq_left hshort]
    exact ⟨rfl, hol, by rw [hot, hod]; exact henc⟩

/-- Opening against a separate tag: a message past 2^38 - 64 bytes is
refused, left as it is; otherwise the call succeeds exactly when RFC 8439's
tag is `tag`, leaving the plaintext in place, and fails, leaving zeros. -/
theorem chacha20_poly1305_open_separate_tag (key : List (BitVec 8))
    (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag)
    (in_out : Slice U8) (h : Opens aad in_out.length) :
    k.open_in_place_separate_tag nonce.bytes (aead.one aad) tag in_out ⦃ r =>
      if in_out.length ≤ 2 ^ 38 - 64 then
        let out := chacha20poly1305.open key (bvs nonce.bytes.val) (bvs aad.val) (bvs in_out.val)
          (bvs tag.bytes.val)
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate in_out.length 0#u8
      else r.1 = .Err .WrongLength ∧ r.2 = in_out ⦄ := by
  obtain ⟨c, rfl, rfl⟩ := hk
  unfold aead.Key.open_in_place_separate_tag aead.Expanded.open
  simp only [aead.single_one, mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.open]
  apply WP.spec_bind (chacha20_poly1305_decrypt_spec c nonce.bytes aad in_out tag.bytes h)
  rintro ⟨r, out⟩ hr
  dsimp only at hr
  split at hr
  · split at hr
    · obtain ⟨rfl, -, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      simp_all
    · obtain ⟨rfl, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      simp_all
  · obtain ⟨rfl, rfl⟩ := hr
    refine (WP.spec_ok _).2 ?_
    simp_all

/-- Opening the ciphertext followed by its tag: shorter than a tag is
refused, and otherwise the call opens the bytes before the tag against it, as
`chacha20_poly1305_open_separate_tag` states. -/
theorem chacha20_poly1305_open (key : List (BitVec 8)) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad in_out : Slice U8)
    (h : Opens aad (in_out.length - 16)) :
    k.open_in_place nonce.bytes (aead.one aad) in_out ⦃ r =>
      if in_out.length < 16 then r.1 = .Err .DecryptFailed else
      if in_out.length - 16 ≤ 2 ^ 38 - 64 then
        let out := chacha20poly1305.open key (bvs nonce.bytes.val) (bvs aad.val)
          (bvs (in_out.val.take (in_out.length - 16))) (bvs (in_out.val.drop (in_out.length - 16)))
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate (in_out.length - 16) 0#u8
      else r.1 = .Err .WrongLength ∧ r.2.val = in_out.val.take (in_out.length - 16) ⦄ := by
  unfold aead.Key.open_in_place
  by_cases hs : in_out.length < 16
  · rw [ite_eq_left hs]
    exact (WP.spec_ok _).2 (by rw [ite_eq_left hs])
  · rw [ite_eq_right hs]
    have hd : (in_out.val.drop (in_out.length - 16)).length = 16 := by simp [Slice.length] at *; omega
    rw [dite_eq_left hd]
    have hl : ∀ h, (Slice.from (List.take (in_out.length - 16) in_out.val) h).length = in_out.length - 16 := by
      intro h; rw [Slice.length, Slice.from_val, List.length_take]; simp only [Slice.length] at *; omega
    apply WP.spec_mono (chacha20_poly1305_open_separate_tag key k hk nonce aad _ _ (by rw [hl]; exact h))
    intro r hr
    rw [ite_eq_right hs]
    simp only [Slice.from_val, Std.Array.from_val] at hr
    rw [hl] at hr
    split at hr
    · rw [ite_eq_left (by assumption)]; exact hr
    · rw [ite_eq_right (by assumption)]
      obtain ⟨h1, h2⟩ := hr
      exact ⟨h1, by rw [h2, Slice.from_val]⟩

/-! ## `RandomizedNonceKey`, XChaCha20-Poly1305 under a random nonce -/

/-- `RandomizedNonceKey::new` holds the key's bytes. -/
theorem randomized_nonce_key_new (key : Std.Array U8 32#usize) :
    aead.RandomizedNonceKey.new key ⦃ k => k.key.key = key ⦄ := by
  unfold aead.RandomizedNonceKey.new mid.xchacha20poly1305.XChaCha20Poly1305.new
  simp [low.ct.secret_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self, lift, WP.spec_ok]

/-- Sealing with a separate tag, when the system's random source fills the
nonce with `nonce`: what `Q` must hold of for the call's every outcome. -/
private theorem randomized_nonce_key_seal_separate_tag (k : aead.RandomizedNonceKey)
    (aad in_out : Slice U8) (h : Seals aad in_out.length)
    (rr : core.result.Result Unit getrandom.error.Error) (nonce : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 24#usize 0#u8).to_slice = ok (rr, nonce))
    (Q : (core.result.Result (aead.RandomNonce × aead.Tag) error.Error) × Slice U8 → Prop)
    (hrng : rr ≠ .Ok () → Q (.Err .RngFailed, in_out))
    (hlong : rr = .Ok () → 2 ^ 38 - 64 < in_out.length → Q (.Err .WrongLength, in_out))
    (hok : ∀ (n : aead.RandomNonce) (ct : Slice U8) (tag : aead.Tag), rr = .Ok () →
      in_out.length ≤ 2 ^ 38 - 64 → n.bytes.val = nonce.val → ct.length = in_out.length →
      (bvs ct.val, bvs tag.bytes.val) =
        chacha20poly1305.xseal (bvs k.key.key.val) (bvs nonce.val) (bvs aad.val) (bvs in_out.val) →
      Q (.Ok (n, tag), ct)) :
    k.seal_in_place_separate_tag (aead.one aad) in_out ⦃ Q ⦄ := by
  have hn : nonce.length = 24 := getrandom.fill_length hfill
  unfold aead.RandomizedNonceKey.seal_in_place_separate_tag mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  generalize Std.Array.repeat 24#usize 0#u8 = A at hfill ⊢
  generalize Std.Array.repeat 16#usize 0#u8 = T
  have hfrom : (A.from_slice nonce).val = nonce.val := by
    simp [Std.Array.from_slice, hn]
  step with Std.Array.to_slice_mut_spec as ⟨s, back, hs, hb⟩
  have hs' : s = A.to_slice := by
    apply Slice.ext; rw [hs]; simp [Std.Array.to_slice]
  subst hs' hb
  rcases rr with ⟨⟨⟩⟩ | e
  · rw [hfill]
    simp only [core.result.Result.map_err, aead.single_one, bind_ok]
    step*
    apply WP.spec_bind (xchacha20_poly1305_encrypt_spec k.key _ aad in_out _ h)
    rintro ⟨r, ct, tag⟩ hr
    dsimp only at hr
    rw [hfrom] at hr
    split at hr
    · obtain ⟨rfl, hlen, henc⟩ := hr
      exact (WP.spec_ok _).2 (hok ⟨A.from_slice nonce⟩ ct ⟨tag⟩ rfl (by assumption) hfrom hlen henc)
    · obtain ⟨rfl, rfl⟩ := hr
      exact (WP.spec_ok _).2 (hlong rfl (by omega))
  · rw [hfill]
    simp only [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    step*

/-- Sealing through any buffer `InOut`, as `chacha20_poly1305_seal_append_tag`,
when the system's random source fills the nonce with `nonce`. -/
private theorem randomized_nonce_key_seal_append_tag (k : aead.RandomizedNonceKey) (aad : Slice U8)
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back)) (h : Seals aad view.length)
    (rr : core.result.Result Unit getrandom.error.Error) (nonce : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 24#usize 0#u8).to_slice = ok (rr, nonce))
    (Q : (core.result.Result aead.RandomNonce error.Error) × InOut → Prop)
    (hrng : rr ≠ .Ok () → Q (.Err .RngFailed, in_out))
    (hlong : rr = .Ok () → 2 ^ 38 - 64 < view.length → Q (.Err .WrongLength, back view))
    (hext : ∀ (n : aead.RandomNonce) (ct : Slice U8) (tag : Std.Array U8 16#usize), rr = .Ok () →
      view.length ≤ 2 ^ 38 - 64 → n.bytes.val = nonce.val → ct.length = view.length →
      (bvs ct.val, bvs tag.val) =
        chacha20poly1305.xseal (bvs k.key.key.val) (bvs nonce.val) (bvs aad.val) (bvs view.val) →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back ct)
        tag.to_slice ⦃ out => Q (.Ok n, out) ⦄) :
    k.seal_in_place_append_tag AsMutInst ExtendInst (aead.one aad) in_out ⦃ Q ⦄ := by
  have hn : nonce.length = 24 := getrandom.fill_length hfill
  unfold aead.RandomizedNonceKey.seal_in_place_append_tag mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  generalize Std.Array.repeat 24#usize 0#u8 = A at hfill ⊢
  generalize Std.Array.repeat 16#usize 0#u8 = T
  have hfrom : (A.from_slice nonce).val = nonce.val := by
    simp [Std.Array.from_slice, hn]
  step with Std.Array.to_slice_mut_spec as ⟨s, tback, hs, hb⟩
  have hs' : s = A.to_slice := by
    apply Slice.ext; rw [hs]; simp [Std.Array.to_slice]
  subst hs' hb
  rcases rr with ⟨⟨⟩⟩ | e
  · rw [hfill]
    simp only [core.result.Result.map_err, hview, aead.single_one, bind_ok]
    step*
    apply WP.spec_bind (xchacha20_poly1305_encrypt_spec k.key _ aad view _ h)
    rintro ⟨r, ct, tag⟩ hr
    dsimp only at hr
    rw [hfrom] at hr
    split at hr
    · obtain ⟨rfl, hlen, henc⟩ := hr
      exact WP.spec_bind (hext ⟨A.from_slice nonce⟩ ct tag rfl (by assumption) hfrom hlen henc)
        fun out h => (WP.spec_ok _).2 h
    · obtain ⟨rfl, rfl⟩ := hr
      exact (WP.spec_ok _).2 (hlong rfl (by omega))
  · rw [hfill]
    simp only [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    step*

/-- Sealing a `Vec<u8>` with room for the tag, when the system's random
source fills the nonce with `nonce`: the call fails if the source does,
leaving the vector, and otherwise returns `nonce` and makes the vector the
ciphertext followed by the tag, draft-irtf-cfrg-xchacha-03's, or refuses a
vector past 2^38 - 64 bytes, leaving it as it is. -/
theorem randomized_nonce_key_seal_append_tag_vec (k : aead.RandomizedNonceKey)
    (aad : Slice U8) (in_out : alloc.vec.Vec U8) (h : Seals aad in_out.length)
    (hroom : in_out.length + 16 ≤ Usize.max)
    (rr : core.result.Result Unit getrandom.error.Error) (nonce : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 24#usize 0#u8).to_slice = ok (rr, nonce)) :
    k.seal_in_place_append_tag VecAsMut VecExtend (aead.one aad) in_out ⦃ r =>
      (rr = .Ok () →
        if in_out.length ≤ 2 ^ 38 - 64 then
          ∃ n : aead.RandomNonce, r.1 = .Ok n ∧ n.bytes.val = nonce.val ∧ r.2.length = in_out.length + 16 ∧
            (bvs (r.2.val.take in_out.length), bvs (r.2.val.drop in_out.length)) =
              chacha20poly1305.xseal (bvs k.key.key.val) (bvs nonce.val) (bvs aad.val) (bvs in_out.val)
        else r.1 = .Err .WrongLength ∧ r.2 = in_out) ∧
      (rr ≠ .Ok () → r.1 = .Err .RngFailed ∧ r.2 = in_out) ⦄ := by
  have hl : in_out.slice.length = in_out.length := rfl
  apply randomized_nonce_key_seal_append_tag k aad VecAsMut VecExtend in_out in_out.slice
    (fun s => ⟨s⟩) (vec_as_mut in_out) (by rw [hl]; exact h) rr nonce hfill
  · intro hr
    exact ⟨fun hok => absurd hok hr, fun _ => ⟨rfl, rfl⟩⟩
  · intro hr hlong
    rw [hl] at hlong
    refine ⟨fun _ => ?_, fun hne => absurd hr hne⟩
    dsimp only
    rw [ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  · intro n ct tag hr hshort hnv hlen henc
    rw [hl] at hshort hlen
    apply WP.spec_mono (vec_extend_tag ct tag in_out.length hlen hroom)
    rintro out ⟨hol, hot, hod⟩
    refine ⟨fun _ => ?_, fun hne => absurd hr hne⟩
    dsimp only
    rw [ite_eq_left hshort]
    exact ⟨n, rfl, hnv, hol, by rw [hot, hod]; exact henc⟩

/-- Opening against a separate tag under the nonce sealing returned: as
`chacha20_poly1305_open_separate_tag`, with draft-irtf-cfrg-xchacha-03's
tag. -/
private theorem randomized_nonce_key_open_separate_tag (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad : Slice U8) (tag : aead.Tag) (in_out : Slice U8) (h : Opens aad in_out.length) :
    k.open_in_place_separate_tag nonce.bytes (aead.one aad) tag in_out ⦃ r =>
      if in_out.length ≤ 2 ^ 38 - 64 then
        let out := chacha20poly1305.xopen (bvs k.key.key.val) (bvs nonce.bytes.val) (bvs aad.val) (bvs in_out.val)
          (bvs tag.bytes.val)
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate in_out.length 0#u8
      else r.1 = .Err .WrongLength ∧ r.2 = in_out ⦄ := by
  unfold aead.RandomizedNonceKey.open_in_place_separate_tag
  simp only [aead.single_one]
  apply WP.spec_bind (xchacha20_poly1305_decrypt_spec k.key nonce.bytes aad in_out tag.bytes h)
  rintro ⟨r, out⟩ hr
  dsimp only at hr
  split at hr
  · split at hr
    · obtain ⟨rfl, -, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      simp_all
    · obtain ⟨rfl, hout⟩ := hr
      refine (WP.spec_ok _).2 ?_
      simp_all
  · obtain ⟨rfl, rfl⟩ := hr
    refine (WP.spec_ok _).2 ?_
    simp_all

/-- Opening the ciphertext followed by its tag under the nonce sealing
returned: shorter than a tag is refused, and otherwise the call succeeds
exactly when draft-irtf-cfrg-xchacha-03's tag over the bytes before the tag is
the last 16, leaving the plaintext in place, and fails, leaving zeros, or
refuses more than 2^38 - 64 bytes before the tag, leaving them. -/
theorem randomized_nonce_key_open (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad in_out : Slice U8) (h : Opens aad (in_out.length - 16)) :
    k.open_in_place nonce.bytes (aead.one aad) in_out ⦃ r =>
      if in_out.length < 16 then r.1 = .Err .DecryptFailed else
      if in_out.length - 16 ≤ 2 ^ 38 - 64 then
        let out := chacha20poly1305.xopen (bvs k.key.key.val) (bvs nonce.bytes.val) (bvs aad.val)
          (bvs (in_out.val.take (in_out.length - 16))) (bvs (in_out.val.drop (in_out.length - 16)))
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate (in_out.length - 16) 0#u8
      else r.1 = .Err .WrongLength ∧ r.2.val = in_out.val.take (in_out.length - 16) ⦄ := by
  unfold aead.RandomizedNonceKey.open_in_place
  by_cases hs : in_out.length < 16
  · rw [ite_eq_left hs]
    exact (WP.spec_ok _).2 (by rw [ite_eq_left hs])
  · rw [ite_eq_right hs]
    have hd : (in_out.val.drop (in_out.length - 16)).length = 16 := by simp [Slice.length] at *; omega
    rw [dite_eq_left hd]
    have hl : ∀ h, (Slice.from (List.take (in_out.length - 16) in_out.val) h).length = in_out.length - 16 := by
      intro h; rw [Slice.length, Slice.from_val, List.length_take]; simp only [Slice.length] at *; omega
    apply WP.spec_mono (randomized_nonce_key_open_separate_tag k nonce aad _ _ (by rw [hl]; exact h))
    intro r hr
    rw [ite_eq_right hs]
    simp only [Slice.from_val, Std.Array.from_val] at hr
    rw [hl] at hr
    split at hr
    · rw [ite_eq_left (by assumption)]; exact hr
    · rw [ite_eq_right (by assumption)]
      obtain ⟨h1, h2⟩ := hr
      exact ⟨h1, by rw [h2, Slice.from_val]⟩

end rind.x86_64
