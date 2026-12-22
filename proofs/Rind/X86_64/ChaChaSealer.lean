module
public import Rind.X86_64.ChaCha20Poly1305Api
-- BEGIN x86_64
public import Rind.X86_64.ChaCha20Cipher
-- END x86_64
-- aarch64: public import Rind.Aarch64.VgChaCha20
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.cursor rind.chacha_sealer

namespace rind.x86_64
open rind.x86_64.chacha20 rind.x86_64.symmetric
open poly_simd (Unbounded)
open aead.ChaChaState (feed cipher joinedLen)

private theorem sealer_cipher_spec (streams : StreamRuns) (h : RunsCipher) (g : mid.chacha20poly1305.ChaCha20Poly1305)
    (n : aead.Nonce) :
    Correct (spec.bvs g.key.val) (spec.bvs n.bytes.val) (cipher g n) := by
  intro c x hu hc
  have u : (raw x).length ≤ Usize.max := by simpa
  unfold cipher
  rw [dite_eq_left u]
  apply WP.spec_bind (chacha20_apply_keystream_of_runs streams h _ _ _ _)
  rintro ⟨res,out⟩ hout
  have b : (⟨c⟩ : U32).val = c.toNat := rfl
  simp only [b,Slice.length,Slice.from_val,length_raw,hc,↓reduceIte] at hout
  obtain ⟨rfl,he⟩ := hout
  change spec.bvs out.val = chacha20.encrypt (spec.bvs g.key.val) c (spec.bvs n.bytes.val)
    (spec.bvs (raw x)) at he
  rw [bvs_raw] at he
  exact (WP.spec_ok _).2 he

private theorem feed_spec (polys : poly_simd.RunsPoly) {k m p} (hp : Unbounded.Tracks k m p) (x : Bytes) (hu : x.length ≤ Usize.max) :
    feed p x ⦃ q => Unbounded.Tracks k (m ++ x) q ⦄ := by
  unfold feed
  rw [dite_eq_left (show (raw x).length ≤ Usize.max by simpa)]
  apply WP.spec_mono (Unbounded.update_spec polys hp _)
  intro q hq
  simpa only [Slice.from_val,bvs_raw] using hq

private theorem pad_bound (n : Nat) : (padding n).length ≤ Usize.max := by
  have : 16 ≤ Usize.max := by scalar_tac
  simp only [padding,List.length_replicate]
  omega

/-- Rejected updates preserve both arguments, and only accepted pieces
contribute to the one-shot ciphertext and tag. -/
def ChaChaSeals (k n aad : Bytes) (s : aead.Sealer) (plain ct : Bytes) : List (Slice U8) → Prop
  | [] => s.finish ⦃ tag => (ct,spec.bvs tag.bytes.val) = chacha20poly1305.seal k n aad plain ⦄
  | input::rest => s.update input ⦃ r =>
      if limit < plain.length + input.length then
        r = (.Err .WrongLength,s,input) ∧ ChaChaSeals k n aad s plain ct rest
      else r.1 = .Ok () ∧ r.2.2.length = input.length ∧
        ChaChaSeals k n aad r.2.1 (plain ++ spec.bvs input.val) (ct ++ spec.bvs r.2.2.val) rest ⦄

private theorem updates (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher) (g : mid.chacha20poly1305.ChaCha20Poly1305)
    (n : aead.Nonce) (aad : Bytes) (pieces : List (Slice U8)) (p c : Bytes)
    (cur : Cursor) (poly : Unbounded)
    (hs : Valid (spec.bvs g.key.val) (spec.bvs n.bytes.val) p c cur)
    (hp : Unbounded.Tracks (chacha20poly1305.otk (spec.bvs g.key.val) (spec.bvs n.bytes.val))
      (aad ++ chacha20poly1305.pad16 aad ++ c) poly) :
    ChaChaSeals (spec.bvs g.key.val) (spec.bvs n.bytes.val) aad
      (.ChaCha20Poly1305 ⟨g,n,cur,poly,aad.length,p.length⟩) p c pieces := by
  have hk : (spec.bvs g.key.val).length = 32 := by rw [length_bvs]; exact g.key.property
  have hn : (spec.bvs n.bytes.val).length = 12 := by rw [length_bvs]; exact n.bytes.property
  obtain ⟨e,he⟩ := runs.1
  induction pieces generalizing p c cur poly with
  | nil =>
    simp only [ChaChaSeals,aead.Sealer.finish,aead.ChaChaState.finish,he,bind_ok]
    apply WP.spec_bind (feed_spec polys hp _ (pad_bound _))
    intro p1 h1
    apply WP.spec_bind (feed_spec polys h1 _ (by simp; scalar_tac))
    intro p2 h2
    apply WP.spec_bind (feed_spec polys h2 _ (by simp; scalar_tac))
    intro p3 h3
    apply WP.spec_bind (Unbounded.new_spec _)
    intro _ _
    apply WP.spec_bind (Unbounded.finish_spec h3)
    intro tag ht
    have hl : c.length = p.length := by rw [← output hs,vg.length_encrypt _ _ _ _ hk hn]
    simp only [low.ct.public_slice,bind_ok,WP.spec_ok,chacha20poly1305.seal,output hs,ht,
      chacha20poly1305.macData,rind.exec.bytesLE_eq,chacha20poly1305.pad16,padding,hl]
  | cons input rest ih =>
    simp only [ChaChaSeals,aead.Sealer.update,aead.ChaChaState.update]
    by_cases big : limit < p.length + input.length
    · have bad : ¬ accepted p.length input.length := by unfold accepted; omega
      simp only [ite_eq_right bad,bind_ok,uncurry_apply_pair,WP.spec_ok,ite_eq_left big]
      exact ⟨trivial,ih p c cur poly hs hp⟩
    have good : accepted p.length input.length := by unfold accepted; unfold limit at *; omega
    simp only [ite_eq_left good,he,bind_ok,ite_eq_right big,Std.bind_assoc]
    apply WP.spec_bind (piece_spec (sealer_cipher_spec streams runs g n) hk hn hs (spec.bvs input.val)
      (by rw [length_bvs]; exact input.property) (by rw [length_bvs]; exact good.2))
    rintro ⟨next,out⟩ ⟨hout,hnext⟩
    have len : (raw out).length = input.length := by rw [length_raw,hout,length_bvs]
    have hu : (raw out).length ≤ Usize.max := len.trans_le input.property
    simp only [uncurry_apply_pair,dite_eq_left hu,Std.bind_assoc]
    apply WP.spec_bind (Unbounded.update_spec polys hp _)
    intro q hq
    simp only [Slice.from_val,bvs_raw,List.append_assoc] at hq
    simp only [low.ct.public_slice,bind_ok,uncurry_apply_pair,WP.spec_ok,Slice.from_val,bvs_raw]
    refine ⟨trivial,by simpa only [Slice.length,Slice.from_val] using len,?_⟩
    have hstate := ih _ _ _ q hnext (by simpa only [List.append_assoc] using hq)
    simpa only [List.length_append,length_bvs,Slice.length] using hstate

private theorem one_val (aad : Slice U8) : (aead.one aad).val = [aad] := by
  simp [aead.one,Std.Array.to_slice,Std.Array.make]

private theorem joined_one (aad : Slice U8) : joinedLen (aead.one aad) = aad.length := by
  unfold joinedLen
  rw [one_val]
  simp

/-- One slice never overflows `joined_len`'s `u64`. -/
private theorem one_fits (aad : Slice U8) : aad.length < 2^64 := by
  have h : aad.length ≤ Usize.max := by scalar_tac
  apply lt_of_le_of_lt h
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq,U64.max_eq]

private theorem begin_sealer (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher) (g : mid.chacha20poly1305.ChaCha20Poly1305)
    (n : aead.Nonce) (aad : Slice U8) (pieces : List (Slice U8)) :
    aead.Sealer.new (.ChaCha20Poly1305 g) n (aead.one aad) ⦃ started =>
      ∃ s, started = .Ok s ∧ ChaChaSeals (spec.bvs g.key.val) (spec.bvs n.bytes.val)
        (spec.bvs aad.val) s [] [] pieces ⦄ := by
  have hk : (spec.bvs g.key.val).length = 32 := by rw [length_bvs]; exact g.key.property
  have hn : (spec.bvs n.bytes.val).length = 12 := by rw [length_bvs]; exact n.bytes.property
  obtain ⟨e,he⟩ := runs.1
  simp only [aead.Sealer.new,aead.ChaChaState.new,joined_one,ite_eq_left (one_fits aad),he,bind_ok,
    Std.bind_assoc]
  apply WP.spec_bind (sealer_cipher_spec streams runs g n 0 (List.replicate 32 0) (by simp; scalar_tac) (by decide))
  intro key hkey
  rw [short _ _ _ _ (by simp),zeros] at hkey
  have len : (raw key).length = 32 := by
    rw [length_raw,hkey,List.length_take,s2n.length_block _ _ _ hk hn]; decide
  simp only [dite_eq_left len,Std.bind_assoc]
  apply WP.spec_bind (Unbounded.new_spec _)
  intro p hp
  simp only [Array.from_val,bvs_raw,hkey] at hp
  apply WP.spec_bind (Unbounded.updates_spec polys hp _)
  intro q hq
  simp only [one_val,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hq
  apply WP.spec_bind (feed_spec polys hq _ (pad_bound _))
  intro r hr
  simp only [bind_ok,WP.spec_ok]
  refine ⟨_,rfl,?_⟩
  have init := updates streams polys runs g n (spec.bvs aad.val) pieces [] [] ⟨1,[]⟩ r (start _ _)
    (by simpa only [List.append_nil,List.nil_append,chacha20poly1305.otk,chacha20poly1305.pad16,
          length_bvs,Slice.length,padding] using hr)
  simpa only [length_bvs,Slice.length,List.length_nil] using init

/-- The public API, from key expansion through any partition and consuming
finish, computes RFC 8439's ciphertext and tag on the accepted pieces, for
any AAD in one piece. -/
theorem chacha20_poly1305_sealer_of_runs (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher) (key : Slice U8)
    (nonce : aead.Nonce) (aad : Slice U8) (pieces : List (Slice U8)) :
    aead.Key.new aead.CHACHA20_POLY1305 key ⦃ r =>
      if key.length = 32 then ∃ k, r = .Ok k ∧ aead.Sealer.new k nonce (aead.one aad) ⦃ started =>
        ∃ s, started = .Ok s ∧ ChaChaSeals (spec.bvs key.val) (spec.bvs nonce.bytes.val)
          (spec.bvs aad.val) s [] [] pieces ⦄
      else r = .Err .WrongLength ⦄ := by
  apply WP.spec_mono (chacha20_poly1305_new key)
  intro r hr
  split_ifs at hr ⊢
  · obtain ⟨_,rfl,g,rfl,hg⟩ := hr
    refine ⟨_,rfl,?_⟩
    have eq : spec.bvs g.key.val = spec.bvs key.val := hg
    rw [← eq]
    exact begin_sealer streams polys runs g nonce aad pieces
  · exact hr

end rind.x86_64
