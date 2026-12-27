module
public import Rind.X86_64.ChaChaSealer
public import Rind.X86_64.ChaCha20Poly1305Api
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.cursor

/-!
# ChaCha20-Poly1305 sealed in pieces, through the AEAD API

`Rind.X86_64.ChaChaSealer`'s steps under `Sealer`, as
`Rind.X86_64.AeadDispatch` models it.
-/

namespace rind.x86_64
open rind.x86_64.chacha20 rind.x86_64.symmetric

/-- Rejected updates preserve both arguments, and only accepted pieces
contribute to the one-shot ciphertext and tag. -/
def ChaChaSeals (k n aad : Bytes) (s : aead.Sealer) (plain ct : Bytes) : List (Slice U8) → Prop
  | [] => s.finish ⦃ tag => (ct, spec.bvs tag.bytes.val) = chacha20poly1305.seal k n aad plain ⦄
  | input :: rest => s.update input ⦃ r =>
      if limit < plain.length + input.length then
        r = (.Err .WrongLength, s, input) ∧ ChaChaSeals k n aad s plain ct rest
      else r.1 = .Ok () ∧ r.2.2.length = input.length ∧
        ChaChaSeals k n aad r.2.1 (plain ++ spec.bvs input.val) (ct ++ spec.bvs r.2.2.val) rest ⦄

private theorem updates (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher)
    (g : mid.chacha20poly1305.ChaCha20Poly1305) {n aad : Bytes} (pieces : List (Slice U8))
    (plain ct : Bytes) (st : mid.chacha20poly1305.State) (hs : Sealing (bvs g.key.val) n aad plain ct st) :
    ChaChaSeals (bvs g.key.val) n aad (.ChaCha20Poly1305 g st) plain ct pieces := by
  induction pieces generalizing plain ct st with
  | nil =>
    simp only [ChaChaSeals, aead.Sealer.finish]
    apply WP.spec_bind (state_finish_spec polys runs.1 (by rw [bvs, List.length_map]; exact g.key.property) hs)
    rintro ⟨tag, _⟩ htag
    exact (WP.spec_ok _).2 htag
  | cons input rest ih =>
    simp only [ChaChaSeals, aead.Sealer.update]
    apply WP.spec_bind (state_update_spec streams polys runs g hs input)
    rintro ⟨r, st', out⟩ hr
    refine (WP.spec_ok _).2 ?_
    dsimp only at hr ⊢
    split_ifs at hr ⊢
    · simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      exact ⟨rfl, ih _ _ _ hs⟩
    · exact ⟨hr.1, hr.2.1, ih _ _ _ hr.2.2⟩

/-- The public API, from key expansion through any partition and consuming
finish, computes RFC 8439's ciphertext and tag on the accepted pieces. -/
theorem chacha20_poly1305_sealer_of_runs (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher) (key : Slice U8)
    (nonce : aead.Nonce) (aad : Slice U8) (pieces : List (Slice U8)) :
    aead.Key.new aead.CHACHA20_POLY1305 key ⦃ r =>
      if key.length = 32 then ∃ k, r = .Ok k ∧ aead.Sealer.new k nonce aad ⦃ started =>
        ∃ s, started = .Ok s ∧ ChaChaSeals (spec.bvs key.val) (spec.bvs nonce.bytes.val)
          (spec.bvs aad.val) s [] [] pieces ⦄
      else r = .Err .WrongLength ⦄ := by
  apply WP.spec_mono (chacha20_poly1305_new key)
  intro r hr
  split_ifs at hr ⊢
  · obtain ⟨_, rfl, g, rfl, hg⟩ := hr
    refine ⟨_, rfl, ?_⟩
    rw [← show bvs g.key.val = spec.bvs key.val from hg]
    simp only [aead.Sealer.new]
    apply WP.spec_bind (state_new_spec streams polys runs g nonce.bytes aad)
    intro st hs
    exact (WP.spec_ok _).2 ⟨_, rfl, updates streams polys runs g pieces [] [] st hs⟩
  · exact hr

end rind.x86_64
