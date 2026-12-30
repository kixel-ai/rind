module
public import Rind.X86_64.ChaChaSealer
public import Rind.X86_64.ChaCha20Poly1305Api
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.cursor

/-!
# ChaCha20-Poly1305 sealed in pieces, through the AEAD API

`Rind.X86_64.ChaChaSealer`'s steps under `aead::Sealer`, and the separate
passes it proves for associated data in more than one part.
-/

namespace rind.x86_64
open rind.x86_64.chacha20 rind.x86_64.symmetric

/-- `SealsAad` from the one-pass kernels' proof: the separate passes seal
associated data in more parts at every length. -/
theorem seals_aad_of_runs (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher) {len : Nat}
    (h : ∀ s, Seals s len) (aad : Slice (Slice U8)) : SealsAad aad len :=
  ⟨runs.1, fun _ s _ => h s, fun _ g nonce inout tag hl => by
    subst hl
    exact seal_parts_spec streams polys runs g nonce aad inout tag⟩

/-- `OpensAad`, as `seals_aad_of_runs`. -/
theorem opens_aad_of_runs (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher)
    (hheld : low.entry.Entry.assert_held = ok ()) {len : Nat}
    (h : ∀ s, Opens s len) (aad : Slice (Slice U8)) : OpensAad aad len :=
  ⟨runs.1, fun _ s _ => h s, fun _ g nonce inout tag hl => by
    subst hl
    exact open_parts_spec streams polys runs hheld g nonce aad inout tag⟩

/-- After `s`'s bytes so far, any further `pieces` seal as RFC 8439 seals the
whole message at once. -/
abbrev ChaChaSeals (k n aad : Bytes) := SealsPieces ChaCha (chacha20poly1305.seal k n aad) limit

/-- The public API, from key expansion through any partition and consuming
finish, computes RFC 8439's ciphertext and tag on the accepted pieces. Parts of
associated data whose total length overflows are refused. -/
theorem chacha20_poly1305_sealer_of_runs (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher)
    (key : Std.Array U8 32#usize) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (pieces : List (Slice U8)) :
    aead.Key.new ChaCha key ⦃ k => aead.Sealer.new ChaCha k nonce aad ⦃ started =>
      if Usize.max < (joined aad).length then started = .Err .WrongLength
      else ∃ s, started = .Ok s ∧
        ChaChaSeals (spec.bvs key.val) (spec.bvs nonce.val) (spec.bvs (joined aad)) s [] [] pieces ⦄ ⦄ := by
  apply WP.spec_mono (chacha20_poly1305_new key)
  intro k hk
  rw [show spec.bvs key.val = bvs k.key.val from hk.symm]
  refine key_sealer ChaCha (Inv := fun st p c => Sealing (bvs k.key.val) (bvs nonce.val) (bvs (joined aad)) p c st)
    k nonce aad ?_ (fun st p c input hs => state_update_spec streams polys runs k hs input)
    (fun st p c hs => state_finish_spec polys runs.1 (by rw [bvs, List.length_map]; exact k.key.property) hs) pieces
  apply WP.spec_mono (state_new_spec streams polys runs k nonce aad)
  intro r hr
  split at hr
  · rwa [ite_eq_left (by assumption)]
  · rw [ite_eq_right (by assumption)]
    obtain ⟨st, hst, hs, -⟩ := hr
    exact ⟨st, hst, hs⟩

end rind.x86_64
