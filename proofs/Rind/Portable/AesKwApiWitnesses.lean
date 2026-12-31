module
public import Rind.HypothesisWitness
public import Rind.Portable.AesKwApi
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale
namespace rind.portable.aes.witness

private abbrev zeros (n : Usize) := (Array.repeat n 0#u8).to_slice
private theorem room : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

private theorem kek128 (h : RunsAes) {M : Type} (mode : mid.aes_kw.Mode M) :
    ∃ k : mid.aes_kw.AesKek cipher.Aes128 M (Std.Array U8 16#usize),
      KekIs .AES_128 (bvs (Array.repeat 16#usize 0#u8).val) k := by
  obtain ⟨k, hk⟩ := WP.spec_exists (kek128_new_spec h mode (Array.repeat 16#usize 0#u8))
  exact ⟨k, hk⟩

theorem kek128New (h : RunsAes) : hypotheses_of% kek128_new_spec :=
  ⟨h, (mid.aes_kw.Kw : Type 0), mid.aes_kw.Kw.Insts.RindMidAes_kwMode, Array.repeat 16#usize 0#u8, trivial⟩

theorem kek128WrapKey (h : RunsAes) : hypotheses_of% kek128_wrap_key_spec := by
  obtain ⟨k, hk⟩ := kek128 h mid.aes_kw.Kw.Insts.RindMidAes_kwMode
  exact ⟨h, _, k, hk, zeros 16#usize, zeros 24#usize, Nat.le_trans (by decide : 24 ≤ 32) room, trivial⟩

theorem kek128WrapPaddedKey (h : RunsAes) : hypotheses_of% kek128_wrap_padded_key_spec := by
  obtain ⟨k, hk⟩ := kek128 h mid.aes_kw.Kwp.Insts.RindMidAes_kwMode
  exact ⟨h, _, k, hk, zeros 8#usize, zeros 16#usize, Nat.le_trans (by decide : 23 ≤ 32) room, trivial⟩

theorem kek128UnwrapKey (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek128_unwrap_key_spec := by
  obtain ⟨k, hk⟩ := kek128 h mid.aes_kw.Kw.Insts.RindMidAes_kwMode
  exact ⟨h, held, _, k, hk, zeros 24#usize, zeros 16#usize, trivial⟩

theorem kek128UnwrapPaddedKey (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek128_unwrap_padded_key_spec := by
  obtain ⟨k, hk⟩ := kek128 h mid.aes_kw.Kwp.Insts.RindMidAes_kwMode
  exact ⟨h, held, _, k, hk, zeros 16#usize, zeros 8#usize, trivial⟩

private theorem kek192 (h : RunsAes) {M : Type} (mode : mid.aes_kw.Mode M) :
    ∃ k : mid.aes_kw.AesKek cipher.Aes192 M (Std.Array U8 24#usize),
      KekIs .AES_192 (bvs (Array.repeat 24#usize 0#u8).val) k := by
  obtain ⟨k, hk⟩ := WP.spec_exists (kek192_new_spec h mode (Array.repeat 24#usize 0#u8))
  exact ⟨k, hk⟩

theorem kek192New (h : RunsAes) : hypotheses_of% kek192_new_spec :=
  ⟨h, (mid.aes_kw.Kw : Type 0), mid.aes_kw.Kw.Insts.RindMidAes_kwMode, Array.repeat 24#usize 0#u8, trivial⟩

theorem kek192WrapKey (h : RunsAes) : hypotheses_of% kek192_wrap_key_spec := by
  obtain ⟨k, hk⟩ := kek192 h mid.aes_kw.Kw.Insts.RindMidAes_kwMode
  exact ⟨h, _, k, hk, zeros 16#usize, zeros 24#usize, Nat.le_trans (by decide : 24 ≤ 32) room, trivial⟩

theorem kek192WrapPaddedKey (h : RunsAes) : hypotheses_of% kek192_wrap_padded_key_spec := by
  obtain ⟨k, hk⟩ := kek192 h mid.aes_kw.Kwp.Insts.RindMidAes_kwMode
  exact ⟨h, _, k, hk, zeros 8#usize, zeros 16#usize, Nat.le_trans (by decide : 23 ≤ 32) room, trivial⟩

theorem kek192UnwrapKey (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek192_unwrap_key_spec := by
  obtain ⟨k, hk⟩ := kek192 h mid.aes_kw.Kw.Insts.RindMidAes_kwMode
  exact ⟨h, held, _, k, hk, zeros 24#usize, zeros 16#usize, trivial⟩

theorem kek192UnwrapPaddedKey (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek192_unwrap_padded_key_spec := by
  obtain ⟨k, hk⟩ := kek192 h mid.aes_kw.Kwp.Insts.RindMidAes_kwMode
  exact ⟨h, held, _, k, hk, zeros 16#usize, zeros 8#usize, trivial⟩

private theorem kek256 (h : RunsAes) {M : Type} (mode : mid.aes_kw.Mode M) :
    ∃ k : mid.aes_kw.AesKek cipher.Aes256 M (Std.Array U8 32#usize),
      KekIs .AES_256 (bvs (Array.repeat 32#usize 0#u8).val) k := by
  obtain ⟨k, hk⟩ := WP.spec_exists (kek256_new_spec h mode (Array.repeat 32#usize 0#u8))
  exact ⟨k, hk⟩

theorem kek256New (h : RunsAes) : hypotheses_of% kek256_new_spec :=
  ⟨h, (mid.aes_kw.Kw : Type 0), mid.aes_kw.Kw.Insts.RindMidAes_kwMode, Array.repeat 32#usize 0#u8, trivial⟩

theorem kek256WrapKey (h : RunsAes) : hypotheses_of% kek256_wrap_key_spec := by
  obtain ⟨k, hk⟩ := kek256 h mid.aes_kw.Kw.Insts.RindMidAes_kwMode
  exact ⟨h, _, k, hk, zeros 16#usize, zeros 24#usize, Nat.le_trans (by decide : 24 ≤ 32) room, trivial⟩

theorem kek256WrapPaddedKey (h : RunsAes) : hypotheses_of% kek256_wrap_padded_key_spec := by
  obtain ⟨k, hk⟩ := kek256 h mid.aes_kw.Kwp.Insts.RindMidAes_kwMode
  exact ⟨h, _, k, hk, zeros 8#usize, zeros 16#usize, Nat.le_trans (by decide : 23 ≤ 32) room, trivial⟩

theorem kek256UnwrapKey (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek256_unwrap_key_spec := by
  obtain ⟨k, hk⟩ := kek256 h mid.aes_kw.Kw.Insts.RindMidAes_kwMode
  exact ⟨h, held, _, k, hk, zeros 24#usize, zeros 16#usize, trivial⟩

theorem kek256UnwrapPaddedKey (h : RunsAes) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek256_unwrap_padded_key_spec := by
  obtain ⟨k, hk⟩ := kek256 h mid.aes_kw.Kwp.Insts.RindMidAes_kwMode
  exact ⟨h, held, _, k, hk, zeros 16#usize, zeros 8#usize, trivial⟩

end rind.portable.aes.witness
