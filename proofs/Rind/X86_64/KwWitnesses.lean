module
public import Rind.HypothesisWitness
public import Rind.X86_64.AesKw
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale
namespace rind.x86_64.witness
open rind.x86_64.symmetric

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private theorem maxBuffer : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

private abbrev kekBytes := bvs (bytes 16#usize).val

private theorem kek (h : RunsAesHw) : ∃ k, KekIs .AES_128 kekBytes k := by
  obtain ⟨res, hr⟩ := WP.spec_exists (kek_new_spec h .AES_128 cipher.AES_128 rfl (bytes 16#usize))
  rw [ite_eq_left (by decide : (bytes 16#usize).length = 4 * nk .AES_128)] at hr
  obtain ⟨k, -, hk⟩ := hr
  exact ⟨k, hk⟩

theorem kekNew (h : RunsAesHw) : hypotheses_of% kek_new_spec :=
  ⟨h, .AES_128, cipher.AES_128, rfl, bytes 16#usize, trivial⟩

theorem kekWrap (h : RunsAesHw) : hypotheses_of% kek_wrap_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, .AES_128, kekBytes, k, hk, bytes 16#usize, bytes 24#usize, Nat.le_trans (by decide : 24 ≤ 32) maxBuffer, trivial⟩

theorem kekUnwrap (h : RunsAesHw) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, held, .AES_128, kekBytes, k, hk, bytes 24#usize, bytes 16#usize, trivial⟩

theorem kekWrapPadded (h : RunsAesHw) : hypotheses_of% kek_wrap_padded_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, .AES_128, kekBytes, k, hk, bytes 8#usize, bytes 16#usize, Nat.le_trans (by decide : 23 ≤ 32) maxBuffer, trivial⟩

theorem kekUnwrapPadded (h : RunsAesHw) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_padded_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, held, .AES_128, kekBytes, k, hk, bytes 16#usize, bytes 8#usize, trivial⟩

theorem kekWrapKey (h : RunsAesHw) : hypotheses_of% kek_wrap_key_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, .AES_128, kekBytes, k, hk, .Kw, bytes 16#usize, bytes 24#usize, Nat.le_trans (by decide : 31 ≤ 32) maxBuffer, trivial⟩

theorem kekUnwrapKey (h : RunsAesHw) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% kek_unwrap_key_spec := by
  obtain ⟨k, hk⟩ := kek h
  exact ⟨h, held, .AES_128, kekBytes, k, hk, .Kw, bytes 24#usize, bytes 16#usize, trivial⟩

end rind.x86_64.witness
