module
public import Rind.HypothesisWitness
public import Rind.X86_64.ChaCha20Poly1305
public import Rind.X86_64.ChaCha20Cipher
public import Rind.X86_64.ChaCha20Poly1305Separate
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.x86_64.witness
open rind.x86_64.symmetric

private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice
abbrev Entry := ∃ e, low.entry.Entry.new_secret = ok e
abbrev Held := low.entry.Entry.assert_held = ok ()
abbrev Sse41 := ∃ s, low.x86_64.cpu.HaveSse41.check = ok s

theorem onePass (hs : ∃ s, low.x86_64.cpu.HaveSse41.check = ok (some s)) :
    hypotheses_of% one_pass := by
  obtain ⟨s, _⟩ := hs
  exact ⟨s, none, Array.repeat 32#usize 0#u8, Array.repeat 12#usize 0#u8, empty,
    (Array.repeat 64#usize 0#u8).to_slice, by decide, trivial⟩

theorem sealsDispatch (he : Entry) (hh : Held) (hs : Sse41)
    (hc : ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok (some t)) :
    hypotheses_of% seals := by
  obtain ⟨t, ht⟩ := hc
  refine ⟨0, ⟨he, hh, Or.inl ⟨⟨t, ?_⟩, hs⟩⟩, trivial⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using ht

theorem opensDispatch (he : Entry) (hh : Held) (hs : Sse41)
    (hc : ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = ok (some t)) :
    hypotheses_of% opens := by
  obtain ⟨t, ht⟩ := hc
  refine ⟨0, ⟨he, hh, Or.inl ⟨⟨t, ?_⟩, hs⟩⟩, trivial⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using ht


abbrev SeparateChecks : Prop :=
  (∃ s, low.x86_64.chacha20.VgState.uninit = ok s) ∧
  (∃ a, low.x86_64.cpu.HaveAvx512Vl.check = ok a) ∧
  (∃ b, low.x86_64.cpu.HaveAvx2.check = ok b) ∧
  low.x86_64.cpu.HaveSsse3.check = ok none ∧ low.x86_64.cpu.HaveSse41.check = ok none

theorem sealSeparate (he : Entry) (hs : SeparateChecks)
    (hc : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok none) :
    hypotheses_of% seals_separate := by
  obtain ⟨hu, ⟨a, ha⟩, ⟨b, hb⟩, h3, h4⟩ := hs
  refine ⟨0, ⟨he, hu, a, b, none, ha, hb, h3, by simp, h4, ?_⟩, trivial⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using hc

theorem openSeparate (he : Entry) (hh : Held) (hs : SeparateChecks)
    (hc : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = ok none) :
    hypotheses_of% opens_separate := by
  obtain ⟨hu, ⟨a, ha⟩, ⟨b, hb⟩, h3, h4⟩ := hs
  refine ⟨0, ⟨he, hh, hu, a, b, none, ha, hb, h3, by simp, h4, ?_⟩, trivial⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using hc

theorem chachaCipher (he : Entry) (hu : ∃ s, low.x86_64.chacha20.VgState.uninit = ok s)
    (hv : ∃ a, low.x86_64.cpu.HaveAvx512Vl.check = ok a)
    (ha : ∃ b, low.x86_64.cpu.HaveAvx2.check = ok b)
    (hs : low.x86_64.cpu.HaveSsse3.check = ok none) : hypotheses_of% chacha20_apply_keystream := by
  obtain ⟨a, hav⟩ := hv
  obtain ⟨b, hb⟩ := ha
  have h : RunsCipher := ⟨he, hu, a, b, none, hav, hb, hs, by simp⟩
  exact ⟨h, ⟨Array.repeat 32#usize 0#u8⟩, Array.repeat 12#usize 0#u8, 0#u32, empty, trivial⟩

theorem chachaGeneric : hypotheses_of% generic.cipher_spec :=
  ⟨Array.repeat 8#usize 0#u32, Array.repeat 4#usize 0#u32, empty, trivial⟩

end rind.x86_64.witness
