module
public import Rind.WitnessAttributes
public import Rind.Armv7.ChaCha20Api
public import Rind.Armv7.XChaCha20Poly1305
public import Rind.Armv7.ChaCha20Poly1305Api
public import Rind.Armv7.HaclPoly1305Buffer
@[expose] public section
open rind.armv7.symmetric rind.armv7.chacha20

open Aeneas Aeneas.Std Result rind.spec
namespace rind.armv7.witness

private abbrev zeroState : chacha.State := Array.repeat 16#usize 0#u32
private abbrev zeroCipher : low.arm.chacha20.ChaCha20 := ⟨zeroState, none⟩
private abbrev empty : Slice U8 := (Array.repeat 0#usize 0#u8).to_slice

theorem chachaCtr32 : hypotheses_of% chacha.ctr32_spec :=
  ⟨zeroState, empty, none, by simp [Slice.length], trivial⟩

theorem chachaCipher : hypotheses_of% chacha.cipher_spec :=
  ⟨zeroCipher, empty, by simp [Slice.length], trivial⟩

theorem chachaCipherOtk : hypotheses_of% chacha.cipher_otk_spec :=
  ⟨zeroCipher, by decide, trivial⟩

theorem chachaCheckCounter : hypotheses_of% chacha20poly1305.check_counter_spec :=
  ⟨empty, empty, by
    simp [chacha20poly1305.MacFits, chacha20poly1305.macData, chacha20poly1305.pad16, U32.max_eq], trivial⟩

theorem polyMacAfterBlocks : hypotheses_of% hacl.mac_after_blocks :=
  ⟨[], [], [], rfl, trivial⟩

private abbrev keyBytes := Array.repeat 32#usize 0#u8

theorem polyMac (hn : ∃ t, low.arm.cpu.HaveNeon.check = ok (some t)) :
    hypotheses_of% poly1305.mac_spec := by
  obtain ⟨t, -⟩ := hn
  exact ⟨keyBytes, t, [empty], trivial⟩

theorem haclAdd : hypotheses_of% hacl.add_bytes_spec := by
  obtain ⟨s, hs⟩ := WP.spec_exists (hacl.new_spec keyBytes)
  exact ⟨s, empty, keyBytes.val, [], hs, by decide, trivial⟩

theorem haclFinish : hypotheses_of% hacl.finish_spec := by
  obtain ⟨s, hs⟩ := WP.spec_exists (hacl.new_spec keyBytes)
  exact ⟨s, keyBytes.val, [], hs, trivial⟩

theorem keystream (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hn : ∃ o, low.arm.cpu.HaveNeon.check = ok o) : hypotheses_of% chacha.apply_keystream_spec := by
  obtain ⟨o, ho⟩ := hn
  exact ⟨he, o, ho, ⟨keyBytes⟩, Array.repeat 12#usize 0#u8, 0#u32, empty, by decide, trivial⟩

theorem hChaCha : hypotheses_of% chacha.hchacha20_spec :=
  ⟨keyBytes, Array.repeat 16#usize 0#u8, trivial⟩

end rind.armv7.witness
