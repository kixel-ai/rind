module
public import Rind.HypothesisWitness
public import Rind.Armv7.ChaCha20Cipher
public import Rind.Armv7.ChaCha20Poly1305Api
public import Rind.Armv7.HaclPoly1305Buffer
@[expose] public section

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

end rind.armv7.witness
