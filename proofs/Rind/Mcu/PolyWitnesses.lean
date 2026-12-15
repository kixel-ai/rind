module
public import Rind.HypothesisWitness
public import Rind.Mcu.ChaCha20Poly1305Api
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.mcu.witness

theorem hChaCha : hypotheses_of% chacha.hchacha20_spec :=
  ⟨Array.repeat 32#usize 0#u8, Array.repeat 16#usize 0#u8, trivial⟩

theorem cipher : hypotheses_of% chacha.cipher_spec :=
  ⟨⟨Array.repeat 8#usize 0#u32, Array.repeat 4#usize 0#u32⟩, (Array.repeat 0#usize 0#u8).to_slice, trivial⟩

private abbrev zero : rind.armv7.poly1305.Limbs := ⟨0, 0, 0, 0, 0⟩

theorem absorb : hypotheses_of% poly.absorb :=
  ⟨zero, ⟨256, 0, 0, 0, 0⟩, zero, 0, [0], by unfold poly.Acc; decide,
    by unfold poly.Tight; decide, by unfold poly.Tight; decide, Nat.ModEq.refl 0,
    rfl, by decide, by decide, trivial⟩

theorem split : hypotheses_of% poly.split_spec :=
  ⟨0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32, 0#u32,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, trivial⟩

theorem carry : hypotheses_of% poly.carry_spec :=
  ⟨0#u32, 0#u32, 0#u32, 0, by unfold poly.Split; decide, trivial⟩

theorem normalize : hypotheses_of% poly.normalize :=
  ⟨zero, by unfold poly.Acc; decide, trivial⟩

end rind.mcu.witness
