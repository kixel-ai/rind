module
public import Rind.HypothesisWitness
public import Rind.X86_64.ChaChaQuic
@[expose] public section

open rind.x86_64.chacha20
open Aeneas Aeneas.Std
namespace rind.x86_64.witness

theorem bytes32 : ∃ _ : Std.Array U8 32#usize, True := ⟨Array.repeat 32#usize 0#u8, trivial⟩

theorem bytes48 : ∃ _ : Std.Array U8 48#usize, True := ⟨Array.repeat 48#usize 0#u8, trivial⟩

theorem chachaKey : hypotheses_of% chacha20_new :=
  ⟨Array.repeat 32#usize 0#u8, trivial⟩

theorem mask (h : RunsChaCha20) : hypotheses_of% chacha20_mask :=
  ⟨h, (⟨Array.repeat 32#usize 0#u8⟩ : mid.chacha20.ChaCha20), Array.repeat 16#usize 0#u8, trivial⟩

end rind.x86_64.witness
