module
public import Rind.HypothesisWitness
public import Rind.X86_64.Sha3
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness

theorem sha3Digest (h : RunsSha3) : hypotheses_of% sha3_family_digest :=
  ⟨h, .SHA3_256, _, rfl, (Array.repeat 0#usize 0#u8).to_slice, trivial⟩

theorem sha3Context (h : RunsSha3) : hypotheses_of% sha3_family_context :=
  ⟨h, .SHA3_256, _, rfl, [], trivial⟩

theorem sha3FinishReset (h : RunsSha3) : hypotheses_of% sha3_family_finish_reset :=
  ⟨h, .SHA3_256, _, rfl, [], trivial⟩

theorem spongeNew : hypotheses_of% sponge_new_spec := ⟨136#usize, by decide, 6#u8, trivial⟩

private theorem initial : ∃ sp : mid.sha3.Sponge 136#usize 6#u8,
    SpongeAbsorbed 136 sp.s sp.used.val [] :=
  WP.spec_exists (sponge_new_spec 136#usize (by decide) 6#u8)

theorem absorb (h : RunsSha3) : hypotheses_of% sponge_absorb_spec := by
  obtain ⟨sp, hs⟩ := initial
  exact ⟨h, 136#usize, 6#u8, by decide, sp, [], hs, (Array.repeat 0#usize 0#u8).to_slice, trivial⟩

theorem spongeFinish : hypotheses_of% sponge_finish_spec := by
  obtain ⟨sp, hs⟩ := initial
  exact ⟨136#usize, 6#u8, by decide, sp, [], hs, trivial⟩

theorem squeeze (h : RunsSha3) : hypotheses_of% squeezing_squeeze_spec := by
  obtain ⟨sp, hs⟩ := initial
  obtain ⟨s, hsq⟩ := WP.spec_exists (sponge_finish_spec (by decide) sp [] hs)
  exact ⟨h, 136#usize, by decide, s, _, [], 0, hsq, (Array.repeat 1#usize 0#u8).to_slice, trivial⟩

private def shake128Lane : Std.Array U8 40#usize :=
  Std.Array.from (List.replicate 34 0#u8 ++ 31#u8 :: List.replicate 5 0#u8) (by decide)

private theorem lanes : Shake128Inputs (Array.repeat 4#usize shake128Lane) (fun _ => List.replicate 34 0) := by
  intro j hj
  change j < (4#usize).val at hj
  rw [Array.repeat_val, List.getElem!_replicate _ hj]
  exact ⟨by simp, rfl⟩

theorem shake128New (h : RunsSha3) : hypotheses_of% shake128x4_new_spec :=
  ⟨h, _, _, lanes, trivial⟩

theorem shake128Squeeze (h : RunsSha3) : hypotheses_of% shake128x4_squeeze_spec := by
  obtain ⟨s, hs⟩ := WP.spec_exists (shake128x4_new_spec h _ _ lanes)
  exact ⟨h, s, _, hs, Array.repeat 4#usize (Array.repeat 504#usize 0#u8), trivial⟩

theorem shake256Batch (h : RunsSha3) : hypotheses_of% shake256_batch_spec := by
  let lane : Std.Array U8 40#usize :=
    Std.Array.from (List.replicate 33 0#u8 ++ 31#u8 :: List.replicate 6 0#u8) (by decide)
  refine ⟨h, 1#usize, Array.repeat 1#usize lane, fun _ => List.replicate 33 0,
    ?_, Array.repeat 1#usize (Array.repeat 128#usize 0#u8), trivial⟩
  intro j hj
  rw [Array.repeat_val, List.getElem!_replicate _ hj]
  exact ⟨by simp, rfl⟩

end rind.x86_64.witness
