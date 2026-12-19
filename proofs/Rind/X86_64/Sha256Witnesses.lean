module
public import Rind.X86_64.Sha
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness

/-- The entry and dispatch checks required by the SHA-256 block proof. -/
def Sha256Checks : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
-- BEGIN x86_64
    ∃ p, low.x86_64.sha256_mux.path = ok p
-- END x86_64
/- BEGIN aarch64
    ∃ t, low.x86_64.cpu.HaveCryptoExt.check = ok t
END aarch64 -/

theorem sha256Blocks (h : Sha256Checks) : Sha256Blocks := ⟨h.1, h.2.1, h.2.2⟩

/-- The opaque block dispatch can return the five words of the SHA-1 fold. -/
def sha1State (h : Std.Array U32 5#usize) (m : List U8) : Std.Array U32 5#usize :=
  let v := (blocks 64 (bv m)).foldl sha1.compress (words h.val)
  Array.make 5#usize (v.map fun x => (⟨x⟩ : U32)) (by
    rw [List.length_map]
    exact foldl_length _ 5 sha1_compress_length _ _ (by simp [words]))

theorem stateWords (h : Std.Array U32 5#usize) (m : List U8) :
    words (sha1State h m).val = (blocks 64 (bv m)).foldl sha1.compress (words h.val) := by
  simp [sha1State, words, List.map_map, Function.comp_def]

def sha1Model (h : Std.Array U32 5#usize) (m : Slice U8) := ok (sha1State h m.val)

theorem sha1BlocksModel : Compresses sha1.compress sha1Model :=
  fun h m _ => (WP.spec_ok _).mpr (stateWords h m.val)

-- BEGIN x86_64
def sha1PaddedModel (h : Std.Array U32 5#usize) (m : Slice U8)
    (length : Std.Array U8 8#usize) (_ : low.x86_64.cpu.HaveSha1) :=
  ok (sha1State h (m.val ++ [128#u8] ++
    List.replicate (padZeros 64 8 m.length) 0#u8 ++ length.val))

def Sha1Checks : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
  (∃ p, low.x86_64.sha1_mux.path = ok p) ∧
  low.x86_64.sha1.sha1_compress_padded_shaext = sha1PaddedModel ∧
  low.x86_64.sha1_mux.sha1_compress_blocks = sha1Model

theorem sha1Blocks (h : Sha1Checks) : Sha1Blocks := by
  obtain ⟨he, held, path, padded, blocks⟩ := h
  refine ⟨he, held, path, ?_, blocks.symm ▸ sha1BlocksModel⟩
  intro t st m len
  rw [padded]
  exact (WP.spec_ok _).mpr (stateWords st _)
-- END x86_64
/- BEGIN aarch64
def Sha1Checks : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
  low.x86_64.sha1.sha1_compress_blocks = sha1Model

theorem sha1Blocks (h : Sha1Checks) : Sha1Blocks :=
  ⟨h.1, h.2.1, h.2.2.symm ▸ sha1BlocksModel⟩
END aarch64 -/

end rind.x86_64.witness
