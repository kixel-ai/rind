module
public import Rind.Drop.Aarch64Entries
@[expose] public section

/-!
# The AArch64 release drops proven on Arm's Sail model

`Aarch64Listing.lean` is the release build's own machine code, every word and
relocation. `proofs/DropCheck.lean` requires the release ELF to hold it, as
`admin/drop-glue`'s `code` mode prints it without decoding.
`Rind.Drop.Aarch64Witness` has an image that loads it.
-/

namespace Rind.Drop.AArch64
open VG ArmPilot ArmPilot.Routine

/-- The paths found over Sail's decoder are exactly the certificate's, and each
frees every block the value has. -/
theorem agrees : entries.all (fun e => (certified e).any fun (f, g) => g.boxed && e.room < 2 ^ 32 &&
    (explore (step code (shape e.glue g.size) e.room) 1000 { fn := f }).any (found g.paths)) = true := by
  decide +kernel

/-- Every variant of every enum certified has an accessor whose paths find it. -/
theorem variants_agree : aarch64Enums.all (fun e => e.size < 2 ^ 64 && e.variants.all fun v =>
    (code.find? (·.name == e.accessor v)).any fun f =>
      (explore (step code e.any 0) 8 { fn := f }).any (v.found e)) = true := by decide +kernel

/-- No function of `code` has a jump table. -/
theorem code_plain : ∀ f ∈ code, f.table = [] := by decide +kernel

/-- Called at its symbol in any image that loads `code` and whose
`__rust_dealloc` keeps its contract, each entry returns to its caller with
every byte its certificate names zero, every block of the value freed, wiped
first unless public, and all other memory but its stack unchanged. -/
theorem drops {im : Image} {env : Env} (load : Loaded im code) (frees : Frees im env) (under : env.room < 2 ^ 32)
    {e : Entry} (he : e ∈ entries) : ∃ g ∈ Rind.Drop.aarch64, g.name = e.glue ∧ ∀ a rest,
      Ready a (shape e.glue g.size) env rest e.room → a.pc = im.symbols e.symbol →
      ∃ pcs z, im.Runs a pcs z ∧ Dropped a (shape e.glue g.size) env rest e.room (a.x 0) g.zeroed z := by
  have ok := List.all_eq_true.mp agrees e he
  obtain ⟨⟨f, g⟩, h, ok⟩ := Option.any_eq_true _ _ |>.mp ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [certified, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq, Option.pure_def] at h
  obtain ⟨f', hf, g', hg, rfl, rfl⟩ := h
  have name := List.find?_some hf
  have entry := List.find?_some hg
  simp only [beq_iff_eq] at name entry
  refine ⟨g', List.mem_of_find?_eq_some hg, entry, fun a rest ready pc => ?_⟩
  exact wipes load frees (List.mem_of_find?_eq_some hf)
    (fun _ mem => Glue.covers (List.all_eq_true.mp aarch64_ok g' (List.mem_of_find?_eq_some hg)) ok.1.1 mem ..)
    ok.2 (by omega) ready (.none rfl code_plain) (name ▸ pc)

/-- Called at its symbol in any image that loads `code`, the accessor of a
variant returns the address of the variant's payload if the value, whose tag
fits a byte, is of that variant, or null if not, and all memory unchanged. -/
theorem finds {im : Image} (load : Loaded im code) {e : Enum} (he : e ∈ aarch64Enums) {v : Variant}
    (hv : v ∈ e.variants) {a : Machine} (valid : e.Valid a.mem (a.x 0)) (pc : a.pc = im.symbols (e.accessor v)) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z ∧ z.mem = a.mem ∧ z.x 0 = v.payload e a.mem (a.x 0) := by
  have ok := List.all_eq_true.mp variants_agree e he
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨f, hf, found⟩ := Option.any_eq_true _ _ |>.mp (List.all_eq_true.mp ok.2 v hv)
  have name := List.find?_some hf
  simp only [beq_iff_eq] at name
  exact finds_at load code_plain (List.mem_of_find?_eq_some hf) ok.1 valid found (name ▸ pc)

end Rind.Drop.AArch64
