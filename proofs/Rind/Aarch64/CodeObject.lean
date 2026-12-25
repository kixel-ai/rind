module
public import Rind.Aarch64.Machine
public import Rind.Aarch64.RindPlacement
import Mathlib.Tactic.IntervalCases
@[expose] public section

/-!
# Release code as the model's objects

Our instruction model prints a program as words and relocations, and
`LoadedCode` says what an image of them holds. `object` is that print of a
`Code`, so what `Image.Holds` says of the release words, `LoadedCode` says of
the program they equal.
-/

open VG VG.AArch64 ArmPilot ArmPilot.Routine
namespace rind.aarch64

/-- An image as the model's lifts read it. It has no veneers. -/
def Image.model (im : Image) : ArmPilot.Routine.Image where
  symbols := im.symbols
  fetch := im.fetch
  veneerAt _ := none
  ip0 a := a.x 16
  ip1 a := a.x 17
  nzcv a := a.nzcv

theorem Image.Runs.model {im : Image} {a z : Machine} {pcs : List (BitVec 64)} (h : im.Runs a pcs z) :
    im.model.Runs a pcs z := by
  induction pcs generalizing a with
  | nil => obtain rfl : z = a := h; rfl
  | cons pc pcs ih =>
    obtain ⟨rfl, w, b, fetch, ok, rest⟩ := h
    simp only [ArmPilot.Routine.Image.Runs, List.length_cons, ArmPilot.Routine.Image.run]
    rw [show im.model.fetch a.pc = some w from fetch, Option.bind_some, ok, Option.bind_some,
      show im.model.run pcs.length b = some (pcs, z) from ih rest]
    rfl

theorem Image.Runs.of_model {im : Image} {a z : Machine} {pcs : List (BitVec 64)} (h : im.model.Runs a pcs z) :
    im.Runs a pcs z := by
  induction pcs generalizing a with
  | nil => exact (Prod.mk.inj (Option.some.inj h)).2.symm
  | cons p pcs ih =>
    simp only [ArmPilot.Routine.Image.Runs, List.length_cons, ArmPilot.Routine.Image.run, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨w, fetch, b, ok, ⟨xs, y⟩, run, eq⟩ := h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj eq
    exact ⟨rfl, w, b, fetch, ok, ih run⟩

/-- A word before linking, with its relocation's type, symbol and addend. -/
abbrev Emitted := Nat × Option (String × String × Nat)

def Piece.entries : Piece → List Emitted
  | .words ws => ws.map fun w => (w.toNat, none)
  | .address d symbol offset =>
    [(0x90000000 ||| d.toNat, some ("R_AARCH64_ADR_PREL_PG_HI21", symbol, offset)),
      (0x91000000 ||| d.toNat <<< 5 ||| d.toNat, some ("R_AARCH64_ADD_ABS_LO12_NC", symbol, offset))]
  | .call symbol => [(0x94000000, some ("R_AARCH64_CALL26", symbol, 0))]

/-- The relocations of `es`, whose first word is word `i`. -/
def relocs : Nat → List Emitted → List Rind.AArch64.Reloc
  | _, [] => []
  | i, (_, none) :: es => relocs (i + 1) es
  | i, (_, some (type, symbol, addend)) :: es => ⟨4 * i, type, symbol, addend⟩ :: relocs (i + 1) es

def object (ps : List Piece) : Object :=
  let es := ps.flatMap Piece.entries
  ⟨some (es.map (·.1), relocs 0 es)⟩

theorem relocs_find (es : List Emitted) (i k : Nat) :
    (relocs i es).find? (·.off == 4 * (i + k)) =
      (es[k]?.bind (·.2)).map fun r => ⟨4 * (i + k), r.1, r.2.1, r.2.2⟩ := by
  have before (es : List Emitted) (i j : Nat) (h : j < i) : (relocs i es).find? (·.off == 4 * j) = none := by
    induction es generalizing i with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨_, _ | ⟨_, _, _⟩⟩
      · exact ih (i + 1) (by omega)
      · rw [relocs, List.find?_cons_of_neg (by simp; omega)]
        exact ih (i + 1) (by omega)
  induction es generalizing i k with
  | nil => rfl
  | cons e es ih =>
    cases k with
    | zero =>
      rcases e with ⟨_, _ | ⟨_, _, _⟩⟩
      · exact before es (i + 1) i (Nat.lt_succ_self i)
      · exact List.find?_cons_of_pos (by simp)
    | succ k =>
      have next := ih (i + 1) k
      rw [show i + 1 + k = i + (k + 1) by omega] at next
      rcases e with ⟨_, _ | ⟨_, _, _⟩⟩
      · exact next
      · rw [relocs, List.find?_cons_of_neg (by simp)]
        exact next

theorem object_site (ps : List Piece) (i : Nat) : site (object ps) i =
    (ps.flatMap Piece.entries)[i]?.map fun e => (e.1, e.2.map fun r => ⟨4 * i, r.1, r.2.1, r.2.2⟩) := by
  have find := relocs_find (ps.flatMap Piece.entries) 0 i
  rw [Nat.zero_add] at find
  simp only [site, object, Option.bind_eq_bind, Option.bind_some, List.getElem?_map, find]
  cases (ps.flatMap Piece.entries)[i]? <;> rfl

/-! ## The words of an address load -/

private theorem high {n i : Nat} (h : n < 32) (hi : 5 ≤ i) : n.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (by decide) hi))

local macro "bits " high:term : tactic => `(tactic| (
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, BitVec.getLsbD_and, Nat.testBit_or,
    Nat.testBit_shiftLeft]
  rename_i i hi
  interval_cases i <;> simp [$high:term, Nat.testBit_eq_decide_div_mod_eq]))

theorem adrp_fields (q : BitVec 21) {n : Nat} (h : n < 32) :
    BitVec.ofNat 32 (0x90000000 ||| n) ||| (q.setWidth 32 <<< 29) ||| ((q.setWidth 32 >>> 2) <<< 5) =
      1#1 ++ q.extractLsb' 0 2 ++ 0b10000#5 ++ q.extractLsb' 2 19 ++ BitVec.ofNat 5 n := by
  apply BitVec.eq_of_getLsbD_eq
  intros
  bits (fun i => high (i := i) h)

theorem adr_fields (q : BitVec 21) {n : Nat} (h : n < 32) :
    BitVec.ofNat 32 (0x10000000 ||| n) ||| ((q.setWidth 32 &&& 3) <<< 29) ||| ((q.setWidth 32 >>> 2) <<< 5) =
      0#1 ++ q.extractLsb' 0 2 ++ 0b10000#5 ++ q.extractLsb' 2 19 ++ BitVec.ofNat 5 n := by
  apply BitVec.eq_of_getLsbD_eq
  intros
  bits (fun i => high (i := i) h)

theorem add_fields (p : BitVec 64) {n : Nat} (h : n < 32) :
    BitVec.ofNat 32 (0x91000000 ||| n <<< 5 ||| n) ||| ((p.setWidth 12).setWidth 32 <<< 10) =
      0b1001000100#10 ++ p.extractLsb' 0 12 ++ BitVec.ofNat 5 n ++ BitVec.ofNat 5 n := by
  apply BitVec.eq_of_getLsbD_eq
  intros
  bits (fun i => high (i := i) h)

theorem index_lt (r : Reg) : r.index < 32 := by cases r <;> decide

/-- The model's linker words are these. -/
theorem AddressWords.model {r : Reg} {pc p : BitVec 64} {w w' : BitVec 32}
    (h : AddressWords (.ofNat 5 r.index) pc p w w') : ArmPilot.AddressWords r pc p w w' := by
  have back (q : BitVec 21) : (q.signExtend 64).setWidth 21 = q := by
    ext i hi
    rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
    simp [hi, show i < 64 by omega]
  cases h with
  | relocated q reach =>
    have gap : delta pc p = q.signExtend 64 := by rw [delta, ← reach, BitVec.add_comm, BitVec.add_sub_cancel]
    have model : ArmPilot.AddressWords r pc p _ _ := .relocated (by rw [gap, back])
    rwa [gap, back, adrpWord, adrp_fields q (index_lt r), loWord, add_fields p (index_lt r)] at model
  | relaxed q reach =>
    have gap : p - (pc + 4) = q.signExtend 64 := by rw [← reach, BitVec.add_comm, BitVec.add_sub_cancel]
    have model : ArmPilot.AddressWords r pc p _ _ := .relaxed (by rw [gap, back])
    rwa [gap, back, adrWord, adr_fields q (index_lt r)] at model

/-! ## Code in an image -/

variable {im : Image}

theorem Piece.entries_length (a : Piece) : a.entries.length = a.size := by
  cases a <;> simp [entries, size]

theorem entries_length (ps : List Piece) : (ps.flatMap Piece.entries).length = (ps.map Piece.size).sum := by
  simp [List.length_flatMap, Piece.entries_length]

theorem holds_append {ps qs : List Piece} {p : BitVec 64} : im.Holds (ps ++ qs) p ↔
    im.Holds ps p ∧ im.Holds qs (p + .ofNat 64 (4 * (ps.map Piece.size).sum)) := by
  induction ps generalizing p with
  | nil => simp [Image.Holds]
  | cons a ps ih => simp only [List.cons_append, Image.Holds, ih, and_assoc, List.map_cons, List.sum_cons, Nat.mul_add,
      BitVec.ofNat_add, BitVec.add_assoc]

/-- A fact about the entries of each piece holds of all of them. A pair of
entries lies in one piece where the first is an ADRP. -/
theorem holds_plain {ps : List Piece} {p : BitVec 64} (h : im.Holds ps p) {i w : Nat}
    (at' : (ps.flatMap Piece.entries)[i]? = some (w, none)) :
    im.fetch (p + .ofNat 64 (4 * i)) = some (.ofNat 32 w) := by
  induction ps generalizing p i with
  | nil => simp at at'
  | cons a ps ih =>
    rw [List.flatMap_cons, List.getElem?_append, Piece.entries_length] at at'
    split at at'
    · cases a with
      | words ws =>
        simp only [Piece.entries, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq, and_true] at at'
        obtain ⟨v, at', rfl⟩ := at'
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact h.1 i v at'
      | address d s o => rcases i with _ | _ | i <;> simp [Piece.entries] at at'
      | call s => rcases i with _ | i <;> simp [Piece.entries] at at'
    · have rest := ih h.2 at'
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)] at rest

theorem holds_address {ps : List Piece} {p : BitVec 64} (h : im.Holds ps p) {i w off : Nat} {s : String}
    (hi : (ps.flatMap Piece.entries)[i]? = some (w, some ("R_AARCH64_ADR_PREL_PG_HI21", s, off))) :
    ∃ d : BitVec 5, w = 0x90000000 ||| d.toNat ∧ im.HoldsPiece (p + .ofNat 64 (4 * i)) (.address d s off) := by
  induction ps generalizing p i with
  | nil => simp at hi
  | cons a ps ih =>
    rw [List.flatMap_cons, List.getElem?_append, Piece.entries_length] at hi
    split at hi
    · cases a with
      | words ws => simp [Piece.entries] at hi
      | address d s o =>
        rcases i with _ | _ | i <;> simp [Piece.entries] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        exact ⟨d, rfl, by simpa using h.1⟩
      | call s => rcases i with _ | i <;> simp [Piece.entries] at hi
    · obtain ⟨d, eq, rest⟩ := ih h.2 hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)] at rest
      exact ⟨d, eq, rest⟩

theorem holds_call {ps : List Piece} {p : BitVec 64} (h : im.Holds ps p) {i w off : Nat} {s : String}
    (hi : (ps.flatMap Piece.entries)[i]? = some (w, some ("R_AARCH64_CALL26", s, off))) :
    im.HoldsPiece (p + .ofNat 64 (4 * i)) (.call s) := by
  induction ps generalizing p i with
  | nil => simp at hi
  | cons a ps ih =>
    rw [List.flatMap_cons, List.getElem?_append, Piece.entries_length] at hi
    split at hi
    · cases a with
      | words ws => simp [Piece.entries] at hi
      | address d s o => rcases i with _ | _ | i <;> simp [Piece.entries] at hi
      | call s =>
        rcases i with _ | i <;> simp [Piece.entries] at hi
        obtain ⟨-, rfl, -⟩ := hi
        simpa using h.1
    · have rest := ih h.2 hi
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)] at rest

/-- Code that an image holds is loaded as the model's lifts read it. -/
theorem Image.Holds.linked {ps : List Piece} {p : BitVec 64} (h : im.Holds ps p) :
    LinkedCode im.model (object ps) p where
  plain i w at' := by
    rw [object_site, Option.map_eq_some_iff] at at'
    obtain ⟨⟨v, r⟩, at', eq⟩ := at'
    obtain ⟨rfl, plain⟩ := Prod.mk.inj eq
    obtain rfl : r = none := Option.map_eq_none_iff.mp plain
    rw [pc_eq]
    exact holds_plain h at'
  address i d name off at' := by
    obtain ⟨at', -⟩ := at'
    rw [object_site, Option.map_eq_some_iff] at at'
    obtain ⟨⟨v, _ | ⟨t, s, o⟩⟩, at', eq⟩ := at'
    · simp at eq
    simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq, Rind.AArch64.Reloc.mk.injEq, true_and] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    obtain ⟨e, eq, w, w', words, lo, hi⟩ := holds_address h at'
    have same : e = .ofNat 5 d.index := by
      clear * - eq
      revert e
      cases d <;> decide
    subst same
    refine ⟨w, w', ?_, ?_, ?_⟩
    · rw [pc_eq]; exact words.model
    · rw [pc_eq]; exact lo
    · rw [pc_eq, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]; exact hi
  call i name at' := by
    rw [object_site, Option.map_eq_some_iff] at at'
    obtain ⟨⟨v, _ | ⟨t, s, o⟩⟩, at', eq⟩ := at'
    · simp at eq
    simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq, Rind.AArch64.Reloc.mk.injEq, true_and] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    rw [pc_eq]
    exact holds_call h at'

end rind.aarch64
