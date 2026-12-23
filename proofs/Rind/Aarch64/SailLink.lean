module
public import Rind.Aarch64.SailWitness
import VerifiedGarbage.Proof.Framework.Offset
@[expose] public section

/-!
# Linked images and machines for entry-state witnesses

An ABI rule transfers a postcondition shown of every loaded machine, so a call
that no loaded machine can enter would transfer any. `linked` is an image that
holds the given objects with rind's relocations resolved, and `machineAt` is a
machine at one of them, so a witness only has to choose registers and memory.
The model keeps code apart from data, so the static tables at 1024 overlap no
instruction.
-/

namespace ArmPilot.Routine
open VG Rind.AArch64

/-- Object `k` has 16 KiB to itself. -/
def loadAddr (k : Nat) : Addr := BitVec.ofNat 64 (16384 * k)

/-- An object's symbol is its address. Any other symbol is a table, at 1024. -/
def symbol (objects : List (String × Object)) (f : String) : Addr :=
  (objects.findIdx? (·.1 == f)).elim 1024 loadAddr

/-- The word a linker leaves at `q`. -/
def resolve (symbols : String → Addr) (q : Addr) : Nat × Option Reloc → BitVec 32
  | (w, none) => .ofNat 32 w
  | (w, some r) =>
    let target := symbols r.sym + BitVec.ofNat 64 r.addend
    if r.type = "R_AARCH64_CALL26" then 0b100101#6 ++ ((target - q) >>> 2).setWidth 26
    else if r.type = "R_AARCH64_ADR_PREL_PG_HI21" then
      let field := (delta q target).setWidth 21
      .ofNat 32 w ||| (field.setWidth 32 <<< 29) ||| ((field.setWidth 32 >>> 2) <<< 5)
    else .ofNat 32 w ||| ((target.setWidth 12).setWidth 32 <<< 10)

def linked (objects : List (String × Object)) : Image where
  symbols := symbol objects
  fetch q := (objects[q.toNat / 16384]?).bind fun x =>
    (site x.2 (q.toNat % 16384 / 4)).map (resolve (symbol objects) q)
  veneerAt _ := none
  ip0 _ := 0
  ip1 _ := 0
  nzcv _ := 0

/-- Every object encodes, fits in 16 KiB, and is in reach of the others. -/
def fits (objects : List (String × Object)) : Bool :=
  decide (objects.length < 64) && objects.all fun x => x.2.emitted.any fun (ws, rs) =>
    decide (ws.length ≤ 4096) && rs.all (·.addend < 4096)

variable {objects : List (String × Object)} {k : Nat} {x : String × Object}

theorem index_lt (ok : fits objects) (at' : objects[k]? = some x) : k < 64 := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact Nat.lt_trans (List.getElem?_eq_some_iff.mp at').1 ok.1

theorem site_fits (ok : fits objects) (at' : objects[k]? = some x) {i w r} (h : site x.2 i = some (w, r)) :
    i < 4096 ∧ ∀ rel, r = some rel → rel.addend < 4096 := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true] at ok
  have ok := ok.2 x (List.mem_of_getElem? at')
  obtain ⟨⟨ws, rs⟩, code⟩ : ∃ e, x.2.emitted = some e := by
    cases code : x.2.emitted with
    | none => simp [code] at ok
    | some e => exact ⟨e, rfl⟩
  simp only [code, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  simp only [site, code, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨v, at', eq⟩ := h
  refine ⟨Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at').1 ok.1, fun rel hr => ?_⟩
  exact ok.2 rel (List.mem_of_find?_eq_some ((congrArg Prod.snd (Option.some.inj eq)).trans hr))

theorem pc_nat (hk : k < 64) {i : Nat} (hi : i ≤ 4096) : (wordPc (loadAddr k) i).toNat = 16384 * k + 4 * i := by
  rw [pc_eq, loadAddr, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

theorem symbol_nat (ok : fits objects) (f : String) :
    (symbol objects f).toNat ≤ 16384 * 63 ∧ (symbol objects f).toNat % 4 = 0 := by
  unfold symbol
  cases h : objects.findIdx? (·.1 == f) with
  | none => decide
  | some k =>
    have lt : k < 64 := index_lt ok (List.getElem?_eq_getElem (List.findIdx?_eq_some_iff_getElem.mp h).1)
    simp only [Option.elim_some, loadAddr, BitVec.toNat_ofNat]
    omega

theorem linked_fetch (ok : fits objects) (at' : objects[k]? = some x) {i w r} (h : site x.2 i = some (w, r)) :
    (linked objects).fetch (wordPc (loadAddr k) i) = some (resolve (symbol objects) (wordPc (loadAddr k) i) (w, r)) := by
  have hi := (site_fits ok at' h).1
  have nat := pc_nat (index_lt ok at') (Nat.le_of_lt hi)
  change (objects[(wordPc (loadAddr k) i).toNat / 16384]?).bind _ = _
  rw [nat, show (16384 * k + 4 * i) / 16384 = k by omega, at', Option.bind_some]
  rw [show (16384 * k + 4 * i) % 16384 / 4 = i by omega, h, Option.map_some]

theorem extend_eq {x : BitVec 64} {m : Nat} {y : BitVec m} (h : y.toInt = x.toInt) : y.signExtend 64 = x := by
  rw [BitVec.signExtend, h, BitVec.ofInt_toInt]

theorem linked_code (ok : fits objects) (at' : objects[k]? = some x) :
    LinkedCode (linked objects) x.2 (loadAddr k) where
  plain i w h := linked_fetch ok at' h
  address i d f off h := by
    have fit := (site_fits ok at' h.1).2 _ rfl
    have hi := (site_fits ok at' h.2).1
    have hk := index_lt ok at'
    have pc := pc_nat hk (i := i) (by omega)
    have sym := (symbol_nat ok f).1
    refine ⟨_, _, .relocated ?_, linked_fetch ok at' h.1, linked_fetch ok at' h.2⟩
    apply extend_eq
    change ((delta (wordPc (loadAddr k) i) (symbol objects f + BitVec.ofNat 64 off)).setWidth 21).toInt =
      (delta (wordPc (loadAddr k) i) (symbol objects f + BitVec.ofNat 64 off)).toInt
    generalize e : delta (wordPc (loadAddr k) i) (symbol objects f + BitVec.ofNat 64 off) = z
    have hz : z.toNat < 2^20 ∨ 2^64 - 2^20 ≤ z.toNat := by
      rw [← e, delta]
      dsimp only at fit
      bv_omega
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
    split <;> split <;> omega
  call i f h := by
    have hi := (site_fits ok at' h).1
    have hk := index_lt ok at'
    have pc := pc_nat hk (Nat.le_of_lt hi)
    have sym := symbol_nat ok f
    refine ⟨_, linked_fetch ok at' h, ?_⟩
    change _ + (((symbol objects f + 0 - wordPc (loadAddr k) i) >>> 2).setWidth 26 ++ 0#2).signExtend 64 =
      symbol objects f
    rw [show symbol objects f + 0 = symbol objects f from BitVec.add_zero _]
    generalize wordPc (loadAddr k) i = q at *
    generalize symbol objects f = t at *
    have gap : (((t - q) >>> 2).setWidth 26 ++ 0#2).signExtend 64 = t - q := by
      apply extend_eq
      generalize e : t - q = z
      have hz : z.toNat % 4 = 0 ∧ (z.toNat < 2^20 ∨ 2^64 - 2^20 ≤ z.toNat) := by bv_omega
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_append, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
        Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero]
      split <;> split <;> omega
    rw [gap]
    bv_omega

/-- A machine at object `k` in the state `s`. -/
def machineAt (k : Nat) (s : State) : Machine := { rind.aarch64.machineOf s with pc := loadAddr k }

theorem machineAt_related (k : Nat) (s : State) : RindRelated s (machineAt k s) :=
  have h := rind.aarch64.machineOf_related s
  ⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, h.mem⟩, h.fp⟩

/-- The symbols of an unnamed object linked alone, which leave every table at 1024. -/
def tables : String → Addr := symbol [("", ⟨none⟩)]

/-- A machine at an object linked alone, in any state with its symbols. -/
theorem linked_alone {c : Object} (ok : fits [("", c)]) (s : State) (syms : s.vg.syms = tables) :
    ∃ im a, LoadedCode im c a.pc ∧ RindRelated s a ∧ s.vg.syms = im.symbols :=
  ⟨linked [("", c)], machineAt 0 s, (linked_code (k := 0) ok rfl).toLoadedCode, machineAt_related 0 s, syms⟩

/-- A short enough block of plain instructions links alone. -/
theorem plain_fits {is : List Instr} (ok : (is.mapM plainWord).any (·.length ≤ 4096)) :
    fits [("", inlineObject (.block is))] := by
  cases h : is.mapM plainWord with
  | none => simp [h] at ok
  | some ws => simpa [fits, inlineObject, plain_layout h, h] using ok

/-- Ordered ranges that do not wrap are apart, either way round. -/
theorem ordered {r₁ r₂ : Region} (h : r₁.base.toNat + r₁.len ≤ r₂.base.toNat)
    (h' : r₂.base.toNat + r₂.len ≤ 2 ^ 64) : r₁.Disjoint r₂ ∧ r₂.Disjoint r₁ :=
  have d := Offset.disjoint_of_le h h'
  ⟨d, fun a h₂ h₁ => d a h₁ h₂⟩

end ArmPilot.Routine
