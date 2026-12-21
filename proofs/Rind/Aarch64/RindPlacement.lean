module
public import Rind.Aarch64.SailImage

/-! # Placement of RindIsa functions from emitted words and ELF relocations -/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- Word offsets relative to the function entry, with wrapping PC arithmetic. -/
def wordPc (p : Addr) : Nat → Addr
  | 0 => p
  | i+1 => wordPc p i + 4

theorem pc_eq (p : Addr) (i : Nat) : wordPc p i = p + BitVec.ofNat 64 (4*i) := by
  induction i with
  | zero => simp [wordPc]
  | succ i ih => rw [wordPc, ih, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem wordPc_dest (p : Addr) (i j : Nat) :
    wordPc p i + BitVec.ofInt 64 (4 * ((j : Int) - i)) = wordPc p j := by
  rw [pc_eq, pc_eq, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add,
    show ((4 * i : Nat) : Int) + 4 * ((j : Int) - i) = ((4 * j : Nat) : Int) by omega,
    BitVec.ofInt_natCast]

/-- The object word and relocation at the corresponding byte offset. -/
def site (c : Prog isa) (i : Nat) : Option (Nat × Option Reloc) := do
  let (ws, rs) ← function c
  return (← ws[i]?, rs.find? (·.off == 4*i))

/-- Both halves of the address refer to the same symbol and addend. -/
abbrev AddressAt (c : Prog isa) (i : Nat) (d : AArch64.Reg) (name : String) (off : Nat) : Prop :=
    site c i = some (0x90000000 ||| d.index, some ⟨4*i, "R_AARCH64_ADR_PREL_PG_HI21", name, off⟩) ∧
    site c (i+1) = some (0x91000000 ||| d.index <<< 5 ||| d.index,
      some ⟨4*i+4, "R_AARCH64_ADD_ABS_LO12_NC", name, off⟩)

/-- Image obligations for plain code and static addresses, independent of calls. -/
structure LoadedCode (im : Image) (c : Prog isa) (p : Addr) : Prop where
  plain : ∀ i w, site c i = some (w, none) → im.fetch (wordPc p i) = some (.ofNat 32 w)
  address : ∀ i (d : AArch64.Reg) name off,
    AddressAt c i d name off →
    let a := im.symbols name + BitVec.ofNat 64 off
    let page := delta (wordPc p i) a
    (page.setWidth 21).signExtend 64 = page ∧
      im.fetch (wordPc p i) = some (adrpWord d (page.setWidth 21)) ∧
      im.fetch (wordPc p (i+1)) = some (loWord d (a.setWidth 12))

variable {im : Image} {c : Prog isa} {p r : Addr}

theorem LoadedCode.word (h : LoadedCode im c p) {i : Nat} {ins : Instr} {is : List Instr} {w : Nat}
    (enc : ins.encode = some [w]) (fits : w < 2^32) (obj : site c i = some (w, none))
    (rest : Placed im is (wordPc p (i+1)) r) : Placed im (ins :: is) (wordPc p i) r :=
  .word (by rw [enc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]) (h.plain i w obj) rest

def LoadedCode.test (h : LoadedCode im c p) (cond : Cond) (i j : Nat)
    (reach : -2^18 ≤ (j : Int) - i ∧ (j : Int) - i < 2^18)
    (obj : site c i = (branchWord cond ((j : Int) - i)).map (·, none)) :
    Linked.Test im cond (wordPc p i) (wordPc p j) := by
  refine ⟨_, reach, ?_, wordPc_dest p i j⟩
  simp only [branchWord, ite_eq_left reach, Option.map_some] at obj ⊢
  exact h.plain _ _ obj

def LoadedCode.edge (h : LoadedCode im c p) (i j : Nat)
    (reach : -2^25 ≤ (j : Int) - i ∧ (j : Int) - i < 2^25)
    (obj : site c i = (jumpWord ((j : Int) - i)).map (·, none)) :
    Linked.Edge im (wordPc p i) (wordPc p j) := by
  refine ⟨_, reach, ?_, wordPc_dest p i j⟩
  simp only [jumpWord, ite_eq_left reach, Option.map_some] at obj ⊢
  exact h.plain _ _ obj

theorem LoadedCode.adr (h : LoadedCode im c p) {i d name off is}
    (obj : AddressAt c i d name off) (rest : Placed im is (wordPc p (i+2)) r) :
    Placed im (.adrOffset d name off :: is) (wordPc p i) r := by
  obtain ⟨fits, hi, lo⟩ := h.address i d name off obj
  exact .address fits hi lo (by rw [wordPc, wordPc, BitVec.add_assoc] at rest; exact rest)

theorem LoadedCode.sym (h : LoadedCode im c p) {i d name is}
    (obj : AddressAt c i d name 0) (rest : Placed im is (wordPc p (i+2)) r) :
    Placed im (.vg (.adrSym d name) :: is) (wordPc p i) r := by
  have a := h.address i d name 0 obj
  have eq : im.symbols name + BitVec.ofNat 64 0 = im.symbols name := BitVec.add_zero _
  simp only [eq] at a
  exact .symbol a.1 a.2.1 a.2.2
    (by rw [wordPc, wordPc, BitVec.add_assoc] at rest; exact rest)

/-- The word after a block checked against the object, including both sites
of each ADRP/ADD address load. Single words must fit and have no relocation. -/
def blockEnd (c : Prog isa) : List Instr → Nat → Option Nat
  | [], i => some i
  | ins :: is, i =>
    match ins with
    | .vg (.adrSym d name) => if AddressAt c i d name 0 then blockEnd c is (i+2) else none
    | .adrOffset d name off => if AddressAt c i d name off then blockEnd c is (i+2) else none
    | _ =>
      match ins.encode with
      | some [w] => if w < 2^32 ∧ site c i = some (w, none) then blockEnd c is (i+1) else none
      | _ => none

theorem LoadedCode.block (h : LoadedCode im c p) {is : List Instr} {i j : Nat}
    (ok : blockEnd c is i = some j) : Layout im (.block is) (wordPc p i) (wordPc p j) := by
  apply Layout.block
  induction is generalizing i with
  | nil =>
    simp only [blockEnd, Option.some.injEq] at ok
    subst ok
    exact .nil _
  | cons ins is ih =>
    unfold blockEnd at ok
    split at ok
    · split at ok
      · next obj => exact h.sym obj (ih ok)
      · contradiction
    · split at ok
      · next obj => exact h.adr obj (ih ok)
      · contradiction
    · split at ok
      · rename_i w enc
        split at ok
        · next fits => exact h.word enc fits.1 fits.2 (ih ok)
        · contradiction
      · contradiction

def FunctionAt (im : Image) (c : Prog isa) (p : Addr) : Prop :=
  ∃ r, Layout im c p r ∧ im.fetch r = some (.ofNat 32 AArch64.retWord)

theorem LoadedCode.finish (h : LoadedCode im c p) (i : Nat)
    (obj : site c i = some (AArch64.retWord, none))
    (body : Layout im c (wordPc p 0) (wordPc p i)) : FunctionAt im c p :=
  ⟨_, body, h.plain _ _ obj⟩

/-- A conditional branch at word `i` to word `j`. -/
def testAt (c : Prog isa) (cond : Cond) (i j : Nat) : Bool :=
  decide (-2^18 ≤ (j : Int) - i ∧ (j : Int) - i < 2^18) &&
    decide (site c i = (branchWord cond ((j : Int) - i)).map (·, none))

/-- An unconditional jump at word `i` to word `j`. -/
def edgeAt (c : Prog isa) (i j : Nat) : Bool :=
  decide (-2^25 ≤ (j : Int) - i ∧ (j : Int) - i < 2^25) &&
    decide (site c i = (jumpWord ((j : Int) - i)).map (·, none))

/-- The empty arm of a conditional skip. -/
def skips : Prog isa → Bool
  | .block [] => true
  | _ => false

/-- The word after a call-free subprogram placed at word `i` of the emitted
function `c`: blocks without padding, loops tested at their tail, branches
skipping one arm, and two-armed branches with the taken arm last. Calls,
shared entries and padding fail. -/
def placeAt (c : Prog isa) : Prog isa → Nat → Option Nat
  | .block is, i => blockEnd c is i
  | .seq a b, i => (placeAt c a i).bind (placeAt c b)
  | .loop body cond, i => (placeAt c body i).bind fun k =>
    if testAt c cond k i then some (k + 1) else none
  | .ite cond t e, i => (placeAt c e (i + 1)).bind fun k =>
    if skips t then (if testAt c cond i k then some k else none)
    else (placeAt c t (k + 1)).bind fun j =>
      if testAt c cond i (k + 1) && edgeAt c k j then some j else none
  | _, _ => none

theorem LoadedCode.place (h : LoadedCode im c p) {d : Prog isa} {i j : Nat}
    (ok : placeAt c d i = some j) : Layout im d (wordPc p i) (wordPc p j) := by
  induction d generalizing i j with
  | block is => exact h.block ok
  | seq a b left right =>
    obtain ⟨k, l, r⟩ := Option.bind_eq_some_iff.mp ok
    exact .seq (left l) (right r)
  | loop body cond inner =>
    obtain ⟨k, run, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · next test =>
      obtain rfl := Option.some.inj ok
      simp only [testAt, Bool.and_eq_true, decide_eq_true_eq] at test
      exact .loop (inner run) (h.test cond k i test.1 test.2)
    · contradiction
  | ite cond t e taken other =>
    replace ok := Option.bind_eq_some_iff.mp ok
    obtain ⟨k, run, ok⟩ := ok
    have rest : Layout im e (wordPc p (i + 1)) (wordPc p k) := other run
    split at ok
    · next skip =>
      obtain rfl : t = .block [] := by
        cases t with
        | block is => cases is <;> simp_all [skips]
        | _ => simp [skips] at skip
      split at ok
      · next test =>
        obtain rfl := Option.some.inj ok
        simp only [testAt, Bool.and_eq_true, decide_eq_true_eq] at test
        exact .branch (h.test cond i k test.1 test.2) (.block (.nil _)) rest
      · contradiction
    · obtain ⟨j', arm, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · next checks =>
        obtain rfl := Option.some.inj ok
        simp only [testAt, edgeAt, Bool.and_eq_true, decide_eq_true_eq] at checks
        exact .branch (h.test cond i (k+1) checks.1.1 checks.1.2) (taken arm)
          (.exit rest (h.edge k j' checks.2.1 checks.2.2))
      · contradiction
  | call | frame | icall => simp [placeAt] at ok

/-- The emitted function places `c` and ends in RET. -/
def placed (c : Prog isa) : Bool :=
  match placeAt c c 0 with
  | some n => decide (site c n = some (AArch64.retWord, none))
  | none => false

theorem LoadedCode.function (h : LoadedCode im c p) (ok : placed c) : FunctionAt im c p := by
  unfold placed at ok
  split at ok
  · next n body => exact h.finish n (of_decide_eq_true ok) (h.place body)
  · contradiction

end ArmPilot.Routine
