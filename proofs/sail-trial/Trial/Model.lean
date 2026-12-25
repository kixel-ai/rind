module
public import Trial.EndToEnd
public import Trial.Start
public import Trial.Uncalled
@[expose] public section

/-! The assumptions of `El0` can be met, whichever addresses a process may use: this gives functions
that meet them all. An access anywhere else faults. Nothing depends on this file; without it the
theorems could be vacuous. -/
namespace Trial.Model
open Armv9 Register
open ArmPilot (Machine)

/-- A process's memory. -/
class Memory where
  /-- The byte an address names. As on Linux, it may ignore an address's top byte. -/
  byte : BitVec 64 → BitVec 64
  loads : BitVec 64 → Prop
  stores : BitVec 64 → Prop
  one {a b} : loads a ∨ stores a → loads b ∨ stores b → byte a = byte b → a = b
  /-- The addresses asked for before the run. -/
  before : BitVec 64 → Prop

/-- The bytes, and the addresses asked for. -/
abbrev Kept := (BitVec 64 → BitVec 8) × List (BitVec 64)
instance : Sail.Outside where State := Kept
instance : Uncalled := refused
section
variable [Memory]

/-- An address the process may use. -/
abbrev Own (a : BitVec 64) : Prop := Memory.loads a ∨ Memory.stores a

open Classical in
noncomputable def loadFrom (a : BitVec 64) (n : Nat) : Armv9.SailM (BitVec (8 * n)) := fun σ =>
  if Within Memory.loads a n then .ok (ArmPilot.readLE (fun p => σ.outside.1 (Memory.byte p)) a n) { σ with outside := (σ.outside.1, σ.outside.2 ++ [a]) }
  else sailThrow (.Error_Undefined ()) σ

open Classical in
noncomputable def storeTo (a : BitVec 64) (n : Nat) (v : BitVec (8 * n)) : Armv9.SailM Unit := fun σ =>
  if Within Memory.stores a n then
    .ok () { σ with outside := (fun b => if h : ∃ i < n, Memory.byte (a + .ofNat 64 i) = b then v.extractLsb' (8 * h.choose) 8 else σ.outside.1 b, σ.outside.2 ++ [a]) }
  else sailThrow (.Error_Undefined ()) σ

noncomputable instance : Hooks where
  Mem_read a n _ := do return (← loadFrom a n).setWidth _
  Mem_set a n _ v := storeTo a n (v.setWidth _)
  Mem_read__1 a n _ _ := do
    let lo ← loadFrom a (n / 2)
    let hi ← loadFrom (a + .ofNat 64 (n / 2)) (n / 2)
    return (hi ++ lo).setWidth _
  Mem_set__1 a n _ _ v := do
    storeTo a (n / 2) (v.setWidth _)
    storeTo (a + .ofNat 64 (n / 2)) (n / 2) ((v >>> (8 * (n / 2))).setWidth _)
  NewAccDesc t := pure { (default : AccessDescriptor) with acctype := t }
  BRBEBranch _ _ _ := pure ()
  SPEBranch _ _ _ _ := pure ()

instance : Cpu where
  loads := Memory.loads
  stores := Memory.stores
  Holds s mem trace := (∀ a, Own a → s.1 (Memory.byte a) = mem a) ∧ s.2 = trace ∧ ∀ a ∈ trace, Memory.before a ∨ Own a
  has _ := true

theorem onlyMemory {σ : State} (r : Related σ m t) (h : Cpu.Holds o mem trace) : Related { σ with outside := o } { m with mem, trace } t :=
  let ⟨v, hold, rl⟩ := related_iff.mp r
  related_iff.mpr ⟨v, hold, { rl with memory := h }⟩

omit [Memory] in
theorem readLE_eq {mem mem' : BitVec 64 → BitVec 8} (h : ∀ i < n, mem (a + .ofNat 64 i) = mem' (a + .ofNat 64 i)) : ArmPilot.readLE mem a n = ArmPilot.readLE mem' a n := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [readLE_getLsbD, readLE_getLsbD, h _ (by omega)]

theorem loaded {a : BitVec 64} {n : Nat} (pos : 0 < n) (may : Within Memory.loads a n) : Refines Eq (loadFrom a n) (ArmPilot.Mem_read a n) := by
  intro σ m b m' r ok
  obtain ⟨mem, trace, own⟩ := r.memory
  cases ok
  refine ⟨_, _, ite_eq_left may, readLE_eq fun i h => mem _ (.inl (may i h)), onlyMemory r ⟨mem, by rw [trace], ?_⟩⟩
  intro x h
  rcases List.mem_append.mp h with h | h
  · exact own x h
  · have := may 0 pos
    rw [BitVec.add_zero] at this
    rw [List.mem_singleton.mp h]; exact .inr (.inl this)

theorem stored {a : BitVec 64} {n : Nat} {v} (pos : 0 < n) (small : n ≤ 16) (may : Within Memory.stores a n) : Refines Eq (storeTo a n v) (ArmPilot.Mem_set a n v) := by
  intro σ m b m' r ok
  obtain ⟨mem, trace, own⟩ := r.memory
  cases ok
  refine ⟨_, _, ite_eq_left may, rfl, onlyMemory r ⟨fun x hx => ?_, by rw [trace], ?_⟩⟩
  · dsimp only
    by_cases h : (x - a).toNat < n
    · have at_x : a + .ofNat 64 (x - a).toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have ex : ∃ i < n, Memory.byte (a + .ofNat 64 i) = Memory.byte x := ⟨_, h, by rw [at_x]⟩
      have same := Memory.one (.inr (may _ ex.choose_spec.1)) hx ex.choose_spec.2
      have : (x - a).toNat = ex.choose := by
        have := ex.choose_spec.1
        have e : x - a = .ofNat 64 ex.choose := by rw [← BitVec.add_sub_cancel (.ofNat 64 ex.choose) a, BitVec.add_comm _ a, same]
        rw [e, BitVec.toNat_ofNat]; omega
      rw [dite_eq_left ex, ite_eq_left h, this]
    · have no : ¬ ∃ i < n, Memory.byte (a + .ofNat 64 i) = Memory.byte x := by
        rintro ⟨i, hi, e⟩
        have := Memory.one (.inr (may _ hi)) hx e
        rw [← this, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at h; omega
      rw [dite_eq_right no, ite_eq_right h, mem x hx]
  · intro x h
    rcases List.mem_append.mp h with h | h
    · exact own x h
    · have := may 0 pos
      rw [BitVec.add_zero] at this
      rw [List.mem_singleton.mp h]; exact .inr (.inr this)

omit [Memory] in
theorem Within.halves {S : BitVec 64 → Prop} (h : Within S a (2 * n)) : Within S a n ∧ Within S (a + .ofNat 64 n) n :=
  ⟨fun i hi => h i (by omega), fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)⟩

noncomputable instance : El0 where
  Mem_read h may := by
    rw [← bind_pure (ArmPilot.Mem_read _ _)]
    exact (loaded (by simp at h; omega) may).bind fun x y h => .pure (by subst h; simp [Nat.mul_comm])
  Mem_set h may := stored (by simp at h; omega) (by simp at h; omega) may
  Mem_read_pair h may := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨l, r⟩ := Within.halves may
    rcases h with rfl | rfl
    all_goals
      refine (loaded (by decide) l).bind fun lo _ e => (loaded (by decide) r).bind fun hi _ e' => .pure ?_
      subst e e'
      constructor <;> simp only [Nat.reduceMul, Nat.reduceDiv] <;> bv_decide
  Mem_set_pair h may := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨l, r⟩ := Within.halves may
    rcases h with rfl | rfl <;> exact (stored (by decide) (by decide) l).bind fun _ _ _ => stored (by decide) (by decide) r
  NewAccDesc := .pure rfl
  BRBEBranch := .pure trivial
  SPEBranch := .pure trivial

end

theorem withX_other (q : Register) (ne : q ∉ gprs) : ∀ n, withX x v n q = v q
  | 0 => rfl
  | n + 1 => (upd_ne (gpr_ne ne n)).trans (withX_other q ne n)
theorem withX_own (h : i < n) (le : n ≤ 31) : withX x v n (gpr i) = cast (gprType i).symm (x i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst e; exact upd_self
    · exact (upd_ne fun c => e (congrArg Fin.val (gpr_inj ⟨n, by omega⟩ ⟨i, by omega⟩ c)).symm).trans (ih (by omega) (by omega))
theorem load_get (v : Values) (r : Register) : ∀ rs, r ∈ rs → (load v rs).get? r = some (v r)
  | [], h => by cases h
  | q :: rs, h => by
    show ((load v rs).insert q (v q)).get? r = _
    rw [Std.ExtDHashMap.get?_insert]
    by_cases e : q = r
    · subst e; simp
    · simp only [beq_iff_eq, e, dite_false]
      exact load_get v r rs (by cases h with | head => exact absurd rfl e | tail _ h => exact h)
theorem all (r : Register) : r ∈ allRegisters := by cases r <;> decide

attribute [local irreducible] allRegisters in
theorem held [Memory] (v : Values) (c o) : Held v (⟨load v allRegisters, c, o⟩ : State) := fun r => load_get v r _ (all r)

theorem hasAll (f : Feature) : feat (settingsOf l) f = true := by
  have : (Functions.num_of_Feature f).nat! < 259 := by cases f <;> decide
  unfold feat
  rw [getElem!_pos (settingsOf l .FeatureImpl : Vector Bool 259) _ this]
  exact Vector.getElem_replicate ..

theorem settled [Memory] (l : ArmPilot.VL) : Settings (settingsOf l) l where
  size := by show (2048 : Int) ∈ _; decide
  vl := by cases l <;> rfl
  a64 := by simp [aa64, hasAll]
  fp := by cases l <;> rfl
  little := by cases l <;> rfl
  gcs := by cases l <;> rfl
  extensions f _ := hasAll f
  sve _ := by cases l <;> rfl

set_option maxHeartbeats 1000000 in
theorem butX_setting : ∀ r, setting r = true → valuesButX m r = settingsOf m.vl r := by
  intro r; cases r <;> first | exact fun h => absurd h (by decide) | exact fun _ => rfl
theorem setting_gpr : ∀ r, setting r = true → r ∉ gprs := by intro r; cases r <;> decide

variable [Memory]

open Classical in
/-- Every state of the slice has a related state of Sail's. -/
theorem related (m : Machine) (asked : ∀ a ∈ m.trace, Memory.before a) : ∃ σ, Related σ m := by
  have other (q : Register) (ne : q ∉ gprs) := withX_other (x := m.x) (v := valuesButX m) q ne 31
  refine ⟨⟨load (valuesOf m) allRegisters, fun _ p => match p with | .bool => false | .int => 0 | .fin _ => 0 | .bitvector _ => 0, (fun b => if h : ∃ a, Own a ∧ Memory.byte a = b then m.mem h.choose else 0, m.trace)⟩,
    related_iff.mpr ⟨valuesOf m, held _ _ _, ?_⟩⟩
  exact {
    memory := ⟨fun a own => by
      have ex : ∃ x, Own x ∧ Memory.byte x = Memory.byte a := ⟨a, own, rfl⟩
      show dite _ _ _ = _
      rw [dite_eq_left ex, Memory.one ex.choose_spec.1 own ex.choose_spec.2], rfl, fun a h => .inl (asked a h)⟩
    x := fun i h => by rw [valuesOf, withX_own (by omega) (by omega)]; simp
    sp := other _ (by decide)
    pc := other _ (by decide)
    taken := other _ (by decide)
    z := fun i => by
      rw [valuesOf, other ._Z (by decide)]
      show (Vector.ofFn fun i : Fin 32 => m.z i : Vector (BitVec 2048) 32)[i].setWidth _ = _
      simp
    flags := by
      rw [valuesOf, other .PSTATE (by decide)]
      show (m.nzcv.extractLsb' 3 1 ++ m.nzcv.extractLsb' 2 1 ++ m.nzcv.extractLsb' 1 1 ++ m.nzcv.extractLsb' 0 1 : BitVec 4) = m.nzcv
      bv_decide
    dit := by rw [valuesOf, other .PSTATE (by decide)]; rfl
    here := by constructor <;> rw [valuesOf, other .PSTATE (by decide)] <;> rfl
    settings := (settled m.vl).frame fun r h => (other r (setting_gpr r h)).trans (butX_setting r h) }

/-- Whoever proves an `OnSail` chooses `pcs` and `z`, but only the true ones will do: here the CPU has
every extension, so nothing chosen makes a premise false, and Sail really runs through `pcs` to `z`.
That holds for each `Memory` with the addresses the claim names, also one that ends there. -/
theorem pinned {fetch : BitVec 64 → Option (BitVec 32)} {loads stores : BitVec 64 → Prop} {a z : Machine} {pcs : List (BitVec 64)}
    (h : OnSail fetch loads stores a pcs z) (code : ∀ p w, fetch p = some w → p.toNat < 2 ^ 55) (low : z.pc.toNat < 2 ^ 55)
    (l : ∀ p, loads p → Memory.loads p) (s : ∀ p, stores p → Memory.stores p) (asked : ∀ p ∈ a.trace, Memory.before p) :
    ∃ (σ σ' : State) (t : Bool), Related σ a ∧ sailRuns fetch pcs.length σ = .ok pcs σ' ∧ Related σ' z t :=
  let ⟨σ, r⟩ := related a asked
  let ⟨σ', t, run, r'⟩ := h code low (fun _ _ _ _ _ _ _ => rfl) l s σ false r
  ⟨σ, σ', t, r, run, r'⟩

omit [Memory] in
/-- So a run that leaves the addresses a claim names has no proof: where nothing else can be used, all
that `z` says was asked for since `a` is there. -/
theorem stays {fetch : BitVec 64 → Option (BitVec 32)} {loads stores : BitVec 64 → Prop} {a z : Machine} {pcs : List (BitVec 64)}
    (h : OnSail fetch loads stores a pcs z) (code : ∀ p w, fetch p = some w → p.toNat < 2 ^ 55) (low : z.pc.toNat < 2 ^ 55) :
    ∀ p ∈ z.trace, p ∈ a.trace ∨ loads p ∨ stores p :=
  let _ : Memory := { byte := id, loads, stores, one := fun _ _ e => e, before := (· ∈ a.trace) }
  let ⟨_, _, _, _, _, r⟩ := pinned h code low (fun _ h => h) (fun _ h => h) fun _ h => h
  r.memory.2.2

/-- Here each function of `Uncalled` fails, and every word the slice accepts still runs: none is called. -/
theorem noneCalled (w : BitVec 32) : Agrees w := agrees w

end Trial.Model
