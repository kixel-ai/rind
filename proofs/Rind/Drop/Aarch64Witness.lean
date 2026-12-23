module
public import Rind.Drop.Aarch64Code
@[expose] public section

/-! `drops` holds vacuously of an image that loads nothing or a machine no
caller leaves, so here is an image that loads every proven function and the
wipe, and a machine at any symbol of it that is ready for any entry. -/

namespace Rind.Drop.AArch64
open VG ArmPilot ArmPilot.Routine

def zero : Object := Rind.AArch64.Zero.prog

def objects : List (String × Object) := code.map (fun f => (f.name, f.object)) ++ [(zeroName, zero)]

/-- Each object has a page to itself. -/
def symbol (name : String) : Addr :=
  (objects.findIdx? (·.1 == name)).elim 0 fun k => BitVec.ofNat 64 (4096 * k)

/-- The branch field a linker leaves at `q`. -/
def field (q : Addr) (name : String) : BitVec 26 := ((symbol name - q) >>> 2).setWidth 26

/-- `BL` for a call, and `B` for a jump. -/
def opcode (r : Rind.AArch64.Reloc) : BitVec 6 := if r.type = "R_AARCH64_CALL26" then 0b100101 else 0b000101

def image : Image where
  symbols := symbol
  fetch q := (objects[q.toNat / 4096]?).bind fun x => (site x.2 (q.toNat % 4096 / 4)).map fun
    | (w, none) => .ofNat 32 w
    | (_, some r) => opcode r ++ field q r.sym
  veneerAt _ := none
  ip0 _ := 0
  ip1 _ := 0
  nzcv _ := 0

theorem code_linked : code.all (fun f => (List.range f.words.length).all fun i =>
    let q := wordPc (symbol f.name) i
    match site f.object i with
    | some (w, none) => image.fetch q == some (.ofNat 32 w)
    | some (_, some r) => image.fetch q == some (opcode r ++ field q r.sym) &&
        q + (field q r.sym ++ 0#2).signExtend 64 == symbol r.sym
    | none => false) = true := by decide +kernel

theorem zero_linked : zero.emitted.any (fun (ws, rs) => rs.isEmpty &&
    (List.range ws.length).all fun i =>
      image.fetch (wordPc (symbol zeroName) i) == ws[i]?.map (BitVec.ofNat 32)) = true := by decide +kernel

/-- An object with no relocations is loaded where its words are. -/
theorem loaded_plain {c : Object} {ws : List Nat} {p : Addr} (emitted : c.emitted = some (ws, []))
    (ok : ∀ i w, ws[i]? = some w → image.fetch (wordPc p i) = some (.ofNat 32 w)) : LoadedCode image c p where
  plain i w h := by
    simp only [site, emitted, Option.bind_eq_bind, Option.bind_some, List.find?_nil, Option.bind_eq_some_iff] at h
    obtain ⟨v, at', eq⟩ := h
    obtain rfl : v = w := congrArg Prod.fst (Option.some.inj eq)
    exact ok i v at'
  address i d name off h := by
    have h := h.1
    simp only [site, emitted, Option.bind_eq_bind, Option.bind_some, List.find?_nil, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, eq⟩ := h
    exact absurd (congrArg Prod.snd (Option.some.inj eq)) (by simp)

theorem loaded : Loaded image code where
  funs f hf := by
    have ok := List.all_eq_true.mp code_linked f hf
    have at' {i x} (h : site f.object i = some x) : i ∈ List.range f.words.length := by
      simp only [site, Fun.object, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
      exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp h.choose_spec.1).1
    constructor
    · intro i w h
      have := List.all_eq_true.mp ok i (at' h)
      simp only [h, beq_iff_eq] at this
      exact this
    all_goals
      intro i name h
      have := List.all_eq_true.mp ok i (at' h)
      simp only [h, Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨_, this⟩
  zero := by
    obtain ⟨⟨ws, rs⟩, emitted, ok⟩ := Option.any_eq_true _ _ |>.mp zero_linked
    simp only [Bool.and_eq_true, List.isEmpty_iff] at ok
    obtain ⟨rfl, ok⟩ := ok
    refine loaded_plain emitted fun i w at' => ?_
    have := List.all_eq_true.mp ok i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at').1)
    rw [at', Option.map_some, beq_iff_eq] at this
    exact this

/-- A megabyte of stack below 0x300000, and the value at 0x100000. -/
def machine (pc : Addr) : Machine where
  x _ := 0x100000
  sp := 0x300000
  pc := pc
  nzcv := 0
  dit := false
  vl := .b128
  z _ := 0
  mem _ := 0

/-- Each entry is certified for a value that fits there. -/
theorem fits : entries.all (fun (e, room) => (certified e).any (·.2.size ≤ 16384) && room ≤ 4096) = true := by decide +kernel

/-- A drop of up to 16,384 bytes, with up to 4,096 of stack, may start at any symbol. -/
theorem ready {pc : Addr} {size room : Nat} (small : size ≤ 16384 ∧ room ≤ 4096) : Ready (machine pc) size room where
  aligned _ := (by decide : (0x300000 : BitVec 64).toNat % 16 = 0)
  apart x h := by
    change (x - 0x100000).toNat < size at h
    change ¬ (x - (0x300000 - BitVec.ofNat 64 room)).toNat < room
    bv_omega

end Rind.Drop.AArch64
