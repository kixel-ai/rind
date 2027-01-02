module
public import Rind.Drop.Aarch64Tagged
public import Rind.Drop.HeapWitness
@[expose] public section

/-! The drop theorems hold vacuously of an image that loads nothing, an
allocator that breaks its contract or a machine no caller leaves, so here is an
image that loads every proven function, the wipe and a `__rust_dealloc`, and a
machine that is ready for each drop with a value that owns every block the drop
may free, and with the static data that the drop reads. -/

namespace Rind.Drop.AArch64.Witness
open VG ArmPilot ArmPilot.Routine

def zero : Object := Rind.AArch64.Zero.prog

/-- A `__rust_dealloc` that only returns. -/
def deallocRet : Fun := { name := deallocName, words := [0xd65f03c0] }

def objects : List (String × Object) :=
  all.map (fun f => (f.name, f.object)) ++ [(zeroName, zero), (deallocName, deallocRet.object)]

/-- Each object has a page to itself, whose second half is a function's jump table. -/
def symbol (name : String) : Addr :=
  match objects.findIdx? (·.1 == name) with
  | some k => BitVec.ofNat 64 (4096 * k)
  | none => (all.findIdx? (·.data == name)).elim 0 fun k => BitVec.ofNat 64 (4096 * k + 2048)

def pages (q : Addr) (name : String) : Addr := delta q (symbol name)

/-- What a linker leaves at `q`: a branch's distance in words, or the halves of
the distance in pages and the offset that the switch adds up in `x9`. -/
def word (q : Addr) : Nat × Option Rind.AArch64.Reloc → BitVec 32
  | (w, none) => .ofNat 32 w
  | (_, some r) =>
    if r.type = "R_AARCH64_ADR_PREL_PG_HI21" then adrpWord .x9 ((pages q r.sym).setWidth 21)
    else if r.type = "R_AARCH64_ADD_ABS_LO12_NC" then loWord .x9 ((symbol r.sym).setWidth 12)
    else (if r.type = "R_AARCH64_CALL26" then 0b100101#6 else 0b000101#6) ++ ((symbol r.sym - q) >>> 2).setWidth 26

def image : Image where
  symbols := symbol
  fetch q := (objects[q.toNat / 4096]?).bind fun x => (site x.2 (q.toNat % 4096 / 4)).map (word q)
  veneerAt _ := none
  ip0 _ := 0
  ip1 _ := 0
  nzcv _ := 0

/-- A symbol is in reach of what refers to it. -/
def reaches (q : Addr) : Nat × Option Rind.AArch64.Reloc → Bool
  | (_, none) => true
  | (w, some r) =>
    if r.type = "R_AARCH64_ADR_PREL_PG_HI21" then
      w == 0x90000009 && ((pages q r.sym).setWidth 21).signExtend 64 == pages q r.sym
    else r.type == "R_AARCH64_ADD_ABS_LO12_NC" ||
      q + (((symbol r.sym - q) >>> 2).setWidth 26 ++ 0#2).signExtend 64 == symbol r.sym

theorem all_linked : all.all (fun f => (List.range f.words.length).all fun i =>
    let q := wordPc (symbol f.name) i
    (site f.object i).any fun x => image.fetch q == some (word q x) && reaches q x) = true := by decide +kernel

theorem zero_linked : zero.emitted.any (fun (ws, rs) => rs.isEmpty &&
    (List.range ws.length).all fun i =>
      image.fetch (wordPc (image.symbols zeroName) i) == ws[i]?.map (BitVec.ofNat 32)) = true := by decide +kernel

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

theorem x9_of {d : AArch64.Reg} : 0x90000000 ||| d.index = 0x90000009 → d = .x9 := by cases d <;> decide

theorem loaded_all : Loaded image all where
  funs f hf := by
    have ok := List.all_eq_true.mp all_linked f hf
    have at' {i x} (h : site f.object i = some x) : image.fetch (wordPc (symbol f.name) i) = some (word (wordPc (symbol f.name) i) x) ∧
        reaches (wordPc (symbol f.name) i) x = true := by
      have lt : i < f.words.length := by
        simp only [site, Fun.object, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
        exact (List.getElem?_eq_some_iff.mp h.choose_spec.1).1
      have := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
      simpa only [h, Option.any_some, Bool.and_eq_true, beq_iff_eq] using this
    constructor
    · exact fun i w h => (at' h).1
    · exact fun i name h => ⟨_, (at' h).1, beq_iff_eq.mp (at' h).2⟩
    · exact fun i name h => ⟨_, (at' h).1, beq_iff_eq.mp (at' h).2⟩
    · intro i d name ⟨hi, lo⟩
      obtain ⟨fetch, reach⟩ := at' hi
      simp only [reaches, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at reach
      obtain rfl : d = .x9 := x9_of reach.1
      exact ⟨_, _, .relocated reach.2, fetch, (at' lo).1⟩
  zero := by
    obtain ⟨⟨ws, rs⟩, emitted, ok⟩ := Option.any_eq_true _ _ |>.mp zero_linked
    simp only [Bool.and_eq_true, List.isEmpty_iff] at ok
    obtain ⟨rfl, ok⟩ := ok
    refine loaded_plain emitted fun i w at' => ?_
    have := List.all_eq_true.mp ok i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at').1)
    rw [at', Option.map_some, beq_iff_eq] at this
    exact this

theorem loaded {part : List Fun} (sub : ∀ f ∈ part, f ∈ all) : Loaded image part where
  funs f hf := loaded_all.funs f (sub f hf)
  zero := loaded_all.zero

section
-- Which functions these are says nothing here.
attribute [local irreducible] plainCode hpkeShared boxCode hpkeKeyDrop hpkePublicDrop hpkeOnly keyPairDrop keyPairOnly

theorem code_all (f : Fun) (h : f ∈ code) : f ∈ all := List.mem_append_right _ h
theorem enum_all (f : Fun) (h : f ∈ enumCode) : f ∈ all :=
  (List.mem_append.mp h).elim (List.mem_append_left _ <| List.mem_append_left _ ·) (code_all f)
theorem hpke_all (f : Fun) (h : f ∈ hpkeCode) : f ∈ all := by
  rcases List.mem_append.mp h with h | h
  · exact (List.mem_append.mp h).elim (List.mem_append_left _ <| List.mem_append_right _ ·)
      (code_all f <| List.mem_append_left _ <| List.mem_append_right _ ·)
  · exact code_all f (List.mem_append_right _ h)
end

/-- It never reuses a block, and needs no stack. -/
def env : Env := ⟨leaky, 0⟩

theorem frees : Frees image env := by
  intro a L c pc _ _ _ _ _ _ _ _ _
  have fetch : image.fetch a.pc = some 0xd65f03c0 := by
    rw [pc]
    decide +kernel
  obtain ⟨pcs, z, path, rfl⟩ := runs (.step a (· = { a with pc := a.x 30 }) ⟨_, _, fetch, step_ret rfl a, rfl⟩ fun _ h => .done _ h)
  exact ⟨pcs, _, path, ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, trivial, fun _ _ _ => rfl⟩

/-- A value of that shape above the first megabyte, which has the jump tables. -/
def memory (sh : Shape) : VG.Mem := fun x =>
  if x.toNat < 0x100000 then ((all[x.toNat / 4096]?).bind fun f => f.table[x.toNat % 4096 - 2048]?).elim 0 (.ofNat 8)
  else owned sh x

/-- A megabyte of stack below 0x300000, and the value at 0x100000. -/
def machine (sh : Shape) (pc : Addr) : Machine where
  x _ := valueAt
  sp := 0x300000
  pc := pc
  nzcv := 0
  dit := false
  vl := .b128
  z _ := 0
  mem := memory sh

/-- Each jump table's place in the first megabyte. -/
theorem tables_placed : all.zipIdx.all (fun (f, j) => f.table.length ≤ 2048 && f.table.all (· < 256) && j < 240 &&
    (f.table.isEmpty || symbol f.data == BitVec.ofNat 64 (4096 * j + 2048))) = true := by decide +kernel

-- Nothing below computes these.
attribute [local irreducible] all symbol

theorem ready {sh : Shape} {pc : Addr} {room : Nat} (ok : sh.placed = true) (small : room ≤ 4096) :
    Ready (machine sh pc) sh env (fun _ => False) room ∧ Statics image all (machine sh pc) sh env (fun _ => False) room ∧
      ∀ b ∈ sh.blocks, sh.Has (memory sh) valueAt b := by
  have same (x : Addr) (h : 0x100000 ≤ x.toNat) : memory sh x = owned sh x := by
    rw [memory, ite_eq_right (by omega)]
  have own := Shape.owned_ready (scratch := Below 0x300000 (room + 0)) same ok rfl fun x hx => by
    unfold Below at hx
    unfold valueAt
    bv_omega
  have size := Shape.placed_size ok
  have low {x : Addr} (h : x.toNat < 0x100000) :
      sh.Fixed leaky (fun _ => False) (Below 0x300000 (room + 0)) (memory sh) valueAt x := by
    refine ⟨fun s => ?_, nofun, fun v => ?_, fun b hb hx => ?_⟩
    · unfold Below at s
      bv_omega
    · replace v := Nat.lt_of_lt_of_le v size
      unfold valueAt at v
      bv_omega
    · obtain ⟨_, k, _, is, le⟩ := own.2 b hb.mem
      change (x - Cell.start _).toNat < _ at hx
      rw [is] at hx
      replace hx := Nat.lt_of_lt_of_le hx le
      unfold blockAt at hx
      bv_omega
  refine ⟨⟨fun _ => (by decide : (0x300000 : BitVec 64).toNat % 16 = 0), own.1⟩, ⟨fun f hf i k h => ?_⟩,
    fun b hb => (own.2 b hb).1⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
    have placed := List.all_eq_true.mp tables_placed (f, j) (List.mk_mem_zipIdx_iff_getElem?.mpr hj)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff, beq_iff_eq] at placed
    obtain ⟨⟨⟨short, bytes⟩, few⟩, is⟩ := placed
    have lt := (List.getElem?_eq_some_iff.mp h).1
    have is := is.resolve_left fun nil => by simp [nil] at lt
    have at' : (symbol f.data + BitVec.ofNat 64 i).toNat = 4096 * j + 2048 + i := by
      rw [is]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine ⟨?_, bytes k (List.mem_of_getElem? h), low (by rw [show image.symbols f.data = symbol f.data from rfl, at']; omega)⟩
    change memory sh (symbol f.data + BitVec.ofNat 64 i) = _
    rw [memory, at', ite_eq_left (by omega), show (4096 * j + 2048 + i) / 4096 = j by omega, hj,
      show (4096 * j + 2048 + i) % 4096 - 2048 = i by omega, Option.bind_some, h]
    rfl

theorem statics {part : List Fun} (sub : ∀ f ∈ part, f ∈ all) {a : Machine} {sh : Shape} {room : Nat}
    (h : Statics image all a sh env (fun _ => False) room) : Statics image part a sh env (fun _ => False) room :=
  ⟨fun f hf => h.jumps f (sub f hf)⟩

/-- Each entry's blocks can all be there. -/
theorem fits : entries.all (fun e => e.room ≤ 4096 && Rind.Drop.aarch64.all fun g =>
    g.name != e.glue || (shape e.glue g.size).placed) = true := by decide +kernel

/-- Each entry drops a value that owns every block the entry may free. -/
theorem dropped {e : Entry} (he : e ∈ entries) : ∃ g ∈ Rind.Drop.aarch64, g.name = e.glue ∧
    let sh := shape e.glue g.size
    (∀ b ∈ sh.blocks, sh.Has (memory sh) valueAt b) ∧ ∃ pcs z, image.Runs (machine sh (symbol e.symbol)) pcs z ∧
      Dropped (machine sh (symbol e.symbol)) sh env (fun _ => False) e.room valueAt g.zeroed z := by
  obtain ⟨g, hg, name, drop⟩ := drops (loaded code_all) frees (by decide) he
  have ok := List.all_eq_true.mp fits e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
  have := ready (pc := symbol e.symbol) ((ok.2 g hg).resolve_left (· name)) ok.1
  exact ⟨g, hg, name, this.2.2, drop _ _ this.1 rfl⟩

theorem hpke_fits : (List.range 5).all (fun d => (List.range 5).all fun e => (hpkeKeyShape (some d) e).placed) = true := by decide +kernel

/-- An HPKE private key's drops one that has both of the tags' halves. -/
theorem dropped_hpke {d e : Nat} (hd : d < 5) (he : e < 5) :
    let sh := hpkeKeyShape (some d) e
    let a := machine sh (symbol "drop_hpke_private_key")
    (∀ b ∈ sh.blocks, sh.Has (memory sh) valueAt b) ∧
      ∃ pcs z, image.Runs a pcs z ∧ Dropped a sh env (fun _ => False) 128 valueAt 688 z := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp hpke_fits d (List.mem_range.mpr hd)) e (List.mem_range.mpr he)
  have := ready (pc := symbol "drop_hpke_private_key") (room := 128) ok (by decide)
  exact ⟨this.2.2, drops_hpke (loaded hpke_all) frees (by decide) hd he this.1 (statics hpke_all this.2.1) rfl⟩

theorem hpke_public_fits : (List.range 5).all (fun e => (hpkeKeyShape none e).placed) = true := by decide +kernel

/-- A standalone public key of each tag has an instance of the drop theorem. -/
theorem dropped_hpke_public {e : Nat} (he : e < 5) :
    let sh := hpkeKeyShape none e
    let a := machine sh (symbol "drop_hpke_public_key")
    (∀ b ∈ sh.blocks, sh.Has (memory sh) valueAt b) ∧
      ∃ pcs z, image.Runs a pcs z ∧ Dropped a sh env (fun _ => False) 128 valueAt 312 z := by
  have ok := List.all_eq_true.mp hpke_public_fits e (List.mem_range.mpr he)
  have := ready (pc := symbol "drop_hpke_public_key") (room := 128) ok (by decide)
  exact ⟨this.2.2, drops_hpke_public (loaded hpke_all) frees (by decide) he this.1 (statics hpke_all this.2.1) rfl⟩

theorem enums_fit : aarch64Enums.all (fun e => e.variants.all fun v => (List.range' v.lo (v.hi + 1 - v.lo)).all fun t =>
    (e.shape table v t).placed) = true := by decide +kernel

/-- An enum's drops one that is each of its variants. -/
theorem dropped_enum {e : Enum} (he : e ∈ aarch64Enums) {v : Variant} (hv : v ∈ e.variants) {t : Nat} (ht : v.lo ≤ t ∧ t ≤ v.hi) :
    let sh := e.shape table v t
    let a := machine sh (symbol ("drop_" ++ e.name))
    (∀ b ∈ sh.blocks, sh.Has (memory sh) valueAt b) ∧
      ∃ pcs z, image.Runs a pcs z ∧ Dropped a sh env (fun _ => False) 80 (v.payload e (memory sh) valueAt) v.span z := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp enums_fit e he) v hv) t
    (List.mem_range'_1.mpr ⟨ht.1, by omega⟩)
  have := ready (pc := symbol ("drop_" ++ e.name)) (room := 80) ok (by decide)
  exact ⟨this.2.2, drops_enum (loaded enum_all) frees (by decide) he hv ht this.1 (statics enum_all this.2.1) rfl⟩

end Rind.Drop.AArch64.Witness
