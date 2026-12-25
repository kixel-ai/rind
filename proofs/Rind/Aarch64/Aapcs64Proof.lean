module
public import Rind.CallDescProof
public import Rind.Aarch64.Aapcs64
public import Rind.Aarch64.Asm
public import Rind.Aarch64.SailCall
public import Rind.Aarch64.SailWitness
@[expose] public section

/-! Every description has a possible entry state, a machine loaded with its
code and statics in that state, and a possible result. A proof's own register
frame gives the rule's, and its Sail contract the constant time that
`#check_spec_boundary` asks of a call. -/

open VG VG.AArch64 ArmPilot ArmPilot.Routine rind.abi
open rind.aarch64.asm (S I)
namespace rind.aarch64.aapcs64

variable {α : Type} [Layout α] (d : CallDesc α)

/-! ## A possible entry -/

theorem refMuts_map {ρ σ : Type} (f : ρ → σ) (g : σ → Addr) (l : List (ρ × Arg)) :
    refMuts (l.map (Prod.map f id)) g = refMuts l (g ∘ f) := by
  induction l with
  | nil => rfl
  | cons a l ih => obtain ⟨r, a⟩ := a; cases a <;> simp_all [refMuts]

theorem refs_map {ρ σ : Type} (f : ρ → σ) (g : σ → Addr) (l : List (ρ × Arg)) :
    refs (l.map (Prod.map f id)) g = refs l (g ∘ f) := by
  induction l with
  | nil => rfl
  | cons a l ih => obtain ⟨r, a⟩ := a; cases a <;> simp_all [refs]

theorem CallDesc.refMuts_linked (g : String ⊕ Reg → Addr) :
    refMuts (d.tables.map (Prod.map .inl id) ++ d.args.map (Prod.map .inr id)) g = refMuts d.args (g ∘ .inr) := by
  rw [← refMuts_map Sum.inr, refMuts, List.filterMap_append]
  exact (congrArg (· ++ _) (List.filterMap_eq_nil_iff.mpr (by rintro _ h; simp [tables] at h; grind))).trans
    (List.nil_append _)

/-- The statics as shared operands below the arguments, named by their symbols. -/
def CallDesc.linked : Operands (String ⊕ Reg) α where
  args := d.tables.map (Prod.map .inl id) ++ d.args.map (Prod.map .inr id)
  stack := d.stack
  clobbers := []
  regs := by
    simp only [List.map_append, List.map_map, tables]
    refine List.nodup_append'.mpr ⟨?_, ?_, ?_⟩
    · simpa [Function.comp_def] using d.symbols.map Sum.inl_injective
    · simpa [Function.comp_def] using d.regs.map Sum.inr_injective
    · simp [List.disjoint_left]
  fits := by
    have fits := d.fits
    have room := d.room
    have sizes : ((d.tables.map (Prod.map (Sum.inl (β := Reg)) id)).map (·.2.room)).sum =
        (d.statics.map (·.2.length)).sum := by simp [tables, Function.comp_def, Arg.room]
    have rooms : ((d.args.map (Prod.map (Sum.inr (α := String)) id)).map (·.2.room)).sum =
        (d.args.map (·.2.room)).sum := by simp [Function.comp_def]
    rw [List.map_append, List.sum_append, sizes, rooms]
    rcases d.near with none | near
    · simpa [none] using fits
    · omega
  onto m g := by
    obtain ⟨r, h⟩ := d.onto m (g ∘ .inr)
    exact ⟨r, h.trans (congrArg _ (d.refMuts_linked g).symm)⟩

theorem held_satisfiable : ∃ g m syms, Held d g (BitVec.ofNat 64 d.stack) m syms ∧
    ∀ s, d.statics.any (·.1 == s) → (syms s).toNat ≤ 2 ^ 31 := by
  obtain ⟨g, m, ⟨args, owned, shared⟩, near⟩ := d.linked.passed_near
  have reads : refs d.linked.args g = refs d.tables (g ∘ .inl) ++ refs d.args (g ∘ .inr) := by
    rw [← refs_map Sum.inl, ← refs_map Sum.inr, refs, CallDesc.linked, List.filterMap_append]
    rfl
  have own : d.linked.owned g (BitVec.ofNat 64 d.linked.stack) = d.owned (g ∘ .inr) (BitVec.ofNat 64 d.stack) :=
    congrArg _ (d.refMuts_linked g)
  rw [reads] at shared
  rw [own] at owned shared
  refine ⟨g ∘ .inr, m, g ∘ .inl, ⟨⟨fun a ha => ?_, owned, fun r hr => ?_⟩, ?_, fun t ht => ?_, fun r hr => ?_,
    fun l hl r hr => ?_⟩, ?_⟩
  · exact args (Prod.map .inr id a) (List.mem_append_right _ (List.mem_map_of_mem ha))
  · exact shared r (List.mem_append_right _ hr)
  · have := d.aligned
    have := d.fits.1
    rw [BitVec.toNat_ofNat]
    omega
  · exact args (Prod.map .inl id t) (List.mem_append_left _ (List.mem_map_of_mem ht))
  · exact shared r (List.mem_append_left _ hr)
  · refine lt_of_le_of_lt (near d.linked.args [] (List.append_nil _).symm r ?_) (lt_of_eq_of_lt ?_ (d.below l hl))
    · rw [reads, CallDesc.linked, d.refMuts_linked]
      rcases List.mem_append.mp hr with hr | hr <;> simp [hr]
    · simp [CallDesc.linked, CallDesc.tables, Function.comp_def, Arg.room, Nat.add_assoc]
  · intro s h
    obtain ⟨⟨s, bs⟩, hs, e⟩ := List.any_eq_true.mp h
    obtain rfl := eq_of_beq e
    have := near _ _ rfl ⟨g (.inl s), bs.length⟩ (List.mem_append_left _ (List.mem_filterMap.mpr
      ⟨(.inl s, .ref bs), List.mem_map.mpr ⟨(s, .ref bs), List.mem_map.mpr ⟨_, hs, rfl⟩, rfl⟩, rfl⟩))
    have reach := d.near.resolve_left (List.ne_nil_of_mem hs)
    refine (Nat.le_add_right _ _).trans (this.trans (le_trans (le_of_eq ?_) reach))
    simp [CallDesc.linked, CallDesc.tables, Function.comp_def, Arg.room]

/-- A machine loaded with the code is in an entry state. -/
theorem entry_satisfiable {code : Object} (loads : Loads code d.statics) : ∃ s, Entry d s ∧
    LoadedCode (imageOf s.vg.syms code) code (machineOf s).pc ∧ RindRelated s (machineOf s) := by
  obtain ⟨g, m, syms, held, near⟩ := held_satisfiable d
  obtain ⟨⟨ws, rs⟩, emitted, ok⟩ := (Option.any_eq_true ..).mp loads
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  let s : S := { x29 := 0, vg := {
    gpr := g, sp := BitVec.ofNat 64 d.stack, mem := m, syms
    rd := refs d.args g ++ refs d.tables syms, wr := d.owned g (BitVec.ofNat 64 d.stack) } }
  exact ⟨s, ⟨held, rfl, rfl⟩, imageOf_loaded emitted ok.1 fun r hr => ⟨(ok.2 r hr).1, near _ (ok.2 r hr).2⟩,
    machineOf_related s⟩

theorem sail_possible {rust : Aeneas.Std.Result α} {code : Prog I} {loads : Loads code d.statics} :
    (∃ s, (d.sail rust code loads).entry s ∧ ∃ im a, LoadedCode im code a.pc ∧ RindRelated s a ∧
      s.vg.syms = im.symbols) ∧ ∀ s u, ∃ r, (d.sail rust code loads).output s u r := by
  obtain ⟨s, entry, loaded, rel⟩ := entry_satisfiable d loads
  exact ⟨⟨s, entry, _, _, loaded, rel, rfl⟩, fun _ _ => d.returned_satisfiable _ _⟩

theorem sailBlock_possible {rust : Aeneas.Std.Result α} {code : Prog I} {loads : Loads (inlineObject code) d.statics} :
    (∃ s, (d.sailBlock rust code loads).entry s ∧ ∃ im a, LoadedCode im (inlineObject code) a.pc ∧
      RindRelated s a ∧ s.vg.syms = im.symbols) ∧ ∀ s u, ∃ r, (d.sailBlock rust code loads).output s u r := by
  obtain ⟨s, entry, loaded, rel⟩ := entry_satisfiable d loads
  exact ⟨⟨s, entry, _, _, loaded, rel, rfl⟩, fun _ _ => d.returned_satisfiable _ _⟩

theorem sailBlockUsize_possible {d : CallDesc Unit} {rust : Aeneas.Std.Result Aeneas.Std.Usize} {code : Prog I}
    {reg : AArch64.Reg} {loads : Loads (inlineObject code) d.statics} :
    (∃ s, (d.sailBlockUsize rust code reg loads).entry s ∧ ∃ im a, LoadedCode im (inlineObject code) a.pc ∧
      RindRelated s a ∧ s.vg.syms = im.symbols) ∧ ∀ s u, ∃ r, (d.sailBlockUsize rust code reg loads).output s u r := by
  obtain ⟨s, entry, loaded, rel⟩ := entry_satisfiable d loads
  refine ⟨⟨s, entry, _, _, loaded, rel, rfl⟩, fun _ u => ?_⟩
  by_cases zero : u.vg.gpr reg = 0
  · exact ⟨0#usize, iff_of_true rfl zero⟩
  · exact ⟨1#usize, iff_of_false (by simp) zero⟩

theorem words_possible {rust : Aeneas.Std.Result α} {code : Object} {loads : Loads code d.statics} {abi} :
    (∃ s, (d.words rust code loads abi).entry s ∧ LoadedCode s.image code s.cpu.pc) ∧
      ∀ s u, ∃ r, (d.words rust code loads abi).output s u r := by
  obtain ⟨s, entry, loaded, rel⟩ := entry_satisfiable d loads
  have gpr : ((machineOf s).x ·.index) = s.vg.gpr := funext rel.gpr
  refine ⟨⟨⟨imageOf s.vg.syms code, machineOf s⟩, ⟨loaded, ?_⟩, loaded⟩, fun _ _ => d.returned_satisfiable _ _⟩
  change Held d ((machineOf s).x ·.index) s.vg.sp s.vg.mem s.vg.syms
  rw [gpr]
  exact entry.toHeld

/-! ## A proof's own frame and contract -/

variable {d} in
/-- The code may change every register its proof says it does. -/
theorem Frame.of {s u : S} {vs : List VReg} {gs : List Reg} (h : asm.Frame s u vs gs) (hg : ∀ r ∈ gs, r ∈ d.clobbers)
    (hv : ∀ r ∈ vs, r ∈ d.vectors) (low : ∀ r ∈ preservedV, r ∉ vs)
    (mem : Outside (d.owned s.vg.gpr s.vg.sp) s.vg.mem u.vg.mem) : Frame d s u where
  gpr r hr := h.gpr r fun m => hr (hg r m)
  v r hr := h.v r fun m => hr (hv r m)
  low r hr := by rw [h.v r (low r hr)]
  rest := Prod.ext h.sp (Prod.ext h.x29 (congrArg Prod.fst h.others))
  mem := mem

variable {d} in
/-- As `Frame.of`, for a function whose proof states AAPCS64's own obligations. -/
theorem Frame.of_abi {s u : S} (clobbers : d.clobbers = volatile) (vectors : d.vectors = volatileV)
    (h : abiPreserved s.vg u.vg) (x29 : u.x29 = s.x29) (dit : u.vg.dit = s.vg.dit)
    (mem : Outside (d.owned s.vg.gpr s.vg.sp) s.vg.mem u.vg.mem) : Frame d s u where
  gpr r hr := h.1 r (by rw [clobbers] at hr; revert hr; cases r <;> decide)
  v r hr := absurd (by rw [vectors]; cases r <;> decide) hr
  low := h.2.2
  rest := Prod.ext h.2.1 (Prod.ext x29 dit)
  mem := mem

/-- The two runs may differ in what `Pre` quantifies, such as a key. -/
theorem _root_.ArmPilot.Routine.SailContract.constant_time {code : Prog I} {Pub : S → S → Prop} {β : Type}
    {Pre : β → S → Prop} {Post : β → S → S → Prop} (h : SailContract code Pub Pre Post) :
    SailCT code (fun s => ∃ x, Pre x s) Pub := by
  intro im a b s u loaded pc ⟨x, pre⟩ ⟨y, pre'⟩ pub rel rel' sym sym'
  obtain ⟨pcs, data, x, y, _, _, run, run', _, _, _, _, link, link', log, log'⟩ :=
    h.2 loaded pc pre pre' pub rel rel' sym sym'
  exact ⟨pcs, data, x, y, run, run', link.trans (rel.gpr .x30), link'.trans (rel'.gpr .x30), log, log'⟩

end rind.aarch64.aapcs64
