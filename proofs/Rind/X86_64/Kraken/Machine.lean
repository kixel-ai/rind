module
public import Rind.X86_64.Kraken.Link

/-!
# A machine and a site for an entry state

Every premise of a bound routine can be met at once. `machine_exists` builds
the Kraken machine a model state describes, `lay` a program of given
directives, and `Site.beside` links a text and the functions it calls one
after another, from the one symbol they name.
-/

@[expose] public section
namespace Rind.X86_64.Ground

/-- The memory that maps just the addresses `as`. -/
def image (m : VG.Mem) : List VG.Addr → DataMem
  | [] => ∅
  | a :: as => (image m as).insert a (.ofBitVec (m a))

theorem image_mem {m : VG.Mem} {as : List VG.Addr} {a : VG.Addr} (h : a ∈ as) : a ∈ image m as := by
  induction h with
  | head => exact Std.ExtHashMap.mem_insert_self
  | tail _ _ ih => exact Std.ExtHashMap.mem_insert.mpr (.inr ih)

theorem image_bytes (m : VG.Mem) (as : List VG.Addr) : Bytes m (image m as) := by
  induction as with
  | nil => intro a b h; simp [image] at h
  | cons a as ih =>
    intro x b h
    rw [image, Std.ExtHashMap.getElem?_insert] at h
    split at h
    · rename_i same
      cases h
      rw [eq_of_beq same]
    · exact ih x b h

/-- The registers of `s`, and its flags with the ones it leaves unknown clear. -/
def machine (s : Cpu) (d : DataMem) : MachineData where
  regs :=
    { rax := .ofBitVec (s.gpr .rax), rbx := .ofBitVec (s.gpr .rbx), rcx := .ofBitVec (s.gpr .rcx)
      rdx := .ofBitVec (s.gpr .rdx), rsi := .ofBitVec (s.gpr .rsi), rdi := .ofBitVec (s.gpr .rdi)
      rsp := .ofBitVec (s.gpr .rsp), rbp := .ofBitVec (s.gpr .rbp), r8 := .ofBitVec (s.gpr .r8)
      r9 := .ofBitVec (s.gpr .r9), r10 := .ofBitVec (s.gpr .r10), r11 := .ofBitVec (s.gpr .r11)
      r12 := .ofBitVec (s.gpr .r12), r13 := .ofBitVec (s.gpr .r13), r14 := .ofBitVec (s.gpr .r14)
      r15 := .ofBitVec (s.gpr .r15) }
  zmms :=
    let low r := s.zmm r
    let high r := s.zmmHiH r ++ s.ymmH r
    { zmm0 := low .xmm0, zmm1 := low .xmm1, zmm2 := low .xmm2, zmm3 := low .xmm3
      zmm4 := low .xmm4, zmm5 := low .xmm5, zmm6 := low .xmm6, zmm7 := low .xmm7
      zmm8 := low .xmm8, zmm9 := low .xmm9, zmm10 := low .xmm10, zmm11 := low .xmm11
      zmm12 := low .xmm12, zmm13 := low .xmm13, zmm14 := low .xmm14, zmm15 := low .xmm15
      zmm16 := high .xmm16, zmm17 := high .xmm17, zmm18 := high .xmm18, zmm19 := high .xmm19
      zmm20 := high .xmm20, zmm21 := high .xmm21, zmm22 := high .xmm22, zmm23 := high .xmm23
      zmm24 := high .xmm24, zmm25 := high .xmm25, zmm26 := high .xmm26, zmm27 := high .xmm27
      zmm28 := high .xmm28, zmm29 := high .xmm29, zmm30 := high .xmm30, zmm31 := high .xmm31 }
  status := ⟨s.cf.getD false, false, false, s.zf.getD false, s.sf.getD false, s.of.getD false⟩
  dmem := d

theorem machine_related (s : Cpu) (d : DataMem) : Related s (machine s d) where
  gpr r := by cases r <;> rfl
  zmm r := by cases r <;> rfl
  upper r := by cases r <;> rfl
  cf b h := by simp [machine, h]
  of b h := by simp [machine, h]
  zf b h := by simp [machine, h]
  sf b h := by simp [machine, h]

/-- Any state whose regions do not wrap describes some machine. -/
theorem machine_exists (s : State) (fits : ∀ r ∈ s.vg.rd ++ reach s, r.base.toNat + r.len ≤ 2 ^ 64) :
    ∃ k : MachineData, Matches s.vg k ∧ Mapped k.dmem s := by
  let as := (s.vg.rd ++ reach s).flatMap fun r => (List.range r.len).map fun i => r.base + BitVec.ofNat 64 i
  have mapped : Mapped (image s.vg.mem as) s := by
    refine ⟨fun r hr x hx => image_mem (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr
      ⟨(x - r.base).toNat, List.mem_range.mpr hx, ?_⟩⟩), fits⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact ⟨machine s.vg (image s.vg.mem as),
    { machine_related s.vg _ with bytes := image_bytes _ _, regions := mapped.regions }, mapped⟩

def Text.labels (T : Text) : List String := T.filterMap fun
  | .label n => some n
  | _ => none

/-- The bytes a text and its return take, one after another. -/
def Text.span (T : Text) : Nat := T.offset T.length + 1

/-! ## A program of given directives -/

/-- A directive takes the bytes Kraken gives it. -/
def Fits (d : Directive × Nat) : Prop := match d.1 with
  | .instr _ => 0 < d.2
  | .label _ => d.2 = 0
  | .byteArray a => a.size = d.2
  | .word n _ => n = d.2

instance : DecidablePred Fits := fun d => by unfold Fits; split <;> infer_instance

/-- The program that holds just these directives, each beside the bytes it takes. -/
abbrev lay (ds : List (Directive × Nat)) : Program := ds.map Prod.fst

section Lay
variable {start : Int64} {ds : List (Directive × Nat)}

@[implicit_reducible]
def lay.sizes (start : Int64) (ds : List (Directive × Nat)) : Kraken.Layout (lay ds) :=
  { start, instrSize := fun n => max 1 ((ds[n]?.map Prod.snd).getD 1), instrSize_pos := fun _ => by omega }

theorem lay.here (fits : ∀ d ∈ ds, Fits d) {n : Nat} {d : Directive × Nat} (h : ds[n]? = some d) :
    (lay ds)[n]? = some d.1 ∧ (letI := lay.sizes start ds; Kraken.Layout.size (p := lay ds) n = d.2) := by
  letI := lay.sizes start ds
  have at_ : (lay ds)[n]? = some d.1 := by simp only [lay, List.getElem?_map, h, Option.map_some]
  have fits := fits d (List.mem_of_getElem? h)
  refine ⟨at_, ?_⟩
  obtain ⟨j, size⟩ := d
  simp only [Kraken.Layout.size, at_]
  cases j with
  | instr => change max 1 ((ds[n]?.map Prod.snd).getD 1) = size; rw [h]; exact Nat.max_eq_right fits
  | label => exact Eq.symm fits
  | byteArray | word => exact fits

@[implicit_reducible]
def lay.layout (start : Int64) {ds : List (Directive × Nat)} (fits : ∀ d ∈ ds, Fits d)
    (small : (ds.map Prod.snd).sum < 2 ^ 64) (labels : (Kraken.Program.labels (lay ds)).Nodup) :
    Kraken.WellFormedLayout (lay ds) :=
  { lay.sizes start ds with
    no_overflow := by
      letI := lay.sizes start ds
      have all : ((lay ds).mapIdx fun i _ => Kraken.Layout.size (p := lay ds) i) = ds.map Prod.snd := by
        apply List.ext_getElem?; intro i
        simp only [List.getElem?_mapIdx, List.getElem?_map]
        cases h : ds[i]? with
        | none => simp [h]
        | some d => simp only [(lay.here fits h).1, Option.map_some, (lay.here fits h).2]
      change ((lay ds).mapIdx fun i _ => Kraken.Layout.size (p := lay ds) i).sum < 2 ^ 64
      rw [all]
      exact small
    unique_labels := labels }

end Lay

/-- A name is at the directive after its label. -/
theorem named {prog : Program} [Kraken.WellFormedLayout prog] {n : Nat} {name : String}
    (h : prog[n]? = some (.label name)) : (span prog (n + 1)).lower.toBitVec = addresses prog name := by
  letI := prog.toExecutable.labels
  have step : prog.toExecutable.program[n]? = some ⟨.label name, 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, h, Option.map_some, Kraken.Layout.size]
  rw [addresses, Kraken.Labels.label!_of_label?
    (Kraken.label?_eq_some_addrOf (findLabel Kraken.WellFormedLayout.unique_labels h))]
  simp only [span]
  rw [Kraken.Executable.addrOf_succ _ step]
  simp

/-! ## A routine beside the functions it calls -/

theorem directive_fits (p : Piece) : Fits (p.directive, p.size) := by
  have datum (size : Nat) : (Array.replicate (max 1 size) (0xCC : UInt8)).size = max 1 size :=
    Array.size_replicate
  have some_ (size : Nat) : 0 < max 1 size := by omega
  cases p <;> simp only [Piece.directive, Piece.code]
  case instr i size => cases form _ i <;> first | exact datum size | exact some_ size
  case jcc c to size => cases cc c <;> first | exact datum size | exact some_ size
  case label => rfl
  all_goals exact some_ _

/-- The directives of functions laid one after another, each after its name
and before its return, and the bytes each takes. -/
def laid : List (String × Text) → List (Directive × Nat)
  | [] => []
  | (name, T) :: fs => (.label name, 0) :: T.map (fun p => (p.directive, p.size)) ++
      (.instr (.regular .W64 .W64 .ret), 1) :: laid fs

theorem laid_fits (fs : List (String × Text)) : ∀ d ∈ laid fs, Fits d := by
  induction fs with
  | nil => exact fun _ h => nomatch h
  | cons f fs ih =>
    intro d h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h; exact directive_fits p
    · rcases List.mem_cons.mp h with rfl | h
      · exact Nat.one_pos
      · exact ih d h

theorem laid_labels (fs : List (String × Text)) :
    Kraken.Program.labels (lay (laid fs)) = fs.flatMap fun f => f.1 :: f.2.labels := by
  have one (T : Text) : Kraken.Program.labels (T.map Piece.directive) = T.labels := by
    simp only [Kraken.Program.labels, Text.labels, List.filterMap_map]
    congr 1
    funext p
    cases p <;> simp only [Function.comp, Piece.directive, Piece.code]
    case instr i _ => cases form _ i <;> rfl
    case jcc c _ _ => cases cc c <;> rfl
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons, ← ih, ← one]
    simp only [lay, laid, Kraken.Program.labels, List.map_cons, List.map_append, List.map_map, List.filterMap_cons,
      List.filterMap_append, List.cons_append, Function.comp_def]

theorem laid_size (fs : List (String × Text)) :
    ((laid fs).map Prod.snd).sum = (fs.map fun f => f.2.span).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have own : (f.2.map fun p => (p.directive, p.size)).map Prod.snd = f.2.map Piece.size := by rw [List.map_map]; rfl
    simp only [laid, List.cons_append, List.map_cons, List.map_append, List.sum_cons, List.sum_append, own, ih, Text.span,
      Text.offset, List.take_length]
    omega

/-- Whether every static the text loads needs no alignment. -/
def Text.unaligned (T : Text) : Bool := T.all fun
  | .instr i _ => alignment i == 1
  | _ => true

/-- Functions laid one after another are each at the address of their name. -/
theorem laid_sits {prog : Program} [Kraken.WellFormedLayout prog] : ∀ (fs : List (String × Text)) (k : Nat)
    (_ : ∀ n d, (laid fs)[n]? = some d → prog[k + n]? = some d.1 ∧ Kraken.Layout.size (p := prog) (k + n) = d.2)
    (_ : ∀ f ∈ fs, f.2.unaligned = true), ∀ f ∈ fs, Function prog f
  | [], _, _, _, _, h => nomatch h
  | (name, T) :: fs, k, here, plain, f, h => by
    have own {n} {p : Piece} (h : T[n]? = some p) : (laid ((name, T) :: fs))[n + 1]? = some (p.directive, p.size) := by
      have lt := (List.getElem?_eq_some_iff.mp h).1
      rw [laid, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (by simpa using lt), List.getElem?_map, h]; rfl
    have ret : (laid ((name, T) :: fs))[T.length + 1]? = some (.instr (.regular .W64 .W64 .ret), 1) := by
      rw [laid, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp
    have shift (n : Nat) : k + 1 + n = k + (n + 1) := by omega
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨k + 1, ⟨⟨fun h => ?_, fun h => ?_, fun {i size} h m _ => ?_⟩, ?_⟩, named (here 0 _ rfl).1⟩
      · rw [shift]; exact (here _ _ (own h)).1
      · rw [shift]; exact (here _ _ (own h)).2
      · rw [eq_of_beq (List.all_eq_true.mp (plain _ (.head _)) _ h), Nat.mod_one]
      · rw [shift]; exact (here _ _ ret).1
    · refine laid_sits fs (k + (T.length + 2)) (fun n d h => ?_) (fun f h => plain f (.tail _ h)) f h
      have := here (T.length + 2 + n) d (by
        rw [laid, List.cons_append, show T.length + 2 + n = T.length + 1 + n + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, show T.length + 1 + n - T.length = n + 1 by omega, List.getElem?_cons_succ]
        exact h)
      rwa [← Nat.add_assoc] at this

/-- The routine at the symbol it names, if any, and the functions it calls. -/
def Text.laid (T : Text) (N : Needs) (lib : Library) : List (String × Text) := (N.symbols.headD "", T) :: lib

/-- Whether a text and the functions it calls link one after another beside
the one symbol they name: they load no aligned static, and no two labels or
names are the same. -/
def Text.links (T : Text) (N : Needs) (lib : Library) : Bool :=
  let fs := T.laid N lib
  decide (N.symbols.length ≤ 1) && decide ((fs.map fun f => f.2.span).sum < 2 ^ 64) && fs.all (·.2.unaligned) &&
    decide (fs.flatMap fun f => f.1 :: f.2.labels).Nodup

/-- A linker may put such a routine right where its symbol starts, its return
next and its functions after that. -/
theorem Site.beside {T : Text} {N : Needs} {lib : Library} (syms : String → VG.Addr) (ok : T.links N lib = true) :
    ∃ S : Site N lib T, S.Returns ∧ ∀ n ∈ N.symbols, S.linkage.addr n = syms n := by
  simp only [Text.links, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨one, small⟩, plain⟩, labels⟩ := ok
  let start : Int64 := .ofBitVec (syms (N.symbols.headD ""))
  letI := lay.layout start (laid_fits (T.laid N lib)) (by rw [laid_size]; exact small) (by rw [laid_labels]; exact labels)
  have here n d (h : (Ground.laid (T.laid N lib))[n]? = some d) := lay.here (start := start) (laid_fits (T.laid N lib)) h
  have sits := laid_sits (prog := lay (Ground.laid (T.laid N lib))) (T.laid N lib) 0
    (fun n d h => by rw [Nat.zero_add]; exact here n d h) plain
  obtain ⟨k, whole, -⟩ := sits _ (.head _)
  refine ⟨⟨_, inferInstance, k, whole.toSits, fun f hf => sits f (.tail _ hf)⟩, whole, fun n hn => ?_⟩
  have own : n = N.symbols.headD "" := by
    match h : N.symbols with
    | [] => rw [h] at hn; cases hn
    | [m] => rw [h] at hn; exact List.mem_singleton.mp hn
    | _ :: _ :: _ => rw [h] at one; simp at one
  subst own
  have at_ := named (prog := lay (Ground.laid (T.laid N lib))) (n := 0) (here 0 _ rfl).1
  change addresses _ _ = _
  rw [← at_]
  have step : (lay (Ground.laid (T.laid N lib))).toExecutable.program[0]? = some ⟨.label (N.symbols.headD ""), 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, (here 0 _ rfl).1, Option.map_some, (here 0 _ rfl).2]
  simp only [span]
  rw [Kraken.Executable.addrOf_succ _ step, Kraken.Executable.addrOf_zero]
  refine (congrArg Int64.toBitVec (a₂ := start) ?_).trans (Int64.toBitVec_ofBitVec _)
  exact Int64.add_zero _

/-- A state a routine starts from that some machine is in. -/
structure Starts (Pre : State → Prop) (s : State) : Prop where
  pre : Pre s
  fits : ∀ r ∈ s.vg.rd ++ reach s, r.base.toNat + r.len ≤ 2 ^ 64

/-- info: 'Rind.X86_64.Ground.machine_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms machine_exists

end Rind.X86_64.Ground
