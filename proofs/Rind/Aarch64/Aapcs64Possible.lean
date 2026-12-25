module
public import Rind.Aarch64.Aapcs64Proof
public import Rind.Aarch64.CallBoundary
@[expose] public section

/-!
# Every call has an entry state and a result

A rule over a call that no machine could enter would transfer any postcondition
(https://github.com/kixel-ai/rind/issues/2552). `CallDesc.possible` links the
code and its callees at address 0, puts the statics and the arguments above the
stack, and so gives every description an entry state. A function returns to address
0, so that its run also ends below 2^55, above which `Trial.OnSail` says nothing.
-/

open VG ArmPilot ArmPilot.Routine rind.abi
namespace rind.aarch64

/-! ## Linking -/

/-- The words a linker leaves for a piece at word `k`, in an image at address 0. -/
def Piece.link (symbols : String → BitVec 64) (k : Nat) : Piece → List (BitVec 32)
  | .words ws => ws
  | .address d symbol offset =>
    let p := symbols symbol + .ofNat 64 offset
    let q := ((p >>> 12) - (BitVec.ofNat 64 (4 * k) >>> 12)).setWidth 21
    [1#1 ++ q.extractLsb' 0 2 ++ 0b10000#5 ++ q.extractLsb' 2 19 ++ d,
      0b1001000100#10 ++ p.extractLsb' 0 12 ++ d ++ d]
  | .call symbol => [0b100101#6 ++ ((symbols symbol - .ofNat 64 (4 * k)) >>> 2).setWidth 26]

def link (symbols : String → BitVec 64) : List Piece → Nat → List (BitVec 32)
  | [], _ => []
  | a :: ps, k => a.link symbols k ++ link symbols ps (k + a.size)

/-- The piece's symbols are in reach of code in the first 128 MiB. -/
def Piece.Near (symbols : String → BitVec 64) : Piece → Prop
  | .words _ => True
  | .address _ symbol offset => (symbols symbol).toNat + offset < 2 ^ 32
  | .call symbol => ∃ t < 2 ^ 25, symbols symbol = .ofNat 64 (4 * t)

theorem Piece.link_length (symbols k) (a : Piece) : (a.link symbols k).length = a.size := by
  cases a <;> rfl

theorem link_size (symbols) (ps : List Piece) (k) : (link symbols ps k).length = (ps.map Piece.size).sum := by
  induction ps generalizing k with
  | nil => rfl
  | cons a ps ih => rw [link, List.length_append, Piece.link_length, ih]; rfl

theorem page_reach {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 27) :
    (y >>> 12) + (((x >>> 12) - (y >>> 12)).setWidth 21).signExtend 64 = x >>> 12 := by
  rw [extend_eq (x := (x >>> 12) - (y >>> 12)), BitVec.add_comm, BitVec.sub_add_cancel]
  have hx : (x >>> 12).toNat < 2 ^ 20 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hy : (y >>> 12).toNat < 2 ^ 15 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  generalize x >>> 12 = a at hx
  generalize y >>> 12 = b at hy
  have diff : (a - b).toNat < 2 ^ 20 ∨ 2 ^ 64 - 2 ^ 20 ≤ (a - b).toNat := by bv_omega
  generalize a - b = z at diff
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  split <;> split <;> omega

theorem call_reach {t k : Nat} (ht : t < 2 ^ 25) (hk : k < 2 ^ 25) :
    BitVec.ofNat 64 (4 * k) + ((((BitVec.ofNat 64 (4 * t) - BitVec.ofNat 64 (4 * k)) >>> 2).setWidth 26) ++
      0#2).signExtend 64 = BitVec.ofNat 64 (4 * t) := by
  rw [extend_eq (x := BitVec.ofNat 64 (4 * t) - BitVec.ofNat 64 (4 * k)), BitVec.add_comm, BitVec.sub_add_cancel]
  have diff : (BitVec.ofNat 64 (4 * t) - BitVec.ofNat 64 (4 * k)).toNat % 4 = 0 ∧
      ((BitVec.ofNat 64 (4 * t) - BitVec.ofNat 64 (4 * k)).toNat < 2 ^ 27 ∨
        2 ^ 64 - 2 ^ 27 ≤ (BitVec.ofNat 64 (4 * t) - BitVec.ofNat 64 (4 * k)).toNat) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  generalize BitVec.ofNat 64 (4 * t) - BitVec.ofNat 64 (4 * k) = z at diff
  have low : ((z >>> 2).setWidth 26 ++ 0#2).toNat = z.toNat % 2 ^ 28 := by
    rw [BitVec.toNat_append, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    simp
    omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, low]
  split <;> split <;> omega

theorem holds_link {im : Image} {ps : List Piece} {k : Nat}
    (fetch : ∀ i w, (link im.symbols ps k)[i]? = some w → im.fetch (.ofNat 64 (4 * (k + i))) = some w)
    (near : ∀ a ∈ ps, a.Near im.symbols) (fit : k + (ps.map Piece.size).sum < 2 ^ 25) :
    im.Holds ps (.ofNat 64 (4 * k)) := by
  induction ps generalizing k with
  | nil => trivial
  | cons a ps ih =>
    rw [List.map_cons, List.sum_cons] at fit
    have first : ∀ i w, (a.link im.symbols k)[i]? = some w → im.fetch (.ofNat 64 (4 * (k + i))) = some w :=
      fun i w h => fetch i w (by
        rw [link, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h])
    refine ⟨?_, ?_⟩
    · have near := near a List.mem_cons_self
      cases a with
      | words ws =>
        intro i w h
        rw [← BitVec.ofNat_add, ← Nat.mul_add]
        exact first i w h
      | address d symbol offset =>
        have small : (im.symbols symbol + BitVec.ofNat 64 offset).toNat < 2 ^ 32 := by
          simp only [Piece.Near] at near
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        refine ⟨_, _, .relocated _ (page_reach small ?_), first 0 _ rfl, ?_⟩
        · rw [BitVec.toNat_ofNat]; omega
        · have := first 1 _ rfl
          rwa [Nat.mul_add, BitVec.ofNat_add] at this
      | call symbol =>
        obtain ⟨t, ht, eq⟩ := near
        exact ⟨_, first 0 _ rfl, by rw [eq]; exact call_reach ht (by omega)⟩
    · rw [← BitVec.ofNat_add, ← Nat.mul_add]
      refine ih (fun i w h => ?_) (fun b hb => near b (List.mem_cons_of_mem _ hb)) (by omega)
      have := fetch (a.size + i) w (by
        rw [link, List.getElem?_append_right (by rw [Piece.link_length]; omega), Piece.link_length,
          Nat.add_sub_cancel_left, h])
      rwa [← Nat.add_assoc] at this

/-- Where each function starts, in words, when they follow one another from word `k`. -/
def starts : List (String × List Piece) → Nat → String → Option Nat
  | [], _, _ => none
  | f :: fs, k, s => if f.1 = s then some k else starts fs (k + (f.2.map Piece.size).sum) s

theorem starts_none {fs : List (String × List Piece)} {k : Nat} {s : String} (h : s ∉ fs.map (·.1)) :
    starts fs k s = none := by
  induction fs generalizing k with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [starts, if_neg fun e => h.1 e.symm, ih h.2]

theorem starts_some {fs : List (String × List Piece)} {k : Nat} {s : String} (h : s ∈ fs.map (·.1)) :
    ∃ j ≤ k + ((fs.flatMap (·.2)).map Piece.size).sum, starts fs k s = some j := by
  induction fs generalizing k with
  | nil => simp at h
  | cons f fs ih =>
    rw [starts]
    split
    · exact ⟨k, by omega, rfl⟩
    next ne =>
      obtain ⟨j, le, eq⟩ := ih (k := k + (f.2.map Piece.size).sum)
        ((List.mem_cons.mp h).resolve_left fun e => ne e.symm)
      exact ⟨j, by rw [List.flatMap_cons, List.map_append, List.sum_append]; omega, eq⟩

theorem starts_hold {im : Image} {fs : List (String × List Piece)} {k : Nat} (distinct : (fs.map (·.1)).Nodup)
    (h : im.Holds (fs.flatMap (·.2)) (.ofNat 64 (4 * k))) :
    ∀ f ∈ fs, ∃ j, starts fs k f.1 = some j ∧ im.Holds f.2 (.ofNat 64 (4 * j)) := by
  induction fs generalizing k with
  | nil => simp
  | cons g fs ih =>
    rw [List.flatMap_cons, holds_append, ← BitVec.ofNat_add, ← Nat.mul_add] at h
    rw [List.map_cons, List.nodup_cons] at distinct
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨k, by rw [starts, if_pos rfl], h.1⟩
    · obtain ⟨j, eq, held⟩ := ih distinct.2 h.2 f hf
      have other : g.1 ≠ f.1 := fun e => distinct.1 (List.mem_map.mpr ⟨f, hf, e.symm⟩)
      exact ⟨j, by rw [starts, if_neg other, eq], held⟩

namespace aapcs64

variable {α : Type} [Layout α] (d : CallDesc α)

/-! ## A possible entry -/

/-- The statics as shared operands below the arguments, named by their symbols. -/
def CallDesc.linked : Operands (String ⊕ Fin 31) α where
  args := d.tables.map (fun a => (.inl a.1, a.2)) ++ d.args.map fun a => (.inr a.1, a.2)
  stack := d.stack
  clobbers := []
  regs := by
    rw [List.map_append, List.map_map, List.map_map]
    refine List.nodup_append'.mpr ⟨?_, ?_, ?_⟩
    · simpa [tables, Function.comp_def] using d.symbols.map Sum.inl_injective
    · simpa [Function.comp_def] using d.regs.map Sum.inr_injective
    · simp [List.disjoint_left]
  fits := by
    have near := d.near
    have room := d.room
    simp only [List.map_append, List.sum_append, List.map_map, tables, Function.comp_def]
    rcases near with none | near
    · simp only [none, List.map_nil, List.sum_nil]
      omega
    · omega
  onto m g := by
    obtain ⟨r, h⟩ := d.onto m (g ∘ .inr)
    refine ⟨r, h.trans ?_⟩
    rw [refMuts, List.filterMap_append, ← refMuts, ← refMuts, writable_region Sum.inr, writable_region Sum.inl,
      ← List.map_append, contents_region]
    simp [writable, tables, Static.arg, List.filterMap_map, Function.comp_def]

theorem statics_shared (g : String → BitVec 64) : writable d.tables g = [] := by
  simp [writable, CallDesc.tables, Static.arg, List.filterMap_map, Function.comp_def]

/-- A machine is in an entry state, with its code loaded in the first 128 MiB and its PC at address 0. -/
theorem entry_satisfiable {code : Code} (link : Linkable code d.statics = true) :
    ∃ s, Entry d code s ∧ (∀ p w, s.image.fetch p = some w → p.toNat < 2 ^ 55) ∧ s.cpu.pc = 0 := by
  obtain ⟨g, m, ⟨args, owned, shared'⟩, near⟩ := d.linked.passed_near
  simp only [Linkable, Bool.and_eq_true, decide_eq_true_eq] at link
  obtain ⟨⟨⟨distinct, apart⟩, small⟩, named⟩ := link
  let all := code.body ++ code.callees.flatMap (·.2)
  let syms : String → BitVec 64 := fun s =>
    ((starts code.callees (code.body.map Piece.size).sum s).map fun k => .ofNat 64 (4 * k)).getD (g (.inl s))
  let im : Image := ⟨fun p => (rind.aarch64.link syms all 0)[p.toNat / 4]?, syms⟩
  have total : (all.map Piece.size).sum < 2 ^ 25 := small
  have sizes : (all.map Piece.size).sum =
      (code.body.map Piece.size).sum + ((code.callees.flatMap (·.2)).map Piece.size).sum := by
    rw [List.map_append, List.sum_append]
  have static {t} (ht : t ∈ d.statics) : syms t.symbol = g (.inl t.symbol) := by
    have : t.symbol ∉ code.callees.map (·.1) := fun mem => by
      simpa using List.all_eq_true.mp (List.all_eq_true.mp apart _ mem) t ht
    simp only [syms, starts_none this, Option.map_none, Option.getD_none]
  have callee {s} (h : s ∈ code.callees.map (·.1)) : ∃ j < 2 ^ 25, syms s = .ofNat 64 (4 * j) := by
    obtain ⟨j, le, eq⟩ := starts_some (k := (code.body.map Piece.size).sum) h
    exact ⟨j, by omega, by simp only [syms, eq, Option.map_some, Option.getD_some]⟩
  have low {t} (ht : t ∈ d.statics) : (syms t.symbol).toNat ≤ 2 ^ 31 := by
    rw [static ht]
    have := near _ _ rfl ⟨g (.inl t.symbol), t.bytes.length⟩ (List.mem_append_left _ (List.mem_filterMap.mpr
      ⟨(.inl t.symbol, .ref t.bytes t.align), List.mem_map.mpr ⟨_, List.mem_map_of_mem ht, rfl⟩, rfl⟩))
    have reach := d.near.resolve_left (List.ne_nil_of_mem ht)
    refine (Nat.le_add_right _ _).trans (this.trans (le_trans (le_of_eq ?_) reach))
    simp [CallDesc.linked, CallDesc.tables, Function.comp_def]
  have held : im.Holds all (.ofNat 64 (4 * 0)) := by
    refine holds_link (fun i w h => ?_) (fun a ha => ?_) (by omega)
    · have := (List.getElem?_eq_some_iff.mp h).1
      rw [show im.symbols = syms from rfl, link_size] at this
      change (rind.aarch64.link syms all 0)[(BitVec.ofNat 64 (4 * (0 + i))).toNat / 4]? = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (by decide), Nat.zero_add]
      exact h
    · have ok := List.all_eq_true.mp named a ha
      cases a with
      | words ws => trivial
      | address r s off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
          beq_iff_eq] at ok
        change (syms s).toNat + off < _
        rcases ok.2 with h | ⟨t, ht, rfl⟩
        · obtain ⟨j, lt, eq⟩ := callee h
          rw [eq, BitVec.toNat_ofNat]
          omega
        · have := low ht
          omega
      | call s =>
        exact callee (List.contains_iff_mem.mp ok)
  have low_code (p w) (h : im.fetch p = some w) : p.toNat < 2 ^ 55 := by
    have := (List.getElem?_eq_some_iff.mp h).1
    rw [link_size] at this
    omega
  obtain ⟨body, callees⟩ := holds_append.mp held
  let cpu : Machine := {
    x := fun i => if h : i < 31 then g (.inr ⟨i, h⟩) else 0
    sp := .ofNat 64 d.stack
    pc := 0
    nzcv := 0
    dit := false
    vl := .b128
    z := fun _ => 0
    mem := m }
  have x (r : Fin 31) : cpu.x r = g (.inr r) := dif_pos r.isLt
  have xs : (fun r : Fin 31 => cpu.x r) = g ∘ .inr := funext x
  have outs : refMuts d.linked.args g = (d.outputs cpu).map Buffer.region := by
    rw [CallDesc.linked, refMuts, List.filterMap_append, ← refMuts, ← refMuts, writable_region Sum.inl,
      writable_region Sum.inr, statics_shared, CallDesc.outputs, xs]
    rfl
  have ins : ∀ b ∈ d.inputs ⟨im, fun _ => True, fun _ => True, cpu⟩, b.region ∈ refs d.linked.args g := by
    have tables : shared d.tables im.symbols = shared d.tables (g ∘ .inl) := shared_congr fun a ha => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      exact static ht
    intro b hb
    rw [CallDesc.linked, refs, List.filterMap_append, ← refs, ← refs, shared_region Sum.inl, shared_region Sum.inr]
    rw [CallDesc.inputs, tables, xs] at hb
    exact (List.mem_append.mp hb).elim (fun h => List.mem_append_right _ (List.mem_map_of_mem h))
      fun h => List.mem_append_left _ (List.mem_map_of_mem h)
  have own : d.linked.owned g (.ofNat 64 d.linked.stack) = (d.owned cpu).map Buffer.region := congrArg _ outs
  have stack : (BitVec.ofNat 64 d.stack).toNat = d.stack := by
    have := d.room
    rw [BitVec.toNat_ofNat]
    omega
  rw [own] at owned shared'
  refine ⟨⟨im, fun _ => True, fun _ => True, cpu⟩, ⟨⟨body, fun f hf => ?_⟩, ?_, fun a ha => ?_, fun t ht => ?_,
    (List.pairwise_map (f := Buffer.region)).mp owned, fun r hr w hw => ?_, stack.ge, fun b hb => ?_,
    fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩, low_code, rfl⟩
  · rw [← BitVec.ofNat_add, ← Nat.mul_add, Nat.zero_add] at callees
    obtain ⟨j, eq, held⟩ := starts_hold distinct callees f hf
    change im.Holds f.2 (syms f.1)
    simpa only [syms, eq, Option.map_some, Option.getD_some] using held
  · change (BitVec.ofNat 64 d.stack).toNat % 16 = 0
    rw [stack]
    exact d.aligned
  · rw [x]
    exact args (.inr a.1, a.2) (List.mem_append_right _ (List.mem_map_of_mem ha))
  · obtain ⟨t, mem, rfl⟩ := List.mem_map.mp ht
    change Arg.At m (syms t.symbol) _
    rw [static mem]
    exact args (.inl t.symbol, t.arg) (List.mem_append_left _ (List.mem_map_of_mem ht))
  · exact shared' _ (ins r hr) _ (List.mem_map_of_mem hw)
  · refine lt_of_le_of_lt (near d.linked.args [] (List.append_nil _).symm b.region ?_) ?_
    · rcases List.mem_append.mp hb with h | h
      · exact List.mem_append_left _ (ins b h)
      · exact List.mem_append_right _ (outs ▸ List.mem_map_of_mem h)
    · have := d.room
      simp only [CallDesc.linked, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      rcases d.near with none | near
      · simp only [CallDesc.tables, none, List.map_nil, List.sum_nil]
        omega
      · simp only [CallDesc.tables, List.map_map, Function.comp_def]
        omega

variable {d} {code : Code} {s : Running}

/-- An entry state only says what the arguments' registers hold. -/
theorem Entry.regs (h : Entry d code s) {x : Nat → BitVec 64} (keep : ∀ r : Fin 31, r ∈ d.args.map (·.1) → x r = s.cpu.x r) :
    Entry d code { s with cpu := { s.cpu with x } } :=
  let t : Running := { s with cpu := { s.cpu with x } }
  have keep {a} (ha : a ∈ d.args) : t.cpu.x a.1 = s.cpu.x a.1 := keep _ (List.mem_map_of_mem ha)
  have outs : d.outputs t.cpu = d.outputs s.cpu := writable_congr fun _ ha => keep ha
  have ins : d.inputs t = d.inputs s := congrArg (· ++ _) (shared_congr fun _ ha => keep ha)
  have own : d.owned t.cpu = d.owned s.cpu := congrArg (_ :: ·) outs
  { loaded := h.loaded
    align := h.align
    args a ha := (keep ha).symm ▸ h.args a ha
    statics := h.statics
    owned := own ▸ h.owned
    inputs := by rw [ins, own]; exact h.inputs
    room := h.room
    whole := by rw [ins, outs]; exact h.whole
    loads := by rw [own, ins]; exact h.loads
    stores := by rw [own]; exact h.stores }

/-- A function's link is no argument, so its caller may be at any address. -/
def Links (code : Code) (args : List (Fin 31)) : Bool := code.inline || !args.contains 30

/-- The registers `x`, with a function's link at address 0. -/
def linking (code : Code) (x : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  if code.inline = false ∧ i = 30 then 0 else x i

theorem linking_arg {args : List (Fin 31)} (links : Links code args = true) {r : Fin 31} (h : r ∈ args) (x) :
    linking code x r = x r := by
  refine if_neg fun ⟨fn, eq⟩ => ?_
  obtain rfl : r = 30 := Fin.ext eq
  simp [Links, fn, h] at links

/-- Such a machine ends below 2^55 too, so that its rule says something of it. -/
theorem linking_represented (loaded : code.Loaded s.image 0) (pc : s.cpu.pc = 0)
    (low : ∀ p w, s.image.fetch p = some w → p.toNat < 2 ^ 55) (small : code.size < 2 ^ 25) {x : Nat → BitVec 64} :
    Represents.state (run := Code.Runs) code { s with cpu := { s.cpu with x := linking code x } } := by
  refine ⟨pc ▸ loaded, low, ?_⟩
  change (code.exit _).toNat < _
  rw [Code.exit]
  split
  · rw [show ({ s.cpu with x := linking code x } : Machine).pc = 0#64 from pc, BitVec.zero_add, BitVec.toNat_ofNat]
    omega
  next fn =>
    rw [show ({ s.cpu with x := linking code x } : Machine).x 30 = 0 from if_pos ⟨Bool.eq_false_iff.mpr fn, rfl⟩]
    decide

theorem Linkable.small {statics : List Static} (link : Linkable code statics = true) : code.size < 2 ^ 25 := by
  simp only [Linkable, Bool.and_eq_true, decide_eq_true_eq, Code.size, List.map_append, List.sum_append] at link
  have := link.1.2
  rw [Code.size]
  omega

/-- Such a machine is in an entry state, whatever else its registers hold. -/
theorem entry_represented (link : Linkable code d.statics = true) (links : Links code (d.args.map (·.1)) = true) :
    ∃ s, Entry d code s ∧ Represents.state (run := Code.Runs) code s := by
  obtain ⟨s, entry, low, pc⟩ := entry_satisfiable d link
  exact ⟨_, entry.regs fun _ hr => linking_arg links hr s.cpu.x,
    linking_represented (pc ▸ entry.loaded) pc low (Linkable.small link)⟩

/-- No rule over descriptions is vacuous. -/
theorem CallDesc.possible {rust : Aeneas.Std.Result α} {link : Linkable code d.statics = true}
    (links : Links code (d.args.map (·.1)) = true := by rfl) : Possible (d.call rust code link) :=
  have ⟨s, entry, state⟩ := entry_represented link links
  ⟨⟨s, entry, state⟩, fun _ _ _ _ => d.onto _ _⟩

theorem CallDesc.possible_usize {d : CallDesc Unit} {rust : Aeneas.Std.Result Aeneas.Std.Usize}
    {reg : Fin 31} {link : Linkable code d.statics = true} (links : Links code (d.args.map (·.1)) = true := by rfl) :
    Possible (d.callUsize rust code reg link) := by
  obtain ⟨s, entry, state⟩ := entry_represented link links
  refine ⟨⟨s, entry, state⟩, fun _ u _ _ => ?_⟩
  by_cases zero : u.cpu.x reg = 0
  · exact ⟨0#usize, iff_of_true rfl zero⟩
  · exact ⟨1#usize, iff_of_false (by simp) zero⟩

end aapcs64
end rind.aarch64
