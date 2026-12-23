module
public import Rind.X86_64.Kraken.Places

/-!
# Binding a routine to the text the linker places

A `Text` is a routine's machine code as pieces: its own instructions, and the
branches, fixed jumps and padding its layout adds. `Site.program` is that
text at one start address, with each RIP-relative displacement the one the
linker writes for the addresses it chose. Nothing about a site is checked
but what a linker must ensure: each operand is within a 32-bit displacement,
and each static is aligned.

`Text.walk` follows the source through the text. It is one pass over closed
data, which the kernel evaluates, and `walk_sound` turns it into `Places` at
every site.
-/

@[expose] public section
namespace Rind.X86_64.Ground

/-- One piece of a text and the bytes it takes. -/
inductive Piece
  | instr (i : Instr) (size : Nat)
  | jcc (c : Cond) (to : String) (size : Nat)
  | jmp (to : String) (size : Nat)
  | nop (size : Nat)
  | label (name : String)
  deriving Repr

def Piece.size : Piece → Nat
  | .instr _ n | .jcc _ _ n | .jmp _ n | .nop n => max 1 n
  | .label _ => 0

def Piece.is (name : String) : Piece → Bool
  | .label n => n == name
  | _ => false

abbrev Text := List Piece

/-- The bytes before the piece `n`. -/
def Text.offset (T : Text) (n : Nat) : Nat := ((T.take n).map Piece.size).sum

def Text.labels (T : Text) : List String := T.filterMap fun
  | .label n => some n
  | _ => none

/-- The text fits in the address space and no label repeats. -/
def Text.sound (T : Text) : Bool := decide (T.offset T.length < 2 ^ 64) && decide T.labels.Nodup

variable (L : Linkage)

/-- The address a RIP-relative operand names. -/
def target (i : Instr) : Option VG.Addr :=
  match symbol i, i with
  | some m, _ => some (L.addr m.name + .ofInt 64 m.disp)
  | none, .rip _ name _ => some (L.addr name)
  | none, _ => none

/-- The alignment an instruction's RIP-relative operand needs. -/
def alignment : Instr → Nat
  | .rip (.movdqa _) .. => 16
  | .rip (.vmovdqa64 _) .. => 32
  | _ => 1

/-- What the linker ensures of an instruction it places at `p` with the
displacement `disp`. -/
structure Reaches (p : Std.Rco Int64) (disp : BitVec 32) (i : Instr) : Prop where
  linked : ∀ a, target L i = some a → Linked p disp a
  aligned : ∀ a, target L i = some a → a.toNat % alignment i = 0

theorem translateLoad_target {i offset} {j : { j // SymbolLoad i j offset }}
    (_ : translateLoad offset i = some j) : ∃ m, symbol i = some m :=
  have ⟨m, h, _⟩ := j.property
  ⟨m, h⟩

theorem translateStatic_target {i offset read} (tr : translateStatic offset i = some read) :
    target L i = some (L.addr read.name) ∧ alignment i = read.align := by
  unfold translateStatic at tr
  split at tr <;> first
    | (cases tr; done)
    | (cases tr; exact ⟨rfl, rfl⟩)
    | (simp only [StaticRead.packed, Option.map_eq_some_iff] at tr
       obtain ⟨_, _, rfl⟩ := tr
       exact ⟨rfl, rfl⟩)

/-- An instruction's Kraken form with the displacement `disp`. -/
def form (disp : BitVec 32) (i : Instr) : Option _root_.Instr :=
  match translate i with
  | some j => some j.val
  | none => match translateUpdate i with
  | some j => some j.val
  | none => match translateStack i with
  | some j => some j.val
  | none => match translateTable i with
  | some read => some read.ast
  | none => match translateLoad disp i with
  | some j => some j.val
  | none => (translateStatic disp i).map StaticRead.ast

/-- Whether an instruction has a place, whatever its displacement. -/
def placeable (N : Needs) (i : Instr) : Bool :=
  match translate i with
  | some _ => true
  | none => match translateUpdate i with
  | some _ => true
  | none => match translateStack i with
  | some _ => N.stack
  | none => match translateTable i with
  | some read => decide ((read.name, read.words) ∈ N.statics)
  | none => match translateLoad 0 i with
  | some _ => (symbol i).any fun m => decide (m.name ∈ N.symbols)
  | none => (translateStatic 0 i).any fun read => decide ((read.name, read.words) ∈ N.statics)

theorem translateLoad_isSome (disp : BitVec 32) (i : Instr) :
    (translateLoad disp i).isSome = (translateLoad 0 i).isSome := by
  unfold translateLoad
  split <;> rfl

theorem translateStatic_image (disp : BitVec 32) (i : Instr) :
    (translateStatic disp i).map (fun r => (r.name, r.words)) =
      (translateStatic 0 i).map fun r => (r.name, r.words) := by
  unfold translateStatic
  split <;> try rfl
  rename_i op l d r name ws
  have := translateLoad_isSome disp (.vbinSym op l d r ⟨name, 0⟩)
  simp only [StaticRead.packed, Option.map_map, Function.comp_def]
  cases h : translateLoad disp (.vbinSym op l d r ⟨name, 0⟩) <;>
    cases h' : translateLoad 0 (.vbinSym op l d r ⟨name, 0⟩) <;> simp_all

variable {L} in
theorem form_placed {i : Instr} (h : placeable L.toNeeds i = true) (disp : BitVec 32) :
    ∃ j, form disp i = some j ∧ ∀ p, Reaches L p disp i → Placed L p i j := by
  unfold placeable at h
  unfold form
  split at h
  · exact ⟨_, rfl, fun _ _ => .plain ‹_›⟩
  split at h
  · exact ⟨_, rfl, fun _ _ => .update ‹_›⟩
  split at h
  · exact ⟨_, rfl, fun _ _ => .stack ‹_› h⟩
  split at h
  · exact ⟨_, rfl, fun _ _ => .table ‹_› (of_decide_eq_true h)⟩
  have load := translateLoad_isSome disp i
  split at h
  · rename_i tr
    rw [tr] at load
    obtain ⟨j, tr⟩ := Option.isSome_iff_exists.mp load
    obtain ⟨m, operand, named⟩ : ∃ m, symbol i = some m ∧ m.name ∈ L.symbols := by
      cases hm : symbol i with
      | none => rw [hm] at h; cases h
      | some m => rw [hm] at h; exact ⟨m, rfl, of_decide_eq_true h⟩
    rw [tr]
    exact ⟨_, rfl, fun _ r => .symbol tr operand named (r.linked _ (by simp only [target, operand]))⟩
  · rename_i tr
    rw [tr] at load
    have none : translateLoad disp i = none := Option.not_isSome_iff_eq_none.mp (by rw [load]; exact Bool.false_ne_true)
    rw [none]
    have image := translateStatic_image disp i
    cases tr' : translateStatic 0 i with
    | none => rw [tr'] at h; cases h
    | some read' =>
      rw [tr'] at h image
      obtain ⟨read, tr, same⟩ := Option.map_eq_some_iff.mp image
      rw [tr]
      obtain ⟨to, align⟩ := translateStatic_target L tr
      refine ⟨_, rfl, fun _ r => .static tr ?_ (r.linked _ to) (align ▸ r.aligned _ to)⟩
      rw [same]; exact of_decide_eq_true h

variable (T : Text)

/-- The address of the piece `n` when the text starts at `start`. -/
def Text.pc (start : Int64) (n : Nat) : Int64 := start + .ofNat (T.offset n)

/-- The displacement the linker writes into the instruction `i` at the piece `n`. -/
def Text.disp (start : Int64) (n : Nat) (i : Instr) : BitVec 32 :=
  match target L i with
  | some a => (a - (T.pc start (n + 1)).toBitVec).setWidth 32
  | none => 0

/-- A position in a text: the piece there and all after it. -/
abbrev Cursor := Nat × Text

def Text.find (to : String) : Option Cursor :=
  (T.findIdx? (·.is to)).map fun k => (k, T.drop k)

/-- What Kraken has no form for is data, which faults. -/
def data (size : Nat) : Directive := .byteArray ⟨Array.replicate (max 1 size) 0xCC⟩

/-- The Kraken directive for the piece `n`. -/
def Piece.directive (start : Int64) (n : Nat) : Piece → Directive
  | .instr i size => match form (T.disp L start n i) i with
    | some j => .instr j
    | none => data size
  | .jcc c to size => match cc c with
    | some code => .instr (.regular .W64 .W64 (.jcc code to))
    | none => data size
  | .jmp to _ => .instr (.regular .W64 .W64 (.jmp (.rel (.int64
      (T.pc start (((T.find to).map Prod.fst).getD 0) - T.pc start (n + 1))))))
  | .nop size => .instr (.regular .W64 .W64 (.nop size))
  | .label name => .label name

/-- The Kraken program that the text linked at `start` is. -/
def Text.link (start : Int64) : Program := T.mapIdx fun n p => p.directive L T start n

/-- Where the linker put a text and the names it uses. Every RIP-relative
operand is within a 32-bit displacement, and every static loaded aligned is
aligned. -/
structure Site (N : Needs) (T : Text) where
  start : Int64
  addr : String → VG.Addr
  sound : T.sound = true
  near : ∀ n i size, T[n]? = some (.instr i size) → ∀ a, target { N with addr } i = some a →
    -2 ^ 31 ≤ (a - (T.pc start (n + 1)).toBitVec).toInt ∧
      (a - (T.pc start (n + 1)).toBitVec).toInt < 2 ^ 31
  aligned : ∀ i size, .instr i size ∈ T → ∀ a, target { N with addr } i = some a →
    a.toNat % alignment i = 0

variable {N : Needs} {T}

theorem disp32 {x : BitVec 64} (lo : -2 ^ 31 ≤ x.toInt) (hi : x.toInt < 2 ^ 31) :
    (x.setWidth 32).signExtend 64 = x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_setWidth]
  have := BitVec.toInt_eq_toNat_bmod x
  rw [Int.bmod_def] at this ⊢
  split at this <;> split <;> omega

namespace Site
variable (S : Site N T)

abbrev linkage : Linkage := { N with addr := S.addr }
abbrev program : Program := T.link S.linkage S.start
abbrev pc (n : Nat) : Int64 := T.pc S.start n

theorem getElem? (n : Nat) : S.program[n]? = T[n]?.map fun p => p.directive S.linkage T S.start n :=
  List.getElem?_mapIdx

/-- A label takes no bytes and every other piece at least one. -/
@[instance_reducible] def layout : Kraken.Layout S.program where
  start := S.start
  instrSize n := max 1 (((T[n]?).map Piece.size).getD 1)
  instrSize_pos _ := by omega

theorem size_eq (n : Nat) : S.layout.size n = ((T[n]?).map Piece.size).getD 0 := by
  have placed : S.layout.instrSize n = max 1 (((T[n]?).map Piece.size).getD 1) := rfl
  simp only [Kraken.Layout.size, S.getElem?]
  cases h : T[n]? with
  | none => rfl
  | some p =>
    rw [h] at placed
    have datum (size : Nat) : (Array.replicate (max 1 size) (0xCC : UInt8)).size = max 1 size :=
      Array.size_replicate
    have fixed (size : Nat) (hp : p.size = max 1 size) : S.layout.instrSize n = max 1 size := by
      rw [placed, Option.map_some, Option.getD_some, hp]
      exact Nat.max_eq_right (Nat.le_max_left 1 size)
    cases p <;> simp only [Option.map_some, Option.getD_some, Piece.directive]
    case instr i size =>
      cases form (T.disp S.linkage S.start n i) i
      · exact datum size
      · exact fixed size rfl
    case jcc c to size =>
      cases cc c
      · exact datum size
      · exact fixed size rfl
    case label => rfl
    all_goals exact fixed _ rfl

theorem sizes (n : Nat) :
    ((S.layout.apply S.program).program.take n).map (·.size) = (T.take n).map Piece.size := by
  apply List.ext_getElem?
  intro i
  simp only [Kraken.Layout.apply, List.getElem?_map, List.getElem?_take, List.getElem?_mapIdx]
  split
  · rw [S.getElem?, Option.map_map, Option.map_map]
    simp only [Function.comp_def, S.size_eq]
    cases T[i]? <;> rfl
  · rfl

theorem before (n : Nat) : (S.layout.apply S.program).sizeBefore n = T.offset n := by
  rw [Kraken.Executable.sizeBefore, S.sizes]; rfl

theorem labels_eq : Kraken.Program.labels S.program = T.labels := by
  have key (T' : Text) (n : Nat) :
      Kraken.Program.labels (T'.mapIdx fun i p => p.directive S.linkage T S.start (i + n)) = Text.labels T' := by
    induction T' generalizing n with
    | nil => rfl
    | cons p T' ih =>
      have ih := ih (n + 1)
      simp only [Kraken.Program.labels, Text.labels, List.mapIdx_cons, List.filterMap_cons,
        Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 n] at ih ⊢
      rw [ih]
      cases p <;> simp only [Piece.directive]
      case instr i _ => cases form (T.disp S.linkage S.start n i) i <;> rfl
      case jcc c _ _ => cases cc c <;> rfl
  exact key T 0

instance : Kraken.WellFormedLayout S.program where
  toLayout := S.layout
  no_overflow := by
    have sound := S.sound
    simp only [Text.sound, Bool.and_eq_true, decide_eq_true_eq] at sound
    rw [← Kraken.Program.map_size_toExecutable_eq (l := S.layout)]
    have all := S.sizes S.program.length
    have len : S.program.length = T.length := List.length_mapIdx
    rw [List.take_of_length_le (by simp [Kraken.Layout.apply])] at all
    change (((S.layout.apply S.program).program.map (·.size)).sum < 2 ^ 64)
    rw [all, len]
    exact sound.1
  unique_labels := by
    have sound := S.sound
    simp only [Text.sound, Bool.and_eq_true, decide_eq_true_eq] at sound
    rw [S.labels_eq]; exact sound.2

theorem lower (n : Nat) : (span S.program n).lower = S.pc n := by
  simp only [span, Kraken.Executable.addrOf]
  rw [show S.program.toExecutable = S.layout.apply S.program from rfl, S.before]; rfl

theorem upper (n : Nat) : (span S.program n).upper = S.pc (n + 1) := S.lower (n + 1)

theorem label {to : String} {k : Nat} (h : T.findIdx? (·.is to) = some k) :
    S.program.toExecutable.labels.label? to = some (S.pc k) := by
  rw [Kraken.label?_eq_some_addrOf (p := S.program) (k := k), ← S.lower]; · rfl
  rw [← h]
  have key (T' : Text) (n : Nat) :
      (T'.mapIdx fun i p => p.directive S.linkage T S.start (i + n)).findIdx? (·.isLabel to) =
        T'.findIdx? (·.is to) := by
    induction T' generalizing n with
    | nil => rfl
    | cons p T' ih =>
      have ih := ih (n + 1)
      simp only [List.mapIdx_cons, List.findIdx?_cons, Nat.zero_add, Nat.add_assoc,
        Nat.add_comm 1 n] at ih ⊢
      rw [ih]
      have same : (p.directive S.linkage T S.start n).isLabel to = p.is to := by
        cases p <;> simp only [Piece.directive]
        case instr i _ => cases form (T.disp S.linkage S.start n i) i <;> rfl
        case jcc c _ _ => cases cc c <;> rfl
        all_goals rfl
      rw [same]
  exact key T 0

theorem step {n size : Nat} {i : Instr} {base : DataMem} {s t : State}
    (here : T[n]? = some (.instr i size)) (ok : placeable N i = true) (h : S.linkage.Holds base s)
    (e : exec i s = some t) (kept : isa.writesSp i = true → Kept s t) :
    Path base S.program (S.pc n) s (S.linkage.expose i (leaks i s)) (S.pc (n + 1)) t := by
  letI := S.program.toExecutable.labels
  obtain ⟨j, hj, placed⟩ := form_placed (L := S.linkage) ok (T.disp S.linkage S.start n i)
  have atPC : S.program[n]? = some (.instr j) := by
    rw [S.getElem?, here]
    simp only [Option.map_some, Piece.directive, hj]
  have reaches : Reaches S.linkage (span S.program n) (T.disp S.linkage S.start n i) i := by
    refine ⟨fun a ha => ?_, S.aligned i size (List.mem_of_getElem? here)⟩
    obtain ⟨lo, hi⟩ := S.near n i size here a ha
    simp only [Linked, S.upper, Text.disp, ha]
    rw [disp32 lo hi, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← S.lower, ← S.upper]
  exact .one atPC ((placed _ reaches).edge h e kept)

end Site

/-! ## The checker -/

/-- The steps a run of padding, labels and jumps may take before the checker
gives up. LLVM pads to 64 bytes with at most seven NOPs. -/
def fuel : Nat := 64

/-- Past the labels, padding and fixed jumps at a cursor. -/
def glide (T : Text) : Nat → Cursor → Cursor
  | 0, p => p
  | f + 1, p => match p with
    | (n, .label _ :: r) | (n, .nop _ :: r) => glide T f (n + 1, r)
    | (_, .jmp to _ :: _) => match T.find to with
      | some q => glide T f q
      | none => p
    | _ => p

def negate : Cond → Option Cond
  | .vg .e => some (.vg .ne) | .vg .ne => some (.vg .e)
  | .vg .b => some (.vg .ae) | .vg .ae => some (.vg .b)
  | .a => some .be | .be => some .a
  | .g => some .le | .le => some .g
  | .ge => some .l | .l => some .ge
  | .rcxz | .rcxnz => none

/-- The branch that decides `c` after a cursor: whether it is on `c`'s
complement, and where it goes if `c` holds and if not. -/
def branch (T : Text) (c : Cond) (p : Cursor) : Option (Bool × Cursor × Cursor) :=
  match glide T fuel p with
  | (n, .jcc c' to _ :: r) =>
    if (cc c').isSome then (T.find to).bind fun q =>
      if c' = c then some (false, q, (n + 1, r))
      else if negate c = some c' then some (true, (n + 1, r), q)
      else none
    else none
  | _ => none

/-- The source's own padding, which the text spells out as NOPs and jumps. -/
def pads : Instr → Bool
  | .align _ | .jmpAlign _ => true
  | _ => false

def walkBlock (N : Needs) (T : Text) : List Instr → Cursor → Option Cursor
  | [], p => some (glide T fuel p)
  | i :: is, p =>
    if pads i then walkBlock N T is p
    else match glide T fuel p with
      | (n, .instr i' _ :: r) => if i' = i ∧ placeable N i = true then walkBlock N T is (n + 1, r) else none
      | _ => none

/-- Follow the source through the text from a cursor to the first piece after
it. Arms must meet and a loop must come back to its start. -/
def walk (N : Needs) (T : Text) : VG.Prog observed → Cursor → Option Cursor
  | .block is, p => walkBlock N T is p
  | .seq x y, p => (walk N T x p).bind (walk N T y)
  | .ite c x y, p => (branch T c p).bind fun q => (walk N T x q.2.1).bind fun a =>
    (walk N T y q.2.2).bind fun b => if a.1 = b.1 then some a else none
  | .loop x c, p => (walk N T x (glide T fuel p)).bind fun m => (branch T c m).bind fun q =>
    if (glide T fuel q.2.1).1 = (glide T fuel p).1 then some (glide T fuel q.2.2) else none
  | _, _ => none

theorem negate_eval {c c' : Cond} (h : negate c = some c') {s : Cpu} {b : Bool}
    (e : eval c s = some b) : eval c' s = some (!b) := by
  cases c with
  | vg c =>
    cases c <;> cases h <;> simp only [eval, VG.X86_64.eval] at e ⊢
    all_goals first
      | (rw [e]; rfl)
      | (obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e; simpa using hv)
  | _ =>
    cases h
    all_goals
      simp only [eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      rcases e with ⟨x, hx, y, hy, hxy⟩
      first
      | (rcases hxy with rfl; simp only [eval, hx, hy]; cases x <;> cases y <;> rfl)
      | (obtain ⟨z, hz, rfl⟩ := hxy; simp only [eval, hx, hy, hz]; cases x <;> cases y <;> cases z <;> rfl)

section Sound
variable (S : Site N T)

/-- A cursor's rest is the text from its index. -/
def Cursor.on (T : Text) (p : Cursor) : Prop := p.2 = T.drop p.1

theorem Cursor.on.head {n : Nat} {p : Piece} {r : Text} (h : Cursor.on T (n, p :: r)) :
    T[n]? = some p ∧ Cursor.on T (n + 1, r) := by
  have h : p :: r = T.drop n := h
  constructor
  · rw [← List.head?_drop, ← h]; rfl
  · change r = T.drop (n + 1)
    rw [← List.tail_drop, ← h]; rfl

theorem Text.find_on {to : String} {q : Cursor} (h : T.find to = some q) :
    Cursor.on T q ∧ T.findIdx? (·.is to) = some q.1 := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, hk⟩

theorem Glide.refl {a : Int64} : Glide S.program a a := fun _ _ => .nil

theorem Glide.trans {a b c : Int64} (x : Glide S.program a b) (y : Glide S.program b c) :
    Glide S.program a c := fun base s => .seq (x base s) (y base s)

theorem glide_sound (f : Nat) : ∀ p, Cursor.on T p →
    Cursor.on T (glide T f p) ∧ Glide S.program (S.pc p.1) (S.pc (glide T f p).1) := by
  letI := S.program.toExecutable.labels
  induction f with
  | zero => exact fun p h => ⟨h, .refl S⟩
  | succ f ih =>
    rintro ⟨n, ps⟩ h
    unfold glide
    split
    · rename_i eq; cases eq
      obtain ⟨here, rest⟩ := h.head
      obtain ⟨on, path⟩ := ih _ rest
      refine ⟨on, ?_⟩
      have same : S.pc (n + 1) = S.pc n := by
        simp only [Site.pc, Text.pc, Text.offset, List.take_add_one, here, Option.toList_some,
          List.map_append, List.sum_append, List.map_cons, List.map_nil, Piece.size,
          List.sum_cons, List.sum_nil, Nat.add_zero]
      exact same ▸ path
    · rename_i size _ eq; cases eq
      obtain ⟨here, rest⟩ := h.head
      obtain ⟨on, path⟩ := ih _ rest
      refine ⟨on, .trans S (fun base s => ?_) path⟩
      have atPC : S.program[n]? = some (.instr (.regular .W64 .W64 (.nop size))) := by
        rw [S.getElem?, here]; rfl
      dsimp only
      rw [← S.lower, ← S.upper]
      exact .one atPC (.nop s size)
    · rename_i to size _ eq; cases eq
      split
      · rename_i q found
        obtain ⟨here, _⟩ := h.head
        obtain ⟨on, k⟩ := Text.find_on found
        obtain ⟨on, path⟩ := ih _ on
        refine ⟨on, .trans S (fun base s => ?_) path⟩
        have atPC := S.getElem? n
        rw [here] at atPC
        simp only [Option.map_some, Piece.directive, found, Option.getD_some] at atPC
        have jump := Path.one (base := base) atPC (.jump s _)
        rw [S.lower, S.upper] at jump
        rwa [show S.pc (n + 1) + (T.pc S.start q.1 - T.pc S.start (n + 1)) = S.pc q.1 by
          rw [Int64.add_comm]; exact Int64.sub_add_cancel _ _] at jump
      · exact ⟨h, .refl S⟩
    · exact ⟨h, .refl S⟩

theorem branch_sound {c : Cond} {p : Cursor} (h : Cursor.on T p) {flip yes no}
    (ok : branch T c p = some (flip, yes, no)) :
    Cursor.on T yes ∧ Cursor.on T no ∧ Test S.program c flip (S.pc p.1) (S.pc yes.1) (S.pc no.1) := by
  letI := S.program.toExecutable.labels
  obtain ⟨on, path⟩ := glide_sound S fuel p h
  unfold branch at ok
  split at ok <;> try contradiction
  rename_i n c' to size r eq
  rw [eq] at on path
  obtain ⟨here, rest⟩ := on.head
  split at ok <;> try contradiction
  rename_i coded
  obtain ⟨code, hc⟩ := Option.isSome_iff_exists.mp coded
  obtain ⟨q, found, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨onq, k⟩ := Text.find_on found
  have atPC : S.program[n]? = some (.instr (.regular .W64 .W64 (.jcc code to))) := by
    rw [S.getElem?, here]; simp only [Option.map_some, Piece.directive, hc]
  have go (base : DataMem) (s : State) (bit : Bool) (e : eval c' s.vg = some bit) :
      Path base S.program (S.pc p.1) s [.branch bit] (if bit then S.pc q.1 else S.pc (n + 1)) s := by
    have one := Path.one (base := base) atPC (.branch hc (S.label k) e)
    rw [S.lower, S.upper] at one
    exact .seq (path base s) one
  split at ok
  · rename_i same
    cases ok; subst same
    exact ⟨onq, rest, fun base s bit e => by simpa using go base s bit e⟩
  split at ok <;> cases ok
  rename_i neg
  refine ⟨rest, onq, fun base s bit e => ?_⟩
  have := go base s (!bit) (negate_eval neg e)
  cases bit <;> simpa using this

theorem walkBlock_sound : ∀ (is : List Instr) (p : Cursor), Cursor.on T p → ∀ {q},
    walkBlock N T is p = some q →
    Cursor.on T q ∧ Block S.linkage S.program (S.pc p.1) is (S.pc q.1) := by
  intro is
  induction is with
  | nil =>
    intro p h q ok
    cases ok
    obtain ⟨on, path⟩ := glide_sound S fuel p h
    exact ⟨on, fun _ r => by cases r; exact path _ _⟩
  | cons i is ih =>
    intro p h q ok
    unfold walkBlock at ok
    split at ok
    · rename_i pad
      obtain ⟨on, runs⟩ := ih p h ok
      refine ⟨on, fun holds r => ?_⟩
      cases r with
      | cons here kept rest =>
        unfold pads at pad
        split at pad <;> cases pad <;> cases here <;> exact runs holds rest
    split at ok <;> try contradiction
    rename_i n i' size r eq
    split at ok <;> try contradiction
    rename_i both
    obtain ⟨rfl, can⟩ := both
    obtain ⟨on, path⟩ := glide_sound S fuel p h
    rw [eq] at on path
    obtain ⟨here, rest⟩ := on.head
    obtain ⟨on, runs⟩ := ih _ rest ok
    refine ⟨on, fun holds r => ?_⟩
    cases r with
    | cons e kept tail =>
      have both := Path.seq (path _ _) (.seq (S.step here can holds e kept) (runs (holds.exec e) tail))
      exact both

/-- What the checker follows is the routine's place at every site. -/
theorem walk_sound : ∀ (code : VG.Prog observed) (p : Cursor), Cursor.on T p → ∀ {q},
    walk N T code p = some q →
    Cursor.on T q ∧ Nonempty (Places S.linkage S.program code (S.pc p.1) (S.pc q.1)) := by
  intro code
  induction code with
  | block is =>
    intro p h q ok
    obtain ⟨on, runs⟩ := walkBlock_sound S is p h ok
    exact ⟨on, ⟨.block runs⟩⟩
  | seq x y ihx ihy =>
    intro p h q ok
    obtain ⟨m, okx, oky⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨on, ⟨dx⟩⟩ := ihx p h okx
    obtain ⟨on, ⟨dy⟩⟩ := ihy m on oky
    exact ⟨on, ⟨.seq dx dy⟩⟩
  | ite c x y ihx ihy =>
    intro p h q ok
    obtain ⟨⟨flip, yes, no⟩, okc, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a, oka, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, okb, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> cases ok
    rename_i meet
    obtain ⟨onyes, onno, test⟩ := branch_sound S h okc
    obtain ⟨on, ⟨dx⟩⟩ := ihx yes onyes oka
    obtain ⟨_, ⟨dy⟩⟩ := ihy no onno okb
    exact ⟨on, ⟨.ite flip test dx (meet ▸ dy)⟩⟩
  | loop x c ih =>
    intro p h q ok
    obtain ⟨m, okx, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨flip, yes, no⟩, okc, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    rename_i back
    cases ok
    obtain ⟨on, enter⟩ := glide_sound S fuel p h
    obtain ⟨onm, ⟨d⟩⟩ := ih _ on okx
    obtain ⟨onyes, onno, test⟩ := branch_sound S onm okc
    obtain ⟨_, again⟩ := glide_sound S fuel yes onyes
    obtain ⟨on, leave⟩ := glide_sound S fuel no onno
    rw [back] at again
    refine ⟨on, ⟨.loop enter flip d fun base s bit e => ?_⟩⟩
    have t := test base s bit e
    cases bit
    · simpa using Path.seq t (leave base s)
    · simpa using Path.seq t (again base s)
  | _ => intro _ _ _ ok; cases ok

end Sound

/-- Whether the text runs `code` and ends with it. -/
def Text.runs (T : Text) (N : Needs) (code : VG.Prog observed) : Bool :=
  T.sound && (walk N T code (0, T)).any fun p => p.1 == T.length

/-- Where the text ends, and the routine's return goes. -/
abbrev Site.stop (S : Site N T) : Int64 := S.pc T.length

theorem Text.places {code} (runs : T.runs N code = true) (S : Site N T) :
    Nonempty (Places S.linkage S.program code S.start S.stop) := by
  obtain ⟨_, runs⟩ := Bool.and_eq_true_iff.mp runs
  cases ok : walk N T code (0, T) with
  | none => rw [ok] at runs; cases runs
  | some q =>
    rw [ok] at runs
    have start : S.pc 0 = S.start := by simp [Site.pc, Text.pc, Text.offset]
    have placed := (walk_sound S code (0, T) rfl ok).2
    rw [beq_iff_eq.mp runs, start] at placed
    exact placed

/-- Kraken runs a checked text at every site from every state the source's
proof starts from, and ends where that proof says. -/
theorem Text.correct {code : VG.Prog isa} (runs : T.runs N code = true) (S : Site N T)
    {s t : State} {l : List VG.Leak} {k : MachineData} (h : Matches s.vg k)
    (link : S.linkage.Holds k.dmem s) (free : code.calls = []) (calm : Calm code s)
    (e : VG.Exec isa code s l t) :
    Eventually (step1 S.program.toExecutable) (Result k t S.stop) ⟨k, S.start⟩ := by
  obtain ⟨d⟩ := T.places runs S
  obtain ⟨_, e, _⟩ := Exec.retrace (f := addrs) (f' := leaks) (fun _ h s => (leaks_quiet h s).symm) e
  obtain ⟨_, r⟩ := d.follow free calm e
  exact (d.path link r).functional (fun _ => id) h

/-- info: 'Rind.X86_64.Ground.Text.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Text.correct

end Rind.X86_64.Ground
