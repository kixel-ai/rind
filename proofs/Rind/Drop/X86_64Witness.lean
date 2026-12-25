module
public import Rind.Drop.X86_64Tagged
public import Rind.Drop.HeapWitness
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# A program and a machine the x86_64 drop theorems are about

The drop theorems hold vacuously of a program that holds no release code, an
allocator that breaks its contract or a machine no caller leaves. `program`
holds every proven function, both wipes, a `detect_once` that finds no feature,
a `__rust_dealloc` that only returns, a GOT and the jump tables. `machine` has
just called into it with a value that owns every block its drop may free, and
the static tables that the drop reads.
-/

namespace Rind.Drop.X86_64.Witness
open VG
open Rind.X86_64.Ground (Bytes Backed Extends)

/-- The functions reached through the GOT, in its order. -/
def gots : List String := (all.flatMap fun f => f.body.filterMap Op.symbol).eraseDups

/-- `detect_once` on a CPU with no feature the drops look for. -/
def detectNone : Program := [.label detect, (Op.imm .rax 0).directive detect, .instr (.regular .W64 .W64 .ret)]

/-- `__rust_dealloc` for an allocator that never reuses a block. -/
def deallocRet : Program := [.label dealloc, .instr (.regular .W64 .W64 .ret)]

/-- What a quadword of the data holds once linked: zero, an address, or two
entries of a function's jump tables, each by its table's offset and its label. -/
inductive Quad where
  | zero
  | address (name : String)
  | entries (f : String) (lo hi : Nat × Nat)

/-- The linker writes the jump tables. -/
def Quad.expr : Quad → ConstExpr
  | .address name => .label name
  | _ => .int64 0

def pairs (f : String) : List (Nat × Nat) → List Quad
  | x :: y :: l => .entries f x y :: pairs f l
  | [x] => [.entries f x x]
  | [] => []

/-- A function's jump tables, with a label on every quadword. -/
def jumps (f : Fun) : List (String × Quad) :=
  (pairs f.name (f.tables.flatMap fun (off, labels) => labels.map (off, ·))).zipIdx.map fun (q, i) =>
    (String.ofList (List.replicate i '+') ++ data f.name, q)

/-- `FEATURES`, the GOT and the jump tables: each one's label and what its quadword holds. -/
def quads : List (String × Quad) :=
  (features, .zero) :: gots.map (fun name => (got name, .address name)) ++ all.flatMap jumps

/-- The functions, each after its symbol. -/
def functions : Program := all.flatMap fun f => .label f.name :: f.program

def text : Program := functions ++ (leaf false ++ (leaf true ++ (detectNone ++ deallocRet)))

def program : Program := text ++ quads.flatMap fun (name, value) => [.label name, .word 8 value.expr]

/-! ## The layout -/

/-- A label's bytes as one number, which the kernel compares faster than strings. -/
def key (label : String) : Nat := label.toByteArray.data.toList.foldl (fun n b => 256 * n + b.toNat) 0

/-- The code defines the label. -/
def defined (name : String) : Bool := text.any fun | .label l => key l == key name && l == name | _ => false

/-- The quadword's entry at `b` is that one of the function's. -/
def Quad.has (f : String) (b : Nat) (e : Nat × Nat) : Quad → Bool
  | .entries g lo hi => f == g && (if b = 0 then lo else hi) == e
  | _ => false

/-- All that is computed of the program, at once for the kernel to share the work. -/
theorem computed : ((Kraken.Program.labels program).map key).Nodup ∧ quads.length ≤ 256 ∧ program.length < 8000 ∧
    program.all (fun | .byteArray _ => false | .word n _ => n == 8 | _ => true) = true ∧
    gots.all defined = true ∧ all.all (fun f => f.tables.all fun (off, labels) => labels.zipIdx.all fun (l, i) =>
      off % 4 == 0 && defined (place f.name l) && (quads.findIdx? (·.1 == data f.name)).any fun j =>
        0 < j && (quads[j + (off / 4 + i) / 2]?).any (·.2.has f.name ((off / 4 + i) % 2) (off, l))) = true := by decide +kernel

theorem labels_unique : (Kraken.Program.labels program).Nodup :=
  List.Pairwise.of_map key (fun _ _ ne eq => ne (congrArg key eq)) computed.1

/-- Every instruction gets eight bytes, as every quadword does. -/
@[instance_reducible] def layout : Kraken.Layout program where
  start := 0x1000
  instrSize _ := 8
  instrSize_pos _ := by decide

theorem quads_length : quads.length ≤ 256 := computed.2.1

theorem program_ok : program.length < 8000 ∧
    program.all (fun | .byteArray _ => false | .word n _ => n == 8 | _ => true) = true :=
  ⟨computed.2.2.1, computed.2.2.2.1⟩

theorem size_le (i : Nat) : layout.size i ≤ 8 := by
  simp only [Kraken.Layout.size]
  split
  · exact Nat.le_refl 8
  · omega
  · next h => simpa using List.all_eq_true.mp program_ok.2 _ (List.mem_of_getElem? h)
  · next h => simpa using Nat.le_of_eq (beq_iff_eq.mp (List.all_eq_true.mp program_ok.2 _ (List.mem_of_getElem? h)))
  · omega

theorem sum_le {xs : List Nat} (h : ∀ x ∈ xs, x ≤ 8) : xs.sum ≤ 8 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x (.head _)
    have := ih fun y hy => h y (.tail _ hy)
    simp only [List.sum_cons, List.length_cons]
    omega

instance : Kraken.WellFormedLayout program where
  toLayout := layout
  no_overflow := by
    have := program_ok.1
    refine Nat.lt_of_le_of_lt (m := 8 * program.length) ?_ (by omega)
    have := sum_le (xs := program.mapIdx fun i _ => layout.size i) fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hx
      exact size_le i
    rwa [List.length_mapIdx] at this
  unique_labels := labels_unique

theorem sized {k : Nat} {d : Directive} (h : program[k]? = some d) :
    program.toExecutable.program[k]? = some {directive := d, size := layout.size k} := by
  simp only [Kraken.Layout.apply_getElem?, h, Option.map_some]

theorem before_lt (k : Nat) : program.toExecutable.sizeBefore k < 64000 := by
  have := program_ok.1
  have := sum_le (xs := (program.toExecutable.program.take k).map (·.size)) fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_of_mem_take hc)
    rw [Kraken.Layout.apply_getElem?] at hi
    obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact size_le i
  have len : program.toExecutable.program.length = program.length := by simp [Kraken.Layout.apply]
  simp only [List.length_map, List.length_take, len] at this
  simp only [Kraken.Executable.sizeBefore]
  omega

/-! ## The code -/

theorem within (before part after : Program) : Within (before ++ (part ++ after)) part :=
  ⟨before.length, fun i d h => by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]⟩

theorem get_set (x : Reg64s) (d r : Reg64) (v : BitVec 64) :
    (x.set64 d v).get64 r = if r = d then v else x.get64 r := by
  cases d <;> cases r <;> rfl

theorem honest_zero (env : Env) : env.Honest 0 := fun h => absurd h (by decide)

theorem detects {p : Program} [Kraken.WellFormedLayout p] {k : Nat} (env : Env)
    (h : ∀ (i : Nat) d, detectNone[i]? = some d → p[k + i]? = some d) : Detects p env (addr p (k + 1)) := by
  intro s ra m called _ _ _ static
  refine eventually_trans _ _ _ _ (run_imm (post := (· = _)) (h 1 _ rfl) rfl) ?_
  rintro _ rfl
  refine run_ret (m := m) (pc := ra) (h 2 _ rfl) called.bytes ?_ ?_ ?_
  · simpa [gpr, get_set] using called.top
  · simpa [gpr, get_set] using called.ra
  · refine ⟨⟨rfl, ?_, fun r hr => ?_, rfl⟩, fun _ h => h, ?_, m, called.bytes, static, fun _ _ _ => rfl⟩
    · simp [gpr, get_set]
    · have : r ≠ .rsp ∧ r ≠ .rax := by revert hr; cases r <;> decide
      simp [gpr, get_set, this.1, this.2]
    · rw [show BitVec.setWidth 32 _ = (0 : BitVec 32) from by simp [gpr, get_set]]
      exact honest_zero env

theorem frees {p : Program} [Kraken.WellFormedLayout p] {k : Nat} {env : Env} (never : env.heap = leaky)
    (h : ∀ (i : Nat) d, deallocRet[i]? = some d → p[k + i]? = some d) : Frees p env (addr p (k + 1)) := by
  intro s ra m L c called _ _ _ _ _ _ _ _ _ _ _ _
  refine run_ret (m := m) (pc := ra) (h 1 _ rfl) called.bytes called.top called.ra ?_
  refine ⟨⟨rfl, ?_, fun r hr => ?_, rfl⟩, fun _ h => h, m, called.bytes, never ▸ trivial, fun _ _ _ => rfl⟩
  · simp [gpr, get_set]
  · have : r ≠ .rsp := by revert hr; cases r <;> decide
    simp [gpr, get_set, this]

theorem holds_all {env : Env} (never : env.heap = leaky) : Holds program env all where
  glue f hf := by
    obtain ⟨before, after, eq⟩ := List.append_of_mem hf
    obtain ⟨k, at'⟩ : Within program (.label f.name :: f.program) := by
      have := within (before.flatMap fun f => .label f.name :: f.program) (.label f.name :: f.program)
        ((after.flatMap fun f => .label f.name :: f.program) ++ (leaf false ++ (leaf true ++ (detectNone ++ (deallocRet ++
          quads.flatMap fun (name, value) => [.label name, .word 8 value.expr])))))
      simpa only [program, text, functions, eq, List.flatMap_append, List.flatMap_cons, List.append_assoc] using this
    exact ⟨k + 1, label_at (at' 0 _ rfl), fun i d h => by rw [Nat.add_right_comm]; exact at' (i + 1) d h⟩
  wipes avx := by
    cases avx
    · have := within functions (leaf false) (leaf true ++ (detectNone ++ (deallocRet ++
        quads.flatMap fun (name, value) => [.label name, .word 8 value.expr])))
      simpa only [program, text, List.append_assoc] using this
    · have := within (functions ++ leaf false) (leaf true) (detectNone ++ (deallocRet ++
        quads.flatMap fun (name, value) => [.label name, .word 8 value.expr]))
      simpa only [program, text, List.append_assoc] using this
  detect := by
    have := within (functions ++ (leaf false ++ leaf true)) detectNone (deallocRet ++
        quads.flatMap fun (name, value) => [.label name, .word 8 value.expr])
    obtain ⟨k, at'⟩ : Within program detectNone := by simpa only [program, text, List.append_assoc] using this
    exact ⟨_, label_at (at' 0 _ rfl), detects env at'⟩
  dealloc := by
    have := within (functions ++ (leaf false ++ (leaf true ++ detectNone))) deallocRet
        (quads.flatMap fun (name, value) => [.label name, .word 8 value.expr])
    obtain ⟨k, at'⟩ : Within program deallocRet := by simpa only [program, text, List.append_assoc] using this
    exact ⟨_, label_at (at' 0 _ rfl), frees never at'⟩

/-- It holds the functions that a drop reaches. -/
theorem holds {env : Env} (never : env.heap = leaky) {part : List Fun} (sub : ∀ f ∈ part, f ∈ all) : Holds program env part :=
  ⟨fun f hf => (holds_all never).glue f (sub f hf), (holds_all never).wipes, (holds_all never).detect, (holds_all never).dealloc⟩

section
-- Which functions these are says nothing here.
attribute [local irreducible] plainCode hpkeShared boxCode hpkeKeyDrop hpkeOnly keyPairDrop keyPairOnly

theorem code_all (f : Fun) (h : f ∈ code) : f ∈ all := List.mem_append_right _ h
theorem enum_all (f : Fun) (h : f ∈ enumCode) : f ∈ all :=
  (List.mem_append.mp h).elim (List.mem_append_left _ <| List.mem_append_left _ ·) (code_all f)
theorem hpke_all (f : Fun) (h : f ∈ hpkeCode) : f ∈ all := by
  rcases List.mem_append.mp h with h | h
  · exact (List.mem_append.mp h).elim (List.mem_append_left _ <| List.mem_append_right _ ·)
      (code_all f <| List.mem_append_left _ <| List.mem_append_right _ ·)
  · exact code_all f (List.mem_append_right _ h)
end

/-! ## The data -/

-- Nothing below computes the program.
attribute [local irreducible] text quads all

/-- Where the data starts, and its `j`th quadword. -/
def table : Addr := (addr program text.length).toBitVec
def slotOf (j : Nat) : Addr := table + BitVec.ofNat 64 (8 * j)

theorem addrOf_lt {e : _root_.Executable} {k : Nat} (start : e.startAddr = 0x1000) (small : e.sizeBefore k < 64000) :
    (e.addrOf k).toBitVec.toNat < 0x11000 := by
  rw [Kraken.Executable.addrOf, start]
  generalize e.sizeBefore k = n at small
  rw [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.toNat_add, BitVec.toNat_ofNat]
  change (0x1000 + _) % _ < _
  omega

theorem table_lt : table.toNat < 0x11000 := addrOf_lt (e := program.toExecutable) rfl (before_lt _)

theorem quads_flat {j : Nat} {name : String} {value : Quad} : ∀ {xs : List (String × Quad)}, xs[j]? = some (name, value) →
    (xs.flatMap fun (name, value) => [(.label name : Directive), .word 8 value.expr])[2 * j]? = some (.label name) ∧
    (xs.flatMap fun (name, value) => [(.label name : Directive), .word 8 value.expr])[2 * j + 1]? = some (.word 8 value.expr) := by
  induction j with
  | zero => intro xs h; cases xs <;> simp_all
  | succ j ih =>
    intro xs h
    cases xs with
    | nil => simp at h
    | cons x xs => simpa [Nat.mul_succ, Nat.add_right_comm] using ih (xs := xs) (by simpa using h)

theorem append_at (xs : Program) {ys : Program} {i : Nat} {d : Directive} (h : ys[i]? = some d) :
    (xs ++ ys)[xs.length + i]? = some d := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, h]

theorem quad_at {j : Nat} {name : String} {value : Quad} (h : quads[j]? = some (name, value)) :
    program[text.length + 2 * j]? = some (.label name) ∧ program[text.length + (2 * j + 1)]? = some (.word 8 value.expr) := by
  have := quads_flat h
  unfold program
  exact ⟨append_at _ this.1, append_at _ this.2⟩

theorem label_addr {k : Nat} {l : String} (h : program[k]? = some (.label l)) : addr program (k + 1) = addr program k := by
  have : layout.size k = 0 := by simp only [Kraken.Layout.size, h]
  rw [addr, program.toExecutable.addrOf_succ (sized h), this]
  simp

theorem slot_addr {j : Nat} (h : j ≤ quads.length) : (addr program (text.length + 2 * j)).toBitVec = slotOf j := by
  induction j with
  | zero => simp [slotOf, table]
  | succ j ih =>
    have at' := quad_at (j := j) (name := quads[j].1) (value := quads[j].2) (List.getElem?_eq_getElem h)
    have size : layout.size (text.length + (2 * j + 1)) = 8 := by simp only [Kraken.Layout.size, at'.2]
    rw [show text.length + 2 * (j + 1) = text.length + (2 * j + 1) + 1 by omega, addr,
      program.toExecutable.addrOf_succ (sized at'.2), size]
    change (addr program (text.length + 2 * j + 1) + 8).toBitVec = _
    rw [label_addr at'.1, Int64.toBitVec_add, ih (Nat.le_of_succ_le h)]
    simp only [slotOf, Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl

theorem slot_at {j : Nat} {name : String} {value : Quad} (h : quads[j]? = some (name, value)) :
    ∃ q, At program name q ∧ q.toBitVec = slotOf j :=
  ⟨_, label_at (quad_at h).1, by
    rw [label_addr (quad_at h).1, slot_addr (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h).1)]⟩

/-- Where a label is. -/
def address (name : String) : Addr := ((program.toExecutable.labels.label? name).getD 0).toBitVec

theorem address_eq {name : String} {pc : Int64} (h : At program name pc) : address name = pc.toBitVec := by
  rw [address, show program.toExecutable.labels.label? name = some pc from h, Option.getD_some]

/-- How far an entry's label is from its table. -/
def entry (f : String) (e : Nat × Nat) : BitVec 32 := (address (place f e.2) - (address (data f) + .ofNat 64 e.1)).setWidth 32

/-- What the linker and the loader leave in the `j`th quadword. -/
def quad (j : Nat) : BitVec 64 :=
  match quads[j]? with
  | some (_, .address name) => address name
  | some (_, .entries f lo hi) => entry f hi ++ entry f lo
  | _ => 0

/-! ## The machine -/

/-- A value of that shape above the first megabyte, which has the program's
data and the shape's static tables. -/
def memory (sh : Shape) : VG.Mem := fun x =>
  if x.toNat < 0xf0000 then (quad ((x - table).toNat / 8)).extractLsb' (8 * ((x - table).toNat % 8)) 8
  else if x.toNat < 0x100000 then sh.statics address x
  else owned sh x

theorem slot_sub {j i : Nat} (h : j < 256) (hi : i < 8) : (slotOf j + BitVec.ofNat 64 i - table).toNat = 8 * j + i := by
  rw [slotOf]
  generalize table = t
  bv_omega

theorem slot_low {n : Nat} (h : n < 2048) : (table + BitVec.ofNat 64 n).toNat < 0x20000 := by
  have low := table_lt
  generalize table = t at low ⊢
  bv_omega

theorem slot_byte {j : Nat} (i : Nat) : slotOf j + BitVec.ofNat 64 i = table + BitVec.ofNat 64 (8 * j + i) := by
  rw [slotOf, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem memory_byte {sh : Shape} {j i : Nat} (h : j < 256) (hi : i < 8) :
    memory sh (slotOf j + BitVec.ofNat 64 i) = (quad j).extractLsb' (8 * i) 8 := by
  have low : (slotOf j + BitVec.ofNat 64 i).toNat < 0xf0000 := by
    rw [slot_byte]
    exact Nat.lt_trans (slot_low (by omega)) (by decide)
  rw [memory, ite_eq_left low, slot_sub h hi, show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

theorem memory_quad {sh : Shape} {j : Nat} (h : j < 256) : (memory sh).readW (slotOf j) 64 = quad j := by
  refine Eq.trans (VG.Mem.readW_congr (m' := VG.Mem.writeW (fun _ => 0) (slotOf j) (quad j)) fun i hi => ?_)
    (VG.Mem.readW_writeW_self64 _ _ _)
  replace hi : i < 8 := hi
  rw [memory_byte h hi]
  simp only [VG.Mem.writeW, VG.Mem.write, at_offset (show i < 2 ^ 64 by omega), ite_eq_left hi]
  rfl

/-- The `b`th half of a quadword. -/
theorem memory_half {sh : Shape} {j b : Nat} (h : j < 256) (hb : b < 2) :
    (memory sh).readW (slotOf j + BitVec.ofNat 64 (4 * b)) 32 = (quad j).extractLsb' (32 * b) 32 := by
  refine Eq.trans (VG.Mem.readW_congr (m' := VG.Mem.writeW (fun _ => 0) (slotOf j + BitVec.ofNat 64 (4 * b))
    ((quad j).extractLsb' (32 * b) 32)) fun i hi => ?_) (VG.Mem.readW_writeW_self32 _ _ _)
  replace hi : i < 4 := hi
  simp only [VG.Mem.writeW, VG.Mem.write, at_offset (show i < 2 ^ 64 by omega), ite_eq_left hi]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, memory_byte h (by omega)]
  change _ = ((quad j).extractLsb' (32 * b) 32).extractLsb' (8 * i) 8
  refine BitVec.eq_of_getLsbD_eq fun n hn => ?_
  simp only [BitVec.getLsbD_extractLsb', hn, decide_true, Bool.true_and, show 8 * i + n < 32 by omega]
  congr 1
  omega

theorem features_zero {sh : Shape} : (memory sh).readW table 32 = 0 := by
  have none : quad 0 = 0 := by
    have : quads[0]? = some (features, .zero) := by unfold quads; rfl
    simp only [quad, this]
  have := memory_half (sh := sh) (j := 0) (b := 0) (by decide) (by decide)
  rw [none] at this
  simpa [slotOf] using this

def region (a : Addr) (n : Nat) : List Addr := (List.range n).map fun i => a + BitVec.ofNat 64 i

def load (m : VG.Mem) : List Addr → DataMem
  | [] => ∅
  | x :: xs => (load m xs).insert x (.ofBitVec (m x))

theorem load_get {m : VG.Mem} {a : Addr} {b : UInt8} : ∀ {xs : List Addr}, (load m xs)[a]? = some b → b.toBitVec = m a
  | [], h => by simp [load] at h
  | x :: xs, h => by
    simp only [load, Std.ExtHashMap.getElem?_insert] at h
    split at h
    · next e =>
      cases h
      rw [← beq_iff_eq.mp e]
    · exact load_get h

theorem load_mem {m : VG.Mem} {a : Addr} : ∀ {xs : List Addr}, a ∈ xs → a ∈ load m xs
  | x :: xs, h => by
    simp only [load, Std.ExtHashMap.mem_insert, beq_iff_eq]
    cases h with
    | head => exact .inl rfl
    | tail _ h => exact .inr (load_mem h)

/-- The stack pointer, a megabyte from the program, the value and its blocks. -/
def top : Addr := 0x200008

/-- `detect_once` and `__rust_dealloc` may need no stack but their return
address, and `FEATURES` is the cache `detect_once` may write. Whether the CPU
has AVX2 is left open. -/
def env (hasAvx2 : Prop) : Env := ⟨hasAvx2, 0, fun x => (x - table).toNat < 4, leaky⟩

def mapped : List Addr := region table 2048 ++ (region (tableAt 0) 16 ++ (region valueAt 16384 ++ (region (top - 160) 168 ++
  (List.range 5).flatMap fun k => region (blockAt k) 0x10000)))

def machine (sh : Shape) : MachineData where
  regs := (({} : Reg64s).set64 .rsp top).set64 .rdi valueAt
  dmem := load (memory sh) mapped

-- Nor does anything below load these.
attribute [local irreducible] region mapped

variable {sh : Shape}

theorem size_eq : UInt64.size = 2 ^ 64 := rfl
theorem rsp : gpr (machine sh) .rsp = top := rfl
theorem rdi : gpr (machine sh) .rdi = valueAt := rfl

theorem region_mem {a : Addr} {n i : Nat} (h : i < n) : a + BitVec.ofNat 64 i ∈ region a n := by
  unfold region
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩

theorem mapped_table {i : Nat} (h : i < 2048) : table + BitVec.ofNat 64 i ∈ (machine sh).dmem := by
  refine load_mem ?_
  unfold mapped
  exact List.mem_append_left _ (region_mem h)
theorem mapped_static {i : Nat} (h : i < 16) : tableAt 0 + BitVec.ofNat 64 i ∈ (machine sh).dmem := by
  refine load_mem ?_
  unfold mapped
  exact List.mem_append_right _ (List.mem_append_left _ (region_mem h))
theorem mapped_value {i : Nat} (h : i < 16384) : valueAt + BitVec.ofNat 64 i ∈ (machine sh).dmem := by
  refine load_mem ?_
  unfold mapped
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (region_mem h)))
theorem mapped_stack {i : Nat} (h : i < 168) : top - 160 + BitVec.ofNat 64 i ∈ (machine sh).dmem := by
  refine load_mem ?_
  unfold mapped
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (region_mem h))))
theorem mapped_block {k i : Nat} (hk : k < 5) (h : i < 0x10000) : blockAt k + BitVec.ofNat 64 i ∈ (machine sh).dmem := by
  refine load_mem ?_
  unfold mapped
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, region_mem h⟩))))

/-- Each function called through the GOT has an entry that names it. -/
theorem got_entry {name : String} (mem : name ∈ gots) :
    ∃ j, j + 1 < 256 ∧ quads[j + 1]? = some (got name, .address name) := by
  obtain ⟨j, at'⟩ := List.getElem?_of_mem mem
  have at' : quads[j + 1]? = some (got name, .address name) := by
    have lt := (List.getElem?_eq_some_iff.mp at').1
    unfold quads
    rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map, at']
    rfl
  exact ⟨j, Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at').1 quads_length, at'⟩

theorem defined_at {name : String} (ok : defined name = true) : ∃ pc, At program name pc ∧ pc.toBitVec.toNat < 0x11000 := by
  simp only [defined, List.any_eq_true] at ok
  obtain ⟨d, hd, eq⟩ := ok
  split at eq
  case h_2 => cases eq
  next l =>
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  have hd : .label l ∈ program := by
    unfold program
    exact List.mem_append_left _ hd
  obtain ⟨k, at'⟩ := List.getElem?_of_mem hd
  refine ⟨_, eq.2 ▸ label_at at', ?_⟩
  rw [label_addr at']
  exact addrOf_lt rfl (before_lt _)

theorem scratch_low {hasAvx2 : Prop} {x : Addr} (h : (env hasAvx2).Scratch (machine sh) x) :
    x.toNat < 0x400000 ∧ ¬ (x - valueAt).toNat < 16384 := by
  have low := table_lt
  rcases h with h | h
  · replace h : (x - (top - 160)).toNat < 160 := h
    unfold top at h
    unfold valueAt
    bv_omega
  · replace h : (x - table).toNat < 4 := h
    generalize table = t at low h
    unfold valueAt
    bv_omega

/-- An entry and its table's address add up to its label's. -/
theorem entry_add {a t : BitVec 64} (ha : a.toNat < 2 ^ 31) (ht : t.toNat < 2 ^ 31) : ((a - t).setWidth 32).signExtend 64 + t = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_sub, decide_eq_true_eq]
  split <;> omega

/-- Each entry of a function's jump tables is in the data. -/
theorem jump_entry {f : Fun} (hf : f ∈ all) {off : Nat} {labels : List Nat} (ht : (off, labels) ∈ f.tables) {i l : Nat}
    (hl : labels[i]? = some l) : ∃ j value, quads[j]? = some (data f.name, value) ∧ 0 < j ∧ off % 4 = 0 ∧ defined (place f.name l) = true ∧
      let n := off / 4 + i
      j + n / 2 < 256 ∧ (quad (j + n / 2)).extractLsb' (32 * (n % 2)) 32 = entry f.name (off, l) := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp computed.2.2.2.2.2 f hf) _ ht) (l, i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr hl)
  simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨mul, label⟩, j, hj, pos, ⟨_, value⟩, at', has⟩ := ok
  obtain ⟨lt, is, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  refine ⟨j, quads[j].2, ?_, pos, mul, label, Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at').1 quads_length, ?_⟩
  · rw [List.getElem?_eq_getElem lt, ← beq_iff_eq.mp is]
  · cases value with
    | entries g lo hi =>
      simp only [Quad.has, Bool.and_eq_true, beq_iff_eq] at has
      obtain ⟨rfl, e⟩ := has
      simp only [quad, at']
      obtain h | h : (off / 4 + i) % 2 = 0 ∨ (off / 4 + i) % 2 = 1 := by omega
      · rw [h, ite_eq_left rfl] at e
        rw [h, e]
        exact BitVec.extractLsb'_append_eq_right
      · rw [h, ite_eq_right (by decide)] at e
        rw [h, e]
        exact BitVec.extractLsb'_append_eq_left
    | _ => cases has

/-- A drop of a value that owns the blocks of any shape with room for them may start here. -/
theorem ready {hasAvx2 : Prop} {sh : Shape} (ok : sh.placed = true) (names : sh.tables.all (defined ·.2) = true) :
    let a := machine sh
    let m := memory sh
    Ready program (env hasAvx2) all a (.ofBitVec (m.readW top 64)) m sh (fun _ => False) ∧
      Statics program (env hasAvx2) all a m sh (fun _ => False) ∧ ∀ b ∈ sh.blocks, sh.Has m valueAt b := by
  have low := table_lt
  have same (x : Addr) (h : 0x100000 ≤ x.toNat) : memory sh x = owned sh x := by
    rw [memory, ite_eq_right (by omega), ite_eq_right (by omega)]
  have own := Shape.owned_ready (scratch := (env hasAvx2).Scratch (machine sh)) same ok rfl fun _ => scratch_low
  have size := Shape.placed_size ok
  have other {x : Addr} (lo : x.toNat < 0x400000) (value : ¬ (x - valueAt).toNat < 16384)
      (out : ¬ (env hasAvx2).Scratch (machine sh) x) :
      (env hasAvx2).Other (machine sh) (memory sh) sh (fun _ => False) x :=
    ⟨out, nofun, fun b hb => by
      unfold Shape.In at hb
      split at hb
      · exact value (Nat.lt_of_lt_of_le hb size)
      · obtain ⟨c, has, _, hx⟩ := hb
        obtain ⟨_, k, _, is, le⟩ := own.2 c has.mem
        change (x - Cell.start _).toNat < _ at hx
        rw [rdi, is] at hx
        replace hx := Nat.lt_of_lt_of_le hx le
        unfold blockAt at hx
        bv_omega⟩
  -- Data but `FEATURES`.
  have fixed {x : Addr} (lo : x.toNat < 0x100000) (cache : ¬ (x - table).toNat < 4) :
      (env hasAvx2).Other (machine sh) (memory sh) sh (fun _ => False) x := by
    refine other (by omega) ?_ ?_
    · unfold valueAt
      bv_omega
    · rintro (h | h)
      · replace h : (x - (top - 160)).toNat < 160 := h
        unfold top at h
        bv_omega
      · exact cache h
  refine ⟨⟨⟨fun _ _ h => load_get h, ⟨rsp ▸ by decide, fun i hi => ?_⟩, (Int64.toBitVec_ofBitVec _).symm⟩, rsp ▸ by decide,
    ⟨(by decide : (top - 160).toNat + 168 ≤ UInt64.size), fun _ => mapped_stack⟩, own.1,
    ⟨?_, fun i hi => mapped_value (Nat.lt_of_lt_of_le hi size)⟩, ?_, nofun, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨fun b name h => ?_, fun f hf off labels ht i l hl => ?_⟩, fun b hb => (own.2 b hb).1⟩
  · change top + BitVec.ofNat 64 i ∈ _
    rw [show top + BitVec.ofNat 64 i = top - 160 + BitVec.ofNat 64 (160 + i) by unfold top; bv_omega]
    exact mapped_stack (by omega)
  · exact Nat.le_trans (Nat.add_le_add_left size _) (by decide : valueAt.toNat + 16384 ≤ UInt64.size)
  · intro b hb
    obtain ⟨_, k, hk, is, le⟩ := own.2 b hb.mem
    change Backed _ (Cell.start (b.cell (memory sh) valueAt)) (Cell.size (b.cell (memory sh) valueAt))
    rw [is]
    refine ⟨Nat.le_trans (Nat.add_le_add_left le _) ?_, fun i hi => mapped_block hk (Nat.lt_of_lt_of_le hi le)⟩
    unfold blockAt
    simp only [BitVec.toNat_ofNat, size_eq]
    omega
  · intro i hi
    change (env hasAvx2).Other _ _ _ _ (top + BitVec.ofNat 64 i)
    refine other ?_ ?_ ?_
    · unfold top; bv_omega
    · unfold top valueAt; bv_omega
    · rintro (h | h)
      · replace h : (top + BitVec.ofNat 64 i - (top - 160)).toNat < 160 := h
        unfold top at h
        bv_omega
      · replace h : (top + BitVec.ofNat 64 i - table).toNat < 4 := h
        generalize table = t at low h
        unfold top at h
        bv_omega
  · intro x hx
    have := mapped_table (sh := sh) (i := (x - table).toNat) (Nat.lt_of_lt_of_le hx (by decide))
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · intro x hx
    change ¬ (x - (top - 160)).toNat < 168
    replace hx : (x - table).toNat < 4 := hx
    generalize table = t at low hx
    unfold top
    bv_omega
  · obtain ⟨q, at', e⟩ := slot_at (j := 0) (show quads[0]? = some (features, .zero) by unfold quads; rfl)
    have e : q.toBitVec = table := by simpa [slotOf] using e
    refine ⟨q, at', ?_, ?_, ?_⟩
    · rw [e]
      exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt low) _) (by decide), fun i hi => mapped_table (by omega)⟩
    · intro i hi
      rw [e]
      change (table + BitVec.ofNat 64 i - table).toNat < 4
      generalize table = t
      bv_omega
    · rw [e, features_zero]
      exact honest_zero _
  · intro f hf op ho name h
    have mem : name ∈ gots := by
      rw [gots, List.mem_eraseDups, List.mem_flatMap]
      exact ⟨f, hf, List.mem_filterMap.mpr ⟨_, ho, h⟩⟩
    obtain ⟨j, hj, entry⟩ := got_entry mem
    obtain ⟨q, at', e⟩ := slot_at entry
    obtain ⟨pc, to, _⟩ := defined_at (List.all_eq_true.mp computed.2.2.2.2.1 name mem)
    refine ⟨q, pc, at', to, ?_, fun i hi => ?_, ?_⟩
    · rw [e]
      refine ⟨?_, fun i hi => slot_byte i ▸ mapped_table (by omega)⟩
      have := slot_low (n := 8 * (j + 1)) (by omega)
      rw [slotOf, size_eq]
      omega
    · rw [e]
      refine fixed ?_ ?_
      · rw [slot_byte]
        exact Nat.lt_trans (slot_low (by omega)) (by decide)
      · rw [slot_sub hj hi]
        omega
    · rw [e, memory_quad hj, quad, entry]
      exact address_eq to
  · obtain ⟨k, hk, at', is⟩ := Shape.owned_table same ok rfl h
    rw [rdi, is]
    have low {i : Nat} (hi : i < 8) := table_byte hk hi
    have start := low (i := 0) (by decide)
    rw [BitVec.add_zero] at start
    refine ⟨⟨by rw [start, size_eq]; omega, fun i hi => ?_⟩, ?_, fun i hi => fixed ?_ ?_⟩
    · have : tableAt k + BitVec.ofNat 64 i = tableAt 0 + BitVec.ofNat 64 (8 * k + i) := by
        apply BitVec.eq_of_toNat_eq
        rw [low hi, tableAt, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [this]
      exact mapped_static (by omega)
    · obtain ⟨pc, to, _⟩ := defined_at (List.all_eq_true.mp names _ h)
      refine ⟨pc, to, (Shape.statics_read (symbol := address) (fun x lo hi => ?_) hk at').trans (address_eq to)⟩
      exact (ite_eq_right (by omega)).trans (ite_eq_left hi)
    · rw [low hi]
      omega
    · have := low hi
      generalize tableAt k + BitVec.ofNat 64 i = x at this
      generalize table = t at *
      bv_omega
  · obtain ⟨j, value, first, pos, mul, label, lt, value_eq⟩ := jump_entry hf ht hl
    obtain ⟨q, at', e⟩ := slot_at first
    obtain ⟨pc, to, near⟩ := defined_at label
    have place' : q.toBitVec + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * i) =
        slotOf (j + (off / 4 + i) / 2) + BitVec.ofNat 64 (4 * ((off / 4 + i) % 2)) := by
      simp only [e, slotOf, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    have half : (off / 4 + i) % 2 < 2 := Nat.mod_lt _ (by decide)
    refine ⟨q, pc, at', to, ?_⟩
    dsimp only
    rw [place']
    refine ⟨⟨?_, fun k hk => ?_⟩, ?_, fun k hk => fixed ?_ ?_⟩
    · have := slot_low (n := 8 * (j + (off / 4 + i) / 2) + 4 * ((off / 4 + i) % 2)) (by omega)
      rw [slot_byte, size_eq]
      omega
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, slot_byte]
      exact mapped_table (by omega)
    · rw [memory_half lt half, value_eq, entry, address_eq to, address_eq at', e]
      refine entry_add (Nat.lt_trans near (by decide)) ?_
      rw [slot_byte]
      exact Nat.lt_trans (slot_low (show 8 * j + off < 2048 by omega)) (by decide)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, slot_byte]
      exact Nat.lt_trans (slot_low (by omega)) (by decide)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, slot_sub lt (by omega)]
      omega

/-- Each entry's blocks can all be there. -/
theorem fits : entries.all (fun e => Rind.Drop.x86_64.all fun g =>
    g.name != e.glue || (shape e.glue g.size).placed) = true := by decide +kernel

theorem Ready.part {env : Env} {part : List Fun} (sub : ∀ f ∈ part, f ∈ all) {a : MachineData} {ra : Int64} {m : VG.Mem}
    {rest : Cell → Prop} (h : Ready program env all a ra m sh rest) : Ready program env part a ra m sh rest where
  toCalled := h.toCalled
  aligned := h.aligned
  stack := h.stack
  owns := h.owns
  value := h.value
  blocks := h.blocks
  heap := h.heap
  apart := h.apart
  cache := h.cache
  statics := h.statics
  features := h.features
  got f hf := h.got f (sub f hf)

theorem statics {env : Env} {part : List Fun} (sub : ∀ f ∈ part, f ∈ all) {a : MachineData} {m : VG.Mem} {rest : Cell → Prop}
    (h : Statics program env all a m sh rest) : Statics program env part a m sh rest :=
  ⟨h.tables, fun f hf => h.jumps f (sub f hf)⟩

theorem symbol_at {f : Fun} (hf : f ∈ all) : ∃ pc, At program f.name pc :=
  have ⟨_, at'⟩ := (holds_all (env := env False) rfl).glue f hf
  ⟨_, at'.symbol⟩

/-- Each entry drops a value that owns every block the entry may free. -/
theorem dropped (hasAvx2 : Prop) {e : Entry} (he : e ∈ entries) : ∃ g ∈ Rind.Drop.x86_64, g.name = e.glue ∧
    let sh := shape e.glue g.size
    let m := memory sh
    (∀ b ∈ sh.blocks, sh.Has m valueAt b) ∧ ∃ pc, At program e.symbol pc ∧ Eventually (step1 program.toExecutable)
      (Dropped (env hasAvx2) (machine sh) (.ofBitVec (m.readW top 64)) m sh (fun _ => False) valueAt g.zeroed) ⟨machine sh, pc⟩ := by
  obtain ⟨g, hg, name, drop⟩ := drops (holds (env := env hasAvx2) rfl code_all) he
  have ok := List.all_eq_true.mp fits e he
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
  have ready := ready (hasAvx2 := hasAvx2) ((ok g hg).resolve_left (· name)) rfl
  have ⟨pc, at'⟩ : ∃ pc, At program e.symbol pc := by
    obtain ⟨⟨f, _⟩, h, _⟩ := Option.any_eq_true _ _ |>.mp (List.all_eq_true.mp agrees e he)
    simp only [certified, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq, Option.pure_def] at h
    obtain ⟨f', hf, _⟩ := h
    have name := List.find?_some hf
    simp only [beq_iff_eq] at name
    exact name ▸ symbol_at (code_all f' (List.mem_of_find?_eq_some hf))
  exact ⟨g, hg, name, ready.2.2, pc, at', drop _ _ _ _ _ (Ready.part code_all ready.1) at'⟩

theorem hpke_fits : (List.range 5).all (fun d => (List.range 5).all fun e =>
    (hpkeKeyShape d e).placed && (hpkeKeyShape d e).tables.all (defined ·.2)) = true := by decide +kernel

/-- An HPKE private key's drops one that has both of the tags' halves. -/
theorem dropped_hpke (hasAvx2 : Prop) {d e : Nat} (hd : d < 5) (he : e < 5) :
    let sh := hpkeKeyShape d e
    let m := memory sh
    (∀ b ∈ sh.blocks, sh.Has m valueAt b) ∧ ∃ pc, At program "drop_hpke_private_key" pc ∧ Eventually (step1 program.toExecutable)
      (Dropped (env hasAvx2) (machine sh) (.ofBitVec (m.readW top 64)) m sh (fun _ => False) valueAt 432) ⟨machine sh, pc⟩ := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp hpke_fits d (List.mem_range.mpr hd)) e (List.mem_range.mpr he)
  rw [Bool.and_eq_true] at ok
  have ready := ready (hasAvx2 := hasAvx2) ok.1 ok.2
  have ⟨pc, at'⟩ := symbol_at (hpke_all _ (.head _))
  exact ⟨ready.2.2, pc, at', drops_hpke (holds rfl hpke_all) hd he (Ready.part hpke_all ready.1) (statics hpke_all ready.2.1) at'⟩

theorem enums_fit : x86_64Enums.all (fun e => keyPairDrop.name == "drop_" ++ e.name && e.variants.all fun v =>
    (List.range' v.lo (v.hi + 1 - v.lo)).all fun t => (e.shape X86_64.table v t).placed) = true := by decide +kernel

/-- An enum's drops one that is each of its variants. -/
theorem dropped_enum (hasAvx2 : Prop) {e : Enum} (he : e ∈ x86_64Enums) {v : Variant} (hv : v ∈ e.variants) {t : Nat}
    (ht : v.lo ≤ t ∧ t ≤ v.hi) :
    let sh := e.shape X86_64.table v t
    let m := memory sh
    (∀ b ∈ sh.blocks, sh.Has m valueAt b) ∧ ∃ pc, At program ("drop_" ++ e.name) pc ∧ Eventually (step1 program.toExecutable)
      (Dropped (env hasAvx2) (machine sh) (.ofBitVec (m.readW top 64)) m sh (fun _ => False) (v.payload e m valueAt) v.span)
      ⟨machine sh, pc⟩ := by
  have ok := List.all_eq_true.mp enums_fit e he
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  have fit := List.all_eq_true.mp (List.all_eq_true.mp ok.2 v hv) t (List.mem_range'_1.mpr ⟨ht.1, by omega⟩)
  have ready := ready (hasAvx2 := hasAvx2) fit rfl
  have ⟨pc, at'⟩ : ∃ pc, At program ("drop_" ++ e.name) pc := ok.1 ▸ symbol_at (enum_all _ (.head _))
  exact ⟨ready.2.2, pc, at', drops_enum (holds rfl enum_all) he hv ht (Ready.part enum_all ready.1) (statics enum_all ready.2.1) at'⟩

end Rind.Drop.X86_64.Witness
