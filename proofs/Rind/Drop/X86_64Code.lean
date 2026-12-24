module
public import Rind.Drop.X86_64Entries
@[expose] public section

/-!
# The x86_64 release drops proven on Kraken

`X86_64Listing.lean` is the release build's glue as `Op`s, and `Fun.encode` its
bytes and relocations. `proofs/DropCheck.lean` requires the release ELF to hold them, as
`admin/drop-glue`'s `code` mode prints it without decoding, and reads the
bytes back through LLVM's disassembler and Kraken's parser, so `Fun.encode`
is not trusted. `Rind.Drop.X86_64Witness` has a program and a machine that
meet every premise.
-/

namespace Rind.Drop.X86_64
open VG

/-! ## Machine code -/

/-- A register's number in an encoding. -/
def num : Reg64 → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- A relocation. Each field but a jump table's entry is the last four bytes of its instruction. -/
structure Reloc where
  off : Nat
  kind : String
  sym : String
  addend : Int := -4

def imm32 (n : BitVec 32) : List Nat := (List.range 4).map fun i => n.toNat / 256 ^ i % 256

/-- An instruction's bytes at the offset `at'`, where `jump` says how far each
label of its function `f` is from an offset. -/
def Op.encode (f : String) (at' : Nat) (jump : Nat → Nat → Option Int) : Op → Option (List Nat × List Reloc)
  | .label _ => some ([], [])
  | .load name => linked [0x8b, 0x05] "R_X86_64_PC32" name
  | .imm d n => some (low d ++ [0xb8 + num d % 8] ++ imm32 n, [])
  | .mov d s => some ([0x48 + 4 * (num s / 8) + num d / 8, 0x89, 0xc0 + 8 * (num s % 8) + num d % 8], [])
  | .get d r off => do return ([0x48 + 4 * (num d / 8) + num r / 8, 0x8b] ++ (← mem (num d % 8) r off), [])
  | .clear r off => do return ([0x48 + num r / 8, 0xc7] ++ (← mem 0 r off) ++ [0, 0, 0, 0], [])
  | .clear32 r off => do return (low r ++ [0xc7] ++ (← mem 0 r off) ++ [0, 0, 0, 0], [])
  | .test => some ([0x85, 0xc0], [])
  | .testq r => some ([0x48 + 5 * (num r / 8), 0x85, 0xc0 + 9 * (num r % 8)], [])
  | .mask k => some (0xa9 :: imm32 k, [])
  | .not => some ([0xf7, 0xd0], [])
  | .push r => some (low r ++ [0x50 + num r % 8], [])
  | .pop r => some (low r ++ [0x58 + num r % 8], [])
  | .free => some ([0x48, 0x83, 0xc4, 0x08], [])
  | .add r n =>
    if n < 128 then some ([0x48 + num r / 8, 0x83, 0xc0 + num r % 8, n], [])
    else if n < 2 ^ 31 then some ([0x48 + num r / 8, 0x81, 0xc0 + num r % 8] ++ imm32 (.ofNat 32 n), [])
    else none
  | .shl r => some ([0x48 + num r / 8, 0xc1, 0xe0 + num r % 8, 10], [])
  | .je (.here n) => short 0x74 n
  | .jne (.here n) => short 0x75 n
  | .jmp (.here n) => short 0xeb n
  | .je (.far n) => near [0x0f, 0x84] n
  | .jne (.far n) => near [0x0f, 0x85] n
  | .jmp (.far n) => near [0xe9] n
  | .je (.sym name) => linked [0x0f, 0x84] "R_X86_64_PLT32" name
  | .jne (.sym name) => linked [0x0f, 0x85] "R_X86_64_PLT32" name
  | .jmp (.sym name) => linked [0xe9] "R_X86_64_PLT32" name
  | .jmpGot name => linked [0xff, 0x25] "R_X86_64_GOTPCREL" name
  | .jmpReg r => some (low r ++ [0xff, 0xe0 + num r % 8], [])
  | .call name => linked [0xe8] "R_X86_64_PLT32" name
  | .callGot name => linked [0xff, 0x15] "R_X86_64_GOTPCREL" name
  | .callReg r => some (low r ++ [0xff, 0xd0 + num r % 8], [])
  | .loadGot d name => linked [0x48 + 4 * (num d / 8), 0x8b, 0x05 + 8 * (num d % 8)] "R_X86_64_GOTPCREL" name
  | .zero => some ([0x31, 0xc0], [])
  | .cmp r off k => do return (low r ++ [0x80] ++ (← mem 7 r off) ++ [k.toNat], [])
  | .cmpd r off k wide =>
    if k.toNat < 128 then do
      return ((if wide then [0x48 + num r / 8] else low r) ++ [0x83] ++ (← mem 7 r off) ++ [k.toNat], [])
    else none
  | .tag off r => if num r < 8 then do return ([0x0f, 0xb6] ++ (← mem 0 r off), []) else none
  | .cmpTag k => if k.toNat < 128 then some ([0x83, 0xf8, k.toNat], []) else none
  | .cmpq k => if k < 128 then some ([0x48, 0x83, 0xf8, k], []) else none
  | .ja (.here n) => short 0x77 n
  | .jbe (.here n) => short 0x76 n
  | .ja (.far n) => near [0x0f, 0x87] n
  | .jbe (.far n) => near [0x0f, 0x86] n
  | .ja (.sym _) | .jbe (.sym _) => none
  | .table off => some ([0x48, 0x8d, 0x0d, 0, 0, 0, 0], [⟨at' + 3, "R_X86_64_PC32", data f, off - 4⟩])
  | .entry => some ([0x48, 0x63, 0x04, 0x81], [])
  | .based => some ([0x48, 0x01, 0xc8], [])
  | .jmpMem r => if num r < 8 then do return (0xff :: (← mem 4 r 0), []) else none
  | .lea d r off => do return ([0x48 + 4 * (num d / 8) + num r / 8, 0x8d] ++ (← mem (num d % 8) r off), [])
  | .cmove => some ([0x48, 0x0f, 0x44, 0xc1], [])
  | .ret => some ([0xc3], [])
where
  low (r : Reg64) : List Nat := if num r < 8 then [] else [0x41]
  linked (code : List Nat) (kind sym : String) : Option (List Nat × List Reloc) :=
    some (code ++ [0, 0, 0, 0], [{ off := at' + code.length, kind, sym }])
  short (code n : Nat) : Option (List Nat × List Reloc) := do
    let d ← jump (at' + 2) n
    if -128 ≤ d ∧ d < 128 then some ([code, (d % 256).toNat], []) else none
  near (code : List Nat) (n : Nat) : Option (List Nat × List Reloc) := do
    let d ← jump (at' + code.length + 4) n
    if -2 ^ 31 ≤ d ∧ d < 2 ^ 31 then some (code ++ imm32 (.ofInt 32 d), []) else none
  /-- The operands `reg` and `off(%r)`, but for `rsp` and `r12`, which take one more byte. -/
  mem (reg : Nat) (r : Reg64) (off : Nat) : Option (List Nat) :=
    let b := 8 * reg + num r % 8
    if num r % 8 = 4 then none
    else if off = 0 ∧ num r % 8 ≠ 5 then some [b]
    else if off < 128 then some [0x40 + b, off]
    else if off < 2 ^ 31 then some ((0x80 + b) :: imm32 (.ofNat 32 off))
    else none

/-- Instructions' bytes from the offset `at'`. A branch is as long wherever it goes. -/
def encodeAll (f : String) (jump : Nat → Nat → Option Int) : Nat → List Op → Option (List Nat × List Reloc)
  | _, [] => some ([], [])
  | at', op :: ops => do
    let (bytes, rels) ← op.encode f at' jump
    let (rest, more) ← encodeAll f jump (at' + bytes.length) ops
    return (bytes ++ rest, rels ++ more)

/-- Each label's offset, taking every branch to go nowhere. -/
def offsets (ops : List Op) (n : Nat) : Option Nat := do
  let i ← ops.findIdx? (· = .label n)
  let (before, _) ← encodeAll "" (fun _ _ => some 0) 0 (ops.take i)
  return before.length

def Fun.jump (f : Fun) (at' n : Nat) : Option Int := (offsets f.body n).map fun l => l - at'

def Fun.encode (f : Fun) : Option (List Nat × List Reloc) := encodeAll f.name f.jump 0 f.body

/-- The relocations of its jump tables, whose bytes are zero before the link.
The linker adds an entry's own offset to its distance from the label, which the
addend makes up for. -/
def Fun.entries (f : Fun) : Option (List Reloc) :=
  (f.tables.flatMap fun (off, labels) => labels.zipIdx.map fun (l, i) => (off + 4 * i, 4 * i, l)).mapM fun (at', i, l) => do
    return ⟨at', "R_X86_64_PC32", f.name, (← offsets f.body l) + i⟩

/-! ## The drops -/

/-- The paths found over Kraken's instructions are exactly the certificate's. -/
theorem agrees : entries.all (fun e => (certified e).any fun (f, g) =>
    g.boxed && (explore (step code (shape e.glue g.size)) 2000 { loc := .fn f 0 }).any (found g.paths)) = true := by decide +kernel

/-- Every variant of every enum certified has an accessor whose paths find it. -/
theorem variants_agree : x86_64Enums.all (fun e => e.variants.all fun v =>
    (code.find? (·.name == e.accessor v)).any fun f =>
      (explore (step code e.any) 8 { loc := .fn f 0 }).any (v.found e)) = true := by decide +kernel

/-- No function of `code` has a jump table. -/
theorem code_plain : ∀ f ∈ code, f.tables = [] := by decide +kernel

/-- The program holds a function, wherever its layout puts it. -/
def Within (p : Program) (part : Program) : Prop := ∃ k : Nat, ∀ (i : Nat) d, part[i]? = some d → p[k + i]? = some d

/-- The program is linked from the release glue, both wipes, and a
`detect_once` and a `__rust_dealloc` that meet their contracts. -/
structure Holds (p : Program) [Kraken.WellFormedLayout p] (env : Env) (code : List Fun) : Prop where
  glue : ∀ f ∈ code, ∃ k, Placed p f k
  wipes : ∀ avx, Within p (leaf avx)
  detect : ∃ pc, At p detect pc ∧ Detects p env pc
  dealloc : ∃ pc, At p dealloc pc ∧ Frees p env pc

theorem Holds.loaded {p : Program} [Kraken.WellFormedLayout p] {env : Env} {code : List Fun} (h : Holds p env code) : Loaded p env code where
  funs := h.glue
  sse2 := leaf_wipes (h.wipes false)
  avx2 := have ⟨pc, at', w⟩ := leaf_wipes (h.wipes true); ⟨pc, at', fun _ => w⟩
  detect := h.detect
  dealloc := h.dealloc

/-- Called at its symbol in any program that holds the release code, each entry
drops its value as its certificate says: a whole type's leaves every byte of
it zero and none of its blocks live. -/
theorem drops {p : Program} [Kraken.WellFormedLayout p] {env : Env} (image : Holds p env code) {e : Entry}
    (he : e ∈ entries) :
    ∃ g ∈ Rind.Drop.x86_64, g.name = e.glue ∧ ∀ a ra m rest pc, Ready p env code a ra m (shape e.glue g.size) rest →
      At p e.symbol pc → Eventually (step1 p.toExecutable) (Dropped env a ra m (shape e.glue g.size) rest (gpr a .rdi) g.zeroed) ⟨a, pc⟩ := by
  have ok := List.all_eq_true.mp agrees e he
  cases h : certified e with
  | none => simp [h] at ok
  | some fg =>
    obtain ⟨f, g⟩ := fg
    simp only [h, Option.any_some, Bool.and_eq_true] at ok
    simp only [certified, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq, Option.pure_def] at h
    obtain ⟨f', hf, g', hg, rfl, rfl⟩ := h
    have name := List.find?_some hf
    have entry := List.find?_some hg
    simp only [beq_iff_eq] at name entry
    refine ⟨g', List.mem_of_find?_eq_some hg, entry, fun a ra m rest pc ready at' => ?_⟩
    exact X86_64.wipes image.loaded (List.mem_of_find?_eq_some hf)
      (fun _ mem => Glue.covers (List.all_eq_true.mp x86_64_ok g' (List.mem_of_find?_eq_some hg)) ok.1 mem ..)
      ok.2 ready (.none p rfl code_plain) (name ▸ at')

/-- Called at its symbol in any program that holds the release code, the
accessor of a variant returns the address of the variant's payload if the
value, whose tag fits a byte, is of that variant, or null if not, and every
byte outside its scratch stays as it was. -/
theorem finds {p : Program} [Kraken.WellFormedLayout p] {env : Env} (image : Holds p env code) {e : Enum}
    (he : e ∈ x86_64Enums) {v : Variant} (hv : v ∈ e.variants) {a : MachineData} {ra : Int64} {m : VG.Mem} {pc : Int64}
    {rest : Cell → Prop} (ready : Ready p env code a ra m e.any rest) (at' : At p (e.accessor v) pc) :
    Eventually (step1 p.toExecutable) (fun z => Back a ra z ∧ gpr z.data .rax = v.payload e m (gpr a .rdi) ∧
      ∀ x u, a.dmem[x]? = some u → ¬ env.Scratch a x → env.heap.Spares rest x → z.data.dmem[x]? = some u) ⟨a, pc⟩ := by
  obtain ⟨f, hf, found⟩ := Option.any_eq_true _ _ |>.mp
    (List.all_eq_true.mp (List.all_eq_true.mp variants_agree e he) v hv)
  have name := List.find?_some hf
  simp only [beq_iff_eq] at name
  exact X86_64.finds_at image.loaded code_plain ready (List.mem_of_find?_eq_some hf) found (name ▸ at')

end Rind.Drop.X86_64
