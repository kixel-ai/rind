module
public import Rind.Drop.Explore
public import Rind.Drop.X86_64Ops
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# Release drop glue on Kraken

`step` runs one `Op` on symbolic registers, stack and feature word, follows
calls into the glue's own functions, and refuses any use it does not list.
Paths meet at each load of the feature word: what they found of the last one
says nothing of the next.
`sound` proves it over Kraken's `step1`, for every program and layout that
holds the functions.

`detect_once` stays a contract (`Detects`): it reads CPUID, which Kraken lacks.
-/

namespace Rind.Drop.X86_64
open VG
open Rind.X86_64.Ground (Bytes Backed Extends)

def features : String := "rind::low::x86_64::cpu::FEATURES"
def detect : String := "rind::low::x86_64::cpu::detect_once"
def sse2 : String := "rind::low::x86_64::cpu::zero_bytes_sse2"
def avx2 : String := "rind::low::x86_64::cpu::zero_bytes_avx2"

/-- `cpuid.rs`'s AVX and AVX2 bits, which `zero_bytes_avx2` needs. -/
def avxBits : BitVec 32 := 0x300

/-- The registers the SysV ABI has a callee keep, besides `rsp`. -/
def saved : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

instance (r : Reg64) : Decidable (r ∈ saved) :=
  decidable_of_iff (saved.any fun q => decide (q = r)) (by simp)

/-! ## Contracts -/

/-- What the theorems leave open about the machine: whether its CPU has AVX2,
the stack `detect_once` needs below its return address, and the bytes it
writes besides (`FEATURES` and std's own feature cache). -/
structure Env where
  avx2 : Prop
  room : Nat
  cache : Addr → Prop

/-- A feature word that claims AVX and AVX2 only of a CPU with AVX2. -/
def Env.Honest (env : Env) (w : BitVec 32) : Prop := w &&& avxBits = avxBits → env.avx2

/-- `s` has just entered a function that returns to `ra`. `m` is its memory,
with any value for a byte Kraken does not map. -/
structure Called (s : MachineData) (ra : Int64) (m : VG.Mem) : Prop where
  bytes : Bytes m s.dmem
  top : Backed s.dmem (gpr s .rsp) 8
  ra : m.readW (gpr s .rsp) 64 = ra.toBitVec

/-- `z` has returned to `ra` from a function `s` had entered, as the ABI says. -/
structure Back (s : MachineData) (ra : Int64) (z : MachineState) : Prop where
  pc : z.pc = ra
  rsp : gpr z.data .rsp = gpr s .rsp + 8
  saved : ∀ r ∈ saved, gpr z.data r = gpr s r
  df : z.data.df = s.df
  ext : Extends s.dmem z.data.dmem

variable (p : Program) [Kraken.WellFormedLayout p]

/-- The routine at `pc` wipes `rsi` bytes at `rdi`, if its return address is elsewhere. -/
def Wipes (pc : Int64) : Prop :=
  ∀ s ra m, Called s ra m → Backed s.dmem (gpr s .rdi) (gpr s .rsi).toNat →
    (∀ i < 8, ¬ (gpr s .rsp + BitVec.ofNat 64 i - gpr s .rdi).toNat < (gpr s .rsi).toNat) →
    Eventually (step1 p.toExecutable) (fun z => Back s ra z ∧
      Bytes (Rind.Zero.wipe m (gpr s .rdi) (gpr s .rsi).toNat) z.data.dmem) ⟨s, pc⟩

/-- The feature word in memory is honest. -/
def Env.Static (env : Env) (m : VG.Mem) : Prop := ∀ q, At p features q → env.Honest (m.readW q.toBitVec 32)

/-- The routine at `pc` returns an honest feature word in `eax`, leaves one in
memory, and writes only its stack and its cache. -/
def Detects (env : Env) (pc : Int64) : Prop :=
  ∀ s ra m, Called s ra m → Backed s.dmem (gpr s .rsp - BitVec.ofNat 64 env.room) env.room →
    (gpr s .rsp).toNat % 16 = 8 → (∀ x, env.cache x → x ∈ s.dmem) → env.Static p m →
    Eventually (step1 p.toExecutable) (fun z => Back s ra z ∧
      env.Honest ((gpr z.data .rax).setWidth 32) ∧
      ∃ m', Bytes m' z.data.dmem ∧ env.Static p m' ∧
        ∀ x, ¬ env.cache x → ¬ Below (gpr s .rsp) env.room x → m' x = m x) ⟨s, pc⟩

/-- The program holds `f` whole from its `k`th directive on, where `f`'s symbol
is. LLVM merges functions with the same code, so two may be at one place. -/
structure Placed (f : Fun) (k : Nat) : Prop where
  symbol : At p f.name (addr p k)
  body : ∀ (i : Nat) d, f.program[i]? = some d → p[k + i]? = some d

/-- The program holds every function of `code` whole, and routines that meet
the contracts of the ones `step` does not enter. -/
structure Loaded (env : Env) (code : List Fun) : Prop where
  funs : ∀ f ∈ code, ∃ k, Placed p f k
  sse2 : ∃ pc, At p sse2 pc ∧ Wipes p pc
  avx2 : ∃ pc, At p avx2 pc ∧ (env.avx2 → Wipes p pc)
  detect : ∃ pc, At p detect pc ∧ Detects p env pc

/-- The stack a drop may use: eight quadwords, the last of them `detect_once`'s
return address, and what that needs. -/
def Env.stack (env : Env) : Nat := env.room + 64

/-- The bytes a drop may change besides its value. -/
def Env.Scratch (env : Env) (a : MachineData) (x : Addr) : Prop :=
  Below (gpr a .rsp) env.stack x ∨ env.cache x

/-- `a` has just called a drop of the `size` bytes at `rdi`. -/
structure Ready (env : Env) (code : List Fun) (a : MachineData) (ra : Int64) (m : VG.Mem) (size : Nat) : Prop
    extends Called a ra m where
  aligned : (gpr a .rsp).toNat % 16 = 8
  stack : Backed a.dmem (gpr a .rsp - BitVec.ofNat 64 env.stack) (env.stack + 8)
  value : Backed a.dmem (gpr a .rdi) size
  /-- The value is apart from the return address and all a drop may write. -/
  apart : ∀ i < 8, ¬ (gpr a .rsp + BitVec.ofNat 64 i - gpr a .rdi).toNat < size
  clear : ∀ x, (x - gpr a .rdi).toNat < size → ¬ env.Scratch a x
  cache : ∀ x, env.cache x → x ∈ a.dmem
  /-- The cache is apart from the stack and the return address. -/
  statics : ∀ x, env.cache x → ¬ (x - (gpr a .rsp - BitVec.ofNat 64 env.stack)).toNat < env.stack + 8
  features : ∃ q, At p features q ∧ Backed a.dmem q.toBitVec 4 ∧
    (∀ i < 4, env.cache (q.toBitVec + BitVec.ofNat 64 i)) ∧ env.Honest (m.readW q.toBitVec 32)
  /-- The loader has resolved each GOT entry, apart from all a drop may write. -/
  got : ∀ f ∈ code, ∀ op ∈ f.body, ∀ name, op.symbol = some name → ∃ q pc, At p (got name) q ∧ At p name pc ∧
    Backed a.dmem q.toBitVec 8 ∧ (∀ i < 8, ¬ env.Scratch a (q.toBitVec + BitVec.ofNat 64 i) ∧
      ¬ (q.toBitVec + BitVec.ofNat 64 i - gpr a .rdi).toNat < size) ∧
    m.readW q.toBitVec 64 = pc.toBitVec

/-! ## Symbolic execution -/

/-- What a register or a stack slot holds: a register's value on entry, a
constant, the path's feature word or its complement in the low 32 bits, the
address of the value's byte at `off`, of a symbol, or of an instruction of a
function, or anything. -/
inductive Val where
  | init (r : Reg64)
  | const (n : BitVec 32)
  | word
  | missing
  | field (off : Nat)
  | sym (name : String)
  | link (f : Fun) (i : Nat)
  | junk
  deriving DecidableEq

def Val.forget : Val → Val
  | .word | .missing => .junk
  | v => v

/-- Where in the value this points. -/
def Val.offset : Val → Option Nat
  | .init r => if r = .rdi then some 0 else none
  | .field off => some off
  | _ => none

/-- What a function whose `rax` holds this returns. -/
def Val.ret : Val → Ret
  | .const n => if n = 0 then .null else .any
  | .field off => .field off
  | _ => .any

/-- What ZF says: the feature word is zero, it has every bit of `k`, or the
value's byte at `off` was `k` on entry. Or what it is. -/
inductive Test where
  | word
  | missing (k : BitVec 32)
  | byte (off : Nat) (k : BitVec 8)
  | known (z : Bool)
  deriving DecidableEq

inductive Loc where
  | fn (f : Fun) (i : Nat)
  | leaf (avx : Bool)
  deriving DecidableEq

/-- A point on a path: the masks its feature word was found to have, and what
it found of the value and did to it. -/
structure Sym where
  loc : Loc
  regs : Reg64 → Val := .init
  /-- Pushed since entry, latest first. -/
  stack : List Val := []
  flags : Option Test := none
  has : List (BitVec 32) := []
  facts : List Fact := []
  effects : List Effect := []

def allRegs : List Reg64 := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

instance : Same Sym where
  same s t := s.loc = t.loc && s.effects = t.effects && s.stack = t.stack && s.flags = t.flags && s.has = t.has &&
    s.facts = t.facts && allRegs.all fun r => s.regs r = t.regs r
  eq {s t} h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨loc, effects⟩, stack⟩, flags⟩, has⟩, facts⟩, regs⟩ := h
    cases s
    cases t
    simp only at loc effects stack flags has facts regs
    simp only [Sym.mk.injEq]
    exact ⟨loc, funext fun r => regs r (by cases r <;> simp [allRegs]), stack, flags, has, facts, effects⟩

def Sym.set (s : Sym) (r : Reg64) (v : Val) : Sym := { s with regs := fun q => if q = r then v else s.regs q }

/-- `s` with a new feature word: nothing says anything of the last one. -/
def Sym.renew (s : Sym) : Sym :=
  { s with regs := fun r => (s.regs r).forget, stack := s.stack.map Val.forget, flags := none, has := [] }

def goto (code : List Fun) (f : Fun) : Target → Option Loc
  | .here n | .far n => (f.body.findIdx? (· = .label n)).map (.fn f <| · + 1)
  | .sym name =>
    if name = sse2 then some (.leaf false)
    else if name = avx2 then some (.leaf true)
    else (code.find? (·.name = name)).map (.fn · 0)

/-- `s` where ZF is known to be `z`. -/
def Sym.learn (s : Sym) (t : Test) (z : Bool) : Sym :=
  match t, z with
  | .missing k, true => { s with has := k :: s.has }
  | .byte off k, z => { s with facts := ⟨off, k, z⟩ :: s.facts }
  | _, _ => s

/-- Return to the caller: one on the path, or the entry's own. -/
def Sym.back (s : Sym) : Option (Next Sym) :=
  match s.stack with
  | [] => if ∀ r ∈ saved, s.regs r = .init r then some (.done ⟨s.facts, s.effects, (s.regs .rax).ret⟩) else none
  | .link f i :: stack => some (.go [{ s with stack, loc := .fn f i }])
  | _ :: _ => none

/-- A wipe, which the ABI lets change every register but the saved ones. -/
def Sym.wipe (s : Sym) (off n : Nat) : Sym :=
  { s with
    regs := fun r => if r ∈ saved then s.regs r else .junk
    flags := none, effects := s.effects ++ [.wipe [] off (.const n)] }

/-- The byte `n` past where `r` points: where it is in the value, and whether it was wiped. -/
def Sym.load (size : Nat) (s : Sym) (r : Reg64) (n : Nat) : Option (Nat × Bool) := do
  let off ← (s.regs r).offset
  return (off + n, ← wiped size (off + n) s.effects)

/-- One instruction, or one wipe. The AVX2 one needs a mask that found AVX and AVX2 (`List.any`,
as deciding `∃ k ∈ s.has` would try every 32-bit `k`). -/
def step (code : List Fun) (size : Nat) (s : Sym) : Option (Next Sym) :=
  match s.loc with
  | .leaf avx =>
    match (s.regs .rdi).offset, s.regs .rsi with
    | some off, .const n =>
      if off + n.toNat ≤ size ∧ (avx = true → s.has.any (· &&& avxBits == avxBits)) then (s.wipe off n.toNat).back
      else none
    | _, _ => none
  | .fn f i =>
    let on (s : Sym) : Option (Next Sym) := some (.go [{ s with loc := .fn f (i + 1) }])
    let fork (t : Target) (z : Bool) : Option (Next Sym) := do
      let test ← s.flags
      let loc ← goto code f t
      match test with
      | .known z' => return .go [{ s with loc := if z' = z then loc else .fn f (i + 1) }]
      | _ => return .go [{ s.learn test z with loc }, { s.learn test (!z) with loc := .fn f (i + 1) }]
    let jump (name : String) : Option (Next Sym) := (goto code f (.sym name)).map fun loc => .go [{ s with loc }]
    -- Room for the quadwords `Env.stack` allows.
    let call (name : String) : Option (Next Sym) :=
      if 8 ≤ s.stack.length then none
      else (goto code f (.sym name)).map fun loc => .go [{ s with stack := .link f (i + 1) :: s.stack, loc }]
    match f.body[i]? with
    | none => none
    | some op => match op with
      | .label _ => on s
      | .load name =>
        if name = features then some (.meet { s.renew.set .rax .word with loc := .fn f (i + 1) }) else none
      | .imm d n => if d = .rsp then none else on (s.set d (.const n))
      | .mov d q => if d = .rsp ∨ q = .rsp then none else on (s.set d (s.regs q))
      | .test =>
        match s.regs .rax with
        | .word => on { s with flags := some .word }
        | .const n => on { s with flags := some (.known (n = 0)) }
        | _ => none
      | .mask k => if s.regs .rax = .missing then on { s with flags := some (.missing k) } else none
      | .not => if s.regs .rax = .word then on (s.set .rax .missing) else none
      | .push r =>
        if r = .rsp ∨ 8 ≤ s.stack.length then none else on { s with stack := s.regs r :: s.stack }
      | .pop r =>
        match s.stack with
        | v :: stack => if r = .rsp then none else on ({ s with stack }.set r v)
        | [] => none
      | .free =>
        match s.stack with
        | _ :: stack => on { s with stack, flags := none }
        | [] => none
      | .add r n =>
        match (s.regs r).offset with
        | some off => if r = .rsp then none else on ({ s with flags := none }.set r (.field (off + n)))
        | none => none
      | .je t => fork t true
      | .jne t => fork t false
      | .jmp t => (goto code f t).map fun loc => .go [{ s with loc }]
      | .jmpGot name => jump name
      | .jmpReg r =>
        match s.regs r with
        | .sym name => if r = .rsp then none else jump name
        | _ => none
      | .call name =>
        if name = detect then
          -- The ABI's stack alignment too.
          if s.stack.length % 2 = 1 ∧ s.stack.length < 8 then
            let t := s.renew
            on ({ t with regs := fun r => if r ∈ saved then t.regs r else .junk }.set .rax .word)
          else none
        else call name
      | .callGot name => call name
      | .callReg r =>
        match s.regs r with
        | .sym name => if r = .rsp then none else call name
        | _ => none
      | .loadGot d name => if d = .rsp then none else on (s.set d (.sym name))
      | .zero => on ({ s with flags := none }.set .rax (.const 0))
      | .cmp r k =>
        match s.load size r 0 with
        | some (off, z) =>
          if r = .rsp then none else on { s with flags := some (if z then .known (k = 0) else .byte off k) }
        | none => none
      | .tag off =>
        match s.load size .rbx off with
        | some (_, true) => on (s.set .rax (.const 0))
        | _ => none
      | .cmpTag _ => none
      | .lea d r n =>
        match (s.regs r).offset with
        | some off => if d = .rsp ∨ r = .rsp then none else on (s.set d (.field (off + n)))
        | none => none
      | .cmove => do
        let test ← s.flags
        let after (z : Bool) : Sym :=
          { (s.learn test z).set .rax (s.regs (if z then .rcx else .rax)) with loc := .fn f (i + 1) }
        return .go [after true, after false]
      | .ret => s.back

/-! ## Soundness -/

/-- `pc` is where `loc` is in the program. -/
def Loc.At (code : List Fun) : Loc → Int64 → Prop
  | .fn f i, pc => f ∈ code ∧ ∃ k, Placed p f k ∧ pc = addr p (k + i)
  | .leaf avx, pc => X86_64.At p (if avx then avx2 else sse2) pc

/-- What `x` is if `v` says what it holds, on a path from `a` whose feature word is `w`. -/
def Val.Holds (code : List Fun) (a : MachineData) (w : BitVec 32) : Val → BitVec 64 → Prop
  | .init r, x => x = gpr a r
  | .const n, x => x = n.setWidth 64
  | .word, x => x.setWidth 32 = w
  | .missing, x => x.setWidth 32 = ~~~w
  | .field off, x => x = gpr a .rdi + BitVec.ofNat 64 off
  | .sym name, x => ∃ pc, At p name pc ∧ x = pc.toBitVec
  | .link f i, x => ∃ pc, (Loc.fn f i).At p code pc ∧ x = pc.toBitVec
  | .junk, _ => True

variable {p : Program} [wf : Kraken.WellFormedLayout p] {env : Env} {code : List Fun}
  {a : MachineData} {ra : Int64} {m₀ : VG.Mem} {size : Nat}

theorem Val.Holds.ret {w x} : ∀ {v : Val}, v.Holds p code a w x → v.ret.Holds (gpr a .rdi) x
  | .const n, h => by
    change (if n = 0 then Ret.null else Ret.any).Holds _ x
    split
    · next z => rw [z] at h; exact h
    · trivial
  | .field _, h => h
  | .init _, _ | .word, _ | .missing, _ | .sym _, _ | .link .., _ | .junk, _ => trivial

theorem Val.Holds.forget {w w' x} : ∀ {v : Val}, v.Holds p code a w x → v.forget.Holds p code a w' x
  | .init _, h | .const _, h | .field _, h | .sym _, h | .link .., h => h
  | .word, _ | .missing, _ | .junk, _ => trivial

theorem Val.Holds.offset {w x off} : ∀ {v : Val}, v.Holds p code a w x → v.offset = some off →
    x = gpr a .rdi + BitVec.ofNat 64 off
  | .init r, h, e => by
    simp only [Val.offset] at e
    split at e <;> cases e
    next z => subst z; exact h.trans (BitVec.add_zero _).symm
  | .field _, h, e => by cases e; exact h

/-- ZF, where the value starts at `q`. -/
def Test.zf (w : BitVec 32) (m : VG.Mem) (q : Addr) : Test → Bool
  | .word => w = 0
  | .missing k => ~~~w &&& k = 0
  | .byte off k => m (q + BitVec.ofNat 64 off) == k
  | .known z => z

/-- The `n`th quadword pushed since entry. -/
def slot (a : MachineData) (n : Nat) : Addr := gpr a .rsp - BitVec.ofNat 64 (8 * n)

def Stacked (p : Program) [Kraken.WellFormedLayout p] (code : List Fun) (a : MachineData) (w : BitVec 32) (m : VG.Mem) :
    List Val → Prop
  | [] => True
  | v :: vs => v.Holds p code a w (m.readW (slot a (vs.length + 1)) 64) ∧ Stacked p code a w m vs

theorem Stacked.keep {w m m'} : ∀ {vs : List Val}, Stacked p code a w m vs →
    (∀ n, 1 ≤ n → n ≤ vs.length → m'.readW (slot a n) 64 = m.readW (slot a n) 64) → Stacked p code a w m' vs
  | [], _, _ => trivial
  | v :: vs, h, e => by
    refine ⟨?_, h.2.keep fun n lo hi => e n lo (Nat.le_succ_of_le hi)⟩
    rw [e _ (by omega) (by simp)]
    exact h.1

theorem Stacked.forget {w w' m} : ∀ {vs : List Val}, Stacked p code a w m vs → Stacked p code a w' m (vs.map Val.forget)
  | [], _ => trivial
  | v :: vs, h => ⟨by rw [List.length_map]; exact h.1.forget, h.2.forget⟩

theorem _root_.Rind.X86_64.Ground.Backed.part {d : DataMem} {x : Addr} {n i k : Nat} (h : Backed d x n) (fits : i + k ≤ n) (_ : 0 < k) :
    Backed d (x + BitVec.ofNat 64 i) k := by
  have := h.bound
  simp only [UInt64.size] at this
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [UInt64.size, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.mapped _ (by omega)

theorem _root_.Rind.X86_64.Ground.Backed.mono {d d' : DataMem} {x : Addr} {n : Nat} (h : Backed d x n) (e : Extends d d') : Backed d' x n :=
  ⟨h.bound, fun i hi => e _ (h.mapped i hi)⟩

theorem goto_at (load : Loaded p env code) {f : Fun} {k : Nat} (hf : f ∈ code)
    (at' : Placed p f k) {t : Target} {loc : Loc}
    (h : goto code f t = some loc) : ∃ pc, At p (t.label f.name) pc ∧ loc.At p code pc := by
  have label {n : Nat} (h : (f.body.findIdx? (· = .label n)).map (.fn f <| · + 1) = some loc) :
      ∃ pc, At p (place f.name n) pc ∧ loc.At p code pc := by
    obtain ⟨i, found, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨lt, is, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    have here : p[k + i]? = some (.label (place f.name n)) := by
      refine at'.body _ _ ?_
      simp only [Fun.program, List.getElem?_map, List.getElem?_eq_getElem lt,
        of_decide_eq_true is, Option.map_some]
      rfl
    exact ⟨_, label_at here, hf, k, at', rfl⟩
  cases t with
  | here n | far n => exact label h
  | sym name =>
    simp only [goto] at h
    split at h
    · next e => cases h; obtain ⟨pc, l, _⟩ := load.sse2; exact ⟨pc, e ▸ l, l⟩
    split at h
    · next e => cases h; obtain ⟨pc, l, _⟩ := load.avx2; exact ⟨pc, e ▸ l, l⟩
    obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have hg := List.mem_of_find?_eq_some found
    have name' : g.name = name := by simpa using List.find?_some found
    obtain ⟨k', at''⟩ := load.funs g hg
    exact ⟨_, name' ▸ at''.symbol, hg, k', at'', rfl⟩

/-- The machine's registers and memory `b` hold what `s` says, having run from
`a` with memory `m₀`. `w` is the path's feature word and `m` its memory. -/
structure Core (p : Program) [Kraken.WellFormedLayout p] (env : Env) (code : List Fun) (a : MachineData)
    (m₀ : VG.Mem) (size : Nat) (w : BitVec 32) (m : VG.Mem) (s : Sym) (b : MachineData) : Prop where
  regs : ∀ r, r ≠ .rsp → (s.regs r).Holds p code a w (gpr b r)
  depth : s.stack.length ≤ 8
  df : b.df = a.df
  bytes : Bytes m b.dmem
  ext : Extends a.dmem b.dmem
  stack : Stacked p code a w m s.stack
  frame : ∀ x, ¬ env.Scratch a x → m x = run (fun _ _ => 0) (gpr a .rdi) m₀ s.effects x
  bounded : ∀ e ∈ s.effects, selfBounded size e = true
  static : env.Static p m
  flags : ∀ t, s.flags = some t → b.status.zf = t.zf w m₀ (gpr a .rdi)
  has : ∀ k ∈ s.has, w &&& k = k
  facts : ∀ f ∈ s.facts, f.on (m₀ (gpr a .rdi + BitVec.ofNat 64 f.off)) = true
  honest : env.Honest w

/-- And it is at the point `s`. -/
structure Rel (p : Program) [Kraken.WellFormedLayout p] (env : Env) (code : List Fun) (a : MachineData)
    (m₀ : VG.Mem) (size : Nat) (w : BitVec 32) (m : VG.Mem) (s : Sym) (b : MachineState) : Prop
    extends Core p env code a m₀ size w m s b.data where
  loc : s.loc.At p code b.pc
  rsp : gpr b.data .rsp = slot a s.stack.length

def Describes (p : Program) [Kraken.WellFormedLayout p] (env : Env) (code : List Fun) (a : MachineData)
    (m₀ : VG.Mem) (size : Nat) (s : Sym) (b : MachineState) : Prop := ∃ w m, Rel p env code a m₀ size w m s b

/-- A path's effects are all it did: it returned as the path says, what it
found of the value holds, and it changed no other byte but its scratch. -/
structure Ends (env : Env) (a : MachineData) (ra : Int64) (m₀ : VG.Mem) (e : End) (z : MachineState) : Prop where
  back : Back a ra z
  facts : ∀ f ∈ e.facts, f.on (m₀ (gpr a .rdi + BitVec.ofNat 64 f.off)) = true
  ret : e.ret.Holds (gpr a .rdi) (gpr z.data .rax)
  mem : ∃ m, Bytes m z.data.dmem ∧
    ∀ x, ¬ env.Scratch a x → m x = run (fun _ _ => 0) (gpr a .rdi) m₀ e.effects x

theorem Ready.low (ready : Ready p env code a ra m₀ size) : env.stack ≤ (gpr a .rsp).toNat ∧
    (gpr a .rsp).toNat + 8 ≤ 2 ^ 64 := by
  have := ready.stack.bound
  have small : env.stack < 2 ^ 64 := by simp only [UInt64.size] at this; omega
  simp only [UInt64.size, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
  have := (gpr a .rsp).isLt
  omega

theorem slot_nat (ready : Ready p env code a ra m₀ size) {n : Nat} (hn : n ≤ 8) :
    (slot a n).toNat = (gpr a .rsp).toNat - 8 * n := by
  have := ready.low
  simp only [Env.stack] at this
  rw [slot, BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem slot_backed (ready : Ready p env code a ra m₀ size) {n : Nat} (hn : n ≤ 8) :
    Backed a.dmem (slot a n) 8 := by
  have low := ready.low
  have h := Backed.part ready.stack (i := env.stack - 8 * n) (k := 8) (by omega) (by decide)
  simp only [Env.stack] at h low
  rw [show slot a n = gpr a .rsp - BitVec.ofNat 64 (env.room + 64) + BitVec.ofNat 64 (env.room + 64 - 8 * n) from ?_]
  · exact h
  apply BitVec.eq_of_toNat_eq
  rw [slot_nat ready hn, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := (gpr a .rsp).isLt
  omega

/-- The bytes of a pushed quadword are in the stack a drop may use. -/
theorem slot_below (ready : Ready p env code a ra m₀ size) {n : Nat} (lo : 1 ≤ n) (hn : n ≤ 8) {x : Addr}
    (h : (x - slot a n).toNat < 8) : Below (gpr a .rsp) env.stack x := by
  have low := ready.low
  have eq := slot_nat ready hn
  simp only [Env.stack, Below] at low ⊢
  have lt := (gpr a .rsp).isLt
  have e : (gpr a .rsp - BitVec.ofNat 64 (env.room + 64)).toNat = (gpr a .rsp).toNat - (env.room + 64) := by
    rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_sub] at h ⊢
  have := x.isLt
  rw [e]
  rw [eq] at h
  omega

/-- The first `n ≤ 8` slots and the return address, as offsets into the stack a drop may use. -/
private theorem slot_off (ready : Ready p env code a ra m₀ size) {n : Nat} (hn : n ≤ 8) :
    (slot a n - (gpr a .rsp - BitVec.ofNat 64 env.stack)).toNat = env.stack - 8 * n := by
  have low := ready.low
  have eq := slot_nat ready hn
  simp only [Env.stack] at low ⊢
  have lt := (gpr a .rsp).isLt
  have e : (gpr a .rsp - BitVec.ofNat 64 (env.room + 64)).toNat = (gpr a .rsp).toNat - (env.room + 64) := by
    rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_sub, e, eq]
  omega

/-- `detect_once` and its cache leave the slots alone. -/
private theorem slot_clear (ready : Ready p env code a ra m₀ size) {n k i : Nat} (hn : n ≤ k) (hk : k ≤ 8) (hi : i < 8) :
    ¬ env.cache (slot a n + BitVec.ofNat 64 i) ∧ ¬ Below (slot a k) env.room (slot a n + BitVec.ofNat 64 i) := by
  have low := ready.low
  have en := slot_nat ready (n := n) (by omega)
  have ek := slot_nat ready hk
  have off := slot_off ready (n := n) (by omega)
  simp only [Env.stack] at low off
  have lt := (gpr a .rsp).isLt
  constructor
  · intro c
    refine ready.statics _ c ?_
    simp only [Env.stack]
    rw [BitVec.toNat_sub] at off ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, en]
    rw [en] at off
    omega
  · simp only [Below]
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, en, BitVec.toNat_sub, BitVec.toNat_ofNat, ek]
    omega

theorem slot_succ (a : MachineData) (n : Nat) : slot a n - 8 = slot a (n + 1) := by
  simp only [slot]
  rw [BitVec.sub_sub]
  congr 1
  rw [Nat.mul_succ, BitVec.ofNat_add]
  rfl

theorem slot_pred (a : MachineData) (n : Nat) : slot a (n + 1) + 8 = slot a n := by
  rw [← slot_succ, BitVec.sub_add_cancel]

/-- Slots are apart. -/
private theorem slot_sep (ready : Ready p env code a ra m₀ size) {i j : Nat} (hi : i ≤ 8) (hj : j ≤ 8) (ne : i ≠ j) :
    VG.Mem.Sep (slot a i) 8 (slot a j) 8 := by
  intro x hx hx'
  have low := ready.low
  simp only [Env.stack] at low
  have ei := slot_nat ready hi
  have ej := slot_nat ready hj
  rw [BitVec.toNat_sub] at hx hx'
  have := x.isLt
  have := (gpr a .rsp).isLt
  omega

theorem Ready.small (ready : Ready p env code a ra m₀ size) : size < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.not_lt.mp (ready.apart 0 (by decide))) (BitVec.isLt _)

/-- No slot, nor the return address, is in the value. -/
theorem slot_apart (ready : Ready p env code a ra m₀ size) {n i : Nat} (hn : n ≤ 8) (hi : i < 8) :
    ¬ (slot a n + BitVec.ofNat 64 i - gpr a .rdi).toNat < size := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · rw [show slot a 0 = gpr a .rsp from BitVec.sub_zero _]
    exact ready.apart i hi
  · refine fun h => ready.clear _ h (.inl (slot_below ready pos hn ?_))
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) hi

/-- What leaves the cache leaves the feature word. -/
theorem Ready.static (ready : Ready p env code a ra m₀ size) {m m' : VG.Mem} (h : env.Static p m)
    (same : ∀ x, env.cache x → m' x = m x) : env.Static p m' := by
  obtain ⟨q, at', _, cached, _⟩ := ready.features
  intro q' h'
  obtain rfl : q = q' := Option.some.inj (at'.symm.trans h')
  rw [show m'.readW q.toBitVec 32 = m.readW q.toBitVec 32 from Mem.readW_congr fun i hi => same _ (cached i hi)]
  exact h q at'

theorem Ready.uncached (ready : Ready p env code a ra m₀ size) {x : Addr} (h : env.cache x) :
    ¬ Below (gpr a .rsp) env.stack x := fun c => ready.statics x h (Nat.lt_of_lt_of_le c (Nat.le_add_right _ _))

variable {w : BitVec 32} {m : VG.Mem} {s : Sym} {b : MachineData} {pc : Int64}

/-- What no drop writes, `b` holds as `a` did. -/
theorem Core.outside (ready : Ready p env code a ra m₀ size) (r : Core p env code a m₀ size w m s b) {x : Addr}
    (scratch : ¬ env.Scratch a x) (value : ¬ (x - gpr a .rdi).toNat < size) : m x = m₀ x :=
  (r.frame x scratch).trans (run_outside r.bounded ready.small value _ _)

/-- A new register value, at a new point. -/
theorem Rel.set (r : Rel p env code a m₀ size w m s ⟨b, pc⟩) {loc : Loc} {pc' : Int64} (at' : loc.At p code pc')
    {d : Reg64} (nd : d ≠ .rsp) {v : Val} {x : BitVec 64} (h : v.Holds p code a w x) :
    Rel p env code a m₀ size w m { s.set d v with loc } ⟨{ b with regs := b.regs.set64 d x }, pc'⟩ :=
  { r with
    loc := at'
    regs := fun q hq => by
      simp only [gpr, gpr_set, Sym.set]
      split
      · exact h
      · exact r.regs q hq
    rsp := by
      simp only [gpr, gpr_set, Ne.symm nd, ↓reduceIte]
      exact r.rsp }

theorem Rel.flag (r : Rel p env code a m₀ size w m s ⟨b, pc⟩) {loc : Loc} {pc' : Int64} (at' : loc.At p code pc')
    {t : Option Test} {st : StatusFlags} (h : ∀ u, t = some u → st.zf = u.zf w m₀ (gpr a .rdi)) :
    Rel p env code a m₀ size w m { s with flags := t, loc } ⟨{ b with status := st }, pc'⟩ :=
  { r with loc := at', flags := h, regs := r.regs, rsp := r.rsp }

theorem Rel.move (r : Rel p env code a m₀ size w m s ⟨b, pc⟩) {loc : Loc} {pc' : Int64} (at' : loc.At p code pc') :
    Rel p env code a m₀ size w m { s with loc } ⟨b, pc'⟩ :=
  { r with loc := at', regs := r.regs, rsp := r.rsp }

theorem Rel.learn (r : Rel p env code a m₀ size w m s ⟨b, pc⟩) {t : Test} (h : s.flags = some t) :
    Rel p env code a m₀ size w m (s.learn t b.status.zf) ⟨b, pc⟩ := by
  unfold Sym.learn
  split
  · next k _ e =>
    refine { r with has := ?_, regs := r.regs, rsp := r.rsp }
    intro k' hk
    rcases List.mem_cons.mp hk with rfl | hk
    · have z := (r.flags _ h).symm.trans e
      simp only [Test.zf, decide_eq_true_eq] at z
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have z := congrArg (·.getLsbD i) z
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at z ⊢
      revert z
      cases w.getLsbD i <;> cases k'.getLsbD i <;> simp
    · exact r.has k' hk
  · next off k =>
    refine { r with facts := ?_, regs := r.regs, rsp := r.rsp }
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · rw [r.flags _ h]
      simp [Fact.on, Test.zf]
    · exact r.facts f hf
  · exact r

theorem Rel.renew (r : Rel p env code a m₀ size w m s ⟨b, pc⟩) {w' : BitVec 32} (honest : env.Honest w') :
    Rel p env code a m₀ size w' m s.renew ⟨b, pc⟩ :=
  { r with
    regs := fun q hq => (r.regs q hq).forget
    rsp := by simpa only [Sym.renew, List.length_map] using r.rsp
    depth := by simpa only [Sym.renew, List.length_map] using r.depth
    stack := r.stack.forget
    flags := nofun
    has := nofun
    honest }

/-- The push of `x`, or of a return address. -/
theorem Rel.pushed (ready : Ready p env code a ra m₀ size) (r : Rel p env code a m₀ size w m s ⟨b, pc⟩)
    (dep : s.stack.length < 8) {x : BitVec 64} :
    Stacked p code a w (m.writeW (gpr b .rsp - 8) x) s.stack ∧
    ∀ y, ¬ Below (gpr a .rsp) env.stack y → m.writeW (gpr b .rsp - 8) x y = m y := by
  rw [show gpr b .rsp = slot a s.stack.length from r.rsp, slot_succ]
  refine ⟨r.stack.keep fun n lo hi => ?_, fun y hy => ?_⟩
  · exact Mem.readW_writeW_sep (w := 64) (w' := 64)
      (slot_sep ready (i := n) (j := s.stack.length + 1) (by omega) (by omega) (by omega)) (by decide)
  · refine Mem.write_apply fun h => hy (slot_below ready (by omega) (by omega) h)

/-- Where the push goes. -/
theorem Rel.pushes (ready : Ready p env code a ra m₀ size) (r : Rel p env code a m₀ size w m s ⟨b, pc⟩)
    (dep : s.stack.length < 8) : Backed b.dmem (gpr b .rsp - 8) 8 := by
  rw [show gpr b .rsp = slot a s.stack.length from r.rsp, slot_succ]
  exact (slot_backed ready (by omega)).mono r.ext

theorem Rel.push (ready : Ready p env code a ra m₀ size) (r : Rel p env code a m₀ size w m s ⟨b, pc⟩)
    (dep : s.stack.length < 8) {v : Val} {x : BitVec 64} (h : v.Holds p code a w x) {d : DataMem}
    (bytes : Bytes (m.writeW (gpr b .rsp - 8) x) d) (ext : Extends b.dmem d) {loc : Loc} {pc' : Int64}
    (at' : loc.At p code pc') :
    Rel p env code a m₀ size w (m.writeW (gpr b .rsp - 8) x) { s with stack := v :: s.stack, loc }
      ⟨{ b with regs := b.regs.set64 .rsp (gpr b .rsp - 8), dmem := d }, pc'⟩ := by
  obtain ⟨old, apart⟩ := r.pushed ready dep (x := x)
  have top : gpr b .rsp - 8 = slot a (s.stack.length + 1) := by
    rw [show gpr b .rsp = slot a s.stack.length from r.rsp, slot_succ]
  exact { r with
    loc := at'
    regs := fun q' hq => by simpa only [gpr, gpr_set, hq, ↓reduceIte] using r.regs q' hq
    rsp := by simpa only [gpr, gpr_set, ↓reduceIte, List.length_cons] using top
    depth := dep
    bytes, ext := fun x hx => ext x (r.ext x hx)
    stack := ⟨by rw [← top, Mem.readW_writeW_self64]; exact h, old⟩
    frame := fun x hx => (apart x fun h => hx (.inl h)).trans (r.frame x hx)
    static := ready.static r.static fun x hx => apart x (ready.uncached hx) }

/-- `s` without its latest quadword. -/
theorem Rel.drop (r : Rel p env code a m₀ size w m s ⟨b, pc⟩) {v : Val} {stack : List Val} (is : s.stack = v :: stack) :
    v.Holds p code a w (m.readW (gpr b .rsp) 64) ∧
    Rel p env code a m₀ size w m { s with stack } ⟨{ b with regs := b.regs.set64 .rsp (gpr b .rsp + 8) }, pc⟩ := by
  have dep := r.depth
  have hs := r.stack
  have hr := r.rsp
  rw [is] at dep hs hr
  simp only [List.length_cons] at dep hr
  refine ⟨by rw [show gpr b .rsp = _ from hr]; exact hs.1, ?_⟩
  exact { r with
    regs := fun q' hq => by simpa only [gpr, gpr_set, hq, ↓reduceIte] using r.regs q' hq
    rsp := by
      simp only [gpr, gpr_set, ↓reduceIte]
      rw [show b.regs.get64 .rsp = _ from hr, slot_pred]
    depth := by simp only; omega
    stack := hs.2 }

/-- What the stack pointer points at is a return address, wherever it is from. -/
theorem Rel.called (ready : Ready p env code a ra m₀ size) (r : Rel p env code a m₀ size w m s ⟨b, pc⟩) :
    Called b (.ofBitVec (m.readW (gpr b .rsp) 64)) m where
  bytes := r.bytes
  top := by rw [show gpr b .rsp = _ from r.rsp]; exact (slot_backed ready r.depth).mono r.ext
  ra := (Int64.toBitVec_ofBitVec _).symm

/-- Returning to the quadword on top of the stack. -/
theorem Core.back (ready : Ready p env code a ra m₀ size) {z : MachineState} (r : Core p env code a m₀ size w m s z.data)
    (rsp : gpr z.data .rsp = slot a s.stack.length + 8) (to : m.readW (slot a s.stack.length) 64 = z.pc.toBitVec)
    {next : Next Sym} (h : s.back = some next) :
    next.Covers (Describes p env code a m₀ size) (Ends env a ra m₀) z := by
  unfold Sym.back at h
  split at h
  · next empty =>
    split at h <;> cases h
    next keep =>
    rw [empty] at rsp to
    have here : slot a 0 = gpr a .rsp := BitVec.sub_zero _
    refine ⟨⟨?_, rsp.trans (congrArg (· + 8) here), fun q hq => ?_, r.df, r.ext⟩, r.facts, (r.regs .rax (by decide)).ret,
      m, r.bytes, r.frame⟩
    · refine Int64.toBitVec_inj.mp (to.symm.trans (Eq.trans ?_ ready.ra))
      rw [show slot a ([] : List Val).length = gpr a .rsp from here]
      refine Mem.readW_congr fun i hi => r.outside ready ?_ (ready.apart i hi)
      have low := ready.low
      have c := (slot_clear ready (n := 0) (k := 0) (by omega) (by omega) hi).1
      rw [here] at c
      rintro (h | h)
      · simp only [Below, Env.stack] at h low
        have := (gpr a .rsp).isLt
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
        omega
      · exact c h
    · have := r.regs q (by rintro rfl; revert hq; decide)
      rwa [keep q hq] at this
  · next f i stack is =>
    cases h
    have dep := r.depth
    have hs := r.stack
    rw [is] at dep hs rsp to
    obtain ⟨⟨pc', at', eq⟩, hs⟩ := hs
    rw [List.length_cons] at rsp to dep
    obtain rfl : z.pc = pc' := Int64.toBitVec_inj.mp (to.symm.trans eq)
    exact ⟨_, .head _, w, m, { r with
      loc := at', rsp := by rw [rsp, slot_pred], depth := by simp only; omega, stack := hs, regs := r.regs }⟩
  · contradiction

/-- A byte of the value. -/
theorem Rel.load (ready : Ready p env code a ra m₀ size) (r : Rel p env code a m₀ size w m s ⟨b, pc⟩) {q : Reg64} (nq : q ≠ .rsp)
    {n off : Nat} {z : Bool} (h : s.load size q n = some (off, z)) : Backed b.dmem (gpr b q + BitVec.ofNat 64 n) 1 ∧
      m (gpr b q + BitVec.ofNat 64 n) = if z then 0 else m₀ (gpr a .rdi + BitVec.ofNat 64 off) := by
  simp only [Sym.load, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_, ptr, _, known, rfl, rfl⟩ := h
  obtain ⟨lt, is⟩ := run_wiped r.bounded known (fun _ _ => 0) (gpr a .rdi) m₀
  rw [(r.regs q nq).offset ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨(Backed.part ready.value (by omega) (by decide)).mono r.ext, (r.frame _ (ready.clear _ ?_)).trans is⟩
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) lt

/-- A GOT entry. -/
theorem Rel.got (ready : Ready p env code a ra m₀ size) (r : Rel p env code a m₀ size w m s ⟨b, pc⟩) {f : Fun} (hf : f ∈ code)
    {i : Nat} {op : Op} (is : f.body[i]? = some op) {name : String} (reads : op.symbol = some name) :
    ∃ q pc', At p (X86_64.got name) q ∧ At p name pc' ∧ Backed b.dmem q.toBitVec 8 ∧ m.readW q.toBitVec 64 = pc'.toBitVec := by
  obtain ⟨q, pc', at', there, mapped, apart, slot⟩ := ready.got f hf op (List.mem_of_getElem? is) name reads
  exact ⟨q, pc', at', there, mapped.mono r.ext,
    (Mem.readW_congr fun i hi => r.outside ready (apart i hi).1 (apart i hi).2).trans slot⟩

/-- Where a path is in the program after its directive. -/
private theorem fetch {f : Fun} {i : Nat} (h : (Loc.fn f i).At p code pc) {op : Op} (is : f.body[i]? = some op) :
    ∃ k, pc = addr p k ∧ p[k]? = some (op.directive f.name) ∧ (Loc.fn f (i + 1)).At p code (addr p (k + 1)) := by
  obtain ⟨hf, k, at', rfl⟩ := h
  exact ⟨_, rfl, at'.body i _ (by simp only [Fun.program, List.getElem?_map, is, Option.map_some]), hf, k, at', rfl⟩

/-- Where a symbol's address leads. -/
private theorem enter (load : Loaded p env code) {f : Fun} {i : Nat} (h : (Loc.fn f i).At p code pc) {name : String}
    {loc : Loc} (to : goto code f (.sym name) = some loc) {pc' : Int64} (at' : At p name pc') : loc.At p code pc' := by
  obtain ⟨hf, k, placed, _⟩ := h
  obtain ⟨q, there, ok⟩ := goto_at load hf placed to
  rwa [Option.some.inj (at'.symm.trans there)]

/-- A wipe within the value leaves the stack and the cache. -/
theorem Rel.wipe (ready : Ready p env code a ra m₀ size) (r : Rel p env code a m₀ size w m s ⟨b, pc⟩) {off n : Nat}
    (fits : off + n ≤ size) {z : MachineState} (back : Back b (.ofBitVec (m.readW (gpr b .rsp) 64)) z)
    (bytes : Bytes (Rind.Zero.wipe m (gpr a .rdi + BitVec.ofNat 64 off) n) z.data.dmem) :
    Core p env code a m₀ size w (Rind.Zero.wipe m (gpr a .rdi + BitVec.ofNat 64 off) n) (s.wipe off n) z.data := by
  have old {x : Addr} (h : env.Scratch a x) : Rind.Zero.wipe m (gpr a .rdi + BitVec.ofNat 64 off) n x = m x :=
    ite_eq_right fun c => ready.clear x (in_value fits c) h
  exact {
    regs := fun q hq => by
      simp only [Sym.wipe]
      split
      · next keep => rw [back.saved q keep]; exact r.regs q hq
      · trivial
    depth := r.depth
    df := back.df.trans r.df
    bytes
    ext := fun x hx => back.ext x (r.ext x hx)
    stack := r.stack.keep fun k lo hi => Mem.readW_congr fun i hi' => old (.inl (slot_below ready lo (Nat.le_trans hi r.depth) (by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le ..) hi')))
    frame := fun x hx => by
      simp only [Sym.wipe, run_wipe, Rind.Zero.wipe]
      split
      · rfl
      · exact r.frame x hx
    bounded := fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact r.bounded e he
      · cases List.mem_singleton.mp he
        exact decide_eq_true fits
    static := ready.static r.static fun x hx => old (.inr hx)
    flags := nofun
    has := r.has
    facts := r.facts
    honest := r.honest }

theorem sound (load : Loaded p env code) (ready : Ready p env code a ra m₀ size) :
    Sound (step1 p.toExecutable) (step code size) (Describes p env code a m₀ size) (Ends env a ra m₀) := by
  rintro s ⟨b, pc⟩ nx ⟨w, m, r⟩ e
  have low := ready.low
  have hr : gpr b .rsp = slot a s.stack.length := r.rsp
  unfold step at e
  split at e
  · -- a wipe
    next avx loc =>
    split at e <;> try contradiction
    next off n ptr len =>
    split at e <;> try contradiction
    next ok =>
    obtain ⟨fits, tested⟩ := ok
    have here := r.loc
    rw [loc] at here
    have di := (r.regs .rdi (by decide)).offset ptr
    have si : (gpr b .rsi).toNat = n.toNat := by
      have := r.regs .rsi (by decide)
      rw [len] at this
      rw [show gpr b .rsi = n.setWidth 64 from this, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
      exact Nat.lt_of_lt_of_le n.isLt (by decide)
    have wipes : Wipes p pc := by
      cases avx with
      | false =>
        obtain ⟨pc', at', h⟩ := load.sse2
        rwa [show pc = pc' from Option.some.inj (here.symm.trans at')]
      | true =>
        obtain ⟨pc', at', h⟩ := load.avx2
        obtain ⟨k, hk, bits⟩ := List.any_eq_true.mp (tested rfl)
        rw [beq_iff_eq] at bits
        rw [show pc = pc' from Option.some.inj (here.symm.trans at')]
        exact h (r.honest (by rw [← bits, ← BitVec.and_assoc, r.has k hk]))
    have run := wipes b _ m (r.called ready)
      (by
        rw [di, si]
        rcases Nat.eq_zero_or_pos n.toNat with zero | pos
        · rw [zero]
          exact ⟨Nat.le_of_lt (BitVec.isLt _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        · exact (Backed.part ready.value fits pos).mono r.ext)
      (fun i hi => by rw [hr, di, si]; exact fun h => slot_apart ready r.depth hi (in_value fits h))
    refine eventually_weaken _ _ _ _ ?_ run
    rintro z ⟨back, bytes⟩
    rw [di, si] at bytes
    have core := r.wipe ready fits back bytes
    refine Core.back ready core (by rw [back.rsp, hr]; rfl) ?_ e
    rw [back.pc, Int64.toBitVec_ofBitVec, hr]
    exact Mem.readW_congr fun i hi => ite_eq_right fun c => slot_apart ready r.depth hi (in_value fits c)
  next f i loc =>
  dsimp only at e
  split at e <;> try contradiction
  next op is =>
  have here := r.loc
  rw [loc] at here
  have hf := here.1
  obtain ⟨k₀, at₀, _⟩ := here.2
  obtain ⟨k, rfl, hd, next⟩ := fetch here is
  split at e
  · -- label
    cases e
    exact run_label hd ⟨_, .head _, _, _, r.move next⟩
  · -- load
    split at e <;> cases e
    next name ok =>
    subst ok
    obtain ⟨q, at', mapped, _⟩ := ready.features
    refine run_load hd at' r.bytes (mapped.mono r.ext) ⟨m.readW q.toBitVec 32, m, ?_⟩
    refine Rel.set (s := s.renew) (pc := addr p k) (r.renew (r.static q at')) next (by decide) ?_
    simp only [Val.Holds]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  · -- imm
    split at e <;> cases e
    next ne => exact run_imm hd ⟨_, .head _, _, _, r.set next ne rfl⟩
  · -- mov
    split at e <;> cases e
    next ne =>
    rw [not_or] at ne
    exact run_mov hd ⟨_, .head _, _, _, r.set next ne.1 (r.regs _ ne.2)⟩
  · -- test
    have v := r.regs .rax (by decide)
    split at e
    all_goals first
      | contradiction
      | next v' =>
        cases e
        refine run_test hd fun st hz => ⟨_, .head _, _, _, r.flag next ?_⟩
        rintro _ ⟨⟩
        rw [hz]
        rw [v'] at v
        simp only [Val.Holds] at v
        rw [v]
        simp [Test.zf]
  · -- mask
    split at e <;> cases e
    next v =>
    have v := r.regs .rax (by decide)
    refine run_mask hd fun st hz => ⟨_, .head _, _, _, r.flag next ?_⟩
    rintro _ ⟨⟩
    rw [hz]
    simp_all [Val.Holds, Test.zf]
  · -- not
    split at e <;> cases e
    next v =>
    have v := r.regs .rax (by decide)
    refine run_not hd ⟨_, .head _, _, _, r.set next (by decide) ?_⟩
    simp_all [Val.Holds]
  · -- push
    split at e <;> cases e
    next q ok =>
    rw [not_or, Nat.not_le] at ok
    exact run_push hd r.bytes (r.pushes ready ok.2) fun d bytes ext =>
      ⟨_, .head _, w, _, r.push ready ok.2 (r.regs _ ok.1) bytes ext next⟩
  · -- pop
    split at e <;> try contradiction
    split at e <;> cases e
    next v stack is' ne =>
    obtain ⟨holds, r'⟩ := r.drop is'
    exact run_pop hd r.bytes (r.called ready).top ⟨_, .head _, w, m,
      Rel.set (s := { s with stack }) (pc := addr p k) r' next ne holds⟩
  · -- free
    split at e <;> cases e
    next v stack is' =>
    exact run_free hd fun st => ⟨_, .head _, w, m, (r.drop is').2.flag next nofun⟩
  · -- add
    split at e <;> try contradiction
    split at e <;> cases e
    next q n off ptr ne =>
    refine run_add hd fun st => ⟨_, .head _, w, m, ?_⟩
    refine Rel.set (s := { s with flags := none }) (pc := addr p k) (b := { b with status := st })
      (r.flag (t := none) r.loc nofun) next ne ?_
    simp only [Val.Holds]
    rw [(r.regs _ ne).offset ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  · -- je
    next t =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨u, flag, loc', to, e⟩ := e
    obtain ⟨q, at', there⟩ := goto_at load hf at₀ to
    refine run_jcc (z := true) hd at' ?_
    split at e <;> cases e
    · next z =>
      rw [show b.status.zf = z from r.flags _ flag]
      refine ⟨_, .head _, _, _, r.move ?_⟩
      split <;> assumption
    · have l := r.learn flag
      cases hz : b.status.zf <;> rw [hz] at l
      · exact ⟨_, .tail _ (.head _), _, _, l.move next⟩
      · exact ⟨_, .head _, _, _, l.move there⟩
  · -- jne
    next t =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨u, flag, loc', to, e⟩ := e
    obtain ⟨q, at', there⟩ := goto_at load hf at₀ to
    refine run_jcc (z := false) hd at' ?_
    split at e <;> cases e
    · next z =>
      rw [show b.status.zf = z from r.flags _ flag]
      refine ⟨_, .head _, _, _, r.move ?_⟩
      split <;> assumption
    · have l := r.learn flag
      cases hz : b.status.zf <;> rw [hz] at l
      · exact ⟨_, .head _, _, _, l.move there⟩
      · exact ⟨_, .tail _ (.head _), _, _, l.move next⟩
  · -- jmp
    obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    obtain ⟨q, at', there⟩ := goto_at load hf at₀ to
    exact run_jmp hd at' ⟨_, .head _, _, _, r.move there⟩
  · -- jmpGot
    obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    obtain ⟨q, pc', at', there, mapped, slot⟩ := r.got ready hf is rfl
    exact run_jmpGot hd at' r.bytes mapped slot ⟨_, .head _, _, _, r.move (enter load here to there)⟩
  · -- jmpReg
    split at e <;> try contradiction
    split at e <;> try contradiction
    next q name held ne =>
    obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    have v := r.regs _ ne
    rw [held] at v
    obtain ⟨pc', there, v⟩ := v
    exact run_jmpReg hd v ⟨_, .head _, _, _, r.move (enter load here to there)⟩
  · -- call
    split at e
    rotate_left
    · next name other =>
      split at e <;> try contradiction
      next dep =>
      rw [Nat.not_le] at dep
      obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      obtain ⟨pc', at', there⟩ := goto_at load hf at₀ to
      exact run_call hd at' r.bytes (r.pushes ready dep) fun d bytes ext =>
        .done _ ⟨_, .head _, w, _, r.push ready dep (v := .link f (i + 1)) ⟨_, next, rfl⟩ bytes ext there⟩
    next name is' =>
    subst is'
    split at e <;> cases e
    next ok =>
    obtain ⟨odd, dep⟩ := ok
    obtain ⟨q, at', contract⟩ := load.detect
    obtain ⟨old, apart⟩ := r.pushed ready dep (x := (addr p (k + 1)).toBitVec)
    have top : gpr b .rsp - 8 = slot a (s.stack.length + 1) := by rw [hr, slot_succ]
    refine run_call hd at' r.bytes (r.pushes ready dep) fun d bytes ext => ?_
    have grown : Extends a.dmem d := fun x hx => ext x (r.ext x hx)
    let t : MachineData := { b with regs := b.regs.set64 .rsp (gpr b .rsp - 8), dmem := d }
    have sp : gpr t .rsp = slot a (s.stack.length + 1) := by
      simp only [t, gpr, gpr_set, ↓reduceIte]
      exact top
    have nat := slot_nat ready (n := s.stack.length + 1) (by omega)
    have align := ready.aligned
    have run := contract t (addr p (k + 1)) (m.writeW (gpr b .rsp - 8) (addr p (k + 1)).toBitVec)
      ⟨bytes, sp ▸ (slot_backed ready (by omega)).mono grown, by rw [sp, top, Mem.readW_writeW_self64]⟩ ?_
      (by rw [sp, nat]; simp only [Env.stack] at low; omega) (fun x hx => grown x (ready.cache x hx))
      (ready.static r.static fun x hx => apart x (ready.uncached hx))
    · refine eventually_weaken _ _ _ _ ?_ run
      rintro z ⟨back, honest, m', bytes', static, kept⟩
      rw [sp] at kept
      have r' := r.renew honest
      refine ⟨_, .head _, (gpr z.data .rax).setWidth 32, m', ?_⟩
      exact {
        loc := by rw [back.pc]; exact next
        regs := fun q' hq => by
          simp only [Sym.set]
          split
          · next e => subst e; rfl
          split
          · next keep =>
            have same : gpr z.data q' = gpr b q' :=
              (back.saved q' keep).trans (by simp only [t, gpr, gpr_set, hq, ↓reduceIte])
            rw [same]
            exact r'.regs q' hq
          · trivial
        rsp := by rw [back.rsp, sp, slot_pred]; exact r'.rsp ▸ hr.symm
        depth := r'.depth
        df := back.df.trans r.df
        bytes := bytes'
        ext := fun x hx => back.ext x (grown x hx)
        stack := by
          refine (Stacked.forget old).keep fun n lo hi => Mem.readW_congr fun i hi' => ?_
          have hi : n ≤ s.stack.length := by simpa only [Sym.renew, List.length_map] using hi
          have c := slot_clear ready (n := n) (k := s.stack.length + 1) (by omega) (by omega) hi'
          exact kept _ c.1 c.2
        frame := fun x hx => by
          refine (kept x (fun c => hx (.inr c)) fun c => hx (.inl ?_)).trans
            ((apart x fun c => hx (.inl c)).trans (r.frame x hx))
          simp only [Below, Env.stack] at c low ⊢
          have := x.isLt
          have := (gpr a .rsp).isLt
          rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat] at c ⊢
          rw [nat] at c
          omega
        bounded := r.bounded
        static
        flags := nofun
        has := nofun
        facts := r.facts
        honest }
    · have part := Backed.part ready.stack (i := 64 - 8 * (s.stack.length + 1)) (k := env.room)
        (by simp only [Env.stack]; omega)
      rcases Nat.eq_zero_or_pos env.room with zero | pos
      · refine ⟨?_, fun i hi => by omega⟩
        simp only [UInt64.size, zero, Nat.add_zero]
        exact Nat.le_of_lt (BitVec.isLt _)
      · have part := (part pos).mono grown
        rw [sp]
        rw [show slot a (s.stack.length + 1) - BitVec.ofNat 64 env.room = _ from ?_]
        · exact part
        apply BitVec.eq_of_toNat_eq
        simp only [Env.stack] at low ⊢
        have := (gpr a .rsp).isLt
        rw [BitVec.toNat_sub, nat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        omega
  · -- callGot
    split at e <;> try contradiction
    next dep =>
    rw [Nat.not_le] at dep
    obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    obtain ⟨q, pc', at', there, mapped, slot⟩ := r.got ready hf is rfl
    exact run_callGot hd at' r.bytes mapped slot (r.pushes ready dep) fun d bytes ext =>
      ⟨_, .head _, w, _, r.push ready dep (v := .link f (i + 1)) ⟨_, next, rfl⟩ bytes ext (enter load here to there)⟩
  · -- callReg
    split at e <;> try contradiction
    split at e <;> try contradiction
    next q name held ne =>
    split at e <;> try contradiction
    next dep =>
    rw [Nat.not_le] at dep
    obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    have v := r.regs _ ne
    rw [held] at v
    obtain ⟨pc', there, v⟩ := v
    exact run_callReg hd v r.bytes (r.pushes ready dep) fun d bytes ext =>
      ⟨_, .head _, w, _, r.push ready dep (v := .link f (i + 1)) ⟨_, next, rfl⟩ bytes ext (enter load here to there)⟩
  · -- loadGot
    split at e <;> cases e
    next ne =>
    obtain ⟨q, pc', at', there, mapped, slot⟩ := r.got ready hf is rfl
    exact run_loadGot hd at' r.bytes mapped ⟨_, .head _, _, _, r.set next ne (v := .sym _) ⟨pc', there, slot⟩⟩
  · -- zero
    cases e
    refine run_zero hd fun st => ⟨_, .head _, w, m, ?_⟩
    exact Rel.set (s := { s with flags := none }) (pc := addr p k) (b := { b with status := st })
      (r.flag (t := none) r.loc nofun) next (by decide) rfl
  · -- cmp
    split at e <;> try contradiction
    next q k' _ off z held =>
    split at e <;> cases e
    next ne =>
    obtain ⟨mapped, byte⟩ := r.load ready ne held
    rw [show gpr b q + BitVec.ofNat 64 0 = gpr b q from BitVec.add_zero _] at mapped byte
    refine run_cmp hd r.bytes mapped fun st hz => ⟨_, .head _, _, _, r.flag next ?_⟩
    rintro _ ⟨⟩
    rw [hz, byte]
    cases z
    · rfl
    · exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (eq_comm.trans decide_eq_true_iff.symm))
  · -- tag
    split at e <;> try contradiction
    next held =>
    cases e
    obtain ⟨mapped, byte⟩ := r.load ready (by decide) held
    refine run_tag hd r.bytes mapped ⟨_, .head _, _, _, r.set next (by decide) ?_⟩
    rw [byte]
    rfl
  · contradiction
  · -- lea
    split at e <;> try contradiction
    split at e <;> cases e
    next off ptr ne =>
    rw [not_or] at ne
    refine run_lea hd ⟨_, .head _, _, _, r.set next ne.1 ?_⟩
    simp only [Val.Holds]
    rw [(r.regs _ ne.2).offset ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  · -- cmove
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨u, flag, rfl⟩ := e
    have l := r.learn flag
    refine run_cmove hd ?_
    cases hz : b.status.zf <;> rw [hz] at l
    · exact ⟨_, .tail _ (.head _), _, _, l.set next (by decide) (r.regs .rax (by decide))⟩
    · exact ⟨_, .head _, _, _, l.set next (by decide) (r.regs .rcx (by decide))⟩
  · -- ret
    have called := r.called ready
    refine run_ret hd called.bytes called.top called.ra (Core.back ready (s := s) (m := m) (w := w) ?_ ?_ ?_ e)
    · exact { r with regs := fun q' hq => by simpa only [gpr, gpr_set, hq, ↓reduceIte] using r.regs q' hq }
    · simp only [gpr, gpr_set, ↓reduceIte]
      rw [show b.regs.get64 .rsp = _ from hr]
    · rw [Int64.toBitVec_ofBitVec, hr]

/-- A function's entry is where its first path starts. -/
theorem Ready.start (load : Loaded p env code) (ready : Ready p env code a ra m₀ size) {f : Fun} (hf : f ∈ code)
    (at' : At p f.name pc) : Describes p env code a m₀ size { loc := .fn f 0 } ⟨a, pc⟩ := by
  obtain ⟨k, holds⟩ := load.funs f hf
  have start : pc = addr p (k + 0) := Option.some.inj (at'.symm.trans holds.symbol)
  obtain ⟨q, there, _, _, honest⟩ := ready.features
  exact ⟨0, m₀, {
    loc := ⟨hf, k, holds, start⟩, regs := fun _ _ => rfl, rsp := by simp [slot], depth := by simp, df := rfl
    bytes := ready.bytes, ext := fun _ h => h, stack := trivial, frame := fun _ _ => rfl
    static := fun q' h => Option.some.inj (there.symm.trans h) ▸ honest
    bounded := nofun, flags := nofun, has := nofun, facts := nofun
    honest := fun h => absurd h (by decide) }⟩

/-- A byte mapped on entry still is, with what the path's effects leave. -/
theorem Ends.byte {e : End} {z : MachineState} (ends : Ends env a ra m₀ e z) {x : Addr} {v : UInt8}
    (hv : a.dmem[x]? = some v) (out : ¬ env.Scratch a x) :
    ∃ u, z.data.dmem[x]? = some u ∧ u.toBitVec = run (fun _ _ => 0) (gpr a .rdi) m₀ e.effects x := by
  obtain ⟨m, bytes, same⟩ := ends.mem
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.isSome_getElem?_iff_mem.mpr
    (ends.back.ext x (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hv]; rfl))))
  exact ⟨u, hu, by rw [bytes x u hu, same x out]⟩

/-- From its entry in a program that holds it, a function whose paths are its
certificate's returns to its caller with its whole value zero and every other
byte outside its scratch unchanged. -/
theorem wipes (load : Loaded p env code) {g : Glue} (ready : Ready p env code a ra m₀ g.size) {f : Fun} (hf : f ∈ code)
    {fuel : Nat} (cert : g.ok) (whole : g.wipes = .whole)
    (found : paths (step code g.size) fuel { loc := .fn f 0 } = some g.paths) (at' : At p f.name pc) :
    Eventually (step1 p.toExecutable) (fun z => Back a ra z ∧
      ∀ x v, a.dmem[x]? = some v → ¬ env.Scratch a x →
        z.data.dmem[x]? = some (if (x - gpr a .rdi).toNat < g.size then 0 else v)) ⟨a, pc⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((sound load ready).wipes found (ready.start load hf at'))
  rintro z ⟨e, mem, ends⟩
  refine ⟨ends.back, fun x v hv out => ?_⟩
  obtain ⟨u, hu, is⟩ := ends.byte hv out
  rw [hu]
  refine congrArg some (UInt8.toBitVec_inj.mp ?_)
  rw [is, correct g cert (by rw [whole]; decide) _ mem, Glue.span, whole]
  simp only [Rind.Zero.wipe]
  split
  · rfl
  · exact (ready.bytes x v hv).symm

/-- From its entry in a program that holds it, an accessor whose paths find
the variant `v` returns to its caller with the address of `v`'s payload if the
value is of that variant, or null if not, and every byte outside its scratch
unchanged. -/
theorem finds_at (load : Loaded p env code) {e : Enum} {v : Variant} (ready : Ready p env code a ra m₀ e.size)
    {f : Fun} (hf : f ∈ code) {fuel : Nat}
    (found : (explore (step code e.size) fuel { loc := .fn f 0 }).any (v.found e) = true) (at' : At p f.name pc) :
    Eventually (step1 p.toExecutable) (fun z => Back a ra z ∧ gpr z.data .rax = v.payload e m₀ (gpr a .rdi) ∧
      ∀ x u, a.dmem[x]? = some u → ¬ env.Scratch a x → z.data.dmem[x]? = some u) ⟨a, pc⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((sound load ready).finds found (ready.start load hf at'))
  rintro z ⟨all, ok, d, mem, ends⟩
  obtain ⟨none, is⟩ := Variant.found_payload ok mem ends.facts ends.ret
  refine ⟨ends.back, is, fun x u hu out => ?_⟩
  obtain ⟨u', hu', same⟩ := ends.byte hu out
  rw [none] at same
  rw [hu', UInt8.toBitVec_inj.mp (same.trans (ready.bytes x u hu).symm)]

end Rind.Drop.X86_64
