module
public import RindIsa.Zero
@[expose] public section

/-! The memory effects admin/drop-glue lifts from each release drop glue,
one list per path, in execution order. A wipe has exactly the memory effect
proved by the two Zero.correct theorems, or is a store of zero. Each
architecture has its own certificate, which `rind-asm drops <arch>` prints
for admin/prove to compare with the lifter's output. -/

namespace Rind.Drop
open VG Rind.Zero

/-- A block: [] is the value itself, and each offset reads the next block's
pointer, as it stood on entry, from the block before. -/
abbrev Base := List Nat

/-- A length: a constant, or the field of `width` bytes at `off` in `base`,
as it stood on entry, shifted left by `shift`. -/
inductive Len where
  | const (n : Nat)
  | field (base : Base) (off width shift : Nat)
  deriving DecidableEq

inductive Effect where
  /-- Zero `len` bytes at `off` in `base`. -/
  | wipe (base : Base) (off : Nat) (len : Len)
  /-- Write unknown bytes there. -/
  | clobber (base : Base) (off : Nat) (len : Len)
  /-- `__rust_dealloc` of the block, `len` bytes. -/
  | free (base : Base) (len : Len)
  deriving DecidableEq

structure Glue where
  name : String
  size : Nat
  paths : List (List Effect)

def Base.str (b : Base) : String := "." ++ String.join (b.map fun o => s!"{o}.")

def Len.str : Len → String
  | .const n => toString n
  | .field b o w s => s!"[{Base.str b}{o}/{w}<<{s}]"

/-- The lifter's spelling. -/
def Effect.str : Effect → String
  | .wipe b o l => s!"w{Base.str b}{o}+{l.str}"
  | .clobber b o l => s!"c{Base.str b}{o}+{l.str}"
  | .free b l => s!"f{Base.str b}{l.str}"

def hits (o n i : Nat) : Bool := decide (o ≤ i ∧ i < o + n)

/-! The value itself. -/

/-- A constant-length write to the value: offset, length, and whether it zeroes. -/
def selfWrite : Effect → Option (Nat × Nat × Bool)
  | .wipe [] o (.const n) => some (o, n, true)
  | .clobber [] o (.const n) => some (o, n, false)
  | _ => none

def onSelf : Effect → Bool
  | .wipe b _ _ | .clobber b _ _ | .free b _ => b.isEmpty

/-- Writes to the value stay within it and have constant lengths, and it is
never freed. -/
def selfBounded (size : Nat) (e : Effect) : Bool :=
  match selfWrite e with
  | some (o, n, _) => decide (o + n ≤ size)
  | none => !onSelf e

/-- The latest write to byte `i` of the value, scanning effects given latest
first: `some true` for a wipe. -/
def lastSelf (i : Nat) : List Effect → Option Bool
  | [] => none
  | e :: es =>
    match selfWrite e with
    | some (o, n, z) => if hits o n i then some z else lastSelf i es
    | none => lastSelf i es

/-- No write leaves the value, and every byte, padding included, ends wiped. -/
def Covers (size : Nat) (es : List Effect) : Bool :=
  decide (size < 2^64) && es.all (selfBounded size) &&
    (List.range size).all fun i => lastSelf i es.reverse == some true

/-! Heap blocks. -/

/-- The latest write to byte `i` of `b`, scanning from the latest effect. -/
def lastAt (b : Base) (i : Nat) : List Effect → Option Bool
  | [] => none
  | .wipe c o (.const n) :: es => if c == b && hits o n i then some true else lastAt b i es
  | .clobber c o (.const n) :: es => if c == b && hits o n i then some false else lastAt b i es
  | _ :: es => lastAt b i es

def touches (b : Base) : Effect → Bool
  | .wipe c _ _ | .clobber c _ _ | .free c _ => b.isPrefixOf c

def symbolicOn (b : Base) : Effect → Bool
  | .wipe c _ (.field ..) | .clobber c _ (.field ..) => c == b
  | _ => false

/-- The latest write to `b`, scanning from the latest effect, wipes all `l`
bytes from its start, and `b` was not freed before. -/
def lastFull (b : Base) (l : Len) : List Effect → Bool
  | [] => false
  | .wipe c o l' :: es => if c == b then o == 0 && l' == l else lastFull b l es
  | .clobber c _ _ :: es => c != b && lastFull b l es
  | .free c _ :: es => c != b && lastFull b l es

/-- Every byte of `b` below `l` was last written by a wipe. -/
def wipedBefore (b : Base) (l : Len) (seen : List Effect) : Bool :=
  match l with
  | .const n => !seen.any (symbolicOn b) && (List.range n).all fun i => lastAt b i seen == some true
  | .field .. => lastFull b l seen

/-- `__rust_dealloc`'s contract: every byte of its block is zero. Nothing
touches a block, or one whose pointer it held, after its free. `seen` holds
the effects so far, latest first. -/
def heapSafe : List Effect → List Effect → Bool
  | _, [] => true
  | seen, e :: rest =>
    (match e with
     | .free b l => wipedBefore b l seen && !rest.any (touches b)
     | _ => true) && heapSafe (e :: seen) rest

def Glue.ok (g : Glue) : Bool := g.paths.all fun es => Covers g.size es && heapSafe [] es

/-! Semantics of the writes to the value. Heap blocks are disjoint from it
and from each other by the allocator's contract, so their effects leave it
alone. Clobber number `k` writes the arbitrary bytes `v k`. -/

def apply (v : Nat → Mem) (p : Addr) (k : Nat) (m : Mem) (e : Effect) : Mem :=
  match selfWrite e with
  | some (o, n, z) => fun a =>
    if (a - (p + BitVec.ofNat 64 o)).toNat < n then (if z then 0 else v k a) else m a
  | none => m

/-- Runs effects given latest first. -/
def runRev (v : Nat → Mem) (p : Addr) (m : Mem) : List Effect → Mem
  | [] => m
  | e :: es => apply v p es.length (runRev v p m es) e

def run (v : Nat → Mem) (p : Addr) (m : Mem) (es : List Effect) : Mem := runRev v p m es.reverse

theorem hit_iff (a p : Addr) (o n : Nat) (h : o + n < 2^64) :
    (a - (p + BitVec.ofNat 64 o)).toNat < n ↔ hits o n (a - p).toNat := by
  rw [show a - (p + BitVec.ofNat 64 o) = (a - p) - BitVec.ofNat 64 o from
    (BitVec.sub_sub _ _ _).symm]
  generalize a - p = q
  have hq := q.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2^64 by omega)]
  simp only [hits, decide_eq_true_eq]
  constructor <;> intro h' <;> omega

variable {v : Nat → Mem} {p : Addr} {m : Mem} {size : Nat}

theorem zero_of_last (hs : size < 2^64) (a : Addr) :
    ∀ rs : List Effect, (∀ e ∈ rs, selfBounded size e = true) →
      lastSelf (a - p).toNat rs = some true → runRev v p m rs a = 0
  | [], _, h => by simp [lastSelf] at h
  | e :: rs, hb, h => by
    have ih := zero_of_last hs a rs (fun e he => hb e (List.mem_cons_of_mem _ he))
    have he := hb e (List.mem_cons_self ..)
    simp only [lastSelf] at h
    simp only [runRev, apply]
    cases hw : selfWrite e with
    | none => simp only [hw] at h ⊢; exact ih h
    | some t =>
      obtain ⟨o, n, z⟩ := t
      simp only [selfBounded, hw, decide_eq_true_eq] at he
      simp only [hw, hit_iff a p o n (by omega)] at h ⊢
      split <;> simp_all

theorem same_of_none (hs : size < 2^64) (a : Addr) :
    ∀ rs : List Effect, (∀ e ∈ rs, selfBounded size e = true) →
      lastSelf (a - p).toNat rs = none → runRev v p m rs a = m a
  | [], _, _ => rfl
  | e :: rs, hb, h => by
    have ih := same_of_none hs a rs (fun e he => hb e (List.mem_cons_of_mem _ he))
    have he := hb e (List.mem_cons_self ..)
    simp only [lastSelf] at h
    simp only [runRev, apply]
    cases hw : selfWrite e with
    | none => simp only [hw] at h ⊢; exact ih h
    | some t =>
      obtain ⟨o, n, z⟩ := t
      simp only [selfBounded, hw, decide_eq_true_eq] at he
      simp only [hw, hit_iff a p o n (by omega)] at h ⊢
      split <;> simp_all

/-- No write within the value reaches a byte past its end. -/
theorem none_past (i : Nat) (hi : size ≤ i) :
    ∀ rs : List Effect, (∀ e ∈ rs, selfBounded size e = true) → lastSelf i rs = none
  | [], _ => rfl
  | e :: rs, hb => by
    have ih := none_past i hi rs (fun e he => hb e (List.mem_cons_of_mem _ he))
    have he := hb e (List.mem_cons_self ..)
    simp only [lastSelf]
    cases hw : selfWrite e with
    | none => simp only [hw]; exact ih
    | some t =>
      obtain ⟨o, n, z⟩ := t
      simp only [selfBounded, hw, decide_eq_true_eq] at he
      have : hits o n i = false := by simp only [hits, decide_eq_false_iff_not]; omega
      simp [hw, this, ih]

/-- Whatever the clobbers write, a covering path leaves the value wiped and
the rest of memory as it was. -/
theorem run_eq (es : List Effect) (h : Covers size es = true) :
    run v p m es = wipe m p size := by
  simp only [Covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨hs, hb⟩, hc⟩ := h
  have hb' : ∀ e ∈ es.reverse, selfBounded size e = true :=
    fun e he => hb e (List.mem_reverse.mp he)
  funext a
  simp only [run, wipe]
  split
  · exact zero_of_last hs a _ hb' (hc _ ‹_›)
  · exact same_of_none hs a _ hb' (none_past _ (by omega) _ hb')

theorem correct (g : Glue) (hg : g.ok = true) (es : List Effect) (he : es ∈ g.paths)
    (v : Nat → Mem) (p : Addr) (m : Mem) : run v p m es = wipe m p g.size := by
  simp only [Glue.ok, List.all_eq_true, Bool.and_eq_true] at hg
  exact run_eq es (hg es he).1

-- The public field ends one byte early. The same checker must refuse it.
example : Covers 304 [.wipe [] 200 (.const 103), .wipe [] 0 (.const 200)] = false := by decide

-- A block freed before its wipe, or wiped short of its freed length, fails.
example : heapSafe [] [.free [8] (.const 32), .wipe [8] 0 (.const 32)] = false := by decide
example : heapSafe []
    [.wipe [8] 0 (.field [] 16 8 0), .free [8] (.field [] 24 8 0)] = false := by decide
example : heapSafe []
    [.wipe [8] 0 (.field [] 16 8 0), .free [8] (.field [] 16 8 0)] = true := by decide

/-! Certificates: `admin/drop-glue <arch> ... lean` prints each entry from
the release object, in the lifter's order. -/

def x86_64 : List Glue :=
  [⟨"ed25519", 304, [[.wipe [] 200 (.const 104), .wipe [] 0 (.const 200)]]⟩,
   ⟨"hmac", 160, [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"private", 240, [[.wipe [] 0 (.const 240)]]⟩,
   ⟨"secret", 67, [[.wipe [] 0 (.const 67)]]⟩]

def aarch64 : List Glue :=
  [⟨"ed25519", 304, [[.wipe [] 200 (.const 104), .wipe [] 0 (.const 200)]]⟩,
   ⟨"hmac", 160, [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"private", 240, [[.wipe [] 0 (.const 240)]]⟩,
   ⟨"secret", 67, [[.wipe [] 0 (.const 67)]]⟩]

theorem x86_64_ok : x86_64.all Glue.ok = true := by decide
theorem aarch64_ok : aarch64.all Glue.ok = true := by decide

end Rind.Drop
