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

/-- What a drop must wipe. -/
inductive Wipes where
  /-- Every byte of the value. -/
  | whole
  /-- Only the block whose pointer the value holds at offset 0, which it
  frees: a `Boxed` wrapper's pointer is no secret, and its key is the block.
  The value itself is left as it was. -/
  | block
  deriving DecidableEq

def Wipes.str : Wipes → String
  | .whole => "whole"
  | .block => "block"

structure Glue where
  name : String
  size : Nat
  wipes : Wipes
  paths : List (List Effect)

/-- The bytes of the value its drop must leave wiped. -/
def Glue.span (g : Glue) : Nat :=
  match g.wipes with
  | .whole => g.size
  | .block => 0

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

/-- No write leaves the value, every byte below `span`, padding included,
ends wiped, and nothing writes the rest. -/
def Covers (size span : Nat) (es : List Effect) : Bool :=
  decide (size < 2^64) && es.all (selfBounded size) &&
    (List.range span).all (fun i => lastSelf i es.reverse == some true) &&
    (List.range size).all fun i => decide (i < span) || lastSelf i es.reverse == none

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

/-- A constant-length write to `b` ends within its first `n` bytes. -/
def within (b : Base) (n : Nat) : Effect → Bool
  | .wipe c o (.const k) | .clobber c o (.const k) => c != b || decide (o + k ≤ n)
  | _ => true

/-- Every byte of `b` below `l` was last written by a wipe. For a constant
`l`, no write to `b` passes it. A symbolic `l` bounds only the last write. -/
def wipedBefore (b : Base) (l : Len) (seen : List Effect) : Bool :=
  match l with
  | .const n => !seen.any (symbolicOn b) && seen.all (within b n) &&
    (List.range n).all fun i => lastAt b i seen == some true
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

def frees (b : Base) : Effect → Bool
  | .free c _ => c == b
  | _ => false

/-- There is a path, every path covers the span and frees only wiped blocks,
and a `block` drop frees its block on every path. -/
def Glue.ok (g : Glue) : Bool := !g.paths.isEmpty && g.paths.all fun es =>
  Covers g.size g.span es && heapSafe [] es && (g.wipes == .whole || es.any (frees [0]))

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

variable {v : Nat → Mem} {p : Addr} {m : Mem} {size span : Nat}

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
    | none => simp only; exact ih
    | some t =>
      obtain ⟨o, n, z⟩ := t
      simp only [selfBounded, hw, decide_eq_true_eq] at he
      have : hits o n i = false := by simp only [hits, decide_eq_false_iff_not]; omega
      simp [this, ih]

/-- Whatever the clobbers write, a covering path's writes to the value leave
its span wiped and change nothing else. `run` applies only those writes: heap
wipes, stores and frees are not modelled. -/
theorem run_eq (es : List Effect) (h : Covers size span es = true) :
    run v p m es = wipe m p span := by
  simp only [Covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, hb⟩, hw⟩, hu⟩ := h
  have hb' : ∀ e ∈ es.reverse, selfBounded size e = true :=
    fun e he => hb e (List.mem_reverse.mp he)
  funext a
  simp only [run, wipe]
  by_cases hj : (a - p).toNat < span
  · rw [ite_eq_left hj]
    exact zero_of_last hs a _ hb' (hw _ hj)
  · rw [ite_eq_right hj]
    by_cases hi : (a - p).toNat < size
    · exact same_of_none hs a _ hb' ((hu _ hi).resolve_left hj)
    · exact same_of_none hs a _ hb' (none_past _ (by omega) _ hb')

theorem correct (g : Glue) (hg : g.ok = true) (es : List Effect) (he : es ∈ g.paths)
    (v : Nat → Mem) (p : Addr) (m : Mem) : run v p m es = wipe m p g.span := by
  simp only [Glue.ok, List.all_eq_true, Bool.and_eq_true] at hg
  exact run_eq es (hg.2 es he).1.1

/-- A `block` drop leaves the value as it was. -/
theorem block_same (g : Glue) (hb : g.wipes = .block) (hg : g.ok = true) (es : List Effect)
    (he : es ∈ g.paths) (v : Nat → Mem) (p : Addr) (m : Mem) : run v p m es = m := by
  rw [correct g hg es he v p m]
  funext a
  simp [wipe, Glue.span, hb]

-- The checks below scan every byte of 300-byte values, too deep for the
-- elaborator's `decide`; the kernel evaluates them without that limit.

-- The public field ends one byte early. The same checker must refuse it.
example : Covers 304 304 [.wipe [] 200 (.const 103), .wipe [] 0 (.const 200)] = false := by
  decide +kernel

-- A `Boxed` wrapper wipes and frees its block and leaves its pointer. The
-- same path fails as a whole-value drop, and a block drop fails if it skips
-- the free or writes its value.
example : Glue.ok ⟨"b", 8, .block, [[.wipe [0] 0 (.const 32), .free [0] (.const 32)]]⟩ = true := by
  decide
example : Glue.ok ⟨"b", 8, .whole, [[.wipe [0] 0 (.const 32), .free [0] (.const 32)]]⟩ = false := by
  decide
example : Glue.ok ⟨"b", 8, .block, [[.wipe [0] 0 (.const 32)]]⟩ = false := by decide
example : Glue.ok ⟨"b", 8, .block,
    [[.wipe [] 0 (.const 8), .wipe [0] 0 (.const 32), .free [0] (.const 32)]]⟩ = false := by decide

-- An entry with no path proves nothing, so it fails.
example : Glue.ok ⟨"b", 8, .whole, []⟩ = false := by decide

-- A wipe or store past a block's constant freed length fails.
example : heapSafe [] [.wipe [8] 0 (.const 64), .free [8] (.const 32)] = false := by decide
example : heapSafe []
    [.clobber [8] 32 (.const 8), .wipe [8] 0 (.const 32), .free [8] (.const 32)] = false := by decide

-- A block freed before its wipe, or wiped short of its freed length, fails.
example : heapSafe [] [.free [8] (.const 32), .wipe [8] 0 (.const 32)] = false := by decide
example : heapSafe []
    [.wipe [8] 0 (.field [] 16 8 0), .free [8] (.field [] 24 8 0)] = false := by decide
example : heapSafe []
    [.wipe [8] 0 (.field [] 16 8 0), .free [8] (.field [] 16 8 0)] = true := by decide

/-! Certificates: `admin/drop-glue <arch> ... lean` prints each entry from
the release object, in the lifter's order. -/

def x86_64 : List Glue :=
  [⟨"aead_key", 896, .whole,
     [[.wipe [] 0 (.const 896)],
      [.wipe [] 392 (.const 8), .wipe [] 0 (.const 896)],
      [.wipe [] 392 (.const 8), .wipe [392] 0 (.const 1088), .free [392] (.const 1088), .wipe [] 0 (.const 896)]]⟩,
   ⟨"aead_randomized_nonce_key", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"aead_sealer", 248, .whole,
     [[.wipe [] 0 (.const 248)]]⟩,
   ⟨"aes", 288, .whole,
     [[.wipe [] 0 (.const 288)]]⟩,
   ⟨"aes_cbc_decrypting_key", 304, .whole,
     [[.wipe [] 0 (.const 304), .wipe [] 0 (.const 288)]]⟩,
   ⟨"aes_cbc_encrypting_key", 304, .whole,
     [[.wipe [] 0 (.const 304), .wipe [] 0 (.const 288)]]⟩,
   ⟨"aes_ctr", 304, .whole,
     [[.wipe [] 0 (.const 304), .wipe [] 0 (.const 288)]]⟩,
   ⟨"aes_kek", 40, .whole,
     [[.wipe [] 0 (.const 40)]]⟩,
   ⟨"agreement_scalar", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"argon2_secret", 16, .whole,
     [[.wipe [] 0 (.const 8), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .free [0] (.field [] 8 8 0), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .wipe [] 0 (.const 16)]]⟩,
   ⟨"boxed_rsa_key_pair", 8, .block,
     [[.wipe [0] 9352 (.const 3176), .wipe [0] 7264 (.const 8), .wipe [0] 7272 (.const 8), .wipe [0] 7280 (.const 8), .wipe [0] 7288 (.const 8), .wipe [0] 0 (.const 2072), .wipe [0] 2072 (.const 520), .wipe [0] 2592 (.const 520), .wipe [0] 3112 (.const 1032), .wipe [0] 4144 (.const 520), .wipe [0] 4664 (.const 520), .wipe [0] 5184 (.const 520), .wipe [0] 5704 (.const 520), .wipe [0] 6224 (.const 520), .wipe [0] 6744 (.const 520), .wipe [0] 7296 (.const 2056), .free [0] (.const 12528)]]⟩,
   ⟨"chacha20", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"ecdsa_key_pair", 2864, .whole,
     [[.wipe [] 0 (.const 2864)]]⟩,
   ⟨"ecdsa_scalar", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"ed25519", 304, .whole,
     [[.wipe [] 200 (.const 104), .wipe [] 0 (.const 200)]]⟩,
   ⟨"ed25519_seed", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"ed448_key_pair", 816, .whole,
     [[.wipe [] 0 (.const 320), .wipe [] 320 (.const 496)]]⟩,
   ⟨"ed448_seed", 57, .whole,
     [[.wipe [] 0 (.const 57)]]⟩,
   ⟨"gcm_key", 960, .whole,
     [[.wipe [] 0 (.const 960)],
      [.wipe [] 392 (.const 8), .wipe [] 0 (.const 960)],
      [.wipe [] 392 (.const 8), .wipe [392] 0 (.const 1088), .free [392] (.const 1088), .wipe [] 0 (.const 960)]]⟩,
   ⟨"hkdf_prk", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hkdf_salt", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hmac", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hmac_context", 384, .whole,
     [[.wipe [] 0 (.const 384)]]⟩,
   ⟨"hpke_exporter", 176, .whole,
     [[.wipe [] 0 (.const 176), .wipe [] 0 (.const 160)]]⟩,
   ⟨"hpke_private_key_bytes", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"hpke_recipient", 1152, .whole,
     [[.wipe [] 0 (.const 1152), .wipe [] 0 (.const 896), .wipe [] 960 (.const 176), .wipe [] 960 (.const 160)],
      [.wipe [] 392 (.const 8), .wipe [] 0 (.const 1152), .wipe [] 0 (.const 896), .wipe [] 960 (.const 176), .wipe [] 960 (.const 160)],
      [.wipe [] 392 (.const 8), .wipe [392] 0 (.const 1088), .free [392] (.const 1088), .wipe [] 0 (.const 1152), .wipe [] 0 (.const 896), .wipe [] 960 (.const 176), .wipe [] 960 (.const 160)]]⟩,
   ⟨"hpke_sender", 1152, .whole,
     [[.wipe [] 0 (.const 1152), .wipe [] 0 (.const 896), .wipe [] 960 (.const 176), .wipe [] 960 (.const 160)],
      [.wipe [] 392 (.const 8), .wipe [] 0 (.const 1152), .wipe [] 0 (.const 896), .wipe [] 960 (.const 176), .wipe [] 960 (.const 160)],
      [.wipe [] 392 (.const 8), .wipe [392] 0 (.const 1088), .free [392] (.const 1088), .wipe [] 0 (.const 1152), .wipe [] 0 (.const 896), .wipe [] 960 (.const 176), .wipe [] 960 (.const 160)]]⟩,
   ⟨"kem_decapsulation_key_1024", 4872, .whole,
     [[.wipe [] 0 (.const 72), .wipe [] 3240 (.const 8), .wipe [3240] 8192 (.const 2048), .wipe [3240] 0 (.const 8192), .free [3240] (.const 10240), .wipe [] 72 (.const 3184), .wipe [] 4856 (.const 8), .wipe [] 3256 (.const 1616)],
      [.wipe [] 0 (.const 72), .wipe [] 3240 (.const 8), .wipe [3240] 8192 (.const 2048), .wipe [3240] 0 (.const 8192), .free [3240] (.const 10240), .wipe [] 72 (.const 3184), .wipe [] 4856 (.const 8), .wipe [4856] 8192 (.const 2048), .wipe [4856] 0 (.const 8192), .free [4856] (.const 10240), .wipe [] 3256 (.const 1616)],
      [.wipe [] 0 (.const 72), .wipe [] 3240 (.const 8), .wipe [] 72 (.const 3184), .wipe [] 4856 (.const 8), .wipe [] 3256 (.const 1616)],
      [.wipe [] 0 (.const 72), .wipe [] 3240 (.const 8), .wipe [] 72 (.const 3184), .wipe [] 4856 (.const 8), .wipe [4856] 8192 (.const 2048), .wipe [4856] 0 (.const 8192), .free [4856] (.const 10240), .wipe [] 3256 (.const 1616)]]⟩,
   ⟨"kem_decapsulation_key_512", 2568, .whole,
     [[.wipe [] 0 (.const 72), .wipe [] 1704 (.const 8), .wipe [1704] 2048 (.const 1024), .wipe [1704] 0 (.const 2048), .free [1704] (.const 3072), .wipe [] 72 (.const 1648), .wipe [] 2552 (.const 8), .wipe [] 1720 (.const 848)],
      [.wipe [] 0 (.const 72), .wipe [] 1704 (.const 8), .wipe [1704] 2048 (.const 1024), .wipe [1704] 0 (.const 2048), .free [1704] (.const 3072), .wipe [] 72 (.const 1648), .wipe [] 2552 (.const 8), .wipe [2552] 2048 (.const 1024), .wipe [2552] 0 (.const 2048), .free [2552] (.const 3072), .wipe [] 1720 (.const 848)],
      [.wipe [] 0 (.const 72), .wipe [] 1704 (.const 8), .wipe [] 72 (.const 1648), .wipe [] 2552 (.const 8), .wipe [] 1720 (.const 848)],
      [.wipe [] 0 (.const 72), .wipe [] 1704 (.const 8), .wipe [] 72 (.const 1648), .wipe [] 2552 (.const 8), .wipe [2552] 2048 (.const 1024), .wipe [2552] 0 (.const 2048), .free [2552] (.const 3072), .wipe [] 1720 (.const 848)]]⟩,
   ⟨"kem_decapsulation_key_768", 3720, .whole,
     [[.wipe [] 0 (.const 72), .wipe [] 2472 (.const 8), .wipe [2472] 0 (.const 1536), .wipe [2472] 1536 (.const 4608), .free [2472] (.const 6144), .wipe [] 72 (.const 2416), .wipe [] 3704 (.const 8), .wipe [] 2488 (.const 1232)],
      [.wipe [] 0 (.const 72), .wipe [] 2472 (.const 8), .wipe [2472] 0 (.const 1536), .wipe [2472] 1536 (.const 4608), .free [2472] (.const 6144), .wipe [] 72 (.const 2416), .wipe [] 3704 (.const 8), .wipe [3704] 0 (.const 1536), .wipe [3704] 1536 (.const 4608), .free [3704] (.const 6144), .wipe [] 2488 (.const 1232)],
      [.wipe [] 0 (.const 72), .wipe [] 2472 (.const 8), .wipe [] 72 (.const 2416), .wipe [] 3704 (.const 8), .wipe [] 2488 (.const 1232)],
      [.wipe [] 0 (.const 72), .wipe [] 2472 (.const 8), .wipe [] 72 (.const 2416), .wipe [] 3704 (.const 8), .wipe [3704] 0 (.const 1536), .wipe [3704] 1536 (.const 4608), .free [3704] (.const 6144), .wipe [] 2488 (.const 1232)]]⟩,
   ⟨"kem_decapsulation_key_bytes_1024", 3168, .whole,
     [[.wipe [] 0 (.const 3168)]]⟩,
   ⟨"kem_decapsulation_key_bytes_512", 1632, .whole,
     [[.wipe [] 0 (.const 1632)]]⟩,
   ⟨"kem_decapsulation_key_bytes_768", 2400, .whole,
     [[.wipe [] 0 (.const 2400)]]⟩,
   ⟨"kem_decapsulation_key_xwing", 5000, .whole,
     [[.wipe [] 0 (.const 40), .wipe [] 2504 (.const 8), .wipe [2504] 0 (.const 1536), .wipe [2504] 1536 (.const 4608), .free [2504] (.const 6144), .wipe [] 40 (.const 2480), .wipe [] 2504 (.const 8), .wipe [] 104 (.const 2416), .wipe [] 4984 (.const 8), .wipe [] 2520 (.const 2480)],
      [.wipe [] 0 (.const 40), .wipe [] 2504 (.const 8), .wipe [2504] 0 (.const 1536), .wipe [2504] 1536 (.const 4608), .free [2504] (.const 6144), .wipe [] 40 (.const 2480), .wipe [] 2504 (.const 8), .wipe [] 104 (.const 2416), .wipe [] 4984 (.const 8), .wipe [4984] 0 (.const 1536), .wipe [4984] 1536 (.const 4608), .free [4984] (.const 6144), .wipe [] 2520 (.const 2480)],
      [.wipe [] 0 (.const 40), .wipe [] 2504 (.const 8), .wipe [] 40 (.const 2480), .wipe [] 2504 (.const 8), .wipe [] 104 (.const 2416), .wipe [] 4984 (.const 8), .wipe [] 2520 (.const 2480)],
      [.wipe [] 0 (.const 40), .wipe [] 2504 (.const 8), .wipe [] 40 (.const 2480), .wipe [] 2504 (.const 8), .wipe [] 104 (.const 2416), .wipe [] 4984 (.const 8), .wipe [4984] 0 (.const 1536), .wipe [4984] 1536 (.const 4608), .free [4984] (.const 6144), .wipe [] 2520 (.const 2480)]]⟩,
   ⟨"kem_encapsulation_key_1024", 1616, .whole,
     [[.wipe [] 1600 (.const 8), .wipe [] 0 (.const 1616)],
      [.wipe [] 1600 (.const 8), .wipe [1600] 8192 (.const 2048), .wipe [1600] 0 (.const 8192), .free [1600] (.const 10240), .wipe [] 0 (.const 1616)]]⟩,
   ⟨"kem_encapsulation_key_512", 848, .whole,
     [[.wipe [] 832 (.const 8), .wipe [] 0 (.const 848)],
      [.wipe [] 832 (.const 8), .wipe [832] 2048 (.const 1024), .wipe [832] 0 (.const 2048), .free [832] (.const 3072), .wipe [] 0 (.const 848)]]⟩,
   ⟨"kem_encapsulation_key_768", 1232, .whole,
     [[.wipe [] 1216 (.const 8), .wipe [] 0 (.const 1232)],
      [.wipe [] 1216 (.const 8), .wipe [1216] 0 (.const 1536), .wipe [1216] 1536 (.const 4608), .free [1216] (.const 6144), .wipe [] 0 (.const 1232)]]⟩,
   ⟨"kem_encapsulation_key_xwing", 2480, .whole,
     [[.wipe [] 2464 (.const 8), .wipe [] 0 (.const 2480)],
      [.wipe [] 2464 (.const 8), .wipe [2464] 0 (.const 1536), .wipe [2464] 1536 (.const 4608), .free [2464] (.const 6144), .wipe [] 0 (.const 2480)]]⟩,
   ⟨"kem_message", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_seed_1024", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_512", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_768", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_xwing", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_1024", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_512", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_768", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_xwing", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"ml_dsa_seed", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"pbkdf2_secret", 168, .whole,
     [[.wipe [] 0 (.const 168), .wipe [] 8 (.const 160)]]⟩,
   ⟨"pkcs8", 16, .whole,
     [[.wipe [] 0 (.const 8), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .free [0] (.field [] 8 8 0), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .wipe [] 0 (.const 16)]]⟩,
   ⟨"private", 240, .whole,
     [[.wipe [] 0 (.const 240)]]⟩,
   ⟨"quic_header_protection_key", 320, .whole,
     [[.wipe [] 0 (.const 320), .wipe [] 16 (.const 288)]]⟩,
   ⟨"rsa_decrypting_key", 12528, .whole,
     [[.wipe [] 9352 (.const 3176), .wipe [] 7264 (.const 8), .wipe [] 7272 (.const 8), .wipe [] 7280 (.const 8), .wipe [] 7288 (.const 8), .wipe [] 0 (.const 2072), .wipe [] 2072 (.const 520), .wipe [] 2592 (.const 520), .wipe [] 3112 (.const 1032), .wipe [] 4144 (.const 520), .wipe [] 4664 (.const 520), .wipe [] 5184 (.const 520), .wipe [] 5704 (.const 520), .wipe [] 6224 (.const 520), .wipe [] 6744 (.const 520), .wipe [] 7296 (.const 2056)]]⟩,
   ⟨"rsa_key_pair", 12528, .whole,
     [[.wipe [] 9352 (.const 3176), .wipe [] 7264 (.const 8), .wipe [] 7272 (.const 8), .wipe [] 7280 (.const 8), .wipe [] 7288 (.const 8), .wipe [] 0 (.const 2072), .wipe [] 2072 (.const 520), .wipe [] 2592 (.const 520), .wipe [] 3112 (.const 1032), .wipe [] 4144 (.const 520), .wipe [] 4664 (.const 520), .wipe [] 5184 (.const 520), .wipe [] 5704 (.const 520), .wipe [] 6224 (.const 520), .wipe [] 6744 (.const 520), .wipe [] 7296 (.const 2056)]]⟩,
   ⟨"sec1", 336, .whole,
     [[.wipe [] 0 (.const 336)]]⟩,
   ⟨"secret", 67, .whole,
     [[.wipe [] 0 (.const 67)]]⟩,
   ⟨"slh_dsa_sha2_128f", 96, .whole,
     [[.wipe [] 64 (.const 32), .wipe [] 0 (.const 64)]]⟩,
   ⟨"slh_dsa_sha2_192f", 144, .whole,
     [[.wipe [] 96 (.const 48), .wipe [] 0 (.const 96)]]⟩,
   ⟨"slh_dsa_sha2_256f", 192, .whole,
     [[.wipe [] 128 (.const 64), .wipe [] 0 (.const 128)]]⟩,
   ⟨"slh_dsa_shake128f", 96, .whole,
     [[.wipe [] 64 (.const 32), .wipe [] 0 (.const 64)]]⟩,
   ⟨"slh_dsa_shake192f", 144, .whole,
     [[.wipe [] 96 (.const 48), .wipe [] 0 (.const 96)]]⟩,
   ⟨"slh_dsa_shake256f", 192, .whole,
     [[.wipe [] 128 (.const 64), .wipe [] 0 (.const 128)]]⟩]

def aarch64 : List Glue :=
  [⟨"aead_key", 512, .whole,
     [[.wipe [] 0 (.const 512)],
      [.wipe [] 488 (.const 8), .wipe [] 0 (.const 512)],
      [.wipe [] 488 (.const 8), .wipe [488] 0 (.const 448), .free [488] (.const 448), .wipe [] 0 (.const 512)]]⟩,
   ⟨"aead_randomized_nonce_key", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"aead_sealer", 192, .whole,
     [[.wipe [] 0 (.const 192)]]⟩,
   ⟨"aes", 272, .whole,
     [[.wipe [] 0 (.const 272)]]⟩,
   ⟨"aes_cbc_decrypting_key", 288, .whole,
     [[.wipe [] 0 (.const 288), .wipe [] 0 (.const 272)]]⟩,
   ⟨"aes_cbc_encrypting_key", 288, .whole,
     [[.wipe [] 0 (.const 288), .wipe [] 0 (.const 272)]]⟩,
   ⟨"aes_ctr", 288, .whole,
     [[.wipe [] 0 (.const 288), .wipe [] 0 (.const 272)]]⟩,
   ⟨"aes_kek", 40, .whole,
     [[.wipe [] 0 (.const 40)]]⟩,
   ⟨"agreement_scalar", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"argon2_secret", 16, .whole,
     [[.wipe [] 0 (.const 8), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .free [0] (.field [] 8 8 0), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .wipe [] 0 (.const 16)]]⟩,
   ⟨"boxed_rsa_key_pair", 8, .block,
     [[.wipe [0] 7296 (.const 3176), .wipe [0] 7264 (.const 8), .wipe [0] 7272 (.const 8), .wipe [0] 7280 (.const 8), .wipe [0] 7288 (.const 8), .wipe [0] 0 (.const 2072), .wipe [0] 2072 (.const 520), .wipe [0] 2592 (.const 520), .wipe [0] 3112 (.const 1032), .wipe [0] 4144 (.const 520), .wipe [0] 4664 (.const 520), .wipe [0] 5184 (.const 520), .wipe [0] 5704 (.const 520), .wipe [0] 6224 (.const 520), .wipe [0] 6744 (.const 520), .free [0] (.const 10472)]]⟩,
   ⟨"chacha20", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"ecdsa_key_pair", 2864, .whole,
     [[.wipe [] 0 (.const 2864)]]⟩,
   ⟨"ecdsa_scalar", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"ed25519", 304, .whole,
     [[.wipe [] 200 (.const 104), .wipe [] 0 (.const 200)]]⟩,
   ⟨"ed25519_seed", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"ed448_key_pair", 816, .whole,
     [[.wipe [] 0 (.const 320), .wipe [] 320 (.const 496)]]⟩,
   ⟨"ed448_seed", 57, .whole,
     [[.wipe [] 0 (.const 57)]]⟩,
   ⟨"gcm_key", 528, .whole,
     [[.wipe [] 0 (.const 528)],
      [.wipe [] 488 (.const 8), .wipe [] 0 (.const 528)],
      [.wipe [] 488 (.const 8), .wipe [488] 0 (.const 448), .free [488] (.const 448), .wipe [] 0 (.const 528)]]⟩,
   ⟨"hkdf_prk", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hkdf_salt", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hmac", 160, .whole,
     [[.wipe [] 0 (.const 160)]]⟩,
   ⟨"hmac_context", 384, .whole,
     [[.wipe [] 0 (.const 384)]]⟩,
   ⟨"hpke_exporter", 176, .whole,
     [[.wipe [] 0 (.const 176), .wipe [] 0 (.const 160)]]⟩,
   ⟨"hpke_private_key_bytes", 80, .whole,
     [[.wipe [] 0 (.const 80)]]⟩,
   ⟨"hpke_recipient", 720, .whole,
     [[.wipe [] 0 (.const 720), .wipe [] 488 (.const 8), .wipe [] 0 (.const 512), .wipe [] 544 (.const 176), .wipe [] 544 (.const 160)],
      [.wipe [] 488 (.const 8), .wipe [] 0 (.const 720), .wipe [] 488 (.const 8), .wipe [] 0 (.const 512), .wipe [] 544 (.const 176), .wipe [] 544 (.const 160)],
      [.wipe [] 488 (.const 8), .wipe [488] 0 (.const 448), .free [488] (.const 448), .wipe [] 0 (.const 720), .wipe [] 488 (.const 8), .wipe [] 0 (.const 512), .wipe [] 544 (.const 176), .wipe [] 544 (.const 160)]]⟩,
   ⟨"hpke_sender", 720, .whole,
     [[.wipe [] 0 (.const 720), .wipe [] 488 (.const 8), .wipe [] 0 (.const 512), .wipe [] 544 (.const 176), .wipe [] 544 (.const 160)],
      [.wipe [] 488 (.const 8), .wipe [] 0 (.const 720), .wipe [] 488 (.const 8), .wipe [] 0 (.const 512), .wipe [] 544 (.const 176), .wipe [] 544 (.const 160)],
      [.wipe [] 488 (.const 8), .wipe [488] 0 (.const 448), .free [488] (.const 448), .wipe [] 0 (.const 720), .wipe [] 488 (.const 8), .wipe [] 0 (.const 512), .wipe [] 544 (.const 176), .wipe [] 544 (.const 160)]]⟩,
   ⟨"kem_decapsulation_key_1024", 4872, .whole,
     [[.wipe [] 0 (.const 72), .wipe [] 3240 (.const 8), .wipe [3240] 8192 (.const 2048), .wipe [3240] 0 (.const 8192), .free [3240] (.const 10240), .wipe [] 72 (.const 3184), .wipe [] 4856 (.const 8), .wipe [] 3256 (.const 1616)],
      [.wipe [] 0 (.const 72), .wipe [] 3240 (.const 8), .wipe [3240] 8192 (.const 2048), .wipe [3240] 0 (.const 8192), .free [3240] (.const 10240), .wipe [] 72 (.const 3184), .wipe [] 4856 (.const 8), .wipe [4856] 8192 (.const 2048), .wipe [4856] 0 (.const 8192), .free [4856] (.const 10240), .wipe [] 3256 (.const 1616)],
      [.wipe [] 0 (.const 72), .wipe [] 3240 (.const 8), .wipe [] 72 (.const 3184), .wipe [] 4856 (.const 8), .wipe [] 3256 (.const 1616)],
      [.wipe [] 0 (.const 72), .wipe [] 3240 (.const 8), .wipe [] 72 (.const 3184), .wipe [] 4856 (.const 8), .wipe [4856] 8192 (.const 2048), .wipe [4856] 0 (.const 8192), .free [4856] (.const 10240), .wipe [] 3256 (.const 1616)]]⟩,
   ⟨"kem_decapsulation_key_512", 2568, .whole,
     [[.wipe [] 0 (.const 72), .wipe [] 1704 (.const 8), .wipe [1704] 2048 (.const 1024), .wipe [1704] 0 (.const 2048), .free [1704] (.const 3072), .wipe [] 72 (.const 1648), .wipe [] 2552 (.const 8), .wipe [] 1720 (.const 848)],
      [.wipe [] 0 (.const 72), .wipe [] 1704 (.const 8), .wipe [1704] 2048 (.const 1024), .wipe [1704] 0 (.const 2048), .free [1704] (.const 3072), .wipe [] 72 (.const 1648), .wipe [] 2552 (.const 8), .wipe [2552] 2048 (.const 1024), .wipe [2552] 0 (.const 2048), .free [2552] (.const 3072), .wipe [] 1720 (.const 848)],
      [.wipe [] 0 (.const 72), .wipe [] 1704 (.const 8), .wipe [] 72 (.const 1648), .wipe [] 2552 (.const 8), .wipe [] 1720 (.const 848)],
      [.wipe [] 0 (.const 72), .wipe [] 1704 (.const 8), .wipe [] 72 (.const 1648), .wipe [] 2552 (.const 8), .wipe [2552] 2048 (.const 1024), .wipe [2552] 0 (.const 2048), .free [2552] (.const 3072), .wipe [] 1720 (.const 848)]]⟩,
   ⟨"kem_decapsulation_key_768", 3720, .whole,
     [[.wipe [] 0 (.const 72), .wipe [] 2472 (.const 8), .wipe [2472] 0 (.const 1536), .wipe [2472] 1536 (.const 4608), .free [2472] (.const 6144), .wipe [] 72 (.const 2416), .wipe [] 3704 (.const 8), .wipe [] 2488 (.const 1232)],
      [.wipe [] 0 (.const 72), .wipe [] 2472 (.const 8), .wipe [2472] 0 (.const 1536), .wipe [2472] 1536 (.const 4608), .free [2472] (.const 6144), .wipe [] 72 (.const 2416), .wipe [] 3704 (.const 8), .wipe [3704] 0 (.const 1536), .wipe [3704] 1536 (.const 4608), .free [3704] (.const 6144), .wipe [] 2488 (.const 1232)],
      [.wipe [] 0 (.const 72), .wipe [] 2472 (.const 8), .wipe [] 72 (.const 2416), .wipe [] 3704 (.const 8), .wipe [] 2488 (.const 1232)],
      [.wipe [] 0 (.const 72), .wipe [] 2472 (.const 8), .wipe [] 72 (.const 2416), .wipe [] 3704 (.const 8), .wipe [3704] 0 (.const 1536), .wipe [3704] 1536 (.const 4608), .free [3704] (.const 6144), .wipe [] 2488 (.const 1232)]]⟩,
   ⟨"kem_decapsulation_key_bytes_1024", 3168, .whole,
     [[.wipe [] 0 (.const 3168)]]⟩,
   ⟨"kem_decapsulation_key_bytes_512", 1632, .whole,
     [[.wipe [] 0 (.const 1632)]]⟩,
   ⟨"kem_decapsulation_key_bytes_768", 2400, .whole,
     [[.wipe [] 0 (.const 2400)]]⟩,
   ⟨"kem_decapsulation_key_xwing", 5000, .whole,
     [[.wipe [] 0 (.const 40), .wipe [] 2504 (.const 8), .wipe [2504] 0 (.const 1536), .wipe [2504] 1536 (.const 4608), .free [2504] (.const 6144), .wipe [] 40 (.const 2480), .wipe [] 2504 (.const 8), .wipe [] 104 (.const 2416), .wipe [] 4984 (.const 8), .wipe [] 2520 (.const 2480)],
      [.wipe [] 0 (.const 40), .wipe [] 2504 (.const 8), .wipe [2504] 0 (.const 1536), .wipe [2504] 1536 (.const 4608), .free [2504] (.const 6144), .wipe [] 40 (.const 2480), .wipe [] 2504 (.const 8), .wipe [] 104 (.const 2416), .wipe [] 4984 (.const 8), .wipe [4984] 0 (.const 1536), .wipe [4984] 1536 (.const 4608), .free [4984] (.const 6144), .wipe [] 2520 (.const 2480)],
      [.wipe [] 0 (.const 40), .wipe [] 2504 (.const 8), .wipe [] 40 (.const 2480), .wipe [] 2504 (.const 8), .wipe [] 104 (.const 2416), .wipe [] 4984 (.const 8), .wipe [] 2520 (.const 2480)],
      [.wipe [] 0 (.const 40), .wipe [] 2504 (.const 8), .wipe [] 40 (.const 2480), .wipe [] 2504 (.const 8), .wipe [] 104 (.const 2416), .wipe [] 4984 (.const 8), .wipe [4984] 0 (.const 1536), .wipe [4984] 1536 (.const 4608), .free [4984] (.const 6144), .wipe [] 2520 (.const 2480)]]⟩,
   ⟨"kem_encapsulation_key_1024", 1616, .whole,
     [[.wipe [] 1600 (.const 8), .wipe [] 0 (.const 1616)],
      [.wipe [] 1600 (.const 8), .wipe [1600] 8192 (.const 2048), .wipe [1600] 0 (.const 8192), .free [1600] (.const 10240), .wipe [] 0 (.const 1616)]]⟩,
   ⟨"kem_encapsulation_key_512", 848, .whole,
     [[.wipe [] 832 (.const 8), .wipe [] 0 (.const 848)],
      [.wipe [] 832 (.const 8), .wipe [832] 2048 (.const 1024), .wipe [832] 0 (.const 2048), .free [832] (.const 3072), .wipe [] 0 (.const 848)]]⟩,
   ⟨"kem_encapsulation_key_768", 1232, .whole,
     [[.wipe [] 1216 (.const 8), .wipe [] 0 (.const 1232)],
      [.wipe [] 1216 (.const 8), .wipe [1216] 0 (.const 1536), .wipe [1216] 1536 (.const 4608), .free [1216] (.const 6144), .wipe [] 0 (.const 1232)]]⟩,
   ⟨"kem_encapsulation_key_xwing", 2480, .whole,
     [[.wipe [] 2464 (.const 8), .wipe [] 0 (.const 2480)],
      [.wipe [] 2464 (.const 8), .wipe [2464] 0 (.const 1536), .wipe [2464] 1536 (.const 4608), .free [2464] (.const 6144), .wipe [] 0 (.const 2480)]]⟩,
   ⟨"kem_message", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_seed_1024", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_512", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_768", 64, .whole,
     [[.wipe [] 0 (.const 64)]]⟩,
   ⟨"kem_seed_xwing", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_1024", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_512", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_768", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"kem_shared_secret_xwing", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"ml_dsa_seed", 32, .whole,
     [[.wipe [] 0 (.const 32)]]⟩,
   ⟨"pbkdf2_secret", 168, .whole,
     [[.wipe [] 0 (.const 168), .wipe [] 8 (.const 160)]]⟩,
   ⟨"pkcs8", 16, .whole,
     [[.wipe [] 0 (.const 8), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .free [0] (.field [] 8 8 0), .wipe [] 0 (.const 16)],
      [.wipe [] 0 (.const 8), .wipe [0] 0 (.field [] 8 8 0), .wipe [] 0 (.const 16)]]⟩,
   ⟨"private", 240, .whole,
     [[.wipe [] 0 (.const 240)]]⟩,
   ⟨"quic_header_protection_key", 304, .whole,
     [[.wipe [] 0 (.const 304), .wipe [] 16 (.const 272)]]⟩,
   ⟨"rsa_decrypting_key", 10472, .whole,
     [[.wipe [] 7296 (.const 3176), .wipe [] 7264 (.const 8), .wipe [] 7272 (.const 8), .wipe [] 7280 (.const 8), .wipe [] 7288 (.const 8), .wipe [] 0 (.const 2072), .wipe [] 2072 (.const 520), .wipe [] 2592 (.const 520), .wipe [] 3112 (.const 1032), .wipe [] 4144 (.const 520), .wipe [] 4664 (.const 520), .wipe [] 5184 (.const 520), .wipe [] 5704 (.const 520), .wipe [] 6224 (.const 520), .wipe [] 6744 (.const 520)]]⟩,
   ⟨"rsa_key_pair", 10472, .whole,
     [[.wipe [] 7296 (.const 3176), .wipe [] 7264 (.const 8), .wipe [] 7272 (.const 8), .wipe [] 7280 (.const 8), .wipe [] 7288 (.const 8), .wipe [] 0 (.const 2072), .wipe [] 2072 (.const 520), .wipe [] 2592 (.const 520), .wipe [] 3112 (.const 1032), .wipe [] 4144 (.const 520), .wipe [] 4664 (.const 520), .wipe [] 5184 (.const 520), .wipe [] 5704 (.const 520), .wipe [] 6224 (.const 520), .wipe [] 6744 (.const 520)]]⟩,
   ⟨"sec1", 336, .whole,
     [[.wipe [] 0 (.const 336)]]⟩,
   ⟨"secret", 67, .whole,
     [[.wipe [] 0 (.const 67)]]⟩,
   ⟨"slh_dsa_sha2_128f", 96, .whole,
     [[.wipe [] 64 (.const 32), .wipe [] 0 (.const 64)]]⟩,
   ⟨"slh_dsa_sha2_192f", 144, .whole,
     [[.wipe [] 96 (.const 48), .wipe [] 0 (.const 96)]]⟩,
   ⟨"slh_dsa_sha2_256f", 192, .whole,
     [[.wipe [] 128 (.const 64), .wipe [] 0 (.const 128)]]⟩,
   ⟨"slh_dsa_shake128f", 96, .whole,
     [[.wipe [] 64 (.const 32), .wipe [] 0 (.const 64)]]⟩,
   ⟨"slh_dsa_shake192f", 144, .whole,
     [[.wipe [] 96 (.const 48), .wipe [] 0 (.const 96)]]⟩,
   ⟨"slh_dsa_shake256f", 192, .whole,
     [[.wipe [] 128 (.const 64), .wipe [] 0 (.const 128)]]⟩]

theorem x86_64_ok : x86_64.all Glue.ok = true := by decide +kernel
theorem aarch64_ok : aarch64.all Glue.ok = true := by decide +kernel

end Rind.Drop
