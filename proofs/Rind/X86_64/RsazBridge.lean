module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Bytes
public import Rind.RsaLemmas
public import Rind.X86_64.Abi.RsaMont
public import Rind.X86_64.Mxcsr
public import Rind.X86_64.Rsa.Funs
public import Rind.X86_64.RsazGather5Proof
public import Rind.X86_64.RsazMulSpec
public import Rind.X86_64.SysVProof
@[expose] public section

/-! What the generic call rule gives RSAZ's proofs: the words and table cells
that Rust passes, and the layout of the products' buffers. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.asm rind.x86_64.sysv
open rind.spec (wordsNat)
open rind.x86_64.rsa.low.x86_64.rsaz
namespace rind.x86_64.rsaz

abbrev Token := low.x86_64.cpu.HaveAvx2

/-- All 40 words including the four zero padding words. -/
structure Words where
  get : Fin 40 → BitVec 64

def words (a : Red) : Words := ⟨fun i => BitVec.ofNat 64 (a.val.getD i 0#u64).val⟩

def memWords (m : Mem) (p : Addr) : Words :=
  ⟨fun i => m.readW (p + BitVec.ofNat 64 (8 * i.val)) 64⟩

/-- The contiguous pairs of words at each table position. -/
structure Cells where
  get : Fin 9 → Fin 32 → BitVec 128

def cells (t : Table) : Cells :=
  let w (k : Nat) := BitVec.ofNat 64 (t.val.getD k 0#u64).val
  ⟨fun j i => let k := 64 * j.val + 2 * i.val; w (k + 1) ++ w k⟩

def memCells (m : Mem) (p : Addr) : Cells :=
  ⟨fun j i => m.readW (p + BitVec.ofNat 64 (512 * j.val + 16 * i.val)) 128⟩

/-- Rust's shared and in-place borrows select the same product code. -/
inductive MulArgs where
  | separate (a b : Red)
  | byWord (b : Red)
  | self

def MulArgs.left (op : MulArgs) (z : Red) := match op with | .separate a _ => a | _ => z
def MulArgs.right (op : MulArgs) (z : Red) := match op with | .separate _ b | .byWord b => b | .self => z

def mulCall (f : Routines) (r : Red) (op : MulArgs) :=
  match op with
  | .separate a b => f.mul r a b
  | .byWord b => f.mul_by r b
  | .self => f.mul_self r

def sqrCall (f : Routines) (r : Red) (src : Option Red) (c : I32) :=
  match src with
  | some a => f.sqr r a c
  | none => f.sqr_by r c

/-! ## Rust values in memory -/

variable {m : Mem} {p : Addr} {n : Nat}

theorem word_held {xs : List U64} (h : memoryBytes m p n = xs.flatMap bytes) (i : Nat) (hi : i < xs.length) :
    m.readW (p + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 (xs.getD i 0#u64).val := by
  rw [List.getD_eq_getElem _ _ hi]
  exact (BitVec.setWidth_eq _).trans ((read_words h i hi).trans (BitVec.ofNat_toNat _ xs[i].bv |>.trans (BitVec.setWidth_eq _)).symm)

theorem words_held {a : Red} (h : memoryBytes m p n = bytes a) : memWords m p = words a :=
  congrArg Words.mk (funext fun i => word_held h i (by simp))

theorem cells_held {t : Table} (h : memoryBytes m p n = bytes t) : memCells m p = cells t := by
  refine congrArg Cells.mk (funext fun j => funext fun i => ?_)
  have low := word_held h (64 * j.val + 2 * i.val) (by simp; omega)
  have high := word_held h (64 * j.val + 2 * i.val + 1) (by simp; omega)
  rw [show 8 * (64 * j.val + 2 * i.val) = 512 * j.val + 16 * i.val by omega] at low
  rw [show 8 * (64 * j.val + 2 * i.val + 1) = 512 * j.val + 16 * i.val + 8 by omega, BitVec.ofNat_add,
    ← BitVec.add_assoc] at high
  change m.readW (p + BitVec.ofNat 64 (512 * j.val + 16 * i.val)) 128 = _
  rw [readW128_words, low, high]

theorem bytes_value : ∀ xs : List U64, Nat.ofDigits 256 ((xs.flatMap bytes).map BitVec.toNat) = wordsNat xs
  | [] => rfl
  | x :: xs => by
    have len : (bytes x).length = 8 := by simp
    rw [List.flatMap_cons, List.map_append, Nat.ofDigits_append, bytes_value xs, rind.spec.rsa.wordsNat_cons, List.length_map, len]
    exact congrArg (· + _) (rind.spec.ofDigits_toLEBytes x.bv)

theorem norm_held {a : Norm} (h : memoryBytes m p n = bytes a) : (m.readW p 1024).toNat = wordsNat a.val := by
  have len : n = 128 := by simpa [memoryBytes] using congrArg List.length h
  subst len
  rw [← bytes_value, ← show memoryBytes m p 128 = a.val.flatMap bytes from h, ← read_bytes, rind.spec.ofDigits_toLEBytes]
  exact congrArg BitVec.toNat (BitVec.setWidth_eq _)

/-- The permutations' bytes are the static that the gather's proof reads. -/
theorem permd_held (h : memoryBytes m p 160 = Rind.X86_64.RsazScatter5.scatterPermd.flatMap BitVec.toLEBytes) :
    m.readW p 1280 = rsaz_gather5.permdBits := by
  have bits : le (w := 8 * 160) [rsaz_gather5.permdBits] =
      Rind.X86_64.RsazScatter5.scatterPermd.flatMap BitVec.toLEBytes := by decide +kernel
  have := le_inj (k := 160) (by decide) (xs := [m.read p 160]) (ys := [rsaz_gather5.permdBits])
    (by rw [bits, ← h, le, List.flatMap_singleton, read_bytes])
  exact (BitVec.setWidth_eq _).trans (List.singleton_inj.mp this)

/-! ## The buffers -/

variable {α : Type} [Layout α] {d : CallDesc α} {s : S}

/-- `size` bytes at `p` that end below `2 ^ 64`, clear of the `n` bytes of stack. -/
structure Clear (s : S) (n : Nat) (p : Addr) (size : Nat) : Prop where
  fin : p.toNat + size ≤ 2 ^ 64
  off : p.toNat + size + n ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ p.toNat

theorem clear (e : Entry d s) (limit : d.limit = some (2 ^ 64)) (stack : 0 < d.stack) {r : Region}
    (hr : r ∈ s.vg.rd ++ refMuts d.args s.vg.gpr) (pos : 0 < r.len) : Clear s d.stack r.base r.len := by
  have room := e.stack
  obtain ⟨fin, off⟩ := e.off limit stack r hr pos
  exact ⟨fin.le, by omega⟩

/-- A buffer read and a buffer written end by `2 ^ 64`, apart. -/
theorem pair (e : Entry d s) (limit : d.limit = some (2 ^ 64)) {r w : Region} (hr : r ∈ s.vg.rd)
    (hw : w ∈ refMuts d.args s.vg.gpr) (pr : 0 < r.len := by simp) (pw : 0 < w.len := by simp) :
    r.base.toNat + r.len ≤ 2 ^ 64 ∧ w.base.toNat + w.len ≤ 2 ^ 64 ∧ w ∈ s.vg.wr ∧
      (w.base.toNat + w.len ≤ r.base.toNat ∨ r.base.toNat + r.len ≤ w.base.toNat) := by
  have written : w ∈ s.vg.wr := e.wr ▸ List.mem_append_right _ hw
  exact ⟨(e.limit _ limit r (List.mem_append_left _ hr)).le, (e.limit _ limit w (List.mem_append_right _ written)).le,
    written, e.sep hr hw pr pw⟩

/-- A reduced value `x` that a product reads at `p`, its destination or apart from it. -/
structure Reads (s : S) (n : Nat) (p : Addr) (x : Red) : Prop extends Clear s n p 320 where
  mem : ⟨p, 320⟩ ∈ s.vg.rd ++ [⟨s.vg.gpr .rdi, 320⟩]
  sep : s.vg.gpr .rdi = p ∨ (s.vg.gpr .rdi).toNat + 320 ≤ p.toNat ∨ p.toNat + 320 ≤ (s.vg.gpr .rdi).toNat
  held : memWords s.vg.mem p = words x

variable {z : Red}

/-- What each product's description says of its destination and its frame. -/
structure Describes (d : CallDesc Red) (z : Red) (n : Nat) : Prop where
  dst : (.rdi, .refMut (bytes z)) ∈ d.args
  writes : ∀ g, refMuts d.args g = [⟨g .rdi, 320⟩]
  stack : d.stack = n
  ret : d.ret = false
  limit : d.limit = some (2 ^ 64)
  clobbers : d.clobbers = volatile
  vectors : d.low = true ∧ d.high = true ∧ d.masks = true

variable {d : CallDesc Red}

theorem Describes.wr (h : Describes d z n) (pos : 0 < n) (e : Entry d s) :
    s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: [⟨s.vg.gpr .rdi, 320⟩] := by
  rw [e.wr, h.ret, h.writes, h.stack, ite_eq_right (by decide), ite_eq_right (by omega)]; rfl

theorem Describes.self (h : Describes d z n) (pos : 0 < n) (e : Entry d s) : Reads s n (s.vg.gpr .rdi) z := by
  have c := clear e h.limit (h.stack ▸ pos) (r := ⟨s.vg.gpr .rdi, 320⟩) (by simp [h.writes]) (Nat.succ_pos _)
  rw [h.stack] at c
  exact ⟨c, by simp, .inl rfl, words_held (e.args _ h.dst).1⟩

theorem Describes.reads (h : Describes d z n) (pos : 0 < n) (e : Entry d s) {r : Reg} {x : Red}
    (arg : (r, .ref (bytes x)) ∈ d.args) : Reads s n (s.vg.gpr r) x ∧
      ((s.vg.gpr .rdi).toNat + 320 ≤ (s.vg.gpr r).toNat ∨ (s.vg.gpr r).toNat + 320 ≤ (s.vg.gpr .rdi).toNat) := by
  obtain ⟨mem, -, rd⟩ := e.ref arg
  have len : (bytes x).length = 320 := by simp
  rw [len] at rd
  have c := clear e h.limit (h.stack ▸ pos) (List.mem_append_left _ rd) (Nat.succ_pos _)
  rw [h.stack] at c
  have sep := e.sep rd (w := ⟨s.vg.gpr .rdi, 320⟩) (by simp [h.writes]) (Nat.succ_pos _) (Nat.succ_pos _)
  exact ⟨⟨c, List.mem_append_left _ rd, .inr sep, words_held mem⟩, sep⟩

/-- An input that Rust borrows, or that names the destination again. -/
theorem Describes.input (h : Describes d z n) (pos : 0 < n) (e : Entry d s) {r : Reg} {x : Red}
    (arg : (r, .ref (bytes x)) ∈ d.args ∨ (r, .rdi) ∈ d.same ∧ x = z) : Reads s n (s.vg.gpr r) x := by
  rcases arg with arg | ⟨same, rfl⟩
  · exact (h.reads pos e arg).1
  · rw [show s.vg.gpr r = s.vg.gpr .rdi from e.same _ same]
    exact h.self pos e

theorem Describes.frame (h : Describes d z n) (e : Entry d s) {u : S} {changed : List Reg}
    (gpr : ∀ g ∉ changed, u.vg.gpr g = s.vg.gpr g) (mxcsr : u.vg.mxcsr = s.vg.mxcsr)
    (keeps : ∀ y, 320 ≤ (y - s.vg.gpr .rdi).toNat →
      y.toNat + n < (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat → u.vg.mem y = s.vg.mem y)
    (few : changed.all (volatile.contains ·) = true := by decide) : Frame d s u := by
  refine .of h.clobbers h.vectors gpr mxcsr (fun y hy => keeps y ?_ ?_) few
  · have := hy ⟨s.vg.gpr .rdi, 320⟩ (by simp [Operands.owned, h.writes])
    simp only [Region.Contains] at this
    omega
  · exact h.stack ▸ e.beyond (hy _ List.mem_cons_self)

end rind.x86_64.rsaz
