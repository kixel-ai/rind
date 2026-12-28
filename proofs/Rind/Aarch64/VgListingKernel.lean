module
public import Rind.Aarch64.VgListing
@[expose] public section

/-!
# VG's listing, as the kernel can evaluate it

`Emission.listing` appends each instruction's words to those before it and
measures its fragments over and over, which costs the kernel the square of a
function's length and a stack as deep. `Kernel.listing` is the same function,
taken 64 instructions at a time with the lengths carried along.
-/

namespace ArmPilot.Routine.Linked.Emission.Kernel
open VG VG.AArch64
open Rind.AArch64 (Reloc nopWord branchWord jumpWord layoutBlock)

/-- `f n`, which makes the kernel evaluate `n` first. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α := match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

/-- `emit`, 64 instructions at a time, with the number of words. -/
def chunks : Nat → List Instr → Nat → Option (List Nat × List Reloc × Nat)
  | 0, is, i => (emit is i).map fun (ws, rs) => (ws, rs, ws.length)
  | f + 1, is, i => match is with
    | [] => some ([], [], 0)
    | ins :: is => do
      let (w, r) ← emit (ins :: is.take 63) i
      force w.length fun n => do
      let (ws, rs, m) ← chunks f (is.drop 63) (i + n)
      return (w ++ ws, r ++ rs, n + m)

/-- `chunks`, for a block of up to 12,800 instructions. A longer one costs more. -/
def block (is : List Instr) (i : Nat) := chunks 200 is i

def endAt : List Instr → Nat → Nat
  | [], j => j
  | ins :: is, j => force (match ins with
      | .align a => j + alignment j a
      | .adrSym .. => j + 2
      | _ => j + 1) (endAt is)

def hotEnd (i : Nat) : Prog isa → Nat
  | .block is => endAt is i
  | .seq a b => hotEnd (hotEnd i a) b
  | .ite _ (.seq (.seq (.block []) (.block [])) _) e
  | .ite _ (.block []) e => hotEnd (i+1) e
  | .ite _ t e => hotEnd (hotEnd (i+1) e + 1) t
  | .loop b _ => hotEnd i b + 1
  | .call .. | .icall .. => i+1
  | .frame _ b _ => hotEnd (i+1) b + 1

/-- A fragment and the lengths of its hot and cold words. -/
structure Sized where
  hot : List Nat
  hots : Nat
  cold : List Nat
  colds : Nat
  relocs : List Reloc

def lower (i k : Nat) : Prog isa → Option Sized
  | .block is => do
    let (ws, rs, n) ← block is i
    return ⟨ws, n, [], 0, rs⟩
  | .seq x y => do
    let a ← lower i k x
    let b ← lower (i + a.hots) (k + a.colds) y
    return ⟨a.hot ++ b.hot, a.hots + b.hots, a.cold ++ b.cold, a.colds + b.colds, a.relocs ++ b.relocs⟩
  | .loop x c => do
    let a ← lower i k x
    let w ← branchWord (.vg c) (-(a.hots : Int))
    return { a with hot := a.hot ++ [w], hots := a.hots + 1 }
  | .ite c (.seq (.seq (.block []) (.block [])) x) y => do
    let b ← lower (i+1) k y
    let start := k + b.colds
    let stop := hotEnd start x
    let a ← lower start (stop+1) x
    guard (start + a.hots == stop)
    let w ← branchWord (.vg c) ((start : Int) - i)
    let j ← jumpWord ((i + 1 + b.hots : Int) - stop)
    return ⟨w :: b.hot, b.hots + 1, b.cold ++ a.hot ++ [j] ++ a.cold, b.colds + (a.hots + (a.colds + 1)), b.relocs ++ a.relocs⟩
  | .ite c (.block []) y => do
    let b ← lower (i+1) k y
    let w ← branchWord (.vg c) (b.hots + 1 : Nat)
    return { b with hot := w :: b.hot, hots := b.hots + 1 }
  | .ite c x y => do
    let b ← lower (i+1) k y
    let a ← lower (i + b.hots + 2) (k + b.colds) x
    let w ← branchWord (.vg c) (b.hots + 2 : Nat)
    let j ← jumpWord (a.hots + 1 : Nat)
    return ⟨w :: b.hot ++ j :: a.hot, b.hots + (a.hots + 1) + 1, b.cold ++ a.cold, b.colds + a.colds, b.relocs ++ a.relocs⟩
  | .frame x body y => do
    let [u] ← x.encode | none
    let [v] ← y.encode | none
    let b ← lower (i+1) k body
    return { b with hot := u :: b.hot ++ [v], hots := b.hots + 1 + 1 }
  | .call g _ => return ⟨[0x94000000], 1, [], 0, [⟨4*i, "R_AARCH64_CALL26", g, 0⟩]⟩
  | .icall (.blr reg) .. => do
    let [w] ← (Instr.blr reg).encode | none
    return ⟨[w], 1, [], 0, []⟩
  | _ => none

def listing (c : Prog isa) : Option (List Nat × List Reloc) := do
  let stop := hotEnd 0 c
  let a ← lower 0 (stop+1) c
  guard (a.hots == stop)
  return (a.hot ++ retWord :: a.cold ++ List.replicate (alignment (a.hots + (a.colds + 1)) 6) nopWord, a.relocs)

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

theorem emit_append (xs ys : List Instr) (i : Nat) : emit (xs ++ ys) i =
    (emit xs i).bind fun (w, r) => (emit ys (i + w.length)).map fun (ws, rs) => (w ++ ws, r ++ rs) := by
  induction xs generalizing i with
  | nil => simp [emit]
  | cons x xs ih =>
    simp only [List.cons_append, emit, Option.bind_eq_bind, ih, Option.pure_def, Option.bind_assoc]
    refine congrArg _ (funext fun a => ?_)
    simp only [Option.map_eq_bind, Option.bind_assoc, Option.bind_some, Function.comp_def, List.length_append,
      Nat.add_assoc, List.append_assoc]

theorem chunks_eq (n : Nat) (is : List Instr) (i : Nat) :
    chunks n is i = (emit is i).map fun (ws, rs) => (ws, rs, ws.length) := by
  induction n generalizing is i with
  | zero => rfl
  | succ n ih =>
    cases is with
    | nil => rfl
    | cons ins is =>
      rw [show emit (ins :: is) i = emit ((ins :: is.take 63) ++ is.drop 63) i by simp, emit_append]
      simp only [chunks, force_eq, ih, Option.bind_eq_bind, Option.pure_def, Option.map_eq_bind, Option.bind_assoc,
        Option.bind_some, Function.comp_def, List.length_append]

theorem block_eq (is : List Instr) (i : Nat) : block is i = (emit is i).map fun (ws, rs) => (ws, rs, ws.length) :=
  chunks_eq ..

theorem endAt_eq (is : List Instr) (j : Nat) : endAt is j = Emission.hotEnd j (.block is) := by
  simp only [Emission.hotEnd]
  induction is generalizing j with
  | nil => rfl
  | cons ins is ih => cases ins <;> exact (force_eq _ _).trans (ih _)

theorem hotEnd_eq (i : Nat) (c : Prog isa) : hotEnd i c = Emission.hotEnd i c := by
  fun_induction hotEnd i c with
  | case5 i c x y cold skip hy hx =>
    rw [hx, hy, Emission.hotEnd]
    · exact cold
    · exact skip
  | _ => simp_all [Emission.hotEnd, endAt_eq]

def Sized.of (f : Fragment) : Sized := ⟨f.hot, f.hot.length, f.cold, f.cold.length, f.relocs⟩

theorem lower_eq (i k : Nat) (c : Prog isa) : lower i k c = (Emission.lower i k c).map Sized.of := by
  fun_induction lower i k c with
  | case5 i k c y hy =>
    rw [lower_skip]
    simp -implicitDefEqProofs only [hy, Sized.of, Option.bind_eq_bind, Option.pure_def, Option.map_eq_bind, Option.bind_assoc, Option.bind_some,
      Function.comp_def, List.length_cons]
  | case6 i k c x y cold skip hy hx =>
    rw [lower_ite cold skip]
    simp -implicitDefEqProofs only [hy, hx, Sized.of, Option.bind_eq_bind, Option.pure_def, Option.map_eq_bind, Option.bind_assoc, Option.bind_some,
      Function.comp_def, List.length_cons, List.length_append, List.cons_append]
  | case7 i k x body y hb =>
    rcases ex : x.encode with _ | _ | ⟨u, _ | _⟩ <;> rcases ey : y.encode with _ | _ | ⟨v, _ | _⟩ <;>
      simp [Emission.lower, ex, ey, hb, Sized.of, Option.map_eq_bind, Option.bind_assoc, Function.comp_def]
  | case9 i k reg _ _ _ =>
    rcases e : (Instr.blr reg).encode with _ | _ | ⟨w, _ | _⟩ <;> simp [Emission.lower, e, Sized.of]
  | _ =>
    simp_all [Emission.lower, block_eq, layoutBlock_eq, hotEnd_eq, Sized.of, Option.map_eq_bind, Option.bind_assoc,
      Function.comp_def, Nat.add_assoc]

theorem listing_eq (c : Prog isa) : listing c = (Emission.listing c).map fun l => (l.words.toList, l.relocs) := by
  simp only [listing, Emission.listing, hotEnd_eq, lower_eq]
  cases Emission.lower 0 (Emission.hotEnd 0 c + 1) c with
  | none => rfl
  | some f =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Sized.of]
    by_cases h : (f.hot.length == Emission.hotEnd 0 c) = true <;> simp [guard, h]

end ArmPilot.Routine.Linked.Emission.Kernel
