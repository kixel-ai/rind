module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Bytes
public import Rind.X86_64.Abi.Affine
public import Rind.X86_64.AffineProof
public import Rind.X86_64.Mxcsr
public import Rind.X86_64.SysVProof
@[expose] public section

/-! The generic call rule gives the P-256 mixed additions their entry state and
turns the coordinates they leave into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.spec rind.x86_64.asm rind.x86_64.sysv
open Rind.X86_64.Affine (polyName prog)
open rind.x86_64.mul4x (wa)
namespace rind.x86_64.affine

/-- Four words of a borrowed buffer are the number that Rust's words make. -/
theorem load_held {m : Mem} {p : Addr} {n : Nat} {xs : List U64} (h : memoryBytes m p n = xs.flatMap bytes) (i : Nat)
    (hi : i + 4 ≤ xs.length) : (load m (p + BitVec.ofNat 64 (8 * i))).val = wordsNat ((xs.drop i).take 4) := by
  have word (j : Nat) (hj : j < 4) : (m.readW (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * j)) 64).toNat =
      ((xs.drop i).take 4)[j]!.val := by
    rw [getElem!_pos _ j (by simp; omega), List.getElem_take, List.getElem_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← Nat.mul_add]
    exact congrArg BitVec.toNat ((BitVec.setWidth_eq _).trans (read_words h (i + j) (by omega)))
  have a := word 0 (by decide)
  have b := word 1 (by decide)
  have c := word 2 (by decide)
  have d := word 3 (by decide)
  rw [wordsNat_four _ (by simp; omega), ← a, ← b, ← c, ← d]
  have at0 (q : Addr) : q + BitVec.ofNat 64 (8 * 0) = q := BitVec.add_zero _
  have at_ (q : Addr) (j : Nat) : q + BitVec.ofNat 64 (8 * j) = wa q j := by
    rw [wa, BitVec.ofNat_mul, BitVec.mul_comm]
  rw [at0]
  simp only [Words.val, load, at_]
  omega

theorem triple_held {m : Mem} {p : Addr} {n : Nat} {a : Std.Array U64 12#usize} (h : memoryBytes m p n = bytes a) :
    values (triple m p) = tripleNat a.val := by
  have x := load_held h 0 (by simp)
  rw [show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero _] at x
  exact Prod.ext x (Prod.ext (load_held h 4 (by simp)) (load_held h 8 (by simp)))

theorem pair_held {m : Mem} {p : Addr} {n : Nat} {a : Std.Array U64 8#usize} (h : memoryBytes m p n = bytes a) :
    pair m p = pairNat a.val := by
  have x := load_held h 0 (by simp)
  rw [show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero _] at x
  exact Prod.ext x (load_held h 4 (by simp))

/-- The registered static holds the words that the proof reads. -/
theorem poly_held {m : Mem} {k : Addr} (h : memoryBytes m k 200 = Rind.X86_64.Affine.poly.flatMap BitVec.toLEBytes) :
    Poly m k := by
  have word (i : Nat) (hi : i < 25) : m.readW (k + BitVec.ofNat 64 (8 * i)) 64 = Rind.X86_64.Affine.poly[i]! := by
    have size : i < Rind.X86_64.Affine.poly.length := hi
    rw [getElem!_pos _ i size]
    exact (BitVec.setWidth_eq _).trans (read_le (k := 8) (by decide) h i size)
  refine ⟨word 1 (by decide), word 3 (by decide), ?_⟩
  have a := word 16 (by decide)
  have b := word 17 (by decide)
  have c := word 18 (by decide)
  have d := word 19 (by decide)
  simp only [BitVec.ofNat_add, show 8 * 17 = 8 * 16 + 8 * 1 by rfl, show 8 * 18 = 8 * 16 + 8 * 2 by rfl,
    show 8 * 19 = 8 * 16 + 8 * 3 by rfl, ← BitVec.add_assoc] at b c d
  change (⟨_, _, _, _⟩ : Words) = _
  exact Words.mk.injEq .. |>.mpr ⟨a, b, c, d⟩

variable {d : CallDesc (Std.Array U64 12#usize)} {p1 : Std.Array U64 12#usize} {p2 : Std.Array U64 8#usize} {s : S}

/-- What both descriptions say. -/
structure Describes (d : CallDesc (Std.Array U64 12#usize)) (p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    Prop where
  point : (.rdi, .refMut (bytes p1)) ∈ d.args
  other : (.rdx, .ref (bytes p2)) ∈ d.args
  writes : ∀ g, refMuts d.args g = [⟨g .rdi, 96⟩]
  static : ∀ s, (s.vg.syms polyName, .ref (Rind.X86_64.Affine.poly.flatMap BitVec.toLEBytes) 16) ∈ d.constants s
  same : (.rsi, .rdi) ∈ d.same
  stack : d.stack = 544
  ret : d.ret = true
  aligned : d.sp16 = true
  limit : d.limit = some (2 ^ 64)
  clobbers : d.clobbers = volatile
  vectors : d.low = true ∧ d.high = true ∧ d.masks = true

/-- Rust's call meets what the proof assumes, and the proof's result is what Rust relies on. -/
theorem call (adx : Bool) (e : sysv.Entry d s) (h : Describes d p1 p2) (kept : (prog adx).allInstrs mxcsr.keeps = true) :
    ∃ t u, Exec I (prog adx) s t u ∧ sysv.Frame d s u ∧
      ∀ r, d.Returned s.vg.gpr u.vg.mem r → Correct (tripleNat p1.val) (pairNat p2.val) (tripleNat r.val) := by
  obtain ⟨x, -, rd⟩ := e.ref h.other
  obtain ⟨tab, align, st⟩ := e.const (h.static s)
  rw [bytes_length] at rd
  rw [show (Rind.X86_64.Affine.poly.flatMap BitVec.toLEBytes).length = 200 by decide +kernel] at tab st
  obtain ⟨sp, clear⟩ := e.clear h.ret h.limit (h.stack ▸ by decide)
  have out {r : Region} (hr : r ∈ s.vg.rd ++ refMuts d.args s.vg.gpr) (pos : 0 < r.len) : Outside r.base r.len (s.vg.gpr .rsp) :=
    ⟨(clear r hr pos).1.le, h.stack ▸ (clear r hr pos).2⟩
  have wr : s.vg.wr = ⟨s.vg.gpr .rsp, 8⟩ :: [⟨s.vg.gpr .rdi, 96⟩] := by rw [e.wr, h.ret, h.writes]; rfl
  obtain ⟨t, u, run, post⟩ := correct adx s ⟨e.same _ h.same, ⟨_, wr, .head _⟩, rd, st, h.stack ▸ e.stack, sp.le,
    e.sp16 h.aligned, align, out (r := ⟨s.vg.gpr .rdi, 96⟩) (by simp [h.writes]) (Nat.succ_pos _),
    out (List.mem_append_left _ rd) (Nat.succ_pos _), out (List.mem_append_left _ st) (Nat.succ_pos _), poly_held tab⟩
  refine ⟨t, u, run, .saved h.clobbers h.vectors post.abi.1 (mxcsr.kept kept run) fun y hy => post.mem y ?_ ?_, fun r hr => ?_⟩
  · have := hy ⟨s.vg.gpr .rdi, 96⟩ (by simp [Operands.owned, h.writes])
    simp only [Region.Contains] at this
    omega
  · have := hy ⟨s.vg.gpr .rsp - 544, 544⟩ (by simp [Operands.owned, h.stack])
    simp only [Region.Contains] at this
    omega
  · rw [Operands.Returned, h.writes] at hr
    rw [← triple_held (e.args _ h.point).1, ← pair_held x, ← triple_held (contents_one hr).symm]
    exact post.result

theorem affine_spec (p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.x86_64.ecp_nistz256.affine_call p1 p2 ⦃ r => Correct (tripleNat p1.val) (pairNat p2.val) (tripleNat r.val) ⦄ :=
  sysv_x86_64_call.affine (.affine p1 p2) _ fun _ e => call false e
    ⟨.head _, .tail _ (.head _), fun _ => by simp [refMuts], fun _ => .head _, .head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by decide +kernel)

theorem affinex_spec (p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) (token : low.x86_64.cpu.HaveBmi2Adx) :
    low.x86_64.ecp_nistz256.affinex_call p1 p2 token ⦃ r =>
      Correct (tripleNat p1.val) (pairNat p2.val) (tripleNat r.val) ⦄ :=
  sysv_x86_64_call.affine (.affinex p1 p2 token) _ fun _ e => call true e
    ⟨.head _, .tail _ (.head _), fun _ => by simp [refMuts], fun _ => .head _, .head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by decide +kernel)

end rind.x86_64.affine
