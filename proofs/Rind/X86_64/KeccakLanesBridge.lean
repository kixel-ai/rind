module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi.Keccak
public import Rind.X86_64.KeccakLanesProof
public import Rind.X86_64.KeccakWordsProof
public import Rind.X86_64.SysVProof
@[expose] public section

/-! The generic call rule gives the Keccak blocks' proofs their entry state
and turns their results into Rust's rows. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.asm rind.x86_64.sysv
open rind.spec (keccak)

namespace rind.x86_64.keccakLanes

/-! ## Rows in memory -/

/-- Item `j` of the `i`th of equal runs. -/
theorem run_get {α β : Type} (f : α → List β) {c : Nat} : ∀ {xs : List α}, (∀ x ∈ xs, (f x).length = c) →
    ∀ {i j : Nat} (hi : i < xs.length), j < c → (xs.flatMap f)[c * i + j]? = (f xs[i])[j]?
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, h, 0, j, _, hj => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [h x (.head _)]; omega), Nat.mul_zero, Nat.zero_add]
    rfl
  | x :: xs, h, i + 1, j, hi, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [h x (.head _), Nat.mul_succ]; omega), h x (.head _),
      show c * (i + 1) + j - c = c * i + j by rw [Nat.mul_succ]; omega]
    exact run_get f (fun y hy => h y (.tail _ hy)) (Nat.lt_of_succ_lt_succ hi) hj

variable {m : Mem} {p : Addr} {k : Nat} {c n : Usize}

theorem rows_of {a : Std.Array (Std.Array U64 c) n} (h : memoryBytes m p k = bytes a) :
    rows m p c.val n.val = bits a := by
  have e : bytes a = le (a.val.flatMap fun r => r.val.map (·.bv)) := by
    rw [le, List.flatMap_assoc]; exact List.flatMap_congr fun r _ => flatMap_le UScalar.bv r.val
  have read := read_le (k := 8) (by decide) (h.trans e)
  refine List.ext_getElem (by simp [rows, bits]) fun i h1 h2 => ?_
  have hi : i < a.val.length := by simpa [bits] using h2
  refine List.ext_getElem (by simp [rows, bits]) fun j h3 h4 => ?_
  have hj : j < c.val := by simpa [rows] using h3
  obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.mp ((run_get (fun r : Std.Array U64 c => r.val.map (·.bv))
    (fun r _ => by simp) hi hj).trans (List.getElem?_eq_getElem (by simpa using hj)))
  simp only [rows, bits, List.getElem_map, List.getElem_range]
  exact (read _ lt).trans (get.trans (List.getElem_map ..))

theorem words_of {a : Std.Array U64 96#usize} (h : memoryBytes m p k = bytes a) : words m p = a.val.map (·.bv) := by
  refine List.ext_getElem (by simp [words]) fun i h1 h2 => ?_
  simp only [words, List.getElem_map, List.getElem_range]
  exact read_words h i (by simpa using h2)

/-! ## The blocks of `sha3_keccak_lanes` -/

section
variable {α : Type} [Layout α] {d : CallDesc α} {o i : List (BitVec 8)} {al bl : ℕ+} {rust : Result α} {prog : Prog I}

/-- A proof of a block that writes at RDI, reads at RSI and uses no stack gives Rust's result. -/
theorem call (sound : abi.Sound (d.call rust prog)) (plain : d.Plain) (args : d.args = [(.rdi, .refMut o al), (.rsi, .ref i bl)])
    (stack : d.stack = 0) (low : d.low = true) {Q : α → Prop}
    (correct : ∀ s, Pre i.length o.length s → memoryBytes s.vg.mem (s.vg.gpr .rdi) o.length = o →
      memoryBytes s.vg.mem (s.vg.gpr .rsi) i.length = i → ∃ t u, Exec I prog s t u ∧
        Frame d.clobbers o.length s u ∧ (d.high = false → high u = high s) ∧
        ∀ r, bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) o.length → Q r) : rust ⦃ Q ⦄ := by
  refine sound _ fun s e => ?_
  obtain ⟨rd, wr⟩ := e.plain plain
  obtain ⟨⟨regs, -, shared⟩, -⟩ := e
  have reads : refs d.args s.vg.gpr = [⟨s.vg.gpr .rsi, i.length⟩] := by simp [args, refs]
  have writes : refMuts d.args s.vg.gpr = [⟨s.vg.gpr .rdi, o.length⟩] := by simp [args, refMuts]
  rw [reads] at rd shared
  rw [writes, stack] at wr
  rw [args] at regs
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨out, -⟩, ⟨inp, -⟩, -⟩ := regs
  obtain ⟨t, u, run, f, hi, res⟩ := correct s
    ⟨rd, wr, shared _ (.head _) _ (by rw [Operands.owned, writes]; exact .tail _ (.head _))⟩ out inp
  have rest := f.other
  simp only [other, Prod.mk.injEq] at rest
  refine ⟨t, u, run, ⟨f.gpr, by simp [low], hi, fun _ => rest.2.2.2.2.2, rest.2.2.1, fun x hx => f.mem x fun w hw => ?_⟩,
    fun r hr => res r ?_⟩
  · exact hx w (by rw [Operands.owned, writes]; exact .tail _ hw)
  · change bytes r = contents _ (refMuts d.args s.vg.gpr) at hr
    rwa [writes, contents, List.flatMap_singleton] at hr
end

/-- A transposed grid, given a block's proof. -/
theorem moved {out : Std.Array (Std.Array U64 n) c} {a : Std.Array (Std.Array U64 c) n}
    {d : CallDesc (Std.Array (Std.Array U64 n) c)} {rust : Result (Std.Array (Std.Array U64 n) c)} {prog : Prog I}
    (sound : abi.Sound (d.call rust prog)) (plain : d.Plain)
    (args : d.args = [(.rdi, .refMut (bytes out) 8), (.rsi, .ref (bytes a) 8)])
    (stack : d.stack = 0) (clobbers : d.clobbers = [.rax]) (low : d.low = true)
    (correct : ∀ s, Pre (8 * (c.val * n.val)) (8 * (n.val * c.val)) s →
      ∃ t u, Exec I prog s t u ∧ Moved c.val n.val s u) :
    rust ⦃ r => bits r = transpose (bits a) c.val n.val ⦄ := by
  have lo : (bytes out).length = 8 * (n.val * c.val) := by simp [Nat.mul_assoc]
  have la : (bytes a).length = 8 * (c.val * n.val) := by simp [Nat.mul_assoc]
  refine call sound plain args stack low fun s pre _ inp => ?_
  rw [lo, la] at pre
  obtain ⟨t, u, run, post⟩ := correct s pre
  refine ⟨t, u, run, ?_, fun _ => post.high, fun r hr => ?_⟩
  · rw [clobbers, lo]; exact post.toFrame
  · rw [← rows_of hr.symm, ← rows_of inp]; exact post.out

/-- The rows of the permuted states. -/
theorem permute8_rows (a : Std.Array (Std.Array U64 8#usize) 25#usize) (k : Std.Array U64 96#usize)
    (hk : k.val.map (·.bv) = constants) :
    low.x86_64.sha3_keccak_lanes.permute8 a k ⦃ r => ∀ i < 25, (bits r)[i]! =
      (List.range 8).map fun j => (keccak 24 (state (bits a) j))[i]! ⦄ := by
  have la : (bytes a).length = 1600 := by simp
  have lk : (bytes k).length = 768 := by simp
  refine call (sysv_x86_64_call.keccak (.permute8 a k)) ⟨rfl, rfl, rfl⟩ rfl rfl rfl fun s pre out inp => ?_
  rw [la, lk] at pre
  obtain ⟨t, u, run, post⟩ := permute8_correct.1 s ⟨pre, (words_of inp).trans hk⟩
  refine ⟨t, u, run, ?_, nofun, fun r hr i hi => ?_⟩
  · rw [la]; exact post.toFrame
  · rw [← rows_of hr.symm, ← rows_of out]; exact post.out i hi

theorem interleave_rows (out : Std.Array (Std.Array U64 8#usize) 25#usize)
    (a : Std.Array (Std.Array U64 25#usize) 8#usize) :
    low.x86_64.sha3_keccak_lanes.interleave out a ⦃ r => bits r = transpose (bits a) 25 8 ⦄ :=
  moved (sysv_x86_64_call.keccak (.interleave out a)) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl interleave_correct.1

theorem deinterleave_rows (out : Std.Array (Std.Array U64 25#usize) 8#usize)
    (a : Std.Array (Std.Array U64 8#usize) 25#usize) :
    low.x86_64.sha3_keccak_lanes.deinterleave out a ⦃ r => bits r = transpose (bits a) 8 25 ⦄ :=
  moved (sysv_x86_64_call.keccak (.deinterleave out a)) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl deinterleave_correct.1

end rind.x86_64.keccakLanes
