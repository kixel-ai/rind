module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Abi.Argon2
public import Rind.Aarch64.Aapcs64Proof
public import Rind.Aarch64.Argon2Sail
@[expose] public section

/-! The generic call rule gives the Argon2 compressors' proof its entry state
and turns its output into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.AArch64 rind.abi rind.aarch64.aapcs64
open Rind.AArch64.Argon2 rind.argon2.low.generic.argon2
namespace rind.aarch64.argon2Call

theorem held {m : Mem} {p : Addr} {n : Nat} {b : Argon2Block} (h : memoryBytes m p n = bytes b) :
    argon2.bytes m p b := fun i hi => by
  rw [getElem!_pos b.val i (by simp; omega)]
  exact read_words h i (by simp; omega)

/-- Where each mode writes. -/
def dst : Option Argon2Block → Arg
  | none => .out 1024 64
  | some old => .refMut (bytes old) 64

/-- The proof covers a call of either kernel in either mode. -/
theorem compress {sha : Bool} {x y : Argon2Block} {out : Option Argon2Block} {d : CallDesc Argon2Block}
    {rust : Result Argon2Block} {loads} (sound : abi.Sound (d.sail rust (prog sha) loads))
    (args : d.args = [(.x0, dst out), (.x1, .ref (bytes x) 64), (.x2, .ref (bytes y) 64),
      (.x3, .imm (if out.isSome then 1 else 0))])
    (stack : d.stack = if sha then 2048 else 2128) (statics : d.statics = [])
    (clobbers : d.clobbers = volatile) (vectors : d.vectors = volatileV) :
    rust ⦃ r => r = argon2.result x y out ⦄ := by
  refine sound _ fun s ⟨⟨⟨regs, apart, shared⟩, align, _, _, _⟩, rd, wr⟩ => ?_
  have reads : refs d.args s.vg.gpr = [⟨s.vg.gpr .x1, 1024⟩, ⟨s.vg.gpr .x2, 1024⟩] := by
    rw [args]; cases out <;> simp [refs, dst]
  have writes : refMuts d.args s.vg.gpr = [⟨s.vg.gpr .x0, 1024⟩] := by
    rw [args]; cases out <;> simp [refMuts, dst]
  have own : d.owned s.vg.gpr s.vg.sp =
      [⟨argon2.base sha s, if sha then 2048 else 2128⟩, ⟨s.vg.gpr .x0, 1024⟩] := by
    rw [Operands.owned, writes, stack, argon2.base, argon2.top]
    cases sha
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), show s.vg.sp - 80 - 2048 = s.vg.sp - 2128 by bv_omega]
      rfl
    · rfl
  rw [reads, CallDesc.tables, statics] at rd
  rw [own] at wr apart shared
  rw [reads] at shared
  rw [args] at regs
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨old, ⟨left, -⟩, ⟨right, -⟩, mode, -⟩ := regs
  have self (p : Addr) (n : Nat) : (⟨p, n⟩ : Region).Contains p n := by simp [Region.Contains]
  obtain ⟨tr, t, run, kept, eq⟩ := (argon2.sail sha).1 (x, y, out) s {
    left := held left
    right := held right
    dst := by rintro b rfl; exact held old.1
    mode := mode
    inputs := by
      rw [rd]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨_, .head _, self ..⟩, ⟨_, .tail _ (.head _), self ..⟩⟩
    output := wr ▸ ⟨_, .tail _ (.head _), self ..⟩
    stack := wr ▸ ⟨_, .head _, self ..⟩
    separate := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨(List.pairwise_cons.mp apart).1 _ (.head _), (shared _ (.head _) _ (.head _)).symm,
        (shared _ (.tail _ (.head _)) _ (.head _)).symm⟩
    align := align }
  refine ⟨tr, t, run, .of_abi clobbers vectors kept.regs kept.fp kept.dit (own ▸ kept.mem), fun r hr => ?_⟩
  change bytes r = contents _ (refMuts d.args s.vg.gpr) at hr
  rw [writes, contents, List.flatMap_singleton] at hr
  exact argon2.unique (held hr.symm) eq

end rind.aarch64.argon2Call
