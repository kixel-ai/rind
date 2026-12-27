module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Derive
public import Rind.X86_64.Abi.Argon2Avx512
public import Rind.X86_64.Argon2Avx512Correct
public import Rind.X86_64.SysVProof
import VerifiedGarbage.Proof.Framework.X86_64.Avx
@[expose] public section

/-! The generic call rule gives the AVX-512 compression's proof its entry state
and turns its output into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.asm rind.x86_64.sysv
open Rind.Argon2.Avx512 rind.argon2.low.generic.argon2 Rind.X86_64.Argon2Avx512

namespace rind.x86_64.argon2avx512asm

theorem block_held {m : Mem} {p : Addr} {n : Nat} {b : Argon2Block} (h : memoryBytes m p n = bytes b) :
    blockAt m p = load b := by
  funext i
  refine words_ext fun j hj => ?_
  have lt : 8 * i.val + j < b.val.length := by simp; omega
  rw [unpack _ _ _ hj, Rind.Argon2.Avx512.word, blockAt, show 64 * j = 8 * (8 * j) by omega]
  refine (VG.X86_64.readW_extract m _ (k := 8 * j) (n := 8) (by omega)).trans ?_
  rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * i.val + 8 * j = 8 * (8 * i.val + j) by omega,
    getElem!_pos b.val _ lt]
  exact (BitVec.setWidth_eq _).trans (read_words h _ lt)

/-- Where each mode writes. -/
def dst : Option Argon2Block → Arg
  | none => .out 1024 64
  | some old => .refMut (bytes old) 64

variable {x y : Argon2Block} {out : Option Argon2Block} {d : CallDesc Argon2Block} {rust : Result Argon2Block}

/-- The proof covers a call in either mode. -/
theorem compress_spec (sound : abi.Sound (d.call rust prog))
    (args : d.args = [(.rdi, dst out), (.rsi, .ref (bytes x) 64), (.rdx, .ref (bytes y) 64),
      (.rcx, .imm (if out.isSome then 1 else 0))])
    (stack : d.stack = 2119) (ret : d.ret = true) (alone : d.pushed = [] ∧ d.statics = [])
    (clobbers : d.clobbers = volatile) (vectors : d.low = true ∧ d.high = true ∧ d.masks = true) :
    rust = ok (result x y out) := by
  have run : WP.spec rust (fun r => r = result x y out) := by
    refine sound _ fun s e => ?_
    have reads : refs d.args s.vg.gpr = [⟨s.vg.gpr .rsi, 1024⟩, ⟨s.vg.gpr .rdx, 1024⟩] := by
      rw [args]; cases out <;> simp [refs, dst]
    have writes : refMuts d.args s.vg.gpr = [⟨s.vg.gpr .rdi, 1024⟩] := by
      rw [args]; cases out <;> simp [refMuts, dst]
    have own : d.owned s.vg.gpr (s.vg.gpr .rsp) =
        [⟨s.vg.gpr .rsp - BitVec.ofNat 64 2119, 2119⟩, ⟨s.vg.gpr .rdi, 1024⟩] := by
      rw [Operands.owned, stack, writes]
    have returns := e.ret ret
    obtain ⟨⟨regs, apart, shared⟩, room, rd, wr, -⟩ := e
    have rd : s.vg.rd = [⟨s.vg.gpr .rsi, 1024⟩, ⟨s.vg.gpr .rdx, 1024⟩] := by
      rw [rd, CallDesc.constants, alone.1, alone.2, reads]; rfl
    rw [ret, writes] at wr
    rw [stack] at room
    rw [rd, writes] at returns
    rw [own] at apart shared
    rw [reads] at shared
    rw [args] at regs
    simp only [List.forall_mem_cons, Arg.At] at regs
    obtain ⟨old, ⟨xs, -⟩, ⟨ys, -⟩, mode, -⟩ := regs
    have sp := space room
    -- The frame is within the call's stack and the return address.
    have within {a : Addr} (h : (a - base s).toNat < depth s) :
        (⟨s.vg.gpr .rsp - BitVec.ofNat 64 2119, 2119⟩ : Region).Contains a 1 := by
      have := sp.near; have := sp.top; have := sp.pad; have := sp.size
      simp only [Region.Contains]
      unfold depth at h
      bv_omega
    have clear {p : Addr} (h : (⟨p, 1024⟩ : Region).Disjoint ⟨s.vg.gpr .rsp - BitVec.ofNat 64 2119, 2119⟩)
        (h' : (⟨p, 1024⟩ : Region).Disjoint ⟨s.vg.gpr .rsp, 8⟩) :
        (⟨p, 1024⟩ : Region).Disjoint ⟨base s, depth s + 8⟩ := by
      intro a ha hb
      by_cases low : (a - base s).toNat < depth s
      · exact h a ha (within low)
      · refine h' a ha ?_
        have := sp.top; have := sp.pad; have := sp.size
        simp only [Region.Contains] at hb ⊢
        unfold depth at low hb
        bv_omega
    obtain ⟨t, u, run, ⟨saved, -, -, mx, -, mem⟩, res⟩ := correct (s := s) (x := x) (y := y) (out := out) {
      stack := wr
      space := room
      inputs := by
        rw [rd]
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨inR (List.mem_cons_self ..) (by simp), inR (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp)⟩
      apart := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨clear ((List.pairwise_cons.mp apart).1 _ (.head _)).symm (returns _ (by simp)),
          clear (shared _ (.head _) _ (.head _)) (returns _ (by simp)),
          clear (shared _ (.tail _ (.head _)) _ (.head _)) (returns _ (by simp))⟩
      xBytes := block_held xs
      yBytes := block_held ys
      oldBytes := by rintro b rfl; exact block_held old.1
      mode := mode }
    refine ⟨t, u, run, ⟨fun r hr => saved r ?_, by simp [vectors], by simp [vectors], by simp [vectors], mx,
      fun a ha => mem a fun w hw => ?_⟩, fun r hr => ?_⟩
    · rw [clobbers] at hr; revert hr; cases r <;> decide
    · rw [own] at ha
      rcases List.mem_cons.mp hw with rfl | hw
      · exact fun h => ha _ (.head _) (within (by simpa [Region.Contains] using h))
      · exact ha w (.tail _ hw)
    · change bytes r = contents _ (refMuts d.args s.vg.gpr) at hr
      rw [writes, contents, List.flatMap_singleton] at hr
      rw [← store_load r, ← block_held hr.symm, res, store_load]
  obtain ⟨r, hr, he⟩ := Rind.Argon2.returned run
  exact hr.trans (congrArg ok he)

end rind.x86_64.argon2avx512asm
