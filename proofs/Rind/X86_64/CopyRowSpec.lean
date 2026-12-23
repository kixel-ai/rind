module
public import Rind.X86_64.Abi
public import Rind.X86_64.CopyRow
import VerifiedGarbage.Proof.Framework.Offset
@[expose] public section

open Aeneas Aeneas.Std Result VG Rind.X86_64.CopyRow

namespace rind.x86_64
open copyRow

/-- Some memory holds any words that fit at `a`. -/
theorem copyRow.exists_words (a : Addr) (xs : List U64) (fit : 8 * xs.length < 2^63) :
    ∃ m, words m a xs := by
  refine ⟨fun x => ((xs.getD ((x - a).toNat / 8) 0#u64).bv : BitVec 64).extractLsb'
    (8 * ((x - a).toNat % 8)) 8, fun i hi => ?_⟩
  change Mem.read _ (a + bv (8*i)) 8 = _
  apply Mem.read_eq_of_bytes
  intro j hj
  have off : (a + bv (8*i) + BitVec.ofNat 64 j - a).toNat = 8*i + j := by
    simp only [bv]; bv_omega
  simp only [off, show (8*i + j) / 8 = i by omega, show (8*i + j) % 8 = j by omega,
    List.getD_eq_getElem _ _ hi]

/-- Every linked call has a state that meets its entry layout. Without one,
`sysv_x86_64_call.copyrow` would give that call every postcondition, even `False`. -/
theorem copyRow.exists_entry {α} {c : abi.Call asm.I α} (linked : CopyRowLinked c) : ∃ s, c.entry s := by
  obtain ⟨z, table, height, index, token, -, size, out, input⟩ := linked
  obtain ⟨m, src⟩ := copyRow.exists_words (16 + bv (8 * z.length)) table.val input
  have bytes : height.val * (8 * z.length) = 8 * table.length := by rw [size]; ring
  have high : height.val < 2^64 := by scalar_tac
  have dst : (16 + bv (8 * z.length) : Addr).toNat = 16 + 8 * z.length := by simp only [bv]; bv_omega
  let rows : Region := ⟨16 + bv (8 * z.length), height.val * (8 * z.length)⟩
  let g : VG.X86_64.Reg → BitVec 64 := fun
    | .rsp => 16 | .rdi => 16 | .rsi => 16 + bv (8 * z.length) | .rdx => height.bv
    | .rcx => bv z.length | .r8 => index.bv | _ => 0
  let s : S := {
    lo := 0
    vg := { gpr := g, cf := none, zf := none, sf := none, of := none, mem := m
            rd := [rows], wr := [⟨16, 0⟩, ⟨16, 8 * z.length⟩] } }
  have low : Region.Disjoint ⟨0, 16⟩ ⟨16, 8 * z.length⟩ :=
    Offset.disjoint_of_le (by change (0 : Addr).toNat + 16 ≤ (16 : Addr).toNat; decide)
      (by change 16 + 8 * z.length ≤ _; omega)
  have apart : ∀ r ∈ [(⟨0, 16⟩ : Region), ⟨16, 8 * z.length⟩], rows.Disjoint r := by
    intro r hr
    have above : r.base.toNat + r.len ≤ 16 + 8 * z.length := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · change 0 + 16 ≤ _; omega
      · exact Nat.le_refl _
    exact fun a h h' => Offset.disjoint_of_le (r₂ := rows) (by rw [dst]; exact above)
      (by change (16 + bv (8 * z.length) : Addr).toNat + height.val * (8 * z.length) ≤ _; rw [dst, bytes]; omega) a h' h
  have base : (args z height s).sp = 0 := by change (16 : Addr) - 16 = 0; decide
  have frame : (args z height s).stack = ⟨0, 16⟩ := congrArg (Region.mk · 16) base
  refine ⟨s, { width := ?_, height := high, bytes := ?_, space := ?_, disj := ?_, sep := ?_, lo := ?_
               sp := ?_, z := rfl, table := rfl, h := ?_, w := rfl, rd := rfl, wr := ?_ }, rfl, src⟩
  · change 8 * z.length < _; omega
  · change height.val * (8 * z.length) < _; omega
  · rw [base]; decide
  · rw [frame]; exact low
  · rw [frame]; exact apart
  · exact Nat.zero_le _
  · rw [base]; change (16 : Addr) = 0 + 16#64; decide
  · change height.bv = BitVec.ofNat 64 height.bv.toNat; simp
  · rw [base]; rfl

/-- Reassemble an output limb from the eight copied bytes. -/
theorem copyRow.read {p : Public} {s u : S} (h : Rind.X86_64.CopyRow.Result p s u)
    {i : Nat} (hi : i < p.w) :
    u.vg.mem.readW (p.dst (8*i)) 64 =
      if idx s < p.h then s.vg.mem.readW (p.ptr (idx s) (8*i)) 64 else 0 := by
  change u.vg.mem.read (p.dst (8*i)) 8 =
    if idx s < p.h then s.vg.mem.read (p.ptr (idx s) (8*i)) 8 else 0
  apply Mem.read_eq_of_bytes
  intro j hj
  have e := h.bytes (8*i+j) (by omega)
  rw [ptr_add, show p.dst (8*i+j) = p.dst (8*i) + bv j by
    simp [Public.dst, bv, BitVec.ofNat_add, BitVec.add_assoc]] at e
  rw [e]
  split
  · exact (Mem.extractLsb'_read _ _ hj).symm
  · simp

/-- The zero-based gather includes empty tables and invalid selectors. -/
theorem copy_row_spec (z table : Slice U64) (height index : U64) (token : low.x86_64.cpu.HaveAvx2)
    (avx : low.x86_64.cpu.HaveAvx2.check = ok (some token))
    (size : table.length = height.val * z.length) (out : 8*z.length < 2^63)
    (input : 8*table.length < 2^63) :
    low.x86_64.bignum_copy_row_from_table_avx2.copy_row z table height index token ⦃ r =>
      r.length = z.length ∧ r.val = if index.val < height.val then
        (table.val.drop (index.val*z.length)).take z.length else List.replicate z.length 0#u64 ⦄ := by
  refine sysv_x86_64_call.copyrow (.copyRow z table height index token avx size out input) _ ?_
  rintro s ⟨entry, sel, src⟩
  obtain ⟨tr, u, e, post⟩ := correct entry
  refine ⟨tr, u, e, ⟨post.keep,post.sp,post.frame⟩, ?_⟩
  rintro r ⟨len, dst⟩
  refine ⟨len, ?_⟩
  have ie : idx s = index.val := by rw [idx, sel]; rfl
  change table.val.length = height.val * z.length at size
  change r.val.length = z.length at len
  split
  · rename_i hi
    have enough := Nat.mul_le_mul_right z.length hi
    rw [Nat.succ_mul] at enough
    apply List.ext_getElem
    · rw [len, List.length_take, List.length_drop, size]; omega
    intro i h1 h2
    have read := copyRow.read post (i := i) (by change i < z.length; omega)
    rw [ie, ite_eq_left (show index.val < (args z height s).h from hi)] at read
    rw [List.getElem_take, List.getElem_drop]
    have addr : (args z height s).ptr index.val (8*i) =
        s.vg.gpr .rsi + bv (8*(index.val*z.length+i)) := by
      simp [Public.ptr, args, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]
    rw [addr, src _ (by omega)] at read
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat ((dst i h1).symm.trans read))
  · rename_i hi
    apply List.ext_getElem
    · rw [len, List.length_replicate]
    intro i h1 h2
    have read := copyRow.read post (i := i) (by change i < z.length; omega)
    rw [ie, ite_eq_right (show ¬index.val < (args z height s).h from hi)] at read
    rw [List.getElem_replicate]
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat ((dst i h1).symm.trans read))

end rind.x86_64
