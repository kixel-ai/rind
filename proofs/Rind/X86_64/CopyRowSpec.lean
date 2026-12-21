module
public import Rind.X86_64.Abi
public import Rind.X86_64.CopyRow
@[expose] public section

open Aeneas Aeneas.Std Result VG Rind.X86_64.CopyRow

namespace rind.x86_64
open copyRow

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
    (size : table.length = height.val * z.length) (out : 8*z.length < 2^64)
    (input : 8*table.length < 2^64) :
    low.x86_64.bignum_copy_row_from_table_avx2.copy_row z table height index token ⦃ r =>
      r.length = z.length ∧ r.val = if index.val < height.val then
        (table.val.drop (index.val*z.length)).take z.length else List.replicate z.length 0#u64 ⦄ := by
  refine sysv_x86_64_call (.manual (.copyRow z table height index token avx size out input)) _ ?_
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
