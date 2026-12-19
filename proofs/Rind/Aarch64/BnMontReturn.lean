module
public import Rind.Aarch64.BnMontCopy
@[expose] public section

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {p : Args} {s u : S} {i j : Nat} {t : Digits}

structure Returned (p : Args) (s u : S) : Prop where
  regs : Preserved s u
  sp : u.vg.sp = p.sp
  fp : u.x29 = s.x29
  x19 : u.vg.gpr .x19 = s.vg.gpr .x19
  x20 : u.vg.gpr .x20 = s.vg.gpr .x20
  x21 : u.vg.gpr .x21 = s.vg.gpr .x21
  x22 : u.vg.gpr .x22 = s.vg.gpr .x22
  x23 : u.vg.gpr .x23 = s.vg.gpr .x23
  x24 : u.vg.gpr .x24 = s.vg.gpr .x24
  ok : u.vg.gpr .x0 = 1

private theorem spill_skip {m : Mem} {a : Addr} {v i j : W}
    (hi : i.toNat ≤ 56) (hj : j.toNat ≤ 56)
    (hne : i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat) :
    (m.write (a+i) 8 v).read (a+j) 8 = m.read (a+j) 8 := by
  apply read_congr
  intro x hx
  apply write_other
  bv_omega

def restoreTrace (p : Args) : List Leak :=
  [.addr (p.fp+16), .addr (p.fp+24), .addr (p.fp+32), .addr (p.fp+40), .addr (p.fp+48),
    .addr (p.fp+56), .addr p.fp]

theorem restore (v : Valid p s) (h : Live p s u) :
    ∃ u', execBlock I (done.drop 3) u = some (u', restoreTrace p) ∧
      Returned p s u' ∧ u'.vg.mem = u.vg.mem := by
  have rf := readable v.wf s.vg.rd
  rw [← h.rd, ← h.wr] at rf
  have r0 : InRegions (u.vg.rd ++ u.vg.wr) p.fp 8 := by simpa using InRegions.sub rf 0 8 (by decide)
  have r16 := InRegions.sub rf 16 8 (by decide)
  have r24 := InRegions.sub rf 24 8 (by decide)
  have r32 := InRegions.sub rf 32 8 (by decide)
  have r40 := InRegions.sub rf 40 8 (by decide)
  have r48 := InRegions.sub rf 48 8 (by decide)
  have r56 := InRegions.sub rf 56 8 (by decide)
  have saved :
      u.vg.mem.read (p.fp+0) 8 = s.x29 ∧
      u.vg.mem.read (p.fp+16) 8 = s.vg.gpr .x19 ∧
      u.vg.mem.read (p.fp+24) 8 = s.vg.gpr .x20 ∧
      u.vg.mem.read (p.fp+32) 8 = s.vg.gpr .x21 ∧
      u.vg.mem.read (p.fp+40) 8 = s.vg.gpr .x22 ∧
      u.vg.mem.read (p.fp+48) 8 = s.vg.gpr .x23 ∧
      u.vg.mem.read (p.fp+56) 8 = s.vg.gpr .x24 := by
    simp (disch := decide) only [h.mem.saved v, spills, spill_skip, rind.asm.read_write8, and_self]
  rw [show p.fp + 0 = p.fp by simp] at saved
  obtain ⟨fp, x19, x20, x21, x22, x23, x24⟩ := saved
  apply ex_of_eq
  · mont_run [done, List.drop_succ_cons, List.drop_zero, h.fp, v.align_fp, BitVec.add_assoc, BitVec.reduceAdd,
      show (4 : Fin 16).val = 4 from rfl, show (2 : Fin 64).val = 2 from rfl,
      show (4 : Fin 64).val = 4 from rfl, show (6 : Fin 64).val = 6 from rfl]
  · rfl
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals mont_out [h.fp, fp, x19, x20, x21, x22, x23, x24, BitVec.add_assoc, BitVec.reduceAdd]
    · exact h.regs
    · exact BitVec.sub_add_cancel _ _
    · exact x19
    · exact x20
    · exact x21
    · exact x22
    · exact x23
    · exact x24

theorem finish (v : Valid p s) (hj : j+1 = p.k) (h : CopyInv p s t j u) :
    ∃ u', Run (some .done) u ([.addr (ptr p.tp j), .addr (ptr p.z j)] ++ restoreTrace p) u' ∧
      Returned p s u' ∧ Safe p s u'.vg.mem ∧ Prefix u'.vg.mem p.z (chosen t (p.n s) p.k) p.k := by
  have wt := rd_slot v.wt (show j < p.k by omega)
  have wz := rd_slot v.output (show j < p.k by omega)
  rw [← h.live.wr] at wt wz
  have back (a : Addr) : ptr a (j+1) - BitVec.ofNat 64 (8 : Fin 257).val = ptr a j := by
    rw [ptr_succ]; exact BitVec.add_sub_cancel _ _
  obtain ⟨mem, out, _, _⟩ := h.store v (by omega)
  rw [hj] at out
  have hr : ∃ a, execBlock I (done.take 3) u = some (a, [.addr (ptr p.tp j), .addr (ptr p.z j)]) ∧
      Live p s a ∧ Prefix a.vg.mem p.z (chosen t (p.n s) p.k) p.k := by
    apply ex_of_eq
    · mont_run [done, List.take_succ_cons, List.take_zero, h.x, h.z, h.a, h.d, h.c, back]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      all_goals mont_out [h.live.fp, h.live.sp, h.x, h.z, h.a, h.d, h.c, back, CondCode.holds]
      · exact h.live.regs
      · exact mem
      · exact out
  obtain ⟨a, ha, live, pref⟩ := hr
  obtain ⟨b, hb, ret, eq⟩ := restore v live
  have hx := execBlock_append_of ha hb
  rw [List.take_append_drop] at hx
  refine ⟨b, ?_, ret, eq ▸ live.mem, eq ▸ pref⟩
  exact Run.step (l := .done) (b := []) (rest := []) hx rfl .stop

end rind.aarch64.bn
