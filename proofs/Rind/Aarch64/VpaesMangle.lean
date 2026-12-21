module
public import Rind.Aarch64.VpaesKey
@[expose] public section

/-! The mangle helper transforms one intermediate key and stores it
one slot after (or before) the last one. Only v1 to v4 are scratch. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def nextSlot (d : Bool) (a : Addr) := if d then a - 16#64 else a + 16#64

theorem nextSlot_eq (d : Bool) (a : Addr) (alg : Algorithm) (i : Nat) (hi : i < nr alg) :
    nextSlot d (rowAddr a (slot d alg i)) = rowAddr a (slot d alg (i+1)) := by
  cases d
  · exact row_next a i
  · simp only [nextSlot, slot, ↓reduceIte]
    rw [show nr alg - i = nr alg - (i+1) + 1 by omega, ← row_next]; bv_omega

def manglePath (d : Bool) : List Ins :=
  [vop (.mov .v4 .v0)] ++ ((if d then Rind.AArch64.Vpaes.mangleDec else mangleEnc) ++ mangleStore)

def advanceShift (a : Addr) := (a + 48) &&& Rind.AArch64.bitMask 63 57

theorem mangle_path (s : S) (d : Bool) (j : Nat) (h : KeyTables s)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x8) 16)
    (hm : s.vg.mem.read (s.vg.gpr .x8) 16 = rows[j]!)
    (hw : InRegions s.vg.wr (nextSlot d (s.vg.gpr .x2)) 16) :
    ∃ u, execBlock I (manglePath d) s = some (u, [.addr (s.vg.gpr .x8), .addr (nextSlot d (s.vg.gpr .x2))]) ∧
      u.vg.gpr .x2 = nextSlot d (s.vg.gpr .x2) ∧ u.vg.gpr .x8 = advanceShift (s.vg.gpr .x8) ∧
      u.vg.mem = s.vg.mem.write (nextSlot d (s.vg.gpr .x2)) 16 (perm j (mangle d (s.vg.v .v0))) ∧
      Frame s u [.v1,.v2,.v3,.v4] [.x2,.x8] := by
  cases d <;> (
    simp only [nextSlot, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [manglePath, Rind.AArch64.Vpaes.mangleDec, mangleEnc, mangleStore,
        vop, fold_tbl, VArr.esize, VShiftOp.ok, VShiftOp.eval, Nat.reduceLeDiff, Bool.and_self,
        decide_true, eq_self_iff_true, ite_true, h.offset, h.mask, h.mc, h.dksd0, h.dksd1, h.dksb0,
        h.dksb1, h.dkse0, h.dkse1, h.dks90, h.dks91, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
        Rind.AArch64.advance, hm, List.cons_append, List.nil_append]
      rfl
    · simp
    · refine ⟨rfl, rfl, ?_, ?_⟩
      · simp only [mem_setMem]
        simp only [mangle, Bool.false_eq_true, ↓reduceIte, mangleDec, mix3, rot, perm,
          transformRows, BitVec.xor_assoc, upper, VArr.map2, Nat.reduceAdd,
          rind.aarch64.gcm8x192.vbyte_eq]
      · a64_out)

theorem branch_path {s u : S} {d : Bool} {t : List Leak} {yes no after : List Ins}
    (h : I.eval decrypting s = some d)
    (e : execBlock I ((if d then yes else no) ++ after) s = some (u, t)) :
    Exec I (.seq (.ite decrypting (.block yes) (.block no)) (.block after)) s (.branch d :: t) u := by
  rw [execBlock_append] at e
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨⟨a, t₁⟩, ha, ⟨b, t₂⟩, hb, rfl, rfl⟩ := e
  cases d
  · exact .seq (.iteF h (.block ha)) (.block hb)
  · exact .seq (.iteT h (.block ha)) (.block hb)

theorem mangle_run (s : S) (d : Bool) (j : Nat) (h : KeyTables s)
    (dir : I.eval decrypting s = some d)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x8) 16)
    (hm : s.vg.mem.read (s.vg.gpr .x8) 16 = rows[j]!)
    (hw : InRegions s.vg.wr (nextSlot d (s.vg.gpr .x2)) 16) :
    ∃ t u, Exec I scheduleMangle s t u ∧
      u.vg.gpr .x2 = nextSlot d (s.vg.gpr .x2) ∧ u.vg.gpr .x8 = advanceShift (s.vg.gpr .x8) ∧
      u.vg.mem = s.vg.mem.write (nextSlot d (s.vg.gpr .x2)) 16 (perm j (mangle d (s.vg.v .v0))) ∧
      Frame s u [.v1,.v2,.v3,.v4] [.x2,.x8] := by
  obtain ⟨u, e, post⟩ := mangle_path s d j h hr hm hw
  let a : S := {s with vg := s.vg.setV .v4 (s.vg.v .v0)}
  have mov : execBlock I [vop (.mov .v4 .v0)] s = some (a, []) := rfl
  rw [manglePath, execBlock_append, mov, Option.bind_some] at e
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, List.nil_append] at e
  obtain ⟨⟨v, t⟩, hv, rfl, rfl⟩ := e
  exact ⟨_, _, .seq (.block mov) (branch_path (s := a) (d := d) dir hv), post⟩

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.mangle_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.mangle_run
