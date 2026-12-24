module
public import Rind.Aarch64.VpaesInverse
public import Rind.Aarch64.VpaesPreheat
@[expose] public section

/-! The one- and two-block cores share their address calculations.
The second block uses v8, v10 and v11 where the first uses v0, v2 and
v3. The two use the same round key and public tables. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def scratch (pair : Bool) : List VReg :=
  if pair then [.v0,.v1,.v2,.v3,.v4,.v5,.v8,.v9,.v10,.v11,.v12,.v13,.v16]
  else [.v0,.v1,.v2,.v3,.v4,.v5,.v16]

def entryCode (dec pair : Bool) :=
  if dec then if pair then decryptPairEntry else decryptOneEntry
  else if pair then encryptPairEntry else encryptOneEntry

theorem entry_run (dec pair : Bool) (s : S)
    (mask : s.vg.v .v17 = splat 15) (inv : s.vg.v .v18 = rows[12]!) (scale : s.vg.v .v19 = rows[13]!)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x9) 16) :
    ∃ u, execBlock I (entryCode dec pair) s = some (u, [.addr (s.vg.gpr .x9)]) ∧
      u.vg.v .v2 = (indices (s.vg.v .v0)).1 ∧ u.vg.v .v3 = (indices (s.vg.v .v0)).2 ∧
      (pair → u.vg.v .v10 = (indices (s.vg.v .v8)).1 ∧ u.vg.v .v11 = (indices (s.vg.v .v8)).2) ∧
      (dec → u.vg.v .v5 = s.vg.v .v5) ∧
      u.vg.v .v16 = s.vg.mem.read (s.vg.gpr .x9) 16 ∧ u.vg.gpr .x9 = s.vg.gpr .x9 + 16 ∧
      u.vg.mem = s.vg.mem ∧ Frame s u (scratch pair) [.x9] := by
  cases dec <;> cases pair <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [entryCode, encryptOneEntry, decryptOneEntry, encryptPairEntry, decryptPairEntry,
         vop, fold_tbl, VArr.esize, VShiftOp.ok, VShiftOp.eval, Nat.reduceLeDiff, Bool.and_self,
         decide_true, eq_self_iff_true, ite_true, mask, inv, scale, Rind.AArch64.ldVecs, Rind.AArch64.advance]
      rfl
    · simp
    · simp only [scratch, Bool.false_eq_true, ↓reduceIte, true_implies, false_implies, true_and]
      a64_out)

def bodyCode (dec pair : Bool) :=
  if dec then if pair then decryptPairBody else decryptOneBody
  else if pair then encryptPairBody else encryptOneBody

def encStep (j : Nat) (u t k : Quad32) :=
  combine j (tbl rows[18]! t ^^^ (tbl rows[19]! u ^^^ k)) (tbl rows[20]! t ^^^ tbl rows[21]! u)

theorem encStep_eq (j : Nat) (x k : Quad32) :
    encStep j (indices x).1 (indices x).2 k = encRound j x k := by
  rw [encStep, ← BitVec.xor_assoc]
  rfl

def decStep (f u t k : Quad32) :=
  let a := tbl rows[26]! u ^^^ k ^^^ tbl rows[27]! t
  let b := tbl a f ^^^ tbl rows[28]! u ^^^ tbl rows[29]! t
  let c := tbl b f ^^^ tbl rows[30]! u ^^^ tbl rows[31]! t
  tbl c f ^^^ tbl rows[32]! u ^^^ tbl rows[33]! t

theorem decStep_eq (j : Nat) (x k : Quad32) :
    decStep rows[revOrder j % 4]! (indices x).1 (indices x).2 k = decRound j x k := by
  rw [decStep, BitVec.xor_assoc _ k, BitVec.xor_comm k]
  simp only [decRound, ds, perm, BitVec.xor_assoc]

def decCount (s : S) := (s.vg.read .w .x8 - 1).setWidth 64

theorem encBody_run (pair : Bool) (s : S) (j : Nat) (h : EncTables s)
    (rf : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x11) 16)
    (rb : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x11 + BitVec.ofNat 64 64) 16)
    (mf : s.vg.mem.read (s.vg.gpr .x11) 16 = rows[j%4]!)
    (mb : s.vg.mem.read (s.vg.gpr .x11 + BitVec.ofNat 64 64) 16 = rows[4+j%4]!) :
    ∃ u, execBlock I (bodyCode false pair) s =
        some (u, [.addr (s.vg.gpr .x11), .addr (s.vg.gpr .x11 + BitVec.ofNat 64 64)]) ∧
      u.vg.v .v0 = encStep j (s.vg.v .v2) (s.vg.v .v3) (s.vg.v .v16) ∧
      (pair → u.vg.v .v8 = encStep j (s.vg.v .v10) (s.vg.v .v11) (s.vg.v .v16)) ∧
      u.vg.gpr .x8 = decCount s ∧
      u.vg.gpr .x11 = (s.vg.gpr .x11 + 16) &&& Rind.AArch64.bitMask 63 57 ∧
      u.vg.mem = s.vg.mem ∧ Frame s u (scratch pair) [.x8,.x10,.x11] := by
  cases pair <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [bodyCode, encryptOneBody, encryptPairBody, vop, fold_tbl, Nat.reduceLeDiff,
        eq_self_iff_true, ite_true, h.sb1t, h.sb1u, h.sb2t, h.sb2u, Rind.AArch64.ldVecs,
        Rind.AArch64.advance, mf, mb]
      rfl
    · simp
    · simp only [scratch, Bool.false_eq_true, ↓reduceIte, true_implies, false_implies, true_and]
      a64_out)

def nextRow (x : Quad32) := ((x ++ x) >>> 96).extractLsb' 0 128

theorem decBody_run (pair : Bool) (s : S) (h : DecTables s) :
    ∃ u, execBlock I (bodyCode true pair) s = some (u, []) ∧
      u.vg.v .v0 = decStep (s.vg.v .v5) (s.vg.v .v2) (s.vg.v .v3) (s.vg.v .v16) ∧
      (pair → u.vg.v .v8 = decStep (s.vg.v .v5) (s.vg.v .v10) (s.vg.v .v11) (s.vg.v .v16)) ∧
      u.vg.gpr .x8 = decCount s ∧ u.vg.v .v5 = nextRow (s.vg.v .v5) ∧
      u.vg.mem = s.vg.mem ∧ Frame s u (scratch pair) [.x8] := by
  cases pair <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [bodyCode, decryptOneBody, decryptPairBody, vop, fold_tbl,
        eq_self_iff_true, ite_true, h.dsb90, h.dsb91, h.dsbd0, h.dsbd1, h.dsbb0, h.dsbb1,
        h.dsbe0, h.dsbe1]
      rfl
    · rfl
    · simp only [scratch, Bool.false_eq_true, ↓reduceIte, true_implies, false_implies, true_and]
      a64_out)

def initCode (dec pair : Bool) :=
  if dec then if pair then decryptPairInit else decryptOneInit
  else if pair then encryptPairInit else encryptOneInit

def input (pair : Bool) : VReg := if pair then .v14 else .v7

def endAddress (s : S) :=
  (((s.vg.gpr .x8 <<< 4) ^^^ Rind.AArch64.bitMask 2 60) &&& Rind.AArch64.bitMask 2 60) +
    (s.vg.syms consts + BitVec.ofNat 64 128)

theorem encInit_run (pair : Bool) (s : S) (h : EncTables s)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x9) 16) :
    ∃ u, execBlock I (initCode false pair) s = some (u, [.addr (s.vg.gpr .x9)]) ∧
      u.vg.v .v0 = encFirst (s.vg.v (input pair)) (s.vg.mem.read (s.vg.gpr .x9) 16) ∧
      (pair → u.vg.v .v8 = encFirst (s.vg.v .v15) (s.vg.mem.read (s.vg.gpr .x9) 16)) ∧
      u.vg.gpr .x11 = s.vg.syms consts + 16 ∧ u.vg.gpr .x9 = s.vg.gpr .x9 + 16 ∧
      u.vg.mem = s.vg.mem ∧ Frame s u (scratch pair) [.x9,.x11] := by
  cases pair <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [initCode, encryptOneInit, encryptPairInit, vop, fold_tbl, VArr.esize, VShiftOp.ok,
        VShiftOp.eval, Nat.reduceLeDiff, Bool.and_self, decide_true, eq_self_iff_true, ite_true,
        h.mask, h.ipt0, h.ipt1, Rind.AArch64.ldVecs, Rind.AArch64.advance]
      rfl
    · simp
    · simp only [scratch, Bool.false_eq_true, ↓reduceIte, true_implies, false_implies, true_and]
      a64_out)

private theorem decFirst_eq (x k : Quad32) :
    tbl rows[23]! (upper x) ^^^ (tbl rows[22]! (x &&& splat 15) ^^^ k) = decFirst x k := by
  rw [← BitVec.xor_assoc]
  rfl

theorem decInit_run (pair : Bool) (s : S) (h : DecTables s)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x9) 16)
    (ht : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms consts + BitVec.ofNat 64 48) 16)
    (mt : s.vg.mem.read (s.vg.syms consts + BitVec.ofNat 64 48) 16 = rows[3]!) :
    ∃ u, execBlock I (initCode true pair) s =
        some (u, [.addr (s.vg.gpr .x9), .addr (s.vg.syms consts + 48)]) ∧
      u.vg.v .v0 = decFirst (s.vg.v (input pair)) (s.vg.mem.read (s.vg.gpr .x9) 16) ∧
      (pair → u.vg.v .v8 = decFirst (s.vg.v .v15) (s.vg.mem.read (s.vg.gpr .x9) 16)) ∧
      u.vg.v .v5 = rows[3]! ∧ u.vg.gpr .x11 = endAddress s ∧ u.vg.gpr .x9 = s.vg.gpr .x9 + 16 ∧
      u.vg.mem = s.vg.mem ∧ Frame s u (scratch pair) [.x9,.x10,.x11] := by
  cases pair <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [initCode, decryptOneInit, decryptPairInit, vop, fold_tbl, VArr.esize, VShiftOp.ok,
        VShiftOp.eval, Nat.reduceLeDiff, Bool.and_self, decide_true, eq_self_iff_true, ite_true,
        h.mask, h.dipt0, h.dipt1, Rind.AArch64.ldVecs, Rind.AArch64.advance, mt]
      rfl
    · simp
    · simp only [scratch, Bool.false_eq_true, ↓reduceIte, true_implies, false_implies, true_and]
      a64_out
      all_goals exact decFirst_eq _ _)

def lastCode (dec pair : Bool) :=
  if dec then if pair then decryptPairLast else decryptOneLast
  else if pair then encryptPairLast else encryptOneLast

def outStep (dec : Bool) (j : Nat) (u t k : Quad32) :=
  let a := if dec then tbl rows[25]! t ^^^ (tbl rows[24]! u ^^^ k)
           else tbl rows[17]! t ^^^ (tbl rows[16]! u ^^^ k)
  perm (8 + j%4) a

theorem outStep_eq (dec : Bool) (j : Nat) (x k : Quad32) :
    outStep dec j (indices x).1 (indices x).2 k =
      if dec then decLast j x k else encLast j x k := by
  cases dec
  · simp only [outStep, Bool.false_eq_true, ↓reduceIte, ← BitVec.xor_assoc]
    rfl
  · simp only [outStep, ↓reduceIte, ← BitVec.xor_assoc]
    rw [BitVec.xor_comm (tbl rows[25]! _)]
    rfl

def lastAddr (dec : Bool) (s : S) :=
  if dec then s.vg.gpr .x11 else s.vg.gpr .x11 + BitVec.ofNat 64 128

theorem last_run (dec pair : Bool) (s : S) (j : Nat)
    (ha : s.vg.v .v22 = if dec then rows[24]! else rows[16]!)
    (hb : s.vg.v .v23 = if dec then rows[25]! else rows[17]!)
    (ht : InRegions (s.vg.rd ++ s.vg.wr) (lastAddr dec s) 16)
    (mt : s.vg.mem.read (lastAddr dec s) 16 = rows[8+j%4]!) :
    ∃ u, execBlock I (lastCode dec pair) s = some (u, [.addr (lastAddr dec s)]) ∧
      u.vg.v .v0 = outStep dec j (s.vg.v .v2) (s.vg.v .v3) (s.vg.v .v16) ∧
      (pair → u.vg.v .v1 = outStep dec j (s.vg.v .v10) (s.vg.v .v11) (s.vg.v .v16)) ∧
      u.vg.mem = s.vg.mem ∧ Frame s u (scratch pair) [.x10] := by
  cases dec <;> cases pair <;> (
    simp only [lastAddr, Bool.false_eq_true, ↓reduceIte] at ha hb ht mt ⊢
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [lastCode, encryptOneLast, decryptOneLast, encryptPairLast, decryptPairLast, vop, fold_tbl,
        Nat.reduceLeDiff, eq_self_iff_true, ite_true, ha, hb, Rind.AArch64.ldVecs, Rind.AArch64.advance, mt]
      rfl
    · simp
    · simp only [scratch, Bool.false_eq_true, ↓reduceIte, true_implies, false_implies, true_and]
      a64_out)

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.entry_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.entry_run

/-- info: 'rind.aarch64.vpaes.encBody_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.encBody_run

/-- info: 'rind.aarch64.vpaes.decBody_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.decBody_run

/-- info: 'rind.aarch64.vpaes.encInit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.encInit_run

/-- info: 'rind.aarch64.vpaes.decInit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.decInit_run

/-- info: 'rind.aarch64.vpaes.last_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.last_run
