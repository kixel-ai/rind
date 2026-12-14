module
public import Rind.X86_64.VpaesRound
import Std.Tactic.BVDecide
@[expose] public section

/-!
# Storing the middle round keys

RDX walks forward for encryption and backward for decryption. The rotating
ShiftRows mask is shared. In both directions the input and the remaining
schedule state survive, so the next expansion sees the unmodified words.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

/-- Rotate each column up one byte. -/
def spin (v : Quad32) : Quad32 := XBinOp.eval .pshufb v (row 11)

/-- The three other rows of the column, including the affine offset. -/
def forwardKey (v : Quad32) : Quad32 :=
  let w := spin (v ^^^ row 24)
  w ^^^ spin w ^^^ spin (spin w)

/-- The inverse round key before XORing the last high-nibble table. -/
def partialKey (v : Quad32) : Quad32 :=
  let step (i : Nat) (acc : Quad32) :=
    lookup (row (i + 1)) (v >>> 4) ^^^ (lookup (row i) v ^^^ acc)
  let first := lookup (row 30) (v >>> 4) ^^^ lookup (row 29) v
  lookup (row 35) v ^^^ spin (step 33 (spin (step 31 (spin first))))

/-- The four pairs of decryption key tables, interleaved with row rotations. -/
def backwardKey (v : Quad32) : Quad32 :=
  lookup (row 36) (v >>> 4) ^^^ partialKey v

/-- Next round-key address. -/
def advance (p : Addr) (dec : Bool) : Addr := if dec then p - 16 else p + 16

/-- XMM1–4, R11 and arithmetic flags are scratch across the two branches. -/
private def Adjusted (s t : State) (p : Addr) (v : Quad32) : Prop :=
  ∃ (a b c : Quad32) (r : Addr) (cf ofl zf sf : Option Bool), t = { s with vg :=
    (s.vg.setXmm .xmm1 a |>.setXmm .xmm2 b |>.setXmm .xmm3 v |>.setXmm .xmm4 c
      |>.setReg .r11 r |>.setReg .rdx p |>.setFlags cf ofl zf sf) }

private theorem mangle_enc (s : State) (hs : Constants s) (h5 : s.vg.xmm .xmm5 = row 11) :
    WP isa mangleEnc s fun t => Adjusted s t (s.vg.gpr .rdx + 16) (forwardKey (s.vg.xmm .xmm4)) := by
  unfold mangleEnc x
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load_static (i := 24) ?_ (by decide) rfl, ?_⟩
  · exact hs
  apply WP.of_runBlock
  simp only [run_vector, run_nil]
  refine ⟨_, rfl, ?_⟩
  let a := s.vg.gpr .rdx
  let w := spin (s.vg.xmm .xmm4 ^^^ row 24)
  refine ⟨s.vg.xmm .xmm1, s.vg.xmm .xmm2, spin (spin w), s.vg.gpr .r11,
    some (decide (2 ^ 64 ≤ a.toNat + 16)), some (addOverflow a 16 (a + 16)),
    some (a + 16 == 0), some (a + 16).msb, ?_⟩
  simp only [XOp.exec, xmm_set, reduceCtorEq, ite_false, ite_true, VG.X86_64.State.setReg,
    arithFlags, VG.X86_64.State.setFlags, h5,
    show ∀ a b, XBinOp.eval .movdqa a b = b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pxor a b = a ^^^ b from fun _ _ => rfl]
  simp only [VG.X86_64.State.setXmm]
  congr 2
  · funext r; cases r <;> rfl
  · funext r
    cases r <;> simp only [ite_true, reduceCtorEq, ite_false, w, forwardKey, spin]

theorem gpr_set (g : VG.X86_64.State) (d : XReg) (v : Quad32) :
    (g.setXmm d v).gpr = g.gpr := rfl

private theorem run_key_row {d : XReg} {disp : Int} {is : List Instr} {s : State} {i : Nat}
    (hi : i < 52) (hd : 464#64 + BitVec.ofInt 64 disp = BitVec.ofNat 64 (16 * i))
    (hs : Constants s) (hr : s.vg.gpr .r11 = s.vg.syms constsName + 464#64) :
    runBlock isa (.movdqaLoad d (m .r11 disp) :: is : List Instr) s =
      runBlock isa is { s with vg := s.vg.setXmm d (row i) } := by
  have h : ReadRow s (s.vg.ea (m .r11 disp)) (row i) := by
    change ReadRow s (s.vg.gpr .r11 + BitVec.ofInt 64 disp) _
    rw [hr, BitVec.add_assoc, hd]
    exact hs i hi
  rw [runBlock, load h, Option.bind_some]

private theorem dec_ptr (s : State) :
    runBlock isa [.vg (.alu .add .rdx (.imm (-16)))] s =
      let a := s.vg.gpr .rdx
      let b := -16#64
      some { s with vg := (arithFlags s.vg (a + b) (2 ^ 64 ≤ a.toNat + b.toNat)
        (addOverflow a b (a + b))).setReg .rdx (a + b) } := rfl

set_option maxRecDepth 2048 in
private theorem mangle_dec (s : State) (hs : Constants s) (h5 : s.vg.xmm .xmm5 = row 11)
    (h9 : s.vg.xmm .xmm9 = row 2) :
    WP isa mangleDec s fun t => Adjusted s t (s.vg.gpr .rdx - 16) (backwardKey (s.vg.xmm .xmm4)) := by
  unfold mangleDec x
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  apply WP.of_runBlock
  simp only [run_vector]
  have hbase : (VG.X86_64.State.setReg s.vg .r11
      ((Mem.sym ⟨constsName, 464⟩).ea s.vg)).gpr .r11 = s.vg.syms constsName + 464#64 := rfl
  have hsym (r : Reg) (a : Addr) : (s.vg.setReg r a).syms = s.vg.syms := rfl
  have hl (r : Reg) (a b : Addr) : (s.vg.setReg r a).load128 b = s.vg.load128 b := rfl
  simp (disch := first
    | (solve | simp only [XOp.exec, gpr_set, syms_set, hsym, hbase])
    | (simpa only [Constants, ReadRow, XOp.exec, syms_set, load_set, hsym, hl] using hs)) only
    [run_vector, run_key_row (disp := 0) (i := 29) (by decide) rfl,
     run_key_row (disp := 16) (i := 30) (by decide) rfl,
     run_key_row (disp := 32) (i := 31) (by decide) rfl,
     run_key_row (disp := 48) (i := 32) (by decide) rfl,
     run_key_row (disp := 64) (i := 33) (by decide) rfl,
     run_key_row (disp := 80) (i := 34) (by decide) rfl,
     run_key_row (disp := 96) (i := 35) (by decide) rfl,
     run_key_row (disp := 112) (i := 36) (by decide) rfl]
  simp only [XOp.exec, xmm_set, reduceCtorEq, ite_false, ite_true, VG.X86_64.State.setReg, h5, h9,
    show ∀ a b, XBinOp.eval .movdqa a b = b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pxor a b = a ^^^ b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pandn a b = ~~~a &&& b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pand a b = a &&& b from fun _ _ => rfl,
    high_nibbles, lookup_eq]
  rw [dec_ptr]
  simp only [gpr_set, reduceCtorEq, ite_false]
  refine ⟨_, rfl, ?_⟩
  let v := s.vg.xmm .xmm4
  let a := s.vg.gpr .rdx
  let b := -16#64
  refine ⟨(v >>> 4) &&& row 2, partialKey v, v &&& row 2,
    (Mem.sym ⟨constsName, 464⟩).ea s.vg, some (decide (2 ^ 64 ≤ a.toNat + b.toNat)),
    some (addOverflow a b (a + b)), some (a + b == 0), some (a + b).msb, ?_⟩
  simp only [VG.X86_64.State.setXmm, VG.X86_64.State.setReg, arithFlags, VG.X86_64.State.setFlags, BitVec.sub_eq_add_neg]
  congr 2
  funext r
  cases r <;> simp only [ite_true, reduceCtorEq, ite_false, v, backwardKey, partialKey, spin]

/-- Select the representation for the direction of traversal. -/
def middle (dec : Bool) (v : Quad32) : Quad32 := if dec then backwardKey v else forwardKey v

private theorem adjust (s : State) (dec : Bool) (hs : Constants s)
    (h5 : s.vg.xmm .xmm5 = row 11) (h9 : s.vg.xmm .xmm9 = row 2)
    (hz : s.vg.zf = some (!dec)) :
    WP isa (.ite (.vg .ne) mangleDec mangleEnc) s fun t =>
      Adjusted s t (advance (s.vg.gpr .rdx) dec) (middle dec (s.vg.xmm .xmm4)) := by
  refine WP.ite dec ?_ ?_ ?_
  · change s.vg.zf.map (!·) = some dec
    simp [hz]
  · rintro rfl
    exact mangle_dec s hs h5 h9
  · rintro rfl
    exact mangle_enc s hs h5

/-- Byte displacement of one of the four ShiftRows powers. -/
def shiftIndex (j : Nat) := BitVec.ofNat 64 (16 * j)

theorem shift_mask (s : State) (j : Nat) (hj : j < 4) (hs : Constants s)
    (h8 : s.vg.gpr .r8 = shiftIndex j) (h10 : s.vg.gpr .r10 = s.vg.syms constsName + 304) :
    ReadRow s (s.vg.ea (indexed .r8 .r10 0)) (row (19 + j)) := by
  have he : s.vg.ea (indexed .r8 .r10 0) = s.vg.syms constsName + shiftIndex (19 + j) := by
    change s.vg.gpr .r8 + s.vg.gpr .r10 * 1#64 + 0#64 = _
    rw [h8, h10, BitVec.mul_one, BitVec.add_zero, BitVec.add_comm (shiftIndex j), BitVec.add_assoc]
    congr 1
    interval_cases j <;> decide
  rw [he]
  exact hs _ (by omega)

private theorem index_step {j : Nat} (hj : j < 4) :
    (shiftIndex j + (-16 : BitVec 32).signExtend 64) &&& (48 : BitVec 32).signExtend 64 =
      shiftIndex ((j + 3) % 4) := by
  interval_cases j <;> decide

/-- The ShiftRows power applied just before the store. -/
def permute (j : Nat) (v : Quad32) := XBinOp.eval .pshufb v (row (19 + j))

/-- State after one middle-key store. Only XMM2, XMM4 and R11 depend
on scratch values from the selected branch. -/
def Stored (s t : State) (p : Addr) (j : Nat) (v : Quad32) : Prop :=
  let idx := shiftIndex ((j + 3) % 4)
  ∃ (b c : Quad32) (r : Addr), t = { s with vg :=
    { (arithFlags s.vg idx false false |>.setReg .r8 idx |>.setReg .rdx p |>.setReg .r11 r
      |>.setXmm .xmm1 (row (19 + j)) |>.setXmm .xmm2 b |>.setXmm .xmm3 (permute j v)
      |>.setXmm .xmm4 c |>.setXmm .xmm5 (row 11)) with
        mem := s.vg.mem.writeW p (permute j v) } }

private theorem put {s : State} (hw : InRegions s.vg.wr (s.vg.gpr .rdx) 16) :
    isa.exec (.vg (.movdquStore (m .rdx 0) .xmm3)) s = some
      { s with vg := { s.vg with mem := s.vg.mem.writeW (s.vg.gpr .rdx) (s.vg.xmm .xmm3) } } := by
  change (s.vg.store128 (s.vg.gpr .rdx + 0#64) (s.vg.xmm .xmm3)).map _ = _
  simp only [BitVec.add_zero, VG.X86_64.State.store128, hw, ite_true, Option.map_some]

private theorem update_index {s : State} {is : List Instr} {j : Nat} (hj : j < 4)
    (h8 : s.vg.gpr .r8 = shiftIndex j) :
    runBlock isa (.vg (.alu .add .r8 (.imm (-16))) :: .vg (.alu .and .r8 (.imm 48)) :: is : List Instr) s =
      let idx := shiftIndex ((j + 3) % 4)
      runBlock isa is { s with vg := (arithFlags s.vg idx false false).setReg .r8 idx } := by
  simp only [runBlock, isa, Rind.X86_64.exec, VG.X86_64.exec, execAlu, readSrc, Option.bind_some,
    Option.map_some, VG.X86_64.State.setReg, VG.X86_64.State.setFlags, arithFlags, ite_true, h8, index_step hj]
  congr 3
  funext r
  split_ifs <;> rfl

private theorem last_store {s : State} (hw : InRegions s.vg.wr (s.vg.gpr .rdx) 16) :
    runBlock isa [.vg (.movdquStore (m .rdx 0) .xmm3)] s = some
      { s with vg := { s.vg with mem := s.vg.mem.writeW (s.vg.gpr .rdx) (s.vg.xmm .xmm3) } } := by
  rw [runBlock, put hw, Option.bind_some, run_nil]

/-- Store the next inner round key without changing XMM0 or XMM6–15.
The sole store is unaligned and its address is the advanced key pointer. -/
theorem mangle_spec (s : State) (dec : Bool) (j : Nat) (hj : j < 4)
    (hs : Constants s) (h9 : s.vg.xmm .xmm9 = row 2)
    (h8 : s.vg.gpr .r8 = shiftIndex j) (h10 : s.vg.gpr .r10 = s.vg.syms constsName + 304)
    (hd : s.vg.gpr .rcx = if dec then 1 else 0)
    (hw : InRegions s.vg.wr (advance (s.vg.gpr .rdx) dec) 16) :
    WP isa scheduleMangle s fun t =>
      Stored s t (advance (s.vg.gpr .rdx) dec) j (middle dec (s.vg.xmm .xmm0)) := by
  unfold scheduleMangle
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load_static (i := 11) ?_ (by decide) rfl, ?_⟩
  · exact hs
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil (WP.seq ?_)⟩
  refine WP.mono (adjust _ dec ?_ rfl ?_ ?_) ?_
  · exact hs
  · exact h9
  · change some (s.vg.gpr .rcx &&& s.vg.gpr .rcx == 0) = _
    rw [hd]
    cases dec <;> rfl
  rintro t ⟨a, b, c, r, cf, ofl, zf, sf, rfl⟩
  simp only [XOp.exec, VG.X86_64.State.setXmm, VG.X86_64.State.setReg, arithFlags,
    VG.X86_64.State.setFlags, reduceCtorEq, ite_true, ite_false,
    show ∀ a b, XBinOp.eval .movdqa a b = b from fun _ _ => rfl]
  refine WP.block_cons_iff.mpr ⟨_, load (v := row (19 + j)) (shift_mask _ j hj ?_ ?_ ?_), ?_⟩
  · exact hs
  · exact h8
  · exact h10
  apply WP.of_runBlock
  unfold x
  rw [run_vector, update_index hj]
  rotate_left
  · exact h8
  rw [last_store]
  rotate_left
  · exact hw
  refine ⟨_, rfl, b, c, r, ?_⟩
  simp only [XOp.exec, VG.X86_64.State.setXmm, VG.X86_64.State.setReg, arithFlags,
    VG.X86_64.State.setFlags, reduceCtorEq, ite_true, ite_false, permute]
  congr 2 <;> funext x <;> cases x <;> simp only [ite_true, reduceCtorEq, ite_false]

end Rind.X86_64.Vpaes
