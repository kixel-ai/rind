module
public import RindIsa.X86_64.Vpaes
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Gcm.X86_64.Rev
import Std.Tactic.BVDecide
@[expose] public section

/-!
# The private register conventions of vpaes key setup

Each helper returns an exact state. In particular the schedule's pointers,
round counter, flags and other live vector registers survive these calls.
-/

namespace Rind.X86_64.Vpaes
open VG VG.X86_64

/-- One aligned row in the static checked against the object. -/
def row (i : Nat) : BitVec 128 :=
  consts.getD (2 * i + 1) 0 ++ consts.getD (2 * i) 0

/-- The two obligations of MOVDQA, including the value at the address. -/
def ReadRow (s : State) (a : Addr) (v : BitVec 128) : Prop :=
  a.toNat % 16 = 0 ∧ s.vg.load128 a = some v

/-- All 52 rows of VPAES_CONSTS are aligned and readable. -/
def Constants (s : State) : Prop :=
  ∀ i < 52, ReadRow s (s.vg.syms constsName + BitVec.ofNat 64 (16 * i)) (row i)

private theorem load {s : State} {d : XReg} {a : MemOp} {v : BitVec 128}
    (h : ReadRow s (s.vg.ea a) v) :
    isa.exec (.movdqaLoad d a) s = some { s with vg := s.vg.setXmm d v } := by
  simp only [isa, Rind.X86_64.exec, h.1, ite_true, h.2, Option.map_some]

private theorem via_r10 {s : State} {disp : Int} {i : Nat} (h : Constants s)
    (hr : s.vg.gpr .r10 = s.vg.syms constsName + 32#64)
    (hi : i < 52) (hd : 32#64 + BitVec.ofInt 64 disp = BitVec.ofNat 64 (16 * i)) :
    ReadRow s (s.vg.ea (m .r10 disp)) (row i) := by
  change ReadRow s (s.vg.gpr .r10 + BitVec.ofInt 64 disp) _
  rw [hr, BitVec.add_assoc, hd]
  exact h i hi

/-- R10 points at the nibble mask. XMM10–11 hold inversion tables,
XMM12–13 and XMM14–15 the two pairs of substitution tables. -/
theorem preheat_spec (s : State) (h : Constants s) :
    WP isa preheat s fun t => t = { s with vg :=
      (s.vg.setReg .r10 (s.vg.syms constsName + 32) |>.setXmm .xmm10 (row 0)
        |>.setXmm .xmm11 (row 1) |>.setXmm .xmm9 (row 2)
        |>.setXmm .xmm13 (row 5) |>.setXmm .xmm12 (row 6)
        |>.setXmm .xmm15 (row 7) |>.setXmm .xmm14 (row 8)) } := by
  unfold preheat
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load (via_r10 (i := 0) ?_ rfl (by decide) rfl), ?_⟩
  · exact h
  refine WP.block_cons_iff.mpr ⟨_, load (via_r10 (i := 1) ?_ rfl (by decide) rfl), ?_⟩
  · exact h
  refine WP.block_cons_iff.mpr ⟨_, load (via_r10 (i := 2) ?_ rfl (by decide) rfl), ?_⟩
  · exact h
  refine WP.block_cons_iff.mpr ⟨_, load (via_r10 (i := 5) ?_ rfl (by decide) rfl), ?_⟩
  · exact h
  refine WP.block_cons_iff.mpr ⟨_, load (via_r10 (i := 6) ?_ rfl (by decide) rfl), ?_⟩
  · exact h
  refine WP.block_cons_iff.mpr ⟨_, load (via_r10 (i := 7) ?_ rfl (by decide) rfl), ?_⟩
  · exact h
  refine WP.block_cons_iff.mpr ⟨_, load (via_r10 (i := 8) ?_ rfl (by decide) rfl), ?_⟩
  · exact h
  exact WP.block_nil rfl

/-- AES-192 carries two words in the top of XMM6. Given the four
new words in XMM7, append the next two by FIPS 197's XOR recurrence. -/
def smear (tail fresh : BitVec 128) : BitVec 128 :=
  let w4 := dword fresh 3 ^^^ dword tail 2
  ofDwords (dword fresh 2) (dword fresh 3) w4 (w4 ^^^ dword tail 3)

private theorem smear_eq (a b : BitVec 128) (ha : qword a 0 = 0) :
    a ^^^ shufDwords a 0x80 ^^^ shufDwords b 0xfe = smear a b := by
  simp only [smear, shufDwords, ofDwords, dword, qword] at *
  bv_decide

/-- XMM0 receives the four-word window. MOVHLPS clears just the low
half of XMM6, preserving the two words for the next call. -/
theorem smear_spec (s : State) (ha : qword (s.vg.xmm .xmm6) 0 = 0) :
    WP isa schedule192Smear s fun t =>
      let v := smear (s.vg.xmm .xmm6) (s.vg.xmm .xmm7)
      t = { s with vg := ((s.vg.setXmm .xmm0 v).setXmm .xmm1 0).setXmm .xmm6 (qword v 1 ++ 0#64) } := by
  unfold schedule192Smear
  repeat' refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  apply WP.block_nil
  simp only [VG.X86_64.XOp.exec, VG.X86_64.State.setXmm, XBinOp.eval, BitVec.xor_self,
    ite_true, reduceCtorEq, ite_false, smear_eq _ _ ha]
  congr 2
  funext r
  cases r <;> rfl

/-- Sixteen simultaneous lookups, indexed by the low nibble of each byte. -/
def lookup (table v : BitVec 128) : BitVec 128 :=
  ofBytes fun i => byte table ((byte v i).extractLsb' 0 4).toNat

private theorem lookup_eq (table v : BitVec 128) :
    XBinOp.eval .pshufb table (v &&& row 2) = lookup table v := by
  apply VG.Proof.Gcm.X86_64.ext_byte
  intro i hi
  have hm : byte (row 2) i = 0x0f#8 := by
    have : ∀ j : Fin 16, byte (row 2) j.val = 0x0f#8 := by decide +kernel
    exact this ⟨i, hi⟩
  have hb : byte (v &&& row 2) i = byte v i &&& 0x0f#8 := by
    rw [← hm]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [byte, hk]
  simp only [XBinOp.eval, lookup, VG.Proof.Gcm.X86_64.byte_ofBytes _ hi, hb]
  have low (a : BitVec 8) : (a &&& 0x0f#8).extractLsb' 0 4 = a.extractLsb' 0 4 := by bv_decide
  have high (a : BitVec 8) : (a &&& 0x0f#8).msb = false := by bv_decide
  simp [high, low]

private theorem high_nibbles (v : BitVec 128) :
    XShiftOp.eval .psrld (~~~(row 2) &&& v) 4 = (v >>> 4) &&& row 2 := by
  rw [show row 2 = 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#128 by decide +kernel]
  simp only [XShiftOp.eval, ofDwords, dword]
  bv_decide

/-- XMM0 changes basis using the pair of tables at R11. Its low
and high nibbles index the first and second row independently. -/
theorem transform_spec (s : State) (lo hi : BitVec 128)
    (hm : s.vg.xmm .xmm9 = row 2)
    (hl : ReadRow s (s.vg.gpr .r11) lo) (hh : ReadRow s (s.vg.gpr .r11 + 16) hi) :
    WP isa scheduleTransform s fun t =>
      let v := s.vg.xmm .xmm0
      let l := lookup lo v
      let h := lookup hi (v >>> 4)
      t = { s with vg := (s.vg.setXmm .xmm0 (h ^^^ l) |>.setXmm .xmm1 ((v >>> 4) &&& row 2)
        |>.setXmm .xmm2 l) } := by
  unfold scheduleTransform
  iterate 4 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load (v := lo) ?_, ?_⟩
  · change ReadRow s (s.vg.gpr .r11 + 0#64) lo
    simpa using hl
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load (v := hi) ?_, ?_⟩
  · simp only [ReadRow, VG.X86_64.State.ea, m, VG.X86_64.State.load128,
      XOp.exec, VG.X86_64.State.setXmm] at hh ⊢
    exact hh
  repeat' refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  apply WP.block_nil
  simp only [XOp.exec, VG.X86_64.State.setXmm, hm, ite_true, reduceCtorEq, ite_false,
    show ∀ a b, XBinOp.eval .movdqa a b = b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pandn a b = ~~~a &&& b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pand a b = a &&& b from fun _ _ => rfl,
    show ∀ a b, XBinOp.eval .pxor a b = a ^^^ b from fun _ _ => rfl,
    high_nibbles, lookup_eq]
  congr 2
  funext r
  cases r <;> rfl

end Rind.X86_64.Vpaes
