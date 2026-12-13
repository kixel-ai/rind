module
public import Rind.X86_64.Mul4xLoop
@[expose] public section

/-! Byte separation for Montgomery routines whose stack probes can use
less than the full frame reserved at entry. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x

namespace rind.x86_64.montFrame

/-- An operand outside the reserved frame is outside the portion used. -/
theorem out_byte (p fp sp0 : Addr) (frame L i c : Nat) (hc : c < 8) (hi : i < L) (hp : p.toNat + 8 * L ≤ 2 ^ 64)
    (hoff : p.toNat + 8 * L ≤ sp0.toNat - frame ∨ sp0.toNat + 8 ≤ p.toNat)
    (h1 : fp.toNat ≤ sp0.toNat) (h2 : sp0.toNat < fp.toNat + frame)
    (hsp : sp0.toNat + 8 ≤ 2 ^ 64) : sp0.toNat - fp.toNat ≤ (wa p i + BitVec.ofNat 64 c - fp).toNat := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, wa_toNat hp hi, BitVec.toNat_ofNat]
  rcases hoff with h | h <;> omega

/-- A byte outside the reserved frame is outside the portion used. -/
theorem frame_off (y fp sp0 : Addr) (frame : Nat)
    (hF : frame ≤ sp0.toNat) (h1 : fp.toNat ≤ sp0.toNat) (h2 : sp0.toNat < fp.toNat + frame)
    (hy : frame ≤ (y - (sp0 - BitVec.ofNat 64 frame)).toNat) :
    sp0.toNat - fp.toNat ≤ (y - fp).toNat := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hy ⊢
  have := y.isLt
  have := sp0.isLt
  have := fp.isLt
  omega

/-- The return-address bytes lie outside the output and the reserved frame. -/
theorem ret_off (rp sp0 : Addr) (k frame c : Nat) (hc : c < 8) (hF : frame ≤ sp0.toNat)
    (hsp : sp0.toNat + 8 ≤ 2 ^ 64) (hp : rp.toNat + 8 * k ≤ 2 ^ 64)
    (hoff : rp.toNat + 8 * k ≤ sp0.toNat - frame ∨ sp0.toNat + 8 ≤ rp.toNat) :
    8 * k ≤ (sp0 + BitVec.ofNat 64 c - rp).toNat ∧
      frame ≤ (sp0 + BitVec.ofNat 64 c - (sp0 - BitVec.ofNat 64 frame)).toNat := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  constructor <;> rcases hoff with h | h <;> omega

end rind.x86_64.montFrame
