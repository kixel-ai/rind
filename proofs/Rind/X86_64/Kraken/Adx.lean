module
public import Rind.X86_64.Kraken.State

public section
namespace Rind.X86_64.Ground

/-- Kraken detects wrap by comparing the truncated sum with the sum in ℤ.
VG tests bit 64 of the untruncated sum. -/
theorem carry (a b : BitVec 64) (c : Bool) :
    ((b + a + (BitVec.ofNat 64 c.toNat)).unsigned != b.unsigned + a.unsigned + (c.toNat : Int)) =
    decide (2^64 ≤ a.toNat + b.toNat + c.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq]
  cases c <;> simp [BitVec.unsigned, BitVec.toNat_add, Bool.toNat] <;> omega

private theorem adxSum (a b : BitVec 64) (c : Bool) :
    b + a + BitVec.ofNat 64 c.toNat = a + b + (BitVec.ofBool c).setWidth 64 := by
  rw [BitVec.add_comm b, ← BitVec.ofNat_toNat, BitVec.toNat_ofBool]

theorem Related.adcx {s : Cpu} {k : MachineData} (h : Related s k)
    (d : Gpr) (b : BitVec 64) (c : Bool) :
    Related ((s.setFlags (some (2^64 ≤ (s.gpr d).toNat + b.toNat + c.toNat))
      s.of s.zf s.sf).setReg d (s.gpr d + b + (BitVec.ofBool c).setWidth 64))
      { k with regs := k.regs.set (g d) (b + s.gpr d + BitVec.ofNat 64 c.toNat)
               status := { k.status with cf :=
                 ((b + s.gpr d + BitVec.ofNat 64 c.toNat).unsigned !=
                   b.unsigned + (s.gpr d).unsigned + (c.toNat : Int)) } } := by
  have flag : Related (s.setFlags (some (2^64 ≤ (s.gpr d).toNat + b.toNat + c.toNat))
      s.of s.zf s.sf) { k with status := { k.status with cf :=
        ((b + s.gpr d + BitVec.ofNat 64 c.toNat).unsigned !=
          b.unsigned + (s.gpr d).unsigned + (c.toNat : Int)) }} := by
    refine { h with cf := fun b hb => ?_ }
    exact (carry _ _ _).trans (Option.some.inj hb)
  rw [← adxSum]
  exact flag.write d _

theorem adcx (d r : Gpr) : Refines (.adcx d (.reg r))
    (.regular .W64 .W64 (.adcx (g d) (.reg (g r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.execAdcx, VG.X86_64.readSrc, Option.bind_some,
    Option.map_eq_some_iff] at e
  obtain ⟨c, hc, rfl⟩ := e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    Reg.interp, h.read64, h.cf c hc, true_and]
  exact h.adcx d (s.gpr r) c

theorem Related.adox {s : Cpu} {k : MachineData} (h : Related s k)
    (d : Gpr) (b : BitVec 64) (c : Bool) :
    Related ((s.setFlags s.cf
      (some (2^64 ≤ (s.gpr d).toNat + b.toNat + c.toNat)) s.zf s.sf).setReg d (s.gpr d + b + (BitVec.ofBool c).setWidth 64))
      { k with regs := k.regs.set (g d) (b + s.gpr d + BitVec.ofNat 64 c.toNat)
               status := { k.status with of :=
                 ((b + s.gpr d + BitVec.ofNat 64 c.toNat).unsigned !=
                   b.unsigned + (s.gpr d).unsigned + (c.toNat : Int)) } } := by
  have flag : Related (s.setFlags s.cf
      (some (2^64 ≤ (s.gpr d).toNat + b.toNat + c.toNat)) s.zf s.sf)
      { k with status := { k.status with of :=
        ((b + s.gpr d + BitVec.ofNat 64 c.toNat).unsigned !=
          b.unsigned + (s.gpr d).unsigned + (c.toNat : Int)) }} := by
    refine { h with of := fun b hb => ?_ }
    exact (carry _ _ _).trans (Option.some.inj hb)
  rw [← adxSum]
  exact flag.write d _

theorem adox (d r : Gpr) : Refines (.adox d (.reg r))
    (.regular .W64 .W64 (.adox (g d) (.reg (g r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.execAdox, VG.X86_64.readSrc, Option.bind_some,
    Option.map_eq_some_iff] at e
  obtain ⟨c, hc, rfl⟩ := e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    Reg.interp, h.read64, h.of c hc, true_and]
  exact h.adox d (s.gpr r) c

theorem mulx (hi lo r : Gpr) : Refines (.mulx hi lo (.reg r))
    (.regular .W64 .W64 (.mulx (g hi) (g lo) (.reg (g r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.execMulx, VG.X86_64.readSrc, Option.map_some,
    Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  have rdx : k.regs.get (.low .rdx .W64) = s.gpr .rdx := h.read64 .rdx
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp, h.read64,
    rdx, BitVec.unsigned, Int.shiftRight_eq_div_pow, ← Int.natCast_mul, ← Int.natCast_ediv,
    BitVec.ofInt_natCast, Nat.mul_comm (s.gpr r).toNat, true_and]
  exact ⟨rfl, rfl, (h.write lo _).write hi _⟩

end Rind.X86_64.Ground
