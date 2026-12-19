module
public import Rind.X86_64.Kraken.Symbol

/-!
# RindIsa's RIP-relative static loads

RindIsa reads an immutable static (`rip`) as a constant value and checks
its alignment against the ELF (`alignedStatics`). Kraken reads its memory
at the linked address and faults when the address is misaligned, so each
refinement takes both as premises, which a routine's layout discharges.
-/

@[expose] public section
namespace Rind.X86_64.Ground

open VG.X86_64 (VReg)

/-- Kraken's memory holds 32 bytes `v` at the 32-byte aligned address `a`,
an access that does not wrap. -/
structure Static256 (d : DataMem) (a : VG.Addr) (v : BitVec 256) : Prop where
  bound : a.toNat + 32 ≤ UInt64.size
  aligned : isAligned 32 a
  load : d.loadInt a 32 = some (Int.ofNat v.toNat)

/-- `vmovdqa64 ymm, YMMWORD PTR [rip + disp]` (EVEX.256.66.0F.W1 6F).
Kraken's parser reads `vmovdqa64` as its `vmovdqa`, whose aligned load
and zeroing above bit 255 are the same for an unmasked EVEX.256 load. -/
def vmovdqa64Rip.ast (d : VReg) (disp : BitVec 32) : _root_.Instr :=
  .avx .W64 .W256 (.vmovdqa (.avx (.ymm (vreg d))) (.mem (rip disp)))

theorem vmovdqa64Rip [Kraken.Labels] {p : Std.Rco Int64} {disp : BitVec 32} {a : VG.Addr}
    {d : VReg} {name ws} {s t : State} {k : MachineData} (h : Matches s.vg k)
    (e : exec (.rip (.vmovdqa64 d) name ws) s = some t) (link : Linked p disp a)
    (static : ∀ v, static256 ws = some v → Static256 k.dmem a v) :
    t.lo = s.lo ∧ t.k = s.k ∧
      Transfer p (run (vmovdqa64Rip.ast d disp) k p) a
        (Result k t p.upper) := by
  simp only [exec, Option.map_eq_some_iff] at e
  obtain ⟨v, hv, rfl⟩ := e
  obtain ⟨bound, aligned, load⟩ := static v hv
  refine ⟨rfl, rfl, ?_⟩
  unfold Linked at link
  simp only [run, vmovdqa64Rip.ast, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx,
    MachineData.setAvx, rip, relative_eq, Int64.toBitVec_ofBitVec, link, AvxWidth.bytes,
    BitVec.zeroExtend, BitVec.setWidth_eq, aligned, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, load]
  apply transfer (.inl rfl) bound
  refine ⟨rfl, rfl, fun _ => id, ?_, ?_, ?_⟩
  · rw [readBits]
    exact h.setVy d v
  all_goals cases d
  all_goals first | exact h.bytes | exact h.regions

/-- info: 'Rind.X86_64.Ground.vmovdqa64Rip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vmovdqa64Rip

end Rind.X86_64.Ground
