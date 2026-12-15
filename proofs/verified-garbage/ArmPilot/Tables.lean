module
public import ArmPilot.Transfer
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG.AArch64

/-- The linker placed the immutable little-endian words at the public symbol.
No assumption about overlapping VG buffer regions is needed for a read. -/
def Static (s : State) (name : String) (ws : List (BitVec 64)) : Prop :=
  ∀ j, j < ws.length → s.mem.read (s.syms name + BitVec.ofNat 64 (8*j)) 8 = ws.getD j 0

/-- VG records a table offset. The machine uses a virtual address. -/
def TableRefines (i : Instr) (name : String) (ws : List (BitVec 64)) : Prop :=
  ∃ w : BitVec 32, i.encode = some [w.toNat] ∧
    ∀ s a t, Related s a → Static s name ws → exec i s = some t →
      ∃ b, step execute w a = some b ∧ After t a b ((addrs i s).map (s.syms name + ·))

private theorem finish {a t f w xs} (dec : dispatch w = some f) (seq : f.branch = false)
    (run : ∃ b, execute f a = some b ∧ Result t a b xs) :
    ∃ b, step execute w a = some b ∧ After t a b xs := by
  obtain ⟨b, hb, r⟩ := run
  exact ⟨_, stepped dec seq hb, ⟨r.gpr, r.sp, r.nzcv, r.dit, r.low, r.mem⟩,
    ⟨r.x18, r.vl, congrArg (· + 4) r.pc, r.trace⟩, r.x29⟩

private theorem halves (m : VG.Mem) (a : VG.Addr) :
    m.read a 8 = m.read (a + 4) 4 ++ m.read a 4 := by
  simp [VG.Mem.read, BitVec.add_assoc]
  bv_decide

private theorem pair (m : VG.Mem) (a : VG.Addr) :
    m.read a 16 = m.read (a + 8#64) 8 ++ m.read a 8 := by
  simp [VG.Mem.read, BitVec.add_assoc]
  bv_decide

private theorem element {s name ws} (hs : Static s name ws) (sz : Size) (off : Nat)
    (aligned : off % sz.bytes = 0) (within : off / 8 < ws.length) :
    (s.mem.read (s.syms name + BitVec.ofNat 64 off) sz.bytes).setWidth sz.bits =
      (ws.getD (off / 8) 0).extractLsb' (8 * (off % 8)) sz.bits := by
  rw [← hs _ within]
  cases sz <;> simp only [Size.bytes, Size.bits] at *
  · rw [halves]
    have pos : off % 8 = 0 ∨ off % 8 = 4 := by omega
    rcases pos with rem | rem
    · rw [show 8 * (off / 8) = off by omega, rem]
      bv_decide
    · rw [rem, show BitVec.ofNat 64 off = BitVec.ofNat 64 (8 * (off / 8)) + 4 by
        rw [← show BitVec.ofNat 64 4 = 4 by decide, ← BitVec.ofNat_add, show 8*(off/8)+4 = off by omega], ← BitVec.add_assoc]
      bv_decide
  · rw [show 8 * (off / 8) = off by omega, aligned]
    bv_decide

theorem scalar_table (sz : Size) (t n : Reg) (off : Nat) (name : String) (ws : List (BitVec 64))
    (hl : off % sz.bytes = 0 ∧ off / sz.bytes < 4096) :
    TableRefines (.ldrTbl sz t n off name ws) name ws := by
  obtain ⟨w, enc, dec⟩ := (mem_words sz t n off hl).1
  refine ⟨w, enc, ?_⟩
  intro s a u h hs ok
  simp only [exec, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨⟨base, _, _, within⟩, rfl⟩ := ok
  have run := load_scalar h sz t n off hl
  dsimp only at run
  rw [base, element hs sz off hl.1 within] at run
  exact finish dec rfl run

theorem quad_table (t : VReg) (n : Reg) (off : Nat) (name : String) (ws : List (BitVec 64))
    (hl : off % 16 = 0 ∧ off / 16 < 4096) :
    TableRefines (.ldrqTbl t n off name ws) name ws := by
  obtain ⟨w, enc, dec⟩ := (vector_words t n off hl).1
  refine ⟨w, enc, ?_⟩
  intro s a u h hs ok
  simp only [exec, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨⟨base, _, _, within⟩, rfl⟩ := ok
  have run := load_quad h t n off hl
  dsimp only at run
  have lo := hs (off / 8) (by omega)
  have hi := hs (off / 8 + 1) (by omega)
  rw [show 8 * (off / 8) = off by omega] at lo
  rw [show 8 * (off / 8 + 1) = off + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at hi
  rw [base, pair, lo, hi] at run
  exact finish dec rfl run

end ArmPilot
