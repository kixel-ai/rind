module
public import RindIsa.Peephole.Check
public import RindIsa.X86_64.MulP521
@[expose] public section

/-!
# P-521 multiplication, from the HOL Light subroutine to the inline block

The two machine models share neither a semantics nor a kernel. Keep the
published subroutine theorem and the correspondence of runs separate.
In particular the latter says nothing about multiplication, or the code
after rewriting. The block has no RET, so on exit RSP still points to the
return slot. The released frame is unknown in RindIsa.
-/

namespace rind.x86_64

open VG (Addr Region Leak Exec Prog)
open VG.X86_64 (Reg)
open Rind.X86_64 (State isa)
open Rind.X86_64.MulP521 (original rewritten)
open Rind.X86_64.Peephole

set_option maxRecDepth 4096 in
theorem bignum_mul_p521_bisim : Bisim original rewritten :=
  sound [shrd .rbx] _ _ (by decide +kernel)

namespace MulP521

/-- Public parameters of BIGNUM_MUL_P521_SUBROUTINE_SAFE. -/
structure Args where
  z : Addr
  x : Addr
  y : Addr
  pc : Addr
  sp : Addr
  ret : Addr

def frame (a : Args) : Region := ⟨a.sp - 112, 112⟩

/-- The projection read by the HOL Light subroutine contract. -/
structure HolState where
  rip : Addr
  reg : Reg → Addr
  mem : VG.Mem

def limbs (m : VG.Mem) (p : Addr) := (m.read p 72).toNat

/-- The code in the HOL Light state includes ENDBR64 and the final RET.
The frame may overlap neither input. The two inputs may alias. -/
structure Entry (a : Args) (h : HolState) : Prop where
  loaded : ∃ bytes, Rind.X86_64.function original Rind.X86_64.plainRet = some (bytes, []) ∧
    (∀ i b, bytes[i]? = some b → h.mem (a.pc + BitVec.ofNat 64 i) = BitVec.ofNat 8 b) ∧
    Region.Disjoint ⟨a.z, 72⟩ ⟨a.pc, bytes.length⟩ ∧
    (frame a).Disjoint ⟨a.pc, bytes.length⟩
  output : Region.Disjoint ⟨a.z, 72⟩ ⟨a.sp - 112, 120⟩
  left : (frame a).Disjoint ⟨a.x, 72⟩
  right : (frame a).Disjoint ⟨a.y, 72⟩
  rip : h.rip = a.pc
  rsp : h.reg .rsp = a.sp
  ret : h.mem.readW a.sp 64 = a.ret
  args : h.reg .rdi = a.z ∧ h.reg .rsi = a.x ∧ h.reg .rdx = a.y

def saved (r : Reg) : Prop := r ∈ [Reg.rbx, .rbp, .r12, .r13, .r14, .r15]

def result (a : Args) (m m' : VG.Mem) : Prop :=
  let p := 2^521 - 1
  limbs m a.x < p → limbs m a.y < p →
    limbs m' a.z = limbs m a.x * limbs m a.y % p

def unchanged (a : Args) (m m' : VG.Mem) : Prop :=
  ∀ b, ¬ (frame a).Contains b 1 → ¬ Region.Contains ⟨a.z, 72⟩ b 1 → m' b = m b

/-- BIGNUM_MUL_P521_SUBROUTINE_CORRECT and _SAFE, projected to the
return, preserved GPRs, memory, and address events in execution order
without RET's read and jump. `runs` denotes the safe HOL executions
(the loads and stores satisfy _SAFE's memaccess_inbounds). -/
structure HolMachine where
  runs : HolState → List Addr → HolState → Prop
  correct : ∃ events : Args → List Addr, ∀ a h, Entry a h → ∃ u,
    runs h (events a) u ∧ u.rip = a.ret ∧ u.reg .rsp = a.sp + 8 ∧
    (∀ r, saved r → u.reg r = h.reg r) ∧ unchanged a h.mem u.mem ∧ result a h.mem u.mem

/-- RindIsa's initial stack claim is empty. It can grow down by 112
bytes without wrapping. The only other writable region is the output. -/
structure Pre (a : Args) (s : State) : Prop where
  entry : Entry a ⟨a.pc, s.vg.gpr, s.vg.mem⟩
  stack : s.lo.toNat + 112 ≤ a.sp.toNat
  rd : s.vg.rd = [⟨a.x, 72⟩, ⟨a.y, 72⟩]
  wr : s.vg.wr = [⟨a.sp, 0⟩, ⟨a.z, 72⟩]

/-- Project a safe run through the RET back to the inline block. Only
the released stack bytes may differ between the two memories. -/
def Corresponds (hol : HolMachine) : Prop :=
  ∀ a s l u, Pre a s → hol.runs ⟨a.pc, s.vg.gpr, s.vg.mem⟩ l u → u.rip = a.ret →
    ∃ t, Exec isa original s (l.map Leak.addr) t ∧
      t.vg.gpr .rsp + 8 = u.reg .rsp ∧ (∀ r, r ≠ .rsp → t.vg.gpr r = u.reg r) ∧
      (∀ b, ¬ (frame a).Contains b 1 → t.vg.mem b = u.mem b)

def Contract (p : Prog isa) : Prop :=
  ∃ trace : Args → List Leak, ∀ a s, Pre a s → ∃ t, Exec isa p s (trace a) t ∧
    t.vg.gpr .rsp = a.sp ∧ (∀ r, saved r → t.vg.gpr r = s.vg.gpr r) ∧
    unchanged a s.vg.mem t.vg.mem ∧ result a s.vg.mem t.vg.mem

private theorem read_eq (m m' : VG.Mem) (b : Addr) (n : Nat)
    (h : ∀ i : Nat, i < n → m (b + BitVec.ofNat 64 i) = m' (b + BitVec.ofNat 64 i)) :
    m.read b n = m'.read b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have h0 : m b = m' b := by simpa using h 0 (by omega)
    rw [VG.Mem.read, VG.Mem.read, h0, ih (b + 1)]
    intro i hi
    rw [BitVec.add_assoc, BitVec.add_comm (1 : Addr)]
    simpa [BitVec.ofNat_add] using h (i + 1) (by omega)

theorem transfer (hol : HolMachine) (models : Corresponds hol) : Contract original := by
  obtain ⟨events, he⟩ := hol.correct
  refine ⟨fun a => (events a).map Leak.addr, ?_⟩
  intro a s pre
  obtain ⟨u, hr, rip, rsp, regs, mem, res⟩ := he a _ pre.entry
  obtain ⟨t, run, sp, gpr, same⟩ := models a s _ u pre hr rip
  refine ⟨t, run, ?_, ?_, ?_, ?_⟩
  · simpa only [BitVec.add_sub_cancel] using congrArg (fun x : Addr => x - 8) (sp.trans rsp)
  · intro r h
    exact (gpr r (by intro e; subst r; simp [saved] at h)).trans (regs r h)
  · intro b hf hz
    exact (same b hf).trans (mem b hf hz)
  · have hz : limbs t.vg.mem a.z = limbs u.mem a.z := by
      unfold limbs
      apply congrArg BitVec.toNat
      apply read_eq
      intro i hi
      apply same
      have inZ : Region.Contains ⟨a.z, 72⟩ (a.z + BitVec.ofNat 64 i) 1 := by
        simp only [Region.Contains, BitVec.add_comm a.z, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        omega
      exact fun inside => pre.entry.output _ inZ (by
        simp only [Region.Contains, frame] at inside ⊢
        omega)
    unfold result
    rw [hz]
    exact res

end MulP521

/-- s2n-bignum x86/proofs/bignum_mul_p521.ml, lines 829 and 996. -/
axiom bignum_mul_p521_hol : MulP521.HolMachine

/-- Trusted cross-model correspondence. Cosimulation tests individual
instructions against the CPU, leaving this projection of runs trusted. -/
axiom bignum_mul_p521_models : MulP521.Corresponds bignum_mul_p521_hol

/-- The rewritten block meets the same ABI, arithmetic and leakage contract. -/
theorem bignum_mul_p521_verified : MulP521.Contract rewritten := by
  obtain ⟨trace, h⟩ := MulP521.transfer bignum_mul_p521_hol bignum_mul_p521_models
  refine ⟨trace, ?_⟩
  intro a s pre
  obtain ⟨t, run, post⟩ := h a s pre
  exact ⟨t, (bignum_mul_p521_bisim ..).mp run, post⟩

end rind.x86_64
