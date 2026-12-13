module
public import RindIsa.Peephole.Check
public import RindIsa.X86_64.MulP521
import RindIsa.X86_64.Frame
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
open Rind.X86_64 (State isa Patch)
open Rind.X86_64.Patch (read_region)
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

set_option maxRecDepth 4096 in
/-- The original subroutine, including ENDBR64 and the final RET. -/
opaque image : { bytes : List Nat //
    Rind.X86_64.function original Rind.X86_64.plainRet = some (bytes, []) ∧
    bytes.length ≤ 2^64 } :=
  ⟨((Rind.X86_64.function original Rind.X86_64.plainRet).get (by decide +kernel)).1,
    rfl, by decide +kernel⟩

def code (a : Args) : Region := ⟨a.pc, image.val.length⟩

def overlay (a : Args) (m : VG.Mem) : VG.Mem := fun b =>
  match image.val[(b - a.pc).toNat]? with
  | some x => BitVec.ofNat 8 x
  | none => m b

/-- The two inputs may alias. The frame may overlap neither input. -/
structure Call (a : Args) (reg : Reg → Addr) : Prop where
  output : Region.Disjoint ⟨a.z, 72⟩ ⟨a.sp - 112, 120⟩
  left : (frame a).Disjoint ⟨a.x, 72⟩
  right : (frame a).Disjoint ⟨a.y, 72⟩
  rsp : reg .rsp = a.sp
  args : reg .rdi = a.z ∧ reg .rsi = a.x ∧ reg .rdx = a.y

/-- Only HOL Light fetches instructions from memory. -/
structure Entry (a : Args) (h : HolState) : Prop extends Call a h.reg where
  loaded : ∃ bytes, Rind.X86_64.function original Rind.X86_64.plainRet = some (bytes, []) ∧
    (∀ i b, bytes[i]? = some b → h.mem (a.pc + BitVec.ofNat 64 i) = BitVec.ofNat 8 b) ∧
    Region.Disjoint ⟨a.z, 72⟩ ⟨a.pc, bytes.length⟩ ∧
    (frame a).Disjoint ⟨a.pc, bytes.length⟩
  rip : h.rip = a.pc
  ret : h.mem.readW a.sp 64 = a.ret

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

/-- RindIsa starts with an empty stack claim that can grow down by 112
bytes. Reserve room for the HOL image away from data and the return slot.
The caller need not supply any particular bytes there. -/
structure Pre (a : Args) (s : State) : Prop extends Call a s.vg.gpr where
  codeX : Region.Disjoint ⟨a.x, 72⟩ (code a)
  codeY : Region.Disjoint ⟨a.y, 72⟩ (code a)
  codeZ : Region.Disjoint ⟨a.z, 72⟩ (code a)
  codeFrame : (frame a).Disjoint (code a)
  codeRet : Region.Disjoint ⟨a.sp, 8⟩ (code a)
  ret : s.vg.mem.readW a.sp 64 = a.ret
  stack : s.lo.toNat + 112 ≤ a.sp.toNat
  rd : s.vg.rd = [⟨a.x, 72⟩, ⟨a.y, 72⟩]
  wr : s.vg.wr = [⟨a.sp, 0⟩, ⟨a.z, 72⟩]

/-- Project a safe HOL run through RET to the inline block starting with
the same memory. The released frame is unknown in RindIsa. -/
def Corresponds (hol : HolMachine) : Prop :=
  ∀ a s l u, Pre a s → Entry a ⟨a.pc, s.vg.gpr, s.vg.mem⟩ →
    hol.runs ⟨a.pc, s.vg.gpr, s.vg.mem⟩ l u → u.rip = a.ret →
    ∃ t, Exec isa original s (l.map Leak.addr) t ∧
      t.vg.gpr .rsp + 8 = u.reg .rsp ∧ (∀ r, r ≠ .rsp → t.vg.gpr r = u.reg r) ∧
      (∀ b, ¬ (frame a).Contains b 1 → t.vg.mem b = u.mem b)

def Contract (p : Prog isa) : Prop :=
  ∃ trace : Args → List Leak, ∀ a s, Pre a s → ∃ t, Exec isa p s (trace a) t ∧
    t.vg.gpr .rsp = a.sp ∧ (∀ r, saved r → t.vg.gpr r = s.vg.gpr r) ∧
    unchanged a s.vg.mem t.vg.mem ∧ result a s.vg.mem t.vg.mem

private theorem outside (a : Args) (m : VG.Mem) (b : Addr)
    (h : ¬ (code a).Contains b 1) : overlay a m b = m b := by
  simp only [Region.Contains, code] at h
  rw [overlay, List.getElem?_eq_none (by omega)]

private theorem read_overlay (a : Args) (m : VG.Mem) (b : Addr) (n : Nat)
    (h : Region.Disjoint ⟨b, n⟩ (code a)) : (overlay a m).read b n = m.read b n :=
  read_region _ _ _ _ fun p hp => outside a m p (h p hp)

private theorem entry (a : Args) (s : State) (pre : Pre a s) :
    Entry a ⟨a.pc, s.vg.gpr, overlay a s.vg.mem⟩ := by
  refine ⟨pre.toCall, ⟨image.val, image.property.1, ?_, pre.codeZ, pre.codeFrame⟩, rfl, ?_⟩
  · intro i b hb
    have hi := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hb).choose image.property.2
    simp only [overlay, BitVec.add_comm a.pc, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi, hb]
  · change (overlay a s.vg.mem).readW a.sp 64 = a.ret
    unfold VG.Mem.readW
    rw [read_overlay a _ a.sp 8 pre.codeRet]
    exact pre.ret

/-- Execute with just the stack space guaranteed by the caller. The code
image need only be disjoint from those 112 bytes, even if more is available. -/
private def staged (a : Args) (s : State) : State :=
  { s with vg := { s.vg with mem := overlay a s.vg.mem }, lo := a.sp - 112 }

private def restore (a : Args) (m : VG.Mem) : Patch :=
  fun b => if (code a).Contains b 1 then some (m b) else none

private theorem frame_base {a : Args} {s : State} (pre : Pre a s) :
    (a.sp - 112).toNat = a.sp.toNat - 112 := by
  have stack := pre.stack
  exact BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ _; omega)

private theorem restore_outside (a : Args) (s : State) (pre : Pre a s) :
    Patch.Outside (restore a s.vg.mem) (staged a s) := by
  intro b hb
  unfold restore
  apply ite_eq_right
  simp only [staged, Patch.StackRoom, VG.InRegions, pre.rd, pre.wr, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨r, rfl | rfl | rfl | rfl, hr⟩ | room
  · exact pre.codeX b hr
  · exact pre.codeY b hr
  · simp [Region.Contains] at hr
  · exact pre.codeZ b hr
  · apply pre.codeFrame b
    rw [frame, Region.Contains]
    simp only [BitVec.toNat_sub_of_le (BitVec.le_def.mpr room.1)]
    have lo := frame_base pre
    omega

private theorem restore_start (a : Args) (s : State) :
    Patch.apply (restore a s.vg.mem) (staged a s) = { s with lo := a.sp - 112 } := by
  have e : Patch.applyMem (restore a s.vg.mem) (overlay a s.vg.mem) = s.vg.mem := by
    funext b
    simp only [Patch.applyMem, restore]
    split
    · rfl
    · exact outside _ _ _ ‹_›
  simp only [Patch.apply, staged, e]

theorem transfer (hol : HolMachine) (models : Corresponds hol) : Contract original := by
  obtain ⟨events, he⟩ := hol.correct
  refine ⟨fun a => (events a).map Leak.addr, ?_⟩
  intro a s pre
  have loaded := entry a s pre
  obtain ⟨u, hr, rip, rsp, regs, mem, res⟩ := he a _ loaded
  have stack := pre.stack
  have lo := frame_base pre
  have ready : Pre a (staged a s) :=
    ⟨pre.toCall, pre.codeX, pre.codeY, pre.codeZ, pre.codeFrame, pre.codeRet,
      loaded.ret, by change (a.sp - 112).toNat + 112 ≤ _; omega, pre.rd, pre.wr⟩
  obtain ⟨t, run, sp, gpr, same⟩ := models a _ _ u ready loaded hr rip
  have restored := Patch.frame run (restore_outside a s pre)
  rw [restore_start] at restored
  have real := Patch.lower (lo := s.lo) restored (by change s.lo.toNat ≤ (a.sp - 112).toNat; omega)
  refine ⟨_, real, ?_, ?_, ?_, ?_⟩
  · change t.vg.gpr .rsp = a.sp
    simpa only [BitVec.add_sub_cancel] using congrArg (fun x : Addr => x - 8) (sp.trans rsp)
  · intro r h
    exact (gpr r (by intro e; subst r; simp [saved] at h)).trans (regs r h)
  · intro b hf hz
    change ((restore a s.vg.mem b).getD (t.vg.mem b)) = s.vg.mem b
    rw [same b hf, restore]
    split
    · rfl
    · rename_i h
      exact (mem b hf hz).trans (outside a _ b h)
  · have hz : (Patch.applyMem (restore a s.vg.mem) t.vg.mem).read a.z 72 = u.mem.read a.z 72 := by
      apply read_region
      intro b hb
      have hf : ¬ (frame a).Contains b 1 := by
        intro inside
        apply pre.output b hb
        simp only [Region.Contains, frame] at inside ⊢
        omega
      rw [Patch.applyMem, restore, ite_eq_right (pre.codeZ b hb), same b hf]
      rfl
    change result a (overlay a s.vg.mem) u.mem at res
    unfold result limbs at res ⊢
    rw [read_overlay a _ _ _ pre.codeX, read_overlay a _ _ _ pre.codeY] at res
    change _ → _ → (Patch.applyMem (restore a s.vg.mem) t.vg.mem |>.read a.z 72).toNat = _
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
