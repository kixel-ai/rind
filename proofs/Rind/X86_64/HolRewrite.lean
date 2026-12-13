module
public import RindIsa.Peephole.Check
import RindIsa.X86_64.Frame
@[expose] public section

/-!
HOL Light and RindIsa have distinct semantics and proof kernels. Keep the
published subroutine theorem separate from the correspondence of executions.
The correspondence carries no arithmetic result and covers only the original
code. The inline block omits RET, so its exit RSP points to the return slot.
-/

namespace rind.x86_64.HolRewrite

open VG (Addr Region Leak Exec Prog)
open VG.X86_64 (Reg)
open Rind.X86_64 (State isa Patch)
open Rind.X86_64.Patch (read_region)
open Rind.X86_64.Peephole (Bisim)

/-- A HOL subroutine projected onto the parts of the SysV ABI the inline
block exposes. Read and write regions order the values in the result predicate. -/
structure Spec (Args : Type) where
  original : Prog isa
  image : { bytes : List Nat //
    Rind.X86_64.function original Rind.X86_64.plainRet = some (bytes, []) ∧
    bytes.length ≤ 2^64 }
  pc : Args → Addr
  sp : Args → Addr
  ret : Args → Addr
  frameBytes : Addr
  readCount : Nat
  writeCount : Nat
  reads : Args → Vector Region readCount
  writes : Args → Vector Region writeCount
  registers : Args → (Reg → Addr) → Prop
  result : Args → Vector Nat readCount → Vector Nat writeCount → Prop
  safe : Bool

variable {Args : Type} (spec : Spec Args)

def frame (a : Args) : Region := ⟨spec.sp a - spec.frameBytes, spec.frameBytes.toNat⟩

/-- The projection read by the HOL Light subroutine contract. -/
structure HolState where
  rip : Addr
  reg : Reg → Addr
  mem : VG.Mem

def code (a : Args) : Region := ⟨spec.pc a, spec.image.val.length⟩

def overlay (a : Args) (m : VG.Mem) : VG.Mem := fun b =>
  match spec.image.val[(b - spec.pc a).toNat]? with
  | some x => BitVec.ofNat 8 x
  | none => m b

/-- Inputs may alias. The frame is disjoint from every read region. -/
structure Call (a : Args) (reg : Reg → Addr) : Prop where
  output : ∀ r ∈ (spec.writes a).toList, Region.Disjoint r
    ⟨spec.sp a - spec.frameBytes, spec.frameBytes.toNat + 8⟩
  input : ∀ r ∈ (spec.reads a).toList, (frame spec a).Disjoint r
  rsp : reg .rsp = spec.sp a
  args : spec.registers a reg

/-- Only HOL Light fetches instructions from memory. -/
structure Entry (a : Args) (h : HolState) : Prop extends Call spec a h.reg where
  loaded : ∃ bytes, Rind.X86_64.function spec.original Rind.X86_64.plainRet = some (bytes, []) ∧
    (∀ i b, bytes[i]? = some b → h.mem (spec.pc a + BitVec.ofNat 64 i) = BitVec.ofNat 8 b) ∧
    (∀ r ∈ (spec.writes a).toList, Region.Disjoint r ⟨spec.pc a, bytes.length⟩) ∧
    (frame spec a).Disjoint ⟨spec.pc a, bytes.length⟩
  rip : h.rip = spec.pc a
  ret : h.mem.readW (spec.sp a) 64 = spec.ret a

def saved (r : Reg) : Prop := r ∈ [Reg.rbx, .rbp, .r12, .r13, .r14, .r15]

def values {n : Nat} (rs : Vector Region n) (m : VG.Mem) : Vector Nat n :=
  rs.map fun r => (m.read r.1 r.2).toNat

private theorem values_congr {n : Nat} {rs : Vector Region n} {m m' : VG.Mem}
    (h : ∀ r ∈ rs.toList, ∀ b, r.Contains b 1 → m b = m' b) :
    values rs m = values rs m' := by
  simp only [← Vector.toList_inj, values, Vector.toList_map]
  apply List.map_congr_left
  intro r hr
  rw [read_region _ _ _ _ (h r hr)]

def unchanged (a : Args) (m m' : VG.Mem) : Prop :=
  ∀ b, ¬ (frame spec a).Contains b 1 → ¬ VG.InRegions (spec.writes a).toList b 1 → m' b = m b

/-- A SAFE import supplies one public trace function. A correctness-only
import supplies no trace restriction. -/
def Allows {Event : Type} (events : Option (Args → List Event)) (a : Args) (l : List Event) :
    Prop := ∀ f, events = some f → l = f a

/-- The HOL run includes RET. When `spec.safe = true`, `runs` denotes only
executions covered by the SAFE theorem, whose accesses satisfy
`memaccess_inbounds`. The address trace omits RET's read and jump.
With `spec.safe = false`, `correct` imports only the CORRECT result. The
existential trace carries no restriction and no access bounds are assumed. -/
structure HolMachine where
  runs : HolState → List Addr → HolState → Prop
  correct : ∃ events : Option (Args → List Addr), events.isSome = spec.safe ∧
    ∀ a h, Entry spec a h → ∃ l u, runs h l u ∧ Allows events a l ∧
      u.rip = spec.ret a ∧ u.reg .rsp = spec.sp a + 8 ∧
      (∀ r, saved r → u.reg r = h.reg r) ∧ unchanged spec a h.mem u.mem ∧
      spec.result a (values (spec.reads a) h.mem) (values (spec.writes a) u.mem)

/-- Start with an empty stack claim and reserve the original image away
from the accessible data, the frame and the return slot. -/
structure Pre (a : Args) (s : State) : Prop extends Call spec a s.vg.gpr where
  codeRd : ∀ r ∈ (spec.reads a).toList, Region.Disjoint r (code spec a)
  codeWr : ∀ r ∈ (spec.writes a).toList, Region.Disjoint r (code spec a)
  codeFrame : (frame spec a).Disjoint (code spec a)
  codeRet : Region.Disjoint ⟨spec.sp a, 8⟩ (code spec a)
  ret : s.vg.mem.readW (spec.sp a) 64 = spec.ret a
  stack : s.lo.toNat + spec.frameBytes.toNat ≤ (spec.sp a).toNat
  rd : s.vg.rd = (spec.reads a).toList
  wr : s.vg.wr = ⟨spec.sp a, 0⟩ :: (spec.writes a).toList

/-- Project a HOL run through RET to the inline block. The released frame
is unknown in RindIsa. Only executions covered by SAFE may be projected
into a region-checked RindIsa execution; CORRECT alone cannot supply that
execution or a leakage claim. -/
def Corresponds (hol : HolMachine spec) : Prop :=
  spec.safe = true → ∀ a s l u, Pre spec a s → Entry spec a ⟨spec.pc a, s.vg.gpr, s.vg.mem⟩ →
    hol.runs ⟨spec.pc a, s.vg.gpr, s.vg.mem⟩ l u → u.rip = spec.ret a →
    ∃ t, Exec isa spec.original s (l.map Leak.addr) t ∧
      t.vg.gpr .rsp + 8 = u.reg .rsp ∧ (∀ r, r ≠ .rsp → t.vg.gpr r = u.reg r) ∧
      (∀ b, ¬ (frame spec a).Contains b 1 → t.vg.mem b = u.mem b)

def Contract (p : Prog isa) : Prop :=
  ∃ events : Option (Args → List Leak), events.isSome = spec.safe ∧
    ∀ a s, Pre spec a s → ∃ l t, Exec isa p s l t ∧ Allows events a l ∧
      t.vg.gpr .rsp = spec.sp a ∧ (∀ r, saved r → t.vg.gpr r = s.vg.gpr r) ∧
      unchanged spec a s.vg.mem t.vg.mem ∧
      spec.result a (values (spec.reads a) s.vg.mem) (values (spec.writes a) t.vg.mem)

private theorem outside (a : Args) (m : VG.Mem) (b : Addr)
    (h : ¬ (code spec a).Contains b 1) : overlay spec a m b = m b := by
  simp only [Region.Contains, code] at h
  rw [overlay, List.getElem?_eq_none (by omega)]

private theorem read_overlay (a : Args) (m : VG.Mem) (b : Addr) (n : Nat)
    (h : Region.Disjoint ⟨b, n⟩ (code spec a)) : (overlay spec a m).read b n = m.read b n :=
  read_region _ _ _ _ fun p hp => outside spec a m p (h p hp)

private theorem entry (a : Args) (s : State) (pre : Pre spec a s) :
    Entry spec a ⟨spec.pc a, s.vg.gpr, overlay spec a s.vg.mem⟩ := by
  refine ⟨pre.toCall, ⟨spec.image.val, spec.image.property.1, ?_, pre.codeWr, pre.codeFrame⟩, rfl, ?_⟩
  · intro i b hb
    have hi := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hb).choose spec.image.property.2
    simp only [overlay, BitVec.add_comm (spec.pc a), BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi, hb]
  · change (overlay spec a s.vg.mem).readW (spec.sp a) 64 = spec.ret a
    unfold VG.Mem.readW
    rw [read_overlay spec a _ (spec.sp a) 8 pre.codeRet]
    exact pre.ret

/-- Execute with just the stack space guaranteed by the caller. The code
image need only be disjoint from that frame, even if more is available. -/
private def staged (a : Args) (s : State) : State :=
  { s with vg := { s.vg with mem := overlay spec a s.vg.mem }, lo := spec.sp a - spec.frameBytes }

private def restore (a : Args) (m : VG.Mem) : Patch :=
  fun b => if (code spec a).Contains b 1 then some (m b) else none

private theorem frame_base {a : Args} {s : State} (pre : Pre spec a s) :
    (spec.sp a - spec.frameBytes).toNat = (spec.sp a).toNat - spec.frameBytes.toNat := by
  have stack := pre.stack
  exact BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)

private theorem restore_outside (a : Args) (s : State) (pre : Pre spec a s) :
    Patch.Outside (restore spec a s.vg.mem) (staged spec a s) := by
  intro b hb
  unfold restore
  apply ite_eq_right
  simp only [staged, Patch.StackRoom, VG.InRegions, pre.rd, pre.wr, List.mem_append,
    List.mem_cons] at hb
  rcases hb with ⟨r, hr | hr | hr, inside⟩ | room
  · exact pre.codeRd r hr b inside
  · subst r; simp [Region.Contains] at inside
  · exact pre.codeWr r hr b inside
  · apply pre.codeFrame b
    rw [frame, Region.Contains]
    simp only [BitVec.toNat_sub_of_le (BitVec.le_def.mpr room.1)]
    have lo := frame_base spec pre
    omega

private theorem restore_start (a : Args) (s : State) :
    Patch.apply (restore spec a s.vg.mem) (staged spec a s) = { s with lo := spec.sp a - spec.frameBytes } := by
  have e : Patch.applyMem (restore spec a s.vg.mem) (overlay spec a s.vg.mem) = s.vg.mem := by
    funext b
    simp only [Patch.applyMem, restore]
    split
    · rfl
    · exact outside spec _ _ _ ‹_›
  simp only [Patch.apply, staged, e]

theorem transfer (hol : HolMachine spec) (safeSpec : spec.safe = true)
    (models : Corresponds spec hol)
    {p : Prog isa} (equiv : Bisim spec.original p) : Contract spec p := by
  obtain ⟨events, safe, he⟩ := hol.correct
  refine ⟨events.map (fun f a => (f a).map Leak.addr), by simpa using safe, ?_⟩
  intro a s pre
  have loaded := entry spec a s pre
  obtain ⟨l, u, hr, trace, rip, rsp, regs, mem, res⟩ := he a _ loaded
  have stack := pre.stack
  have lo := frame_base spec pre
  have ready : Pre spec a (staged spec a s) :=
    ⟨pre.toCall, pre.codeRd, pre.codeWr, pre.codeFrame, pre.codeRet,
      loaded.ret, by change (spec.sp a - spec.frameBytes).toNat + spec.frameBytes.toNat ≤ _; omega,
      pre.rd, pre.wr⟩
  obtain ⟨t, run, sp, gpr, same⟩ := models safeSpec a _ _ u ready loaded hr rip
  have restored := Patch.frame run (restore_outside spec a s pre)
  rw [restore_start] at restored
  have real := Patch.lower (lo := s.lo) restored
    (by change s.lo.toNat ≤ (spec.sp a - spec.frameBytes).toNat; omega)
  refine ⟨_, _, (equiv ..).mp real, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    cases events with
    | none => contradiction
    | some events =>
      simp only [Option.map_some, Option.some.injEq] at hf
      subst f
      rw [trace events rfl]
  · change t.vg.gpr .rsp = spec.sp a
    simpa only [BitVec.add_sub_cancel] using congrArg (fun x : Addr => x - 8) (sp.trans rsp)
  · intro r h
    exact (gpr r (by intro e; subst r; simp [saved] at h)).trans (regs r h)
  · intro b hf hz
    change ((restore spec a s.vg.mem b).getD (t.vg.mem b)) = s.vg.mem b
    rw [same b hf, restore]
    split
    · rfl
    · rename_i h
      exact (mem b hf hz).trans (outside spec a _ b h)
  · have out : values (spec.writes a) (Patch.applyMem (restore spec a s.vg.mem) t.vg.mem) =
        values (spec.writes a) u.mem := by
      apply values_congr
      intro r hr b hb
      have hf : ¬ (frame spec a).Contains b 1 := by
        intro inside
        apply pre.output r hr b hb
        simp only [Region.Contains, frame] at inside ⊢
        omega
      rw [Patch.applyMem, restore, ite_eq_right (pre.codeWr r hr b hb), same b hf]
      rfl
    have inp : values (spec.reads a) (overlay spec a s.vg.mem) = values (spec.reads a) s.vg.mem :=
      values_congr fun r hr b hb => outside spec a _ b (pre.codeRd r hr b hb)
    change spec.result a _ (values _ (Patch.applyMem (restore spec a s.vg.mem) t.vg.mem))
    rw [out, ← inp]
    exact res

end rind.x86_64.HolRewrite
