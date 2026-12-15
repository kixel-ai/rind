module
public import Rind.X86_64.VpaesCore
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# Calling the private vpaes routines

Each call pushes one unknown return address. The callee must preserve
that word even when it writes a key or makes further calls. On return
the word becomes unspecified, so the caller reasons only about memory
outside the released slot.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

/-- The caller's claimed stack and non-stack write permissions. -/
structure Stack where
  sp : Addr
  size : Nat
  wr : List Region

def Stack.slot (p : Stack) : Region := ⟨p.sp - 8, 8⟩
def Stack.down (p : Stack) : Stack := ⟨p.sp - 8, p.size + 8, p.wr⟩
def Stack.writes (p : Stack) : List Region := ⟨p.sp, p.size⟩ :: p.wr

structure Stack.At (p : Stack) (s : State) : Prop where
  sp : s.vg.gpr .rsp = p.sp
  wr : s.vg.wr = p.writes

structure Stack.Ready (p : Stack) (s : State) : Prop extends p.At s where
  room : s.lo.toNat + 8 ≤ p.sp.toNat

def Stack.enter (p : Stack) (s : State) : State :=
  { s with vg := { s.vg.setReg .rsp p.down.sp with
    wr := p.down.writes
    mem := s.vg.mem.writeW p.down.sp (s.vg.unknowns 0)
    unknowns := fun n => s.vg.unknowns (n + 1) } }

def Stack.leave (p : Stack) (t : State) : State :=
  { t with vg := { t.vg.setReg .rsp p.sp with
    wr := p.writes
    mem := lose t.vg.mem p.down.sp 8 t.vg.unknowns
    unknowns := fun n => t.vg.unknowns (n + 2) } }

variable {p : Stack} {s t : State}

theorem Stack.Ready.push (h : p.Ready s) : isa.call s = some (p.enter s) := by
  have h8 : (p.sp - 8).toNat + 8 = p.sp.toNat := by have := h.room; bv_omega
  have hle : s.lo.toNat ≤ (p.sp - 8).toNat ∧ (p.sp - 8).toNat ≤ p.sp.toNat := by
    have := h.room
    omega
  have ok : InRegions p.down.writes (p.sp - 8) 8 :=
    ⟨_, List.mem_cons_self, by simp [Region.Contains, Stack.down]⟩
  change Rind.X86_64.call s = _
  simp only [Rind.X86_64.call, moveSp, claimed, h.wr, Stack.writes, h.sp, ite_true, hle, and_self,
    Option.bind_some, List.tail_cons, show p.sp.toNat - (p.sp - 8).toNat = 8 by omega,
    VG.X86_64.State.store64, VG.X86_64.State.setReg]
  unfold Stack.writes Stack.down at ok
  rw [ite_eq_left ok]
  rfl

theorem Stack.Ready.pop (h : p.Ready s) (ht : p.down.At t)
    (hr : t.vg.mem.readW p.down.sp 64 = (p.enter s).vg.mem.readW p.down.sp 64) :
    isa.ret (p.enter s) t = some (p.leave t) := by
  have h8 : (p.sp - 8).toNat + 8 = p.sp.toNat := by have := h.room; bv_omega
  change Rind.X86_64.ret _ _ = _
  rw [Rind.X86_64.ret, ite_eq_left ⟨ht.sp, by rw [ht.sp]; exact hr⟩]
  simp only [moveSp, claimed, ht.wr, Stack.writes, ht.sp, Stack.down, ite_true, Option.bind_some,
    List.tail_cons, BitVec.sub_add_cancel, show ¬ p.sp.toNat ≤ (p.sp - 8).toNat by omega,
    and_false, ite_false, show (p.sp - 8).toNat < p.sp.toNat by omega,
    show p.sp.toNat - (p.sp - 8).toNat = 8 by omega, Nat.le_add_left, and_self, Nat.add_sub_cancel]
  rfl

theorem invoke {label : String} {body : Prog isa} {P Q : State → Prop} (h : p.Ready s)
    (run : WP isa body (p.enter s) P)
    (post : ∀ t, P t → p.down.At t ∧
      t.vg.mem.readW p.down.sp 64 = (p.enter s).vg.mem.readW p.down.sp 64 ∧ Q (p.leave t)) :
    WP isa (call label body) s Q := by
  obtain ⟨_, t, run, ht⟩ := run
  obtain ⟨ha, hr, hq⟩ := post t ht
  exact ⟨_, _, .call h.push run (h.pop ha hr), hq⟩

theorem Stack.push_frame (p : Stack) (s : State) :
    Frame [p.slot] s.vg.mem (p.enter s).vg.mem :=
  (Frame.refl _ _).writeW List.mem_cons_self _ (Region.contains_self _ 8)

theorem Stack.pop_frame (p : Stack) (s : State) :
    Frame [p.slot] s.vg.mem (p.leave s).vg.mem := by
  intro x hx
  have h : ¬ (x - p.down.sp).toNat < 8 := fun he => hx _ List.mem_cons_self he
  exact ite_eq_right h

/-- A word whose read permission is independent of a call's stack depth. -/
def Read (s : State) (a : Addr) (v : Quad32) : Prop :=
  InRegions s.vg.rd a 16 ∧ s.vg.mem.readW a 128 = v

theorem Read.load {a : Addr} {v : Quad32} (h : Read s a v) : s.vg.load128 a = some v := by
  obtain ⟨⟨r, hr, hc⟩, he⟩ := h
  rw [VG.X86_64.State.load128, ite_eq_left ⟨r, List.mem_append_left _ hr, hc⟩, he]

theorem Read.frame {a : Addr} {v : Quad32} {rs : List Region} (h : Read s a v)
    (hr : t.vg.rd = s.vg.rd) (hf : Frame rs s.vg.mem t.vg.mem)
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 16⟩ r) : Read t a v :=
  ⟨hr ▸ h.1, (hf.readW (Region.contains_self a 16) hd (by decide)).trans h.2⟩

/-- Aligned, read-only VPAES_CONSTS in the caller's memory. -/
def Tables (s : State) : Prop :=
  ∀ i < 52, let a := s.vg.syms constsName + shiftIndex i
            a.toNat % 16 = 0 ∧ Read s a (row i)

theorem Tables.constants (h : Tables s) : Constants s :=
  fun i hi => ⟨(h i hi).1, (h i hi).2.load⟩

def Apart (base : Addr) (r : Region) : Prop :=
  ∀ i < 52, Region.Disjoint ⟨base + shiftIndex i, 16⟩ r

theorem Tables.frame {rs : List Region} (h : Tables s) (hr : t.vg.rd = s.vg.rd)
    (he : t.vg.syms = s.vg.syms) (hf : Frame rs s.vg.mem t.vg.mem)
    (hd : ∀ r ∈ rs, Apart (s.vg.syms constsName) r) : Tables t := by
  intro i hi
  simp only [he]
  exact ⟨(h i hi).1, (h i hi).2.frame hr hf fun r hm => hd r hm i hi⟩

theorem Tables.push (h : Tables s) (hd : Apart (s.vg.syms constsName) p.slot) :
    Constants (p.enter s) :=
  (h.frame (t := p.enter s) rfl rfl (p.push_frame s) (by simpa)).constants

/-- State that a System V caller can rely on across any vpaes routine.
The stack pointer and write permissions are tracked separately by Stack.At. -/
def saved (s : State) : State :=
  { s with vg := { s.vg with
    gpr := fun r => match r with
      | .rbx => s.vg.gpr .rbx
      | .rbp => s.vg.gpr .rbp
      | .r12 => s.vg.gpr .r12
      | .r13 => s.vg.gpr .r13
      | .r14 => s.vg.gpr .r14
      | .r15 => s.vg.gpr .r15
      | _ => 0
    cf := none, zf := none, of := none, sf := none, xmm := fun _ => 0
    wr := [], mem := fun _ => 0, unknowns := fun _ => 0 } }

theorem saved_enter (p : Stack) (s : State) : saved (p.enter s) = saved s := rfl

theorem saved_leave (p : Stack) (s : State) : saved (p.leave s) = saved s := rfl

theorem load_u {d : XReg} {a : MemOp} {v : Quad32} (h : s.vg.load128 (s.vg.ea a) = some v) :
    isa.exec (.vg (.movdquLoad d a)) s = some { s with vg := s.vg.setXmm d v } := by
  simp only [isa, Rind.X86_64.exec, VG.X86_64.exec, h, Option.map_some]

theorem store_u {d : XReg} {a : MemOp} {v : Quad32} {b : Addr}
    (hw : InRegions s.vg.wr b 16) (he : s.vg.ea a = b) (hv : s.vg.xmm d = v) :
    isa.exec (.vg (.movdquStore a d)) s = some { s with vg := { s.vg with mem := s.vg.mem.writeW b v } } := by
  change (s.vg.store128 (s.vg.ea a) (s.vg.xmm d)).map _ = _
  rw [he, hv, VG.X86_64.State.store128, ite_eq_left hw]
  rfl

/-- The constants and both doubling tables survive a single-block call. -/
structure Warm (s : State) : Prop extends Hot s where
  hi : s.vg.xmm .xmm14 = row 8
  lo : s.vg.xmm .xmm15 = row 7

theorem preheat_call (h : p.Ready s) (hc : Constants (p.enter s)) :
    WP isa (call "vpaes_preheat" preheat) s fun t =>
      saved t = saved s ∧ p.At t ∧ Frame [p.slot] s.vg.mem t.vg.mem ∧
      (∀ r, r ≠ .r10 → t.vg.gpr r = s.vg.gpr r) ∧ Warm t ∧
      t.vg.xmm .xmm0 = s.vg.xmm .xmm0 ∧ t.vg.xmm .xmm8 = s.vg.xmm .xmm8 ∧
      t.vg.xmm .xmm6 = s.vg.xmm .xmm6 := by
  refine invoke h (preheat_spec _ hc) ?_
  rintro t rfl
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl⟩, (p.push_frame s).trans (p.pop_frame _), ?_,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, rfl⟩
  intro r hr
  cases r <;> first | rfl | exact h.sp.symm | contradiction

def transform (i : Nat) (v : Quad32) :=
  lookup (row (i+1)) (v >>> 4) ^^^ lookup (row i) v

theorem transform_call (h : p.Ready s) (hc : Constants (p.enter s)) (hm : Hot s)
    (i : Nat) (hi : i+1 < 52) (hp : s.vg.gpr .r11 = s.vg.syms constsName + shiftIndex i) :
    WP isa (call "vpaes_schedule_transform" scheduleTransform) s fun t =>
      saved t = saved s ∧ p.At t ∧ Frame [p.slot] s.vg.mem t.vg.mem ∧
      t.vg.gpr = s.vg.gpr ∧ Hot t ∧ t.vg.xmm .xmm0 = transform i (s.vg.xmm .xmm0) ∧
      t.vg.xmm .xmm3 = s.vg.xmm .xmm3 ∧ t.vg.xmm .xmm7 = s.vg.xmm .xmm7 ∧
      t.vg.xmm .xmm8 = s.vg.xmm .xmm8 := by
  refine invoke h (transform_spec _ (row i) (row (i+1)) hm.mask ?_ ?_) ?_
  · change ReadRow _ (s.vg.gpr .r11) _
    rw [hp]
    exact hc i (by omega)
  · change ReadRow _ (s.vg.gpr .r11 + 16) _
    rw [hp, BitVec.add_assoc, show shiftIndex i + 16 = shiftIndex (i+1) by
      rw [shiftIndex, shiftIndex, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]; rfl]
    exact hc (i+1) hi
  rintro t rfl
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl⟩, (p.push_frame s).trans (p.pop_frame _), ?_,
    ⟨hm.mask, hm.inv, hm.inva, hm.sbhi, hm.sblo⟩, rfl, rfl, rfl, rfl⟩
  funext r
  cases r <;> first | rfl | exact h.sp.symm

end Rind.X86_64.Vpaes
