module
public import Rind.Aarch64.MixMemory
@[expose] public section

open VG VG.AArch64 Rind.AArch64.MixAdd rind.aarch64.asm
namespace rind.aarch64.mix

def volatileRegs : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

def temps : Curve → List Reg
  | .p256 => volatileRegs.take 15
  | .p384 => volatileRegs ++ [.x19, .x20, .x21, .x22, .x23]

structure Ready (c : Curve) (a : Args) (s : S) extends Bounds c a s where
  sp : s.vg.sp = a.stack
  aligned : s.vg.sp.toNat % 16 = 0
  ptr : ∀ k (hk : k ≠ .tmp), s.vg.gpr (k.base c hk) = a.base k

variable {c : Curve} {a : Args} {s u : S}

theorem Ready.frame (h : Ready c a s) (f : Frame s u [] (temps c)) : Ready c a u := by
  refine ⟨⟨f.rd.trans h.rd, f.wr.trans h.wr, h.sep⟩, f.sp.trans h.sp, f.sp ▸ h.aligned, ?_⟩
  intro k hk
  exact (f.gpr _ (by cases c <;> cases k <;> first | contradiction | simp only [Space.base]; decide)).trans (h.ptr k hk)

def accesses (a : Args) (l : Loc) : List Addr := [address a l, address a l + 8]

def events (a : Args) : Op → List Addr
  | .load _ _ l | .store _ _ l => accesses a l
  | .calc .. => []

structure One (c : Curve) (a : Args) (s : S) (op : Op) (u : S) : Prop where
  run : Rind.AArch64.exec (op.ins c) s = some u
  leak : Rind.AArch64.addrs (op.ins c) s = events a op
  frame : Frame s u [] (temps c)
  mem : Changed c a s.vg.mem u.vg.mem

def atSp (s : S) (p : Addr) : S := { s with vg := { s.vg with sp := p } }

/-- A scalar update changes at most one register and NZCV. Its operands
and result are independent of SP. -/
def Scalar (s : S) (d : Reg) (x y : Option S) : Prop :=
  ∃ u, x = some u ∧ Frame s u [] [d] ∧ u.vg.mem = s.vg.mem ∧ y = some (atSp u 0)

private theorem scalar_write (s : S) (d : Reg) (v : Addr) :
    Scalar s d (some { s with vg := s.vg.write .x d v })
      (some { s with vg := (atSp s 0).vg.write .x d v }) :=
  ⟨_, rfl, ⟨fun r hr => by simp [show r ≠ d by simpa using hr], fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem scalar_add (s : S) (d : Reg) (x y : Addr) (b : Bool) :
    Scalar s d (some { s with vg := s.vg.addWithCarry .x d x y b })
      (some { s with vg := (atSp s 0).vg.addWithCarry .x d x y b }) :=
  ⟨_, rfl, ⟨fun r hr => by simp [show r ≠ d by simpa using hr], fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem scalar_flags (s : S) (d : Reg) (x y : Addr) (b : Bool) :
    Scalar s d (some { s with vg := s.vg.flagsAdd x y b })
      (some { s with vg := (atSp s 0).vg.flagsAdd x y b }) :=
  ⟨_, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

set_option maxHeartbeats 800000 in
theorem calc_step (s : S) (a : Args) (d : Reg) (o : Alu) (hd : d ∈ temps c) :
    ∃ u, One c a s (.calc d o) u ∧ u.vg.mem = s.vg.mem ∧
      Rind.AArch64.exec (o.ins d) (atSp s 0) = some (atSp u 0) := by
  have ccsp (cc : CondCode) : cc.holds (atSp s 0).vg = cc.holds s.vg := by cases cc <;> rfl
  have effect : Scalar s d (Rind.AArch64.exec (o.ins d) s)
      (Rind.AArch64.exec (o.ins d) (atSp s 0)) := by
    cases o <;> simp only [Alu.ins, Rind.AArch64.exec, VG.AArch64.exec, Size.bits, Nat.reduceMul,
      Nat.reduceLT, ↓reduceIte, Option.map_some, ccsp]
    case cmpZr => exact ⟨_, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    case adds | addsLsl | addsOne | adcs | adcsZr | subs | sbcs | sbcsZr => apply scalar_add
    case sbcsFlags => apply scalar_flags
    all_goals apply scalar_write
  obtain ⟨u, h, f, m, p⟩ := effect
  exact ⟨u, ⟨h, by cases o <;> rfl, f.mono (by simp) (by simpa using hd), fun x _ _ => congrFun m x⟩, m, p⟩

def loadPair (s : S) (t u : Reg) (v : Pair) : S :=
  { s with vg := (s.vg.write .x t v.1).write .x u v.2 }

def storePair (s : S) (t u : Reg) (b : Addr) : S :=
  { s with vg := setMem s.vg (put s.vg.mem b (s.vg.gpr t, s.vg.gpr u)) }

theorem offsets {l : Loc} (hl : fits c l) :
    8 * (Fin.ofNat 64 (2 * l.index)).val = 16 * l.index ∧
    16 * l.index % 8 = 0 ∧ 16 * l.index ≤ 504 := by
  have := small hl
  simp only [Fin.ofNat]
  omega

theorem load (h : Ready c a s) (t u : Reg) (l : Loc) (hl : fits c l)
    (ht : t ∈ temps c) (hu : u ∈ temps c) (hne : t ≠ u) :
    One c a s (.load t u l) (loadPair s t u (get s.vg.mem (address a l))) := by
  have hr : region c a l.space ∈ s.vg.rd ++ s.vg.wr := by
    rw [h.rd, h.wr]; cases l.space <;> simp
  have hx := load_of s.vg ⟨_, hr, (within hl a).1⟩
  have hy := load_of s.vg ⟨_, hr, (within hl a).2⟩
  obtain ⟨ho, hm, hb⟩ := offsets hl
  refine ⟨?_, ?_, ⟨?_, fun _ _ => rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩
  · by_cases he : l.space = .tmp
    · have e : s.vg.sp + BitVec.ofNat 64 (16 * l.index) = address a l := by
        simp [address, shift, h.sp, he, Args.base]
      simp only [Op.ins, dite_eq_left he, Rind.AArch64.exec, h.aligned, Ne, show ¬ t = u from hne, not_false_eq_true, and_self, ↓reduceIte,
        ho, e, hx, hy, Option.bind_some, Option.map_some, loadPair, get]
    · have e : s.vg.gpr (l.space.base c he) + BitVec.ofNat 64 (16 * l.index) = address a l := by
        rw [h.ptr _ he]; rfl
      simp only [Op.ins, dite_eq_right he, Rind.AArch64.exec, VG.AArch64.exec, Ne, show ¬ t = u from hne, not_false_eq_true, hm, hb, and_self,
        ↓reduceIte, e, hx, hy, Option.bind_some, Option.map_some, loadPair, get, BitVec.setWidth_eq]
  · by_cases he : l.space = .tmp
    · simp only [Op.ins, ↓reduceDIte, Rind.AArch64.addrs, h.sp, ho, events, accesses, address, shift, he, Args.base]
    · simp only [Op.ins, dite_eq_right he, Rind.AArch64.addrs, VG.AArch64.addrs, h.ptr _ he]; rfl
  · intro r hr
    have ht' : r ≠ t := fun e => hr (e.symm ▸ ht)
    have hu' : r ≠ u := fun e => hr (e.symm ▸ hu)
    simp [loadPair, ht', hu']

theorem store (h : Ready c a s) (t u : Reg) (l : Loc) (hl : fits c l) (hw : writable l) :
    One c a s (.store t u l) (storePair s t u (address a l)) := by
  have hr : region c a l.space ∈ s.vg.wr := by rw [h.wr]; rcases hw with e | e <;> simp [e]
  have hx : InRegions s.vg.wr (address a l) 8 := ⟨_, hr, (within hl a).1⟩
  have hy : InRegions s.vg.wr (address a l + 8) 8 := ⟨_, hr, (within hl a).2⟩
  obtain ⟨ho, hm, hb⟩ := offsets hl
  refine ⟨?_, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, changed_put hl hw _ _⟩
  · by_cases he : l.space = .tmp
    · have e : s.vg.sp + BitVec.ofNat 64 (16 * l.index) = address a l := by
        simp [address, shift, h.sp, he, Args.base]
      simp only [Op.ins, dite_eq_left he, Rind.AArch64.exec, h.aligned, ↓reduceIte, ho, e, State.store,
        hx, hy, Option.bind_some, Option.map_some, storePair, setMem, put]
    · have e : s.vg.gpr (l.space.base c he) + BitVec.ofNat 64 (16 * l.index) = address a l := by
        rw [h.ptr _ he]; rfl
      simp only [Op.ins, dite_eq_right he, Rind.AArch64.exec, VG.AArch64.exec, hm, hb, and_self,
        ↓reduceIte, e, State.store, hx, hy, Option.bind_some, Option.map_some, storePair,
        setMem, put, read_x, BitVec.setWidth_eq]
  · by_cases he : l.space = .tmp
    · simp only [Op.ins, ↓reduceDIte, Rind.AArch64.addrs, h.sp, ho, events, accesses, address, shift, he, Args.base]
    · simp only [Op.ins, dite_eq_right he, Rind.AArch64.addrs, VG.AArch64.addrs, h.ptr _ he]; rfl

end rind.aarch64.mix
