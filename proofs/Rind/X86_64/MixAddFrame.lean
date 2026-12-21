module
public import Rind.X86_64.MixAddLayout
public import Rind.Asm
public import RindIsa.X86_64.MixAdd
@[expose] public section

/-!
# Checking the mixed-addition field macros

Each field operation starts with its operands in memory, arbitrary flags,
and a set of address registers. Track which of those registers still hold
the entry value, and which flags can be read. Check every store against
the destination field element, including temporary writes during a square.
-/

namespace rind.x86_64.mixAdd

open VG VG.X86_64 Rind.X86_64.MixAdd

abbrev Ins := Rind.X86_64.Instr
abbrev I := Rind.X86_64.isa

/-- Byte ranges accessed through unmodified base registers. -/
structure Span where
  base : Reg
  off : Nat
  len : Nat

def Span.atState (b : Span) (s : S) : Region :=
  ⟨s.vg.gpr b.base + BitVec.ofNat 64 b.off, b.len⟩

def Span.contains (b : Span) (p : MemOp) : Bool :=
  decide (p.base = b.base ∧ p.index = none ∧ (b.off : Int) ≤ p.disp ∧
    p.disp + 8 ≤ (b.off : Int) + b.len)

structure Layout where
  dst : Span
  src : List Span

structure Permitted (l : Layout) (s : S) : Prop where
  write : ∀ a, (l.dst.atState s).Contains a 8 → InRegions s.vg.wr a 8
  read : ∀ b ∈ l.src, ∀ a, (b.atState s).Contains a 8 → InRegions (s.vg.rd ++ s.vg.wr) a 8

/-- Registers still holding their entry values, and defined flags. -/
structure Facts where
  regs : List Reg
  carry : Bool
  other : Bool

def Facts.kill (a : Facts) (d : Reg) : Facts := { a with regs := a.regs.filter (· != d) }

def Facts.flags (a : Facts) (c z : Bool) : Facts := { a with carry := c, other := z }

def Facts.known (a : Facts) (l : Layout) (p : MemOp) : Bool :=
  a.regs.contains p.base && (l.dst.contains p || l.src.any (·.contains p))

def Facts.source (a : Facts) (l : Layout) : Src → Bool
  | .mem p => a.known l p
  | _ => true

def Facts.alu (a : Facts) : AluOp → Bool
  | .adc | .sbb => a.carry
  | _ => true

def Facts.cond (a : Facts) : Cond → Bool
  | .b | .ae => a.carry
  | .e | .ne => a.other

def advance (l : Layout) (a : Facts) : Ins → Option Facts
  | .vg (.mov d src) => if a.source l src then some (a.kill d) else none
  | .vg (.mov32 d (.imm _)) | .vg (.mov32 d (.reg _)) | .vg (.movImm64 d _) => some (a.kill d)
  | .vg (.store p _) => if a.regs.contains p.base && l.dst.contains p then some a else none
  | .vg (.alu op d src) =>
    if a.source l src && a.alu op then some ((a.kill d).flags true true) else none
  | .vg (.alu32 op d (.reg _)) =>
    if a.alu op then some ((a.kill d).flags true true) else none
  | .vg (.adcx d (.reg _)) => if a.carry then some (a.kill d) else none
  | .vg (.adox d (.reg _)) => if a.other then some (a.kill d) else none
  | .vg (.cmov c d (.reg _)) => if a.cond c then some (a.kill d) else none
  | .vg (.shift .shl d 32) => some ((a.kill d).flags true false)
  | .notReg d | .lea d _ => if d ≠ .rsp then some (a.kill d) else none
  | .neg d => some ((a.kill d).flags true true)
  | .dec d => some ((a.kill d).flags a.carry true)
  | .vg (.mulx h d (.reg _)) => some ((a.kill d).kill h)
  | .vg (.mulx h d (.mem p)) => if a.known l p then some ((a.kill d).kill h) else none
  | .vg (.mul _) => some (((a.kill .rax).kill .rdx).flags true false)
  | .mulMem p => if a.known l p then some (((a.kill .rax).kill .rdx).flags true false) else none
  | _ => none

/-- The parts of the machine untouched by field arithmetic. -/
def fixed (s : S) :=
  (s.vg.xmm, s.vg.ymmHi, s.vg.zmmHi, s.vg.ymmH, s.vg.zmmHiH, s.vg.mxcsr, s.vg.unknowns,
   s.vg.syms, s.lo, s.k)

structure Inv (l : Layout) (s : S) (a : Facts) (u : S) : Prop where
  regs : ∀ r ∈ a.regs, u.vg.gpr r = s.vg.gpr r
  mem : ∀ x, ¬ (l.dst.atState s).Contains x 1 → u.vg.mem x = s.vg.mem x
  rest : fixed u = fixed s
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  cf : a.carry → u.vg.cf.isSome
  zf : a.other → u.vg.zf.isSome
  of : a.other → u.vg.of.isSome

namespace Inv

variable {l : Layout} {s u : S} {a : Facts}

theorem inside (h : Inv l s a u) {p : MemOp} {b : Span}
    (hr : a.regs.contains p.base) (hp : b.contains p) :
    (b.atState s).Contains (u.vg.ea p) 8 := by
  obtain ⟨hb, hi, hlo, hhi⟩ := of_decide_eq_true hp
  simp only [Span.atState, Region.Contains, State.ea, hi, h.regs _ (by simpa using hr)]
  rw [hb, rind.asm.add_sub_add]
  rw [show BitVec.ofInt 64 p.disp = BitVec.ofNat 64 p.disp.toNat by
        conv => lhs; rw [← Int.toNat_of_nonneg (show 0 ≤ p.disp by omega)]
        rfl]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := Nat.mod_le (p.disp.toNat - b.off) (2 ^ 64)
  omega

theorem load (h : Inv l s a u) (hl : Permitted l s) {p : MemOp} (hp : a.known l p) :
    u.vg.load64 (u.vg.ea p) = some (u.vg.mem.readW (u.vg.ea p) 64) := by
  unfold State.load64
  rw [ite_eq_left]
  rw [h.rd, h.wr]
  obtain ⟨hr, hm⟩ := Bool.and_eq_true _ _ |>.mp hp
  rcases (Bool.or_eq_true _ _).mp hm with hd | hs
  · obtain ⟨r, hw, he⟩ := hl.write _ (h.inside hr hd)
    exact ⟨r, List.mem_append_right _ hw, he⟩
  · obtain ⟨b, hb, hd⟩ := List.any_eq_true.mp hs
    exact hl.read b hb _ (h.inside hr hd)

theorem source (h : Inv l s a u) (hl : Permitted l s) {src : Src} (hp : a.source l src) :
    ∃ b, readSrc u.vg src = some b := by
  cases src with
  | mem p => exact ⟨_, h.load hl hp⟩
  | _ => exact ⟨_, rfl⟩

theorem kill (h : Inv l s a u) (d : Reg) (v : Addr) :
    Inv l s (a.kill d) { u with vg := u.vg.setReg d v } := by
  refine ⟨fun r hr => ?_, h.mem, h.rest, h.rd, h.wr, h.cf, h.zf, h.of⟩
  simp only [Facts.kill, List.mem_filter, bne_iff_ne] at hr
  simp [State.setReg, hr.2, h.regs r hr.1]

theorem flags (h : Inv l s a u) {c z : Bool} {cf ofl zf sf : Option Bool}
    (hc : c → cf.isSome) (hz : z → zf.isSome) (ho : z → ofl.isSome) :
    Inv l s (a.flags c z) { u with vg := u.vg.setFlags cf ofl zf sf } :=
  ⟨h.regs, h.mem, h.rest, h.rd, h.wr, hc, hz, ho⟩

theorem arith (h : Inv l s a u) (d : Reg) (v : Addr) {cf ofl zf sf : Bool} :
    Inv l s ((a.kill d).flags true true) { u with vg :=
      (u.vg.setFlags (some cf) (some ofl) (some zf) (some sf)).setReg d v } :=
  (h.kill d v).flags (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end Inv

private theorem yes {α : Type} {p : Prop} [Decidable p] {x y : α}
    (h : (if p then some x else none) = some y) : p ∧ x = y := by
  split at h <;> simp_all

private theorem mul_frame {l : Layout} {s u : S} {a : Facts} (h : Inv l s a u)
    (g : VG.X86_64.State) (hg : ∀ r, r ≠ .rdx → g.gpr r = u.vg.gpr r)
    (hm : g.mem = u.vg.mem) (hr : g.rd = u.vg.rd) (hw : g.wr = u.vg.wr)
    (hf : fixed {u with vg := g} = fixed u) (r : Reg) :
    Inv l s (((a.kill .rax).kill .rdx).flags true false) {u with vg := execMul r g} := by
  refine ⟨fun j hj => ?_, hm ▸ h.mem, hf.trans h.rest, hr.trans h.rd, hw.trans h.wr,
    fun _ => rfl, by simp [Facts.flags], by simp [Facts.flags]⟩
  simp only [Facts.flags, Facts.kill, List.mem_filter, bne_iff_ne] at hj
  simp [execMul, State.setReg, State.setFlags, hj.2, hj.1.2, hg _ hj.2, h.regs j hj.1.1]

set_option maxHeartbeats 1600000 in
theorem advance_sound {l : Layout} {s u : S} {a b : Facts} {i : Ins}
    (hl : Permitted l s) (h : Inv l s a u) (hc : advance l a i = some b) :
    ∃ v, Rind.X86_64.exec i u = some v ∧ Inv l s b v := by
  unfold advance at hc
  split at hc
  · rename_i d src
    obtain ⟨hp, rfl⟩ := yes hc
    obtain ⟨v, hv⟩ := h.source hl hp
    simp only [Rind.X86_64.exec, VG.X86_64.exec, hv, Option.map_some]
    exact ⟨_, rfl, h.kill d v⟩
  · rename_i d v
    cases hc
    exact ⟨_, rfl, h.kill d _⟩
  · rename_i d r
    cases hc; exact ⟨_, rfl, h.kill d _⟩
  · rename_i d v
    cases hc; exact ⟨_, rfl, h.kill d _⟩
  · rename_i p r
    obtain ⟨hp, rfl⟩ := yes hc
    obtain ⟨hr, hd⟩ := (Bool.and_eq_true _ _).mp hp
    have hin := h.inside hr hd
    have hw : InRegions u.vg.wr (u.vg.ea p) 8 := h.wr.symm ▸ hl.write _ hin
    simp only [Rind.X86_64.exec, VG.X86_64.exec, State.store64, hw, ↓reduceIte, Option.map_some]
    refine ⟨_, rfl, h.regs, fun x hx => ?_, h.rest, h.rd, h.wr, h.cf, h.zf, h.of⟩
    have ho : ¬ (x - u.vg.ea p).toNat < 8 := by
      intro hh
      apply hx
      have H := rind.asm.contains_byte hin hh
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (u.vg.ea p),
        BitVec.sub_add_cancel] using H
    simp only [Mem.writeW, Mem.write, Nat.reduceDiv, ho, ↓reduceIte, h.mem x hx]
  · rename_i op d src
    obtain ⟨hp, rfl⟩ := yes hc
    obtain ⟨hs, ho⟩ := (Bool.and_eq_true _ _).mp hp
    obtain ⟨v, hv⟩ := h.source hl hs
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu, hv, Option.bind_some]
    cases op
    case adc | sbb =>
      obtain ⟨_, hh⟩ := Option.isSome_iff_exists.mp (h.cf ho)
      rw [hh]; exact ⟨_, rfl, h.arith d _⟩
    case cmp | test =>
      refine ⟨_, rfl, fun r hr => h.regs r (List.mem_filter.mp hr).1, h.mem, h.rest,
        h.rd, h.wr, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    all_goals exact ⟨_, rfl, h.arith d _⟩
  · rename_i op d r
    obtain ⟨ho, rfl⟩ := yes hc
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu32, readSrc32, Option.bind_some]
    cases op
    case adc | sbb =>
      obtain ⟨_, hh⟩ := Option.isSome_iff_exists.mp (h.cf ho)
      rw [hh]; exact ⟨_, rfl, h.arith d _⟩
    case cmp | test =>
      refine ⟨_, rfl, fun r hr => h.regs r (List.mem_filter.mp hr).1, h.mem, h.rest,
        h.rd, h.wr, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    all_goals exact ⟨_, rfl, h.arith d _⟩
  · rename_i d r
    obtain ⟨hflag, rfl⟩ := yes hc
    obtain ⟨_, hh⟩ := Option.isSome_iff_exists.mp (h.cf hflag)
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execAdcx, readSrc, Option.bind_some, hh, Option.map_some]
    exact ⟨_, rfl, (h.kill d _).regs, h.mem, h.rest, h.rd, h.wr, fun _ => rfl, h.zf, h.of⟩
  · rename_i d r
    obtain ⟨ho, rfl⟩ := yes hc
    obtain ⟨_, hh⟩ := Option.isSome_iff_exists.mp (h.of ho)
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execAdox, readSrc, Option.bind_some, hh, Option.map_some]
    exact ⟨_, rfl, (h.kill d _).regs, h.mem, h.rest, h.rd, h.wr, h.cf, h.zf, fun _ => rfl⟩
  · rename_i c d r
    obtain ⟨hflag, rfl⟩ := yes hc
    have he : (VG.X86_64.eval c u.vg).isSome := by
      cases c <;> simp only [VG.X86_64.eval, Option.isSome_map] <;> first | exact h.cf hflag | exact h.zf hflag
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execCmov, readSrc, Option.bind_some, hv, Option.map_some]
    cases v
    · exact ⟨_, rfl, fun j hj => h.regs j (List.mem_filter.mp hj).1, h.mem, h.rest, h.rd, h.wr, h.cf, h.zf, h.of⟩
    · exact ⟨_, rfl, h.kill d _⟩
  · rename_i d
    cases hc
    exact ⟨_, rfl, (h.kill d _).flags (fun _ => rfl) (by simp) (by simp)⟩
  · rename_i d
    obtain ⟨hd, rfl⟩ := yes hc
    simp [Rind.X86_64.exec, hd]
    exact h.kill d _
  · rename_i d p
    obtain ⟨hd, rfl⟩ := yes hc
    simp only [Rind.X86_64.exec, hd, ↓reduceIte]
    exact ⟨_, rfl, h.kill d _⟩
  · rename_i d
    cases hc; exact ⟨_, rfl, h.arith d _⟩
  · rename_i d
    cases hc; exact ⟨_, rfl, (h.kill d _).flags h.cf (fun _ => rfl) (fun _ => rfl)⟩
  · rename_i hi d r
    cases hc; exact ⟨_, rfl, (h.kill d _).kill hi _⟩
  · rename_i hi d p
    obtain ⟨hp, rfl⟩ := yes hc
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execMulx, readSrc, h.load hl hp, Option.map_some]
    exact ⟨_, rfl, (h.kill d _).kill hi _⟩
  · rename_i r
    cases hc; exact ⟨_, rfl, mul_frame h u.vg (fun _ _ => rfl) rfl rfl rfl rfl r⟩
  · rename_i p
    obtain ⟨hp, rfl⟩ := yes hc
    simp only [Rind.X86_64.exec, h.load hl hp, Option.map_some]
    exact ⟨_, rfl, mul_frame h (u.vg.setReg .rdx _) (fun r hr => by simp [State.setReg, hr])
      rfl rfl rfl rfl .rdx⟩
  · contradiction

def initial : Facts := ⟨[.rsp, .rdi, .rsi, .rbp, .rcx], false, false⟩

def checkFrame (l : Layout) (is : List Ins) (keep : List Reg) : Bool :=
  match is.foldlM (advance l) initial with
  | some b => keep.all (b.regs.contains ·)
  | none => false

private theorem run {l : Layout} {s : S} (hl : Permitted l s) {is : List Ins} {a b : Facts}
    {u : S} (h : Inv l s a u) (hc : is.foldlM (advance l) a = some b) :
    ∃ v t, execBlock I is u = some (v, t) ∧ Inv l s b v := by
  induction is generalizing u a with
  | nil =>
    simp only [List.foldlM, pure, Option.some.injEq] at hc
    exact ⟨u, [], rfl, hc ▸ h⟩
  | cons i is ih =>
    simp only [List.foldlM, bind, Option.bind_eq_some_iff] at hc
    obtain ⟨_, hstep, hc⟩ := hc
    obtain ⟨v, he, hv⟩ := advance_sound hl h hstep
    obtain ⟨w, t, hw, hf⟩ := ih hv hc
    refine ⟨w, (I.addrs i u).map Leak.addr ++ t, ?_, hf⟩
    rw [execBlock, show I.exec i u = some v from he]
    simp only [hw, Option.map_some]

theorem checkFrame_sound {l : Layout} {s : S} {is : List Ins} {keep : List Reg}
    (hc : checkFrame l is keep) (hl : Permitted l s) :
    ∃ v t, execBlock I is s = some (v, t) ∧
      (∀ r ∈ keep, v.vg.gpr r = s.vg.gpr r) ∧
      (∀ x, ¬ (l.dst.atState s).Contains x 1 → v.vg.mem x = s.vg.mem x) ∧
      fixed v = fixed s ∧ v.vg.rd = s.vg.rd ∧ v.vg.wr = s.vg.wr := by
  unfold checkFrame at hc
  split at hc
  · rename_i b hb
    have h : Inv l s initial s :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, by simp [initial], by simp [initial], by simp [initial]⟩
    obtain ⟨v, t, he, hv⟩ := run hl h hb
    exact ⟨v, t, he, fun r hr => hv.regs r (by simpa using List.all_eq_true.mp hc r hr),
      hv.mem, hv.rest, hv.rd, hv.wr⟩
  · contradiction

def layout (wide : Bool) (op : Operation) : Layout :=
  let n := if wide then 48 else 32
  ⟨⟨.rsp, op.slot * n, n⟩, op.inputs.map fun p => ⟨p.base, p.disp.toNat, n⟩⟩

def pointers (wide : Bool) : List Reg :=
  if wide then [.rsp, .rdi] else [.rsp, .rdi, .rsi, .rbp]

def checked (f : Field) (wide : Bool) : Bool :=
  (schedule f wide).all fun op => checkFrame (layout wide op) op.code (pointers wide)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem p256_frames : checked p256 false := by decide +kernel
theorem p256_alt_frames : checked p256Alt false := by decide +kernel
theorem p384_frames : checked p384 true := by decide +kernel
theorem p384_alt_frames : checked p384Alt true := by decide +kernel

end rind.x86_64.mixAdd
