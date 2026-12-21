module
public import Rind.Aarch64.VpaesMangle
@[expose] public section

/-! Memory and register invariants for key expansion. The input and
output schedules have different lengths for each variant, but every
store is to a distinct block in the same 240-byte array. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure Setup where
  dec : Bool
  alg : Algorithm
  kw : List (BitVec 32)
  base : Addr
  start : S

namespace Setup

def addr (k : Setup) (i : Nat) := rowAddr k.base (slot k.dec k.alg i)
def shift (k : Setup) (i : Nat) := rowAddr (k.start.vg.syms consts) (shiftRow k.dec k.alg i)
def key (k : Setup) (i : Nat) := roundKey k.alg k.kw i
def value (k : Setup) (i : Nat) := storedKey k.dec k.alg k.kw i

/-- The schedule through key i inclusive. -/
def through (k : Setup) : Nat → Mem
  | 0 => k.start.vg.mem.write (k.addr 0) 16 (k.value 0)
  | i+1 => (k.through i).write (k.addr (i+1)) 16 (k.value (i+1))

variable {k : Setup} {i j : Nat}

theorem slot_bound (hi : i ≤ nr k.alg) : slot k.dec k.alg i ≤ 14 := by
  have := nr_bounds k.alg
  unfold slot
  split <;> omega

theorem within (hi : i ≤ nr k.alg) (x : Addr) (hx : (x - k.addr i).toNat < 16) :
    (x - k.base).toNat < 240 := by
  have := slot_bound hi
  unfold addr rowAddr at hx
  bv_omega

theorem apart (hi : i < j) (hj : j ≤ nr k.alg) : Mem.Sep (k.addr i) 16 (k.addr j) 16 := by
  have b := slot_bound (hi.le.trans hj)
  have c := slot_bound hj
  have ne : slot k.dec k.alg i ≠ slot k.dec k.alg j := by unfold slot; split <;> omega
  intro x hx hy
  unfold addr rowAddr at hx hy
  bv_omega

theorem other (hi : i ≤ nr k.alg) (x : Addr) (hx : ¬(x - k.base).toNat < 240) :
    k.through i x = k.start.vg.mem x := by
  induction i with
  | zero => rw [through, Mem.write_apply (fun h => hx (within hi x h))]
  | succ i ih => rw [through, Mem.write_apply (fun h => hx (within hi x h)), ih (by omega)]

theorem read (hi : i ≤ nr k.alg) {a : Addr} {n : Nat} (hn : n < 2^64) (h : Mem.Sep a n k.base 240) :
    (k.through i).read a n = k.start.vg.mem.read a n := by
  apply Mem.read_congr
  intro j hj
  exact other hi _ (h _ (by rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hj))

theorem read_slot (hi : i ≤ j) (hj : j ≤ nr k.alg) :
    (k.through j).read (k.addr i) 16 = k.value i := by
  have same (m : Mem) (a : Addr) (v : Quad32) : (m.write a 16 v).read a 16 = v := by
    apply Mem.read_eq_of_bytes
    intro r hr
    simp only [Mem.write, Mem.sub_ofNat_toNat _ (show r < 2^64 by omega), hr, ↓reduceIte]
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [through, same]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e, through, same]
    rw [through, Mem.read_write_sep (apart (by omega) hj) (by decide), ih (by omega) (by omega)]

/-- The last store has initialized exactly the rows the cipher reads. -/
theorem complete (k : Setup) (i : Nat) (hi : i ≤ nr k.alg) :
    (k.through (nr k.alg)).read (rowAddr k.base i) 16 =
      expanded k.dec k.alg (keyToRoundKeys k.alg k.kw) i := by
  have b : slot k.dec k.alg i ≤ nr k.alg := by unfold slot; split <;> omega
  have eq : slot k.dec k.alg (slot k.dec k.alg i) = i := by unfold slot; split <;> omega
  simpa only [addr, value, storedKey, eq] using read_slot (k := k) b (le_refl _)

end Setup

/-- Conditions on the buffers at the start of expansion, after the
schedule core has saved its frame and loaded the tables. -/
structure Buffers (k : Setup) : Prop where
  constants : Constants k.start
  aligned : (k.start.vg.syms consts).toNat % 128 = 0
  tablesSafe : Mem.Sep (k.start.vg.syms consts) 752 k.base 240
  write : InRegions k.start.vg.wr k.base 240

/-- Registers and address space common to every round. The calls
overwrite x30, which the outer frame restores. -/
structure Stable (k : Setup) (s : S) : Prop where
  gpr : ∀ r ∈ preserved, r ≠ .x30 → s.vg.gpr r = k.start.vg.gpr r
  v : ∀ r ∈ preservedV, r ≠ .v8 → r ≠ .v9 → s.vg.v r = k.start.vg.v r
  sp : s.vg.sp = k.start.vg.sp
  fp : s.x29 = k.start.x29
  rd : s.vg.rd = k.start.vg.rd
  wr : s.vg.wr = k.start.vg.wr
  syms : s.vg.syms = k.start.vg.syms
  dir : I.eval decrypting s = some k.dec

structure Written (k : Setup) (i : Nat) (s : S) : Prop extends Stable k s where
  tables : KeyTables s
  mem : s.vg.mem = k.through i
  dest : s.vg.gpr .x2 = k.addr i
  row : s.vg.gpr .x8 = k.shift (i+1)

variable {k : Setup} {s u : S} {i : Nat}

theorem Written.getRow (h : Written k i s) (b : Buffers k) (hi : i ≤ nr k.alg) :
    InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x8) 16 ∧
      s.vg.mem.read (s.vg.gpr .x8) 16 = rows[shiftRow k.dec k.alg (i+1)]! := by
  have hj := (shift_bounds k.dec k.alg (i+1)).2
  rw [h.rd, h.wr, h.row, h.mem]
  refine ⟨InRegions.sub b.constants.readable (16 * shiftRow k.dec k.alg (i+1)) 16 (by omega), ?_⟩
  exact (Setup.read hi (by decide) (sep_sub b.tablesSafe _ 16 (by omega))).trans (b.constants.row _ (by omega))

theorem Stable.writable (h : Stable k s) (b : Buffers k) (hi : i ≤ nr k.alg) :
    InRegions s.vg.wr (k.addr i) 16 := by
  rw [h.wr]
  have := Setup.slot_bound hi
  exact InRegions.sub b.write (16 * slot k.dec k.alg i) 16 (by omega)

/-- v8 changes with every round constant. The rest of the table
registers, including the column rotation in v9, remain fixed. -/
theorem KeyTables.keep (h : KeyTables s) (v : ∀ r : VReg, 9 ≤ r.index → u.vg.v r = s.vg.v r) :
    KeyTables u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> rw [v _ (by decide)]
    exacts [h.offset, h.mask, h.inv, h.scale, h.sb1t, h.sb1u]
  all_goals rw [v _ (by decide)]
  exacts [h.mc, h.ipt0, h.ipt1, h.dksd0, h.dksd1, h.dksb0, h.dksb1,
    h.dkse0, h.dkse1, h.dks90, h.dks91]

theorem Stable.call (h : Stable k s) : Stable k (jump s) := by
  refine ⟨?_, h.v, h.sp, h.fp, h.rd, h.wr, h.syms, h.dir⟩
  intro r hr ne
  have a : r ≠ .x16 := by intro e; subst r; contradiction
  have b : r ≠ .x17 := by intro e; subst r; contradiction
  simp [jump, VG.AArch64.call, a, b, ne, h.gpr r hr ne]

theorem Written.call (h : Written k i s) : Written k i (jump s) :=
  ⟨h.toStable.call, h.tables.keep (fun _ _ => rfl), h.mem, h.dest, h.row⟩

theorem Stable.step {vs gs} (h : Stable k s) (f : Frame s u vs gs)
    (hv : ∀ v ∈ vs, v.index ≤ 9 ∨ 16 ≤ v.index) (hg : ∀ r ∈ gs, r ∈ [Reg.x0,.x2,.x8,.x10,.x11]) : Stable k u := by
  refine ⟨?_, ?_, f.sp.trans h.sp, f.x29.trans h.fp, f.rd.trans h.rd, f.wr.trans h.wr,
    f.syms.trans h.syms, ?_⟩
  · intro r hr ne
    exact (f.gpr _ (fun m => by have := hg _ m; cases r <;> contradiction)).trans (h.gpr _ hr ne)
  · intro v hr a b
    exact (f.v _ (fun m => by rcases hv _ m with h | h <;> cases v <;> contradiction)).trans (h.v _ hr a b)
  · have e := f.gpr .x3 (fun m => by have := hg _ m; contradiction)
    have dir := h.dir
    simpa only [I, Rind.AArch64.isa, decrypting, VG.AArch64.eval, VG.AArch64.State.read, e] using dir

theorem Written.step {vs gs} (h : Written k i s) (mem : u.vg.mem = s.vg.mem) (f : Frame s u vs gs)
    (hv : ∀ v ∈ vs, v.index ≤ 8) (hg : ∀ r ∈ gs, r = Reg.x0) : Written k i u := by
  refine ⟨h.toStable.step f (fun v m => .inl (by have := hv _ m; omega)) (fun r hr => by rw [hg _ hr]; simp),
    h.tables.keep (fun v ge => f.v _ (fun m => by have := hv _ m; omega)), mem.trans h.mem,
    (f.gpr _ (fun m => by have := hg _ m; contradiction)).trans h.dest,
    (f.gpr _ (fun m => by have := hg _ m; contradiction)).trans h.row⟩

/-- Mangle and store the next key. Its input remains live in v0.
AES-192 and AES-256 also keep the partial keys in v6 and v7. -/
theorem Written.store (h : Written k i s) (b : Buffers k) (hi : i+1 < nr k.alg)
    (v0 : s.vg.v .v0 = encode (k.key (i+1))) :
    ∃ t u, Exec I mangleCall s t u ∧ Written k (i+1) u ∧ u.vg.gpr .x0 = s.vg.gpr .x0 ∧
      ∀ r ∉ [VReg.v1,.v2,.v3,.v4], u.vg.v r = s.vg.v r := by
  have a := h.call
  obtain ⟨hr, hm⟩ := a.getRow b (by omega)
  have addr : nextSlot k.dec ((jump s).vg.gpr .x2) = k.addr (i+1) := by
    rw [a.dest]; exact nextSlot_eq _ _ _ _ (by omega)
  have w := a.toStable.writable b hi.le
  rw [← addr] at w
  obtain ⟨_, u, e, dest, row, mem, f⟩ := mangle_run _ _ _ a.tables a.dir hr hm w
  refine ⟨_, u, called _ e (f.gpr .x30 (by decide)),
    ⟨a.toStable.step f (by decide) (by decide), a.tables.keep ?_, ?_, dest.trans addr, ?_⟩,
    f.gpr .x0 (by decide), f.v⟩
  · intro r ge
    exact f.v _ (by cases r <;> first | decide | contradiction)
  · have input : (jump s).vg.v .v0 = encode (k.key (i+1)) := v0
    rw [mem, a.mem, addr, input, Setup.key, mangle_correct _ _ _ _ (by omega) hi]
    rfl
  · rw [row, a.row]
    exact shift_next _ b.aligned _ _ _ hi

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.Written.store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.Written.store

/-- info: 'rind.aarch64.vpaes.Setup.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.Setup.complete
