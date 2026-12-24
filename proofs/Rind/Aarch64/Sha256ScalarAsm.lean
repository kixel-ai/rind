module
public import Rind.Aarch64.Sha256ScalarAbi
@[expose] public section

/-! The scalar SHA-256 block function. The table includes a zero sentinel.
The routine feeds forward after every block, so the caller's digest cannot
overlap unread blocks or the constants. The block count must fit in bytes
for the one-past-end pointer comparison to count the blocks exactly. -/

open VG VG.AArch64 Rind.AArch64.Sha256Scalar rind.aarch64.asm rind.spec
open rind.aarch64.sha256hw (words8 msgOf inputBlocks Pub)

namespace rind.aarch64.sha256Scalar

def output (s : S) := s.vg.gpr .x0

/-- Writable frame and state, readable data and table. The assembly uses
one 128-byte frame and four more 32-bit spill slots below it. -/
structure Pre (s : S) : Prop where
  len : 0 < blocks s
  size : 64 * blocks s < 2^64
  align : s.vg.sp.toNat % 16 = 0
  out : InRegions s.vg.wr (output s) 32
  frame : InRegions s.vg.wr (fp s - 16) 144
  input : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) (64 * blocks s)
  constants : InRegions (s.vg.rd ++ s.vg.wr) (base s) 260
  stateFrame : Mem.Sep (output s) 32 (fp s - 16) 144
  dataFrame : Mem.Sep (s.vg.gpr .x1) (64 * blocks s) (fp s - 16) 144
  tableFrame : Mem.Sep (base s) 260 (fp s - 16) 144
  dataState : Mem.Sep (s.vg.gpr .x1) (64 * blocks s) (output s) 32
  tableState : Mem.Sep (base s) 260 (output s) 32
  k : ∀ j ≤ 64, s.vg.mem.read (ptr (base s) j) 4 = table[j]!

/-- The scalar and hardware routines implement the same block spec. -/
structure Post (s u : S) : Prop where
  hash : words8 u.vg.mem (output s) =
    s2n.hashBlocks (inputBlocks s) (words8 s.vg.mem (output s)) (blocks s)
  mem : ∀ x, ¬(x-output s).toNat < 32 → ¬(x-(fp s-16)).toNat < 144 → u.vg.mem x = s.vg.mem x
  abi : abiPreserved s.vg u.vg
  x29 : u.x29 = s.x29
  dit : u.vg.dit = s.vg.dit

private structure Inv (s : S) (i : Nat) (u : S) : Prop where
  saved : Saved s u.vg.mem
  frame : u.x29 = fp s
  stack : u.vg.sp = fp s - 16
  next : u.vg.gpr .x1 = data s i
  const : u.vg.gpr .x30 = base s
  v : u.vg.v = s.vg.v
  rest : others u.vg = others s.vg
  live : digest u (alloc 0) = words8 u.vg.mem (output s)
  hash : digest u (alloc 0) = s2n.hashBlocks (inputBlocks s) (words8 s.vg.mem (output s)) i
  mem : ∀ x, ¬(x-output s).toNat < 32 → ¬(x-(fp s-16)).toNat < 144 → u.vg.mem x = s.vg.mem x

private theorem above {x f : Addr} (h : (x-f).toNat < 128) : (x-(f-16)).toNat < 144 := by bv_omega

private theorem safe {a f : Addr} {n : Nat} (h : Mem.Sep a n (f-16) 144) : Safe a n f := by
  constructor <;> intro x hx hx' <;> apply h x hx <;> bv_omega

private theorem frame128 {s : S} (p : Pre s) : InRegions s.vg.wr (fp s) 128 := by
  have h := InRegions.sub p.frame 16 128 (by decide)
  rwa [show fp s - 16 + BitVec.ofNat 64 16 = fp s from BitVec.sub_add_cancel _ _] at h

private theorem enter {s u : S} (p : Pre s) (e : Entered s u) : Inv s 0 u := by
  refine ⟨e.saved, e.frame, e.stack, ?_, e.const, e.v, e.rest, ?_, e.hash,
    fun x _ hx => e.mem _ fun h => hx (above h)⟩
  · simpa [data] using e.next
  · rw [e.hash]
    unfold words8
    symm
    apply List.map_congr_left
    intro i hi
    replace hi := List.mem_range.mp hi
    apply Mem.read_congr
    intro j hj
    apply e.mem
    intro hx
    apply p.stateFrame _ _ (above hx)
    rw [add_ofNat, Mem.sub_ofNat_toNat _ (by omega)]; omega

private theorem unchanged {s u : S} {i : Nat} (a : Inv s i u)
    {p : Addr} {n : Nat} (hs : Mem.Sep p n (output s) 32) (hf : Mem.Sep p n (fp s-16) 144)
    (j : Nat) (hj : j < n / 4) :
    u.vg.mem.read (ptr p j) 4 = s.vg.mem.read (ptr p j) 4 := by
  apply Mem.read_congr
  intro k hk
  have h : (ptr p j + BitVec.ofNat 64 k - p).toNat < n := by
    unfold ptr
    rw [add_ofNat, add_sub_left, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  exact a.mem _ (hs _ h) (hf _ h)

private theorem ready {s u : S} {i : Nat} (p : Pre s) (a : Inv s i u) (hi : i < blocks s) :
    BlockPre u (output s) (data s (blocks s)) (data s i) (base s) := by
  have hr : u.vg.rd = s.vg.rd := congrArg (fun t => t.2.1) a.rest
  have hw : u.vg.wr = s.vg.wr := congrArg (fun t => t.2.2.1) a.rest
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a.next, a.const, a.live⟩
  · rw [a.frame]
    refine ⟨a.stack, ?_, ?_, ?_, (safe p.tableFrame).1, ?_⟩
    · have := aligned s p.align
      simp only [BitVec.toNat_sub, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
      omega
    · rw [hw]
      simpa using InRegions.sub p.frame 0 16 (by decide)
    · rw [hr, hw]; exact p.constants
    · intro j hj
      exact (unchanged a p.tableState p.tableFrame j (by omega)).trans (p.k j hj)
  · rw [hw, a.frame]; exact frame128 p
  · rw [hw]; exact p.out
  · rw [hr, hw]; exact InRegions.sub p.input _ _ (by omega)
  · rw [a.frame]; exact safe p.stateFrame
  · rw [a.frame]; exact safe (sep_off p.dataFrame _ _ (by omega))
  · rw [a.frame]; exact safe p.tableFrame
  · rw [a.frame]; exact a.saved.p
  · rw [a.frame]; exact a.saved.last

theorem data_next (s : S) (i : Nat) : data s i + 64 = data s (i+1) := by
  unfold data
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

private theorem advance {s u v : S} {i : Nat} (p : Pre s) (a : Inv s i u) (hi : i < blocks s)
    (b : BlockPost u v (output s) (data s (blocks s)) (data s i) (base s)) :
    Inv s (i+1) v := by
  have hmem := b.mem
  rw [a.frame] at hmem
  refine ⟨?_, b.fp.trans a.frame, b.sp.trans a.stack, b.next.trans (data_next _ _),
    b.const, b.v.trans a.v, b.rest.trans a.rest, b.state.symm, ?_, ?_⟩
  · apply a.saved.keep
    intro j hj
    apply Mem.read_congr
    intro k hk
    have hf : (fp s + j + BitVec.ofNat 64 k - fp s).toNat < 128 := by bv_omega
    apply hmem
    · intro hy
      exact p.stateFrame _ hy (above hf)
    · bv_omega
    · bv_omega
  · have hm : msgOf u.vg.mem (data s i) = inputBlocks s i := by
      rw [inputBlocks, ite_eq_left (show i < (s.vg.gpr .x2).toNat from hi)]
      unfold sha256hw.msgs msgOf
      apply List.map_congr_left
      intro j hj
      replace hj := List.mem_range.mp hj
      rw [← rev_read, ← rev_read]
      exact congrArg rev32 (unchanged a (sep_off p.dataState (64*i) 64 (by omega))
        (sep_off p.dataFrame (64*i) 64 (by omega)) j hj)
    rw [b.hash, hm, a.hash]
    rfl
  · intro x hx hy
    exact (hmem x hx (by omega) (by bv_omega)).trans (a.mem _ hx hy)

private theorem different (s : S) (p : Pre s) (j : Nat) (hj : j < blocks s) :
    data s j ≠ data s (blocks s) := by
  intro h
  have h' := congrArg (fun x : Addr => (x-s.vg.gpr .x1).toNat) h
  have hs := p.size
  simp only [data, Mem.sub_ofNat_toNat _ (show 64*j < 2^64 by omega), Mem.sub_ofNat_toNat _ hs] at h'
  omega

def routineTrace (s : S) : List Leak :=
  prologueTrace (fp s) (output s) ++
  (loopTrace (fun i => blockTrace (fp s) (output s) (data s i) (base s)) 1 0 (blocks s - 1) ++
    epilogueTrace (fp s))

/-- Total correctness and the exact trace for the byte-checked program. -/
theorem correct (s : S) (p : Pre s) : ∃ u, Exec I prog s (routineTrace s) u ∧ Post s u := by
  obtain ⟨u, eu, hu⟩ := prologue_ok s p.align (frame128 p) p.out
    (fun x hx hy => p.stateFrame x hx (above hy))
  let go := fun i => data s (i+1) != data s (blocks s)
  let t := fun i => blockTrace (fp s) (output s) (data s i) (base s)
  have step (i : Nat) (v : S) (a : Inv s i v) (hi : i < blocks s) :
      ∃ w, Exec I block v (t i) w ∧ I.eval (.flags .ne) w = some (go i) ∧ Inv s (i+1) w := by
    obtain ⟨w, ew, hw⟩ := block_correct (ready p a hi)
    rw [a.frame] at ew
    exact ⟨w, ew, by rw [hw.flag, data_next], advance p a hi hw⟩
  have hn := p.len
  obtain ⟨w, ew, aw⟩ := loop_ok (body := block) (c := .flags .ne)
    (Inv s) (· < blocks s) go t 1 step (blocks s - 1) 0 u (enter p hu)
    (by intro i hi; omega)
    (by intro i hi; exact bne_iff_ne.mpr (different _ p _ (by omega)))
    (by unfold go; rw [show 0 + 1 * (blocks s - 1) + 1 = blocks s by omega]; simp)
  rw [show 0 + 1 * (blocks s - 1 + 1) = blocks s by omega] at aw
  have wr : w.vg.wr = s.vg.wr := congrArg (fun t => t.2.2.1) aw.rest
  obtain ⟨v, ev, mv, abi, x29⟩ := epilogue_ok s w p.align (by rw [wr]; exact frame128 p)
    aw.saved aw.frame aw.stack aw.v
  have run := Exec.seq (.block eu) (.seq ew (.block ev))
  refine ⟨v, run, ?_, ?_, abi, x29, dit.kept (by decide +kernel) (by decide +kernel) run⟩
  · rw [mv, ← aw.live, aw.hash]
  · intro x hx hy; rw [mv]; exact aw.mem x hx hy

/-- As on the hardware SHA-256 path the public values are the argument
registers, the stack pointer and the address of K256. -/
theorem constant_time : ConstantTime I Pre Pub prog := by
  intro s u t t' v v' ps pu hp es eu
  obtain ⟨_, hs, _⟩ := correct s ps
  obtain ⟨_, hu, _⟩ := correct u pu
  rw [(es.det hs).1, (eu.det hu).1]
  obtain ⟨h0, h1, h2, hsp, hk⟩ := hp
  simp only [routineTrace, fp, output, blocks, data, base, h0, h1, h2, hsp, hk]

/-- One block with distinct input, state, table and frame, using the
hardware proof's memory image (zero beyond the 64 constants). -/
def witness : S :=
  {sha256hw.witness with vg := {sha256hw.witness.vg with
    rd := [⟨512, 64⟩, ⟨1024, 260⟩], wr := [⟨0, 32⟩, ⟨3952, 144⟩]}}

theorem pre_witness : Pre witness := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    intro x hx hy
    simp [witness, sha256hw.witness, fp, base, output, blocks] at hx hy
    bv_omega
  intro j hj
  rcases hj.eq_or_lt with rfl | hj
  · decide +kernel
  · rw [table_eq _ hj]
    exact sha256hw.tableAt_tableMem 1024 j hj

/-- aws-lc's scalar SHA-256 routine computes the FIPS 180-4 block
function, preserves the ABI, and leaks only public information. -/
theorem sha256_block_data_order_nohw_correct :
    (∀ s, Pre s → ∃ t u, Exec I prog s t u ∧ Post s u) ∧
    ConstantTime I Pre Pub prog ∧ ∃ s, Pre s :=
  ⟨fun s h => let ⟨u, e, p⟩ := correct s h; ⟨_, u, e, p⟩, constant_time, _, pre_witness⟩

end rind.aarch64.sha256Scalar

/-- info: 'rind.aarch64.sha256Scalar.sha256_block_data_order_nohw_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.sha256Scalar.sha256_block_data_order_nohw_correct
