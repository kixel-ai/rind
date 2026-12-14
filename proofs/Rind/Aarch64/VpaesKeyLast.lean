module
public import Rind.Aarch64.VpaesKey192
@[expose] public section

/-! The last round skips MixColumns. The forward path applies its
final row permutation, then both paths change basis before the store. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale
open rind.aarch64.gcm8x192 (byte_ofVBytes)

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {k : Setup} {s : S}

def finalTable (d : Bool) := if d then 45 else 43
def finalVector (k : Setup) :=
  let x := encode (k.key (nr k.alg))
  if k.dec then x else perm (shiftRow k.dec k.alg (nr k.alg)) x

def beforeFinal : List Ins := [.adrOffset .x11 consts 720]
def shuffleFinal : List Ins := [.ld1 1 .d2 .v1 .x8 false, .adrOffset .x11 consts 688,
  .vg (.addImm .x .x2 .x2 32), vop (.tbl .v0 .v0 .v1)]
def adjustFinal : List Ins := [.ld1 2 .d2 .v20 .x11 false, .vg (.subImm .x .x2 .x2 16),
  vop (.logic .eor .v0 .v0 .v16)]

theorem final_addr (k : Setup) :
    (if k.dec then k.addr (nr k.alg-1) else k.addr (nr k.alg-1) + 32#64) - 16#64 = k.addr (nr k.alg) := by
  have := nr_bounds k.alg
  unfold Setup.addr slot rowAddr
  split <;> bv_omega

structure Selected (k : Setup) (s : S) : Prop extends Stable k s where
  mem : s.vg.mem = k.through (nr k.alg-1)
  zero : s.vg.gpr .x0 = 0
  dest : s.vg.gpr .x2 - 16#64 = k.addr (nr k.alg)
  table : s.vg.gpr .x11 = rowAddr (k.start.vg.syms consts) (finalTable k.dec)
  data : s.vg.v .v0 = finalVector k
  offset : s.vg.v .v16 = splat 0x5b
  mask : s.vg.v .v17 = splat 15

theorem select_final (h : FinalKey k s) (b : Buffers k) :
    ∃ t u, Exec I (.seq (.block beforeFinal) (.ite decrypting (.block []) (.block shuffleFinal))) s t u ∧
      Selected k u := by
  let a : S := {s with vg := s.vg.write .x .x11 (s.vg.syms consts + 720)}
  have mov : Exec I (.block beforeFinal) s [] a := .block rfl
  have f : Frame s a [] [.x11] := by unfold a; a64_out
  have q := h.toStable.step f (by decide) (by decide)
  have dest := final_addr k
  have test := q.dir
  cases d : k.dec
  · rw [d] at test dest
    obtain ⟨r, m⟩ := h.toWritten.getRow b (by omega)
    have z := nr_bounds k.alg
    rw [show nr k.alg-1+1 = nr k.alg by omega] at m
    have run : ∃ u, execBlock I shuffleFinal a = some (u, [.addr (s.vg.gpr .x8)]) ∧
        u.vg.gpr .x2 = s.vg.gpr .x2 + 32#64 ∧ u.vg.gpr .x11 = s.vg.syms consts + 688 ∧
        u.vg.v .v0 = perm (shiftRow k.dec k.alg (nr k.alg)) (s.vg.v .v0) ∧ u.vg.mem = s.vg.mem ∧
        Frame a u [.v0,.v1] [.x2,.x11] := by
      apply ex_of_eq
      · rw [execBlock_acc, shuffleFinal]
        a64_run [a, vop, fold_tbl, Rind.AArch64.ldVecs, Rind.AArch64.advance, Nat.reduceLeDiff,
          eq_self_iff_true, ite_true, m]
        rfl
      · simp
      · unfold a; a64_out
    obtain ⟨u, e, g, t, x, mem, fr⟩ := run
    refine ⟨_, u, .seq mov (.iteF test (.block e)),
      q.step fr (by decide) (by decide), mem.trans h.mem, (fr.gpr .x0 (by decide)).trans h.zero,
      ?_, ?_, ?_, (fr.v .v16 (by decide)).trans h.tables.offset, (fr.v .v17 (by decide)).trans h.tables.mask⟩
    · rw [g, h.dest]; exact dest
    · rw [t, h.syms, d]; rfl
    · rw [x, h.key, finalVector]; simp [d]
  · rw [d] at test dest
    have skip : Exec I (.block []) a [] a := .block rfl
    refine ⟨_, a, .seq mov (.iteT test skip), q, h.mem, h.zero, ?_, ?_, ?_, h.tables.offset, h.tables.mask⟩
    · change s.vg.gpr .x2 - 16#64 = _
      rw [h.dest]; exact dest
    · change s.vg.syms consts + 720 = _
      rw [h.syms, d]; rfl
    · rw [finalVector, d]; exact h.key

theorem Selected.read (h : Selected k s) (b : Buffers k) (j : Nat) (hj : j < 47) :
    InRegions (s.vg.rd ++ s.vg.wr) (rowAddr (k.start.vg.syms consts) j) 16 ∧
    s.vg.mem.read (rowAddr (k.start.vg.syms consts) j) 16 = rows[j]! := by
  rw [h.rd, h.wr, h.mem]
  exact ⟨InRegions.sub b.constants.readable (16*j) 16 (by omega),
    (Setup.read (by omega) (by decide) (sep_sub b.tablesSafe _ 16 (by omega))).trans (b.constants.row _ hj)⟩

theorem adjust_final (h : Selected k s) (b : Buffers k) :
    ∃ t u, Exec I (.block adjustFinal) s t u ∧ u.vg.gpr .x2 = k.addr (nr k.alg) ∧
      u.vg.v .v0 = finalVector k ^^^ splat 0x5b ∧ u.vg.v .v20 = rows[finalTable k.dec]! ∧
      u.vg.v .v21 = rows[finalTable k.dec + 1]! ∧ u.vg.mem = s.vg.mem ∧
      Frame s u [.v0,.v20,.v21] [.x2] := by
  have bound : finalTable k.dec ≤ 45 := by unfold finalTable; split <;> decide
  obtain ⟨r, m⟩ := h.read b (finalTable k.dec) (by omega)
  obtain ⟨r', m'⟩ := h.read b (finalTable k.dec + 1) (by omega)
  rw [← row_next, ← h.table] at r' m'
  rw [← h.table] at r m
  have run : ∃ u, execBlock I adjustFinal s = some (u, [.addr (s.vg.gpr .x11), .addr (s.vg.gpr .x11 + 16)]) ∧
      u.vg.gpr .x2 = s.vg.gpr .x2 - 16#64 ∧ u.vg.v .v0 = s.vg.v .v0 ^^^ s.vg.v .v16 ∧
      u.vg.v .v20 = rows[finalTable k.dec]! ∧ u.vg.v .v21 = rows[finalTable k.dec + 1]! ∧
      u.vg.mem = s.vg.mem ∧ Frame s u [.v0,.v20,.v21] [.x2] := by
    apply ex_of_eq
    · rw [execBlock_acc, adjustFinal]
      a64_run [vop, Rind.AArch64.ldVecs, Rind.AArch64.advance, VReg.succ, Nat.reduceLeDiff,
        eq_self_iff_true, ite_true, m, m']
      rfl
    · simp [List.range_succ]
    · a64_out
  obtain ⟨u, e, g, x, f⟩ := run
  exact ⟨_, u, .block e, g.trans h.dest, by rw [x, h.data, h.offset], f⟩

theorem transform_output (s : S) (j : Nat)
    (mask : s.vg.v .v17 = splat 15) (lo : s.vg.v .v20 = rows[j]!) (hi : s.vg.v .v21 = rows[j+1]!) :
    ∃ u, execBlock I transform s = some (u, []) ∧ u.vg.v .v0 = transformRows j (s.vg.v .v0) ∧
      u.vg.mem = s.vg.mem ∧ Frame s u [.v0,.v1,.v2] [] := by
  obtain ⟨u, e, v, m, f⟩ := transform_correct s mask
  refine ⟨u, e, ?_, m, f⟩
  rw [v, lo, hi]
  apply eq_of_byte_eq
  intro i hi'
  simp only [transformRows, tbl, upper, splat, byte_ofVBytes _ hi', byte_xor, byte_and]
  rfl

/-- The frame saved by the schedule core, distinct from the outer
frame that also saves d8 and d9. -/
structure SavedFrame (k : Setup) : Prop where
  aligned : k.start.vg.sp.toNat % 16 = 0
  read : InRegions (k.start.vg.rd ++ k.start.vg.wr) k.start.vg.sp 16
  safe : Mem.Sep k.start.vg.sp 16 k.base 240

structure Done (k : Setup) (s : S) : Prop where
  gpr : ∀ r ∈ preserved, r ≠ .x30 → s.vg.gpr r = k.start.vg.gpr r
  v : ∀ r ∈ preservedV, r ≠ .v8 → r ≠ .v9 → s.vg.v r = k.start.vg.v r
  sp : s.vg.sp = k.start.vg.sp + 16
  fp : s.x29 = k.start.vg.mem.read k.start.vg.sp 8
  lr : s.vg.gpr .x30 = k.start.vg.mem.read (k.start.vg.sp + 8) 8
  rd : s.vg.rd = k.start.vg.rd
  wr : s.vg.wr = k.start.vg.wr
  mem : s.vg.mem = k.through (nr k.alg)
  zero : s.vg.gpr .x0 = 0

def storedFinal (k : Setup) (s : S) : S :=
  {s with vg := setMem s.vg (k.through (nr k.alg))}

theorem store_final (b : Buffers k) (p : Stable k s) (x : s.vg.v .v0 = k.value (nr k.alg))
    (m : s.vg.mem = k.through (nr k.alg - 1)) (g : s.vg.gpr .x2 = k.addr (nr k.alg)) :
    ∃ t, execBlock I [.st1 1 .d2 .v0 .x2 false] s = some (storedFinal k s, t) := by
  have w := p.writable b (le_refl _)
  have eq : (k.through (nr k.alg-1)).write (k.addr (nr k.alg)) 16 (k.value (nr k.alg)) =
      k.through (nr k.alg) := by
    have := nr_bounds k.alg
    generalize nr k.alg = n at *
    cases n with
    | zero => omega
    | succ n => rfl
  refine ⟨[.addr (k.addr (nr k.alg))], ?_⟩
  rw [execBlock_acc]
  a64_run [g, x, m, eq, Rind.AArch64.stVecs, Rind.AArch64.advance, Nat.reduceLeDiff,
    eq_self_iff_true, ite_true, storedFinal]
  simp

def popFrame (s : S) : S :=
  ⟨{s.vg.write .x .x30 (s.vg.mem.read (s.vg.sp + 8) 8) with sp := s.vg.sp + 16},
    s.vg.mem.read s.vg.sp 8⟩

theorem pop_frame (s : S) (al : s.vg.sp.toNat % 16 = 0)
    (r : InRegions (s.vg.rd ++ s.vg.wr) s.vg.sp 16) :
    execBlock I [.restoreFrame16] s = some (popFrame s, [.addr s.vg.sp, .addr (s.vg.sp + 8)]) := by
  obtain ⟨ra, rb⟩ := halves r
  rw [execBlock_acc]
  a64_run [al, popFrame]

theorem restore_final (p : Stable k s) (w : SavedFrame k) (z : s.vg.gpr .x0 = 0) :
    ∃ t u, execBlock I [.restoreFrame16] (storedFinal k s) = some (u, t) ∧ Done k u := by
  have al : (storedFinal k s).vg.sp.toNat % 16 = 0 := by rw [storedFinal, sp_setMem, p.sp, w.aligned]
  have r : InRegions ((storedFinal k s).vg.rd ++ (storedFinal k s).vg.wr) (storedFinal k s).vg.sp 16 := by
    rw [storedFinal, rd_setMem, wr_setMem, sp_setMem, p.sp, p.rd, p.wr]; exact w.read
  refine ⟨_, _, pop_frame _ al r, ?_, p.v, ?_, ?_, ?_, p.rd, p.wr, rfl, z⟩
  · intro r hr ne
    simp only [popFrame, gpr_write, ne, ↓reduceIte, storedFinal, gpr_setMem, p.gpr r hr ne]
  · exact congrArg (· + 16) p.sp
  · change (k.through (nr k.alg)).read s.vg.sp 8 = _
    rw [p.sp]
    exact Setup.read (le_refl _) (by decide) (fun x hx => w.safe x (by omega))
  · change (k.through (nr k.alg)).read (s.vg.sp+8) 8 = _
    rw [p.sp]
    exact Setup.read (le_refl _) (by decide) (sep_sub w.safe 8 8 (by decide))

theorem last_run_key (h : FinalKey k s) (b : Buffers k) (w : SavedFrame k) :
    ∃ t u, Exec I scheduleLast s t u ∧ Done k u := by
  obtain ⟨_, a, e, p⟩ := select_final h b
  obtain ⟨_, v, f, dest, x, lo, hi, mem, fr⟩ := adjust_final p b
  have r := p.toStable.step fr (by decide) (by decide)
  obtain ⟨u, g, data, m, frame⟩ := transform_output (jump v) (finalTable k.dec)
    ((fr.v .v17 (by decide)).trans p.mask) lo hi
  have q := r.call.step frame (by decide) (by decide)
  have val : u.vg.v .v0 = k.value (nr k.alg) := by
    have v0 : (jump v).vg.v .v0 = finalVector k ^^^ splat 0x5b := x
    rw [data, v0]
    exact last_correct _ _ _
  obtain ⟨_, store⟩ := store_final b q val (m.trans (mem.trans p.mem)) ((frame.gpr .x2 (by decide)).trans dest)
  obtain ⟨_, out, pop, done⟩ := restore_final q w
    ((frame.gpr .x0 (by decide)).trans ((fr.gpr .x0 (by decide)).trans p.zero))
  cases e with | seq e₁ e₂ =>
  exact ⟨_, out, .seq e₁ (.seq e₂ (.seq f (.seq (called _ (.block g) (frame.gpr _ (by decide)))
    (.block (execBlock_append_of store pop))))), done⟩

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.last_run_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.last_run_key
