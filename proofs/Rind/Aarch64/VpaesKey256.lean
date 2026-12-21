module
public import Rind.Aarch64.VpaesKeyLoop
@[expose] public section

/-! AES-256 alternates a full round on the low half with a half-round
on the high half. The last group omits the half-round. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {k : Setup} {s u : S} {j : Nat}

theorem transform_input (s : S) (h : KeyTables s) :
    ∃ u, execBlock I transform s = some (u, []) ∧ u.vg.v .v0 = encode (s.vg.v .v0) ∧
      u.vg.mem = s.vg.mem ∧ Frame s u [.v0,.v1,.v2] [] := by
  obtain ⟨u, e, v, m, f⟩ := transform_correct s h.mask
  refine ⟨u, e, ?_, m, f⟩
  rw [v, h.ipt0, h.ipt1, encode]
  exact congrArg ofVBytes (funext fun _ => (byte_correct _).1)

/-- Both long schedules load sixteen bytes ending at the end of the
original key, backing up eight bytes first for AES-192. -/
def tailAddr (short : Bool) (s : S) := if short then s.vg.gpr .x0 - 8#64 else s.vg.gpr .x0
def tailCode (short : Bool) : List Ins :=
  (if short then [.vg (.subImm .x .x0 .x0 8)] else []) ++ [.ld1 1 .b16 .v0 .x0 false]

structure TailInput (s : S) (short : Bool) (v : Quad32) : Prop where
  read : InRegions (s.vg.rd ++ s.vg.wr) (tailAddr short s) 16
  data : s.vg.mem.read (tailAddr short s) 16 = v

theorem loadTail {short : Bool} {v : Quad32} (h : Written k 0 s) (input : TailInput s short v) :
    ∃ t u, Exec I (.block (tailCode short)) s t u ∧ Written k 0 u ∧ u.vg.v .v0 = v ∧
      u.vg.v .v7 = s.vg.v .v7 ∧ u.vg.v .v8 = s.vg.v .v8 := by
  obtain ⟨r, m⟩ := input
  have run : ∃ u, execBlock I (tailCode short) s = some (u, [.addr (tailAddr short s)]) ∧
      u.vg.v .v0 = v ∧ u.vg.mem = s.vg.mem ∧ Frame s u [.v0] [.x0] := by
    cases short <;> (
      simp only [tailAddr, Bool.false_eq_true, ↓reduceIte] at r m ⊢
      apply ex_of_eq
      · rw [execBlock_acc]
        a64_run [tailCode, Rind.AArch64.ldVecs, Rind.AArch64.advance, eq_self_iff_true,
          Nat.reduceLeDiff, ite_true, m]
        rfl
      · simp
      · a64_out)
  obtain ⟨u, e, x, mem, f⟩ := run
  exact ⟨_, u, .block e, h.step mem f (by decide) (by decide), x, f.v _ (by decide), f.v _ (by decide)⟩

theorem encodeTail (h : Written k 0 s) :
    ∃ t u, Exec I transformCall s t u ∧ Written k 0 u ∧ u.vg.v .v0 = encode (s.vg.v .v0) ∧
      u.vg.v .v7 = s.vg.v .v7 ∧ u.vg.v .v8 = s.vg.v .v8 := by
  obtain ⟨u, e, x, m, f⟩ := transform_input (jump s) h.call.tables
  exact ⟨_, u, called _ (.block e) (f.gpr _ (by decide)), h.call.step m f (by decide) (by decide), x,
    f.v .v7 (by decide), f.v .v8 (by decide)⟩

structure Before256 (k : Setup) (j : Nat) (s : S) : Prop extends Written k (2*j) s where
  count : s.vg.gpr .x0 = left 7 j
  v0 : s.vg.v .v0 = encode (k.key (2*j+1))
  v7 : s.vg.v .v7 = encode (k.key (2*j))
  rc : s.vg.v .v8 = rcon j

structure After256 (k : Setup) (j : Nat) (s : S) : Prop extends Written k (2*j-1) s where
  count : s.vg.gpr .x0 = left 7 j
  v0 : s.vg.v .v0 = encode (k.key (2*j))
  v7 : s.vg.v .v7 = encode (k.key (2*j))
  v6 : s.vg.v .v6 = encode (k.key (2*j-1))
  rc : s.vg.v .v8 = rcon j

def head256 := seqs [decrement, mangleCall, .block [vop (.mov .v6 .v0)], roundCall]
def swap256 : List Ins :=
  [vop (.dupE .s4 .v0 .v0 3), .moviB .v4 0, vop (.mov .v5 .v7), vop (.mov .v7 .v6)]
def tail256 := seqs [mangleCall, .block swap256, helper "schedule_low_round" (.block lowRound),
  .block [vop (.mov .v7 .v5)]]

theorem step256 (a : k.alg = .AES_256) (b : Buffers k) (hj : j < 7) (h : Before256 k j s) :
    ∃ t u, Exec I head256 s t u ∧ After256 k (j+1) u := by
  have hn : nr k.alg = 14 := by rw [a]; rfl
  obtain ⟨e, w, c⟩ := h.toWritten.dec h.count hj (by decide)
  obtain ⟨_, v, f, p, cv, keep⟩ := w.store b (by omega) h.v0
  let u : S := {v with vg := v.vg.setV .v6 (v.vg.v .v0)}
  have frame : Frame v u [.v6] [] := by unfold u; a64_out
  have q := p.step (u := u) rfl frame (by decide) (by decide)
  have x : u.vg.v .v0 = encode (k.key (2*j+1)) := (keep .v0 (by decide)).trans h.v0
  have y : u.vg.v .v7 = encode (k.key (2*j)) := (keep .v7 (by decide)).trans h.v7
  have r : u.vg.v .v8 = rcon j := (keep .v8 (by decide)).trans h.rc
  have eq : full j (k.key (2*j+1)) (k.key (2*j)) = k.key (2*j+2) := by
    simp only [Setup.key, a]
    exact (roundKey256_even k.kw j).symm
  obtain ⟨_, z, g, hz, cz, xz, yz, rz, vz⟩ := q.round (by omega) x y r eq
  have mov : Exec I (.block [vop (.mov .v6 .v0)]) v [] u := .block rfl
  refine ⟨_, z, .seq e (.seq f (.seq mov g)), ?_⟩
  have sub : 2*(j+1)-1 = 2*j+1 := by omega
  refine ⟨by rw [sub]; exact hz, cz.trans (cv.trans c), ?_, ?_, ?_, rz⟩
  · rw [show 2*(j+1) = 2*j+2 by omega]; exact xz
  · rw [show 2*(j+1) = 2*j+2 by omega]; exact yz
  · rw [sub, vz]; exact x

theorem swap_run (s : S) :
    ∃ u, execBlock I swap256 s = some (u, []) ∧ u.vg.v .v0 = broadcast (vword (s.vg.v .v0) 3) ∧
      u.vg.v .v4 = 0 ∧ u.vg.v .v5 = s.vg.v .v7 ∧ u.vg.v .v7 = s.vg.v .v6 ∧
      u.vg.mem = s.vg.mem ∧ Frame s u [.v0,.v4,.v5,.v7] [] := by
  apply ex_of_eq
  · rw [execBlock_acc, swap256]
    a64_run [vop, VArr.esize, VArr.map2]
    rfl
  · rfl
  · a64_out

theorem next256 (a : k.alg = .AES_256) (b : Buffers k) (hj : 0 < j) (hl : j < 7)
    (h : After256 k j s) : ∃ t u, Exec I tail256 s t u ∧ Before256 k j u := by
  have hn : nr k.alg = 14 := by rw [a]; rfl
  have sub : 2*j-1+1 = 2*j := by omega
  obtain ⟨_, v, e, q, cv, keep⟩ := h.toWritten.store b (by omega) (by rw [sub]; exact h.v0)
  rw [sub] at q
  obtain ⟨u, f, x, zero, save7, y, m, frame⟩ := swap_run v
  have p := q.step m frame (by decide) (by decide)
  have x' : u.vg.v .v0 = broadcast (vword (encode (k.key (2*j))) 3) := by
    rw [x, keep _ (by decide), h.v0]
  have y' : u.vg.v .v7 = encode (k.key (2*j-1)) := by rw [y, keep _ (by decide), h.v6]
  obtain ⟨z, g, out, _, mem, fr⟩ := schedule256_low_correct (jump u) _ _
    p.call.tables.toTables x' zero y'
  have eq : nextKey (k.key (2*j-1)) (subWord (vword (k.key (2*j)) 3)) = k.key (2*j+1) := by
    cases j with
    | zero => omega
    | succ j =>
      simp only [Setup.key, a, show 2*(j+1) = 2*j+2 by omega]
      exact (roundKey256_odd k.kw j).symm
  rw [eq] at out
  let r : S := {z with vg := z.vg.setV .v7 (z.vg.v .v5)}
  have back : Exec I (.block [vop (.mov .v7 .v5)]) z [] r := .block rfl
  have rf : Frame z r [.v7] [] := by unfold r; a64_out
  have t := p.call.step mem fr (by decide) (by decide)
  refine ⟨_, r, .seq e (.seq (.block f) (.seq (called _ (.block g) (fr.gpr _ (by decide))) back)),
    t.step rfl rf (by decide) (by decide), ?_, out, ?_, ?_⟩
  · exact (fr.gpr .x0 (by decide)).trans ((frame.gpr .x0 (by decide)).trans (cv.trans h.count))
  · exact (fr.v .v5 (by decide)).trans (save7.trans ((keep .v7 (by decide)).trans h.v7))
  · exact (fr.v .v8 (by decide)).trans ((frame.v .v8 (by decide)).trans ((keep _ (by decide)).trans h.rc))

theorem run256 (a : k.alg = .AES_256) (b : Buffers k) (h : Written k 0 s)
    (input : TailInput s false (k.key 1)) (v7 : s.vg.v .v7 = encode (k.key 0))
    (rc : s.vg.v .v8 = rcon 0) : ∃ t u, Exec I schedule256 s t u ∧ FinalKey k u := by
  have hn : nr k.alg = 14 := by rw [a]; rfl
  suffices ∃ t u, Exec I schedule256 s t u ∧ After256 k 7 u by
    obtain ⟨_, u, e, z⟩ := this
    exact ⟨_, u, e, ⟨by rw [hn]; exact z.toWritten, z.count, by rw [hn]; exact z.v0⟩⟩
  apply schedule_loop (n := 7) (head := head256) (tail := tail256) (init :=
    seqs [.block (tailCode false), transformCall, .block [.vg (.movz .x .x0 7 0)]])
    (Before256 k) (After256 k) (by decide) (by decide) _ (fun _ hj _ => step256 a b hj)
    (fun _ hj hl _ => next256 a b hj hl) (fun _ _ h => h.count)
  obtain ⟨_, v, e, q, x, y, r⟩ := loadTail h input
  obtain ⟨_, u, f, p, x', y', r'⟩ := encodeTail q
  let z : S := {u with vg := u.vg.write .x .x0 7}
  have fr : Frame u z [] [.x0] := by unfold z; a64_out
  have set : Exec I (.block [.vg (.movz .x .x0 7 0)]) u [] z := .block rfl
  rw [x] at x'
  exact ⟨_, z, .seq e (.seq f set), p.step rfl fr (by decide) (by decide), rfl, x',
    y'.trans (y.trans v7), r'.trans (r.trans rc)⟩

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.run256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.run256
