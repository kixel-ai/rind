module
public import Rind.X86_64.ChaCha20Poly1305Rounds4
public import VerifiedGarbage.Proof.Framework.Mem
public import RindIsa.X86_64.ChaCha20Ssse3
@[expose] public section

/-! Each XMM register holds the same word of four blocks. The two high
C words live in stack slots 2 and 3 across a double round. -/

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.x86_64.chacha20poly1305asm
open Rind.X86_64.ChaCha20Ssse3 hiding rot16

namespace rind.x86_64.chacha20ssse3

abbrev V := BitVec 128
abbrev Words := List chacha20.Word
abbrev Four := Nat → Words

/-- Pack word i of each of four consecutive states. -/
def packed (f : Four) (i : Nat) : V :=
  ofDwords (f 0)[i]! (f 1)[i]! (f 2)[i]! (f 3)[i]!

def vqr (p : Nat → V) (a b c d : Nat) : Nat → V :=
  let q := qrV (p a) (p b) (p c) (p d)
  fun i => if i = d then q.2.2.2 else if i = c then q.2.2.1 else if i = b then q.2.1
    else if i = a then q.1 else p i

theorem vqr_packed (f : Four) (hf : ∀ i, (f i).length = 16)
    (a b c d : Nat) (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) :
    vqr (packed f) a b c d = packed (fun i => chacha20.quarterRound (f i) a b c d) := by
  funext i
  have atSet (s : Words) (hs : s.length = 16) (j : Nat) (hj : j < 16) (w : chacha20.Word) :
      (s.set j w)[i]! = if i = j then w else s[i]! := by
    by_cases h : i = j
    · subst i; simp [hs, hj]
    · simp [List.getElem!_eq_getElem?_getD, h, Ne.symm h]
  simp (disch := simp [hf, ha, hb, hc, hd]) only [packed, vqr, qrV, paddd_W, pxor_W, rotV_W,
    chacha20.quarterRound, chacha20.qr, atSet]
  split_ifs <;> rfl

/-- The two pairs of columns and two pairs of diagonals. -/
def rounds (p : Nat → V) : Nat → V :=
  let p := vqr (vqr p 0 4 8 12) 1 5 9 13
  let p := vqr (vqr p 2 6 10 14) 3 7 11 15
  let p := vqr (vqr p 0 5 10 15) 1 6 11 12
  vqr (vqr p 2 7 8 13) 3 4 9 14

theorem rounds_packed (f : Four) (hf : ∀ i, (f i).length = 16) :
    rounds (packed f) = packed (fun i => chacha20.innerBlock (f i)) := by
  simp (disch := simp [quarterRound_length, hf]) only [rounds, vqr_packed]
  rfl

theorem or12 (v : V) :
    XBinOp.eval .por (XShiftOp.eval .pslld v 12) (XShiftOp.eval .psrld v 20) = rotV 12 v := by
  rw [pslld12, psrld20]
  simp only [XBinOp.eval, rotV, ofDwords, ← BitVec.or_append, BitVec.rotateLeft_def, Nat.reduceMod, Nat.reduceSub]

theorem or7 (v : V) :
    XBinOp.eval .por (XShiftOp.eval .pslld v 7) (XShiftOp.eval .psrld v 25) = rotV 7 v := by
  rw [pslld7, psrld25]
  simp only [XBinOp.eval, rotV, ofDwords, ← BitVec.or_append, BitVec.rotateLeft_def, Nat.reduceMod, Nat.reduceSub]

/-- Word layout at the head of the double-round loop. -/
def work (p : Nat → V) (tmp : V) : XReg → V
  | .xmm8 => p 0 | .xmm9 => p 1 | .xmm10 => p 2 | .xmm11 => p 3
  | .xmm12 => p 4 | .xmm13 => p 5 | .xmm14 => p 6 | .xmm15 => p 7
  | .xmm4 => p 8 | .xmm5 => p 9 | .xmm6 => tmp | .xmm7 => rot16
  | .xmm0 => p 12 | .xmm1 => p 13 | .xmm2 => p 14 | .xmm3 => p 15

def save4 (mm : Mem) (sp : Addr) (a b c d : V) : Mem :=
  (((mm.writeW sp a).writeW (sp + 16) b).writeW (sp + 32) c).writeW (sp + 48) d

def roundMem (mm : Mem) (sp : Addr) (p : Nat → V) : Mem :=
  save4 mm sp (vqr p 0 4 8 12 8) (vqr p 1 5 9 13 9) (rounds p 10) (rounds p 11)

def decEax (g : State) : State :=
  let a := (g.gpr .rax).setWidth 32
  let r := a - 1
  ({ arithFlags g r false (subOverflow a 1 r) with cf := g.cf }).setReg32 .rax r

/-- Access to the two shuffle masks and the four spill slots. -/
structure RoundAccess (g : State) : Prop where
  masks : ∀ r ∈ [Reg.r10, .r11], (g.gpr r).toNat % 16 = 0 ∧
    InRegions (g.rd ++ g.wr) (g.gpr r) 16 ∧
    g.mem.readW (g.gpr r) 128 = (if r = .r10 then rot16 else rot8)
  slots : ∀ d ∈ ([0,16,32,48] : List Addr), (g.gpr .rsp + d).toNat % 16 = 0 ∧
    InRegions g.wr (g.gpr .rsp + d) 16 ∧ InRegions (g.rd ++ g.wr) (g.gpr .rsp + d) 16
  sep : ∀ d ∈ ([0,16,32,48] : List Addr), ∀ r ∈ [Reg.r10, .r11], Sep 16 (g.gpr .rsp + d) (g.gpr r)

theorem skip_store {a b : Addr} (h : Sep 16 a b) (mm : Mem) (v : V) :
    (mm.writeW a v).readW b 128 = mm.readW b 128 := readW_writeW_disj mm a b v 128 h

theorem skip_slot (sp i j : Addr) (h : Sep 16 i j) (mm : Mem) (v : V) :
    (mm.writeW (sp+i) v).readW (sp+j) 128 = mm.readW (sp+j) 128 := by
  apply skip_store
  simpa only [chacha20poly1305asm.Sep, add_sub_add_left_eq_sub] using h

set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

/-- One pass of the actual SSSE3 loop implements the vector double round,
including both swaps of C words through the stack. -/
theorem doubleRound_eq (s : S) (p : Nat → V) (tmp : V)
    (ha : RoundAccess s.vg) (hx : s.vg.xmm = work p tmp)
    (h2 : s.vg.mem.readW (s.vg.gpr .rsp + 32) 128 = p 10)
    (h3 : s.vg.mem.readW (s.vg.gpr .rsp + 48) 128 = p 11) :
    ∃ tmp' tr, execBlock I doubleRound s = some
      ({s with vg := decEax {s.vg with
        xmm := work (rounds p) tmp'
        mem := roundMem s.vg.mem (s.vg.gpr .rsp) p }}, tr) := by
  obtain ⟨a10,r10,h10⟩ := ha.masks .r10 (by decide)
  obtain ⟨a11,r11,h11⟩ := ha.masks .r11 (by decide)
  obtain ⟨a0,w0,r0⟩ := ha.slots 0 (by decide)
  obtain ⟨a1,w1,r1⟩ := ha.slots 16 (by decide)
  obtain ⟨a2,w2,r2⟩ := ha.slots 32 (by decide)
  obtain ⟨a3,w3,r3⟩ := ha.slots 48 (by decide)
  have skipMask (d : Addr) (hd : d ∈ ([0,16,32,48] : List Addr)) (r : Reg)
      (hr : r ∈ [Reg.r10, .r11]) := skip_store (ha.sep d hd r hr)
  have skip (i j : Addr) (h : Sep 16 i j) := skip_slot (s.vg.gpr .rsp) i j h
  have base0 := skip 0 16 (by unfold chacha20poly1305asm.Sep; decide)
  have base1 := skip 0 32 (by unfold chacha20poly1305asm.Sep; decide)
  have base2 := skip 0 48 (by unfold chacha20poly1305asm.Sep; decide)
  have base3 := skipMask 0 (by decide) .r10 (by decide)
  have base4 := skipMask 0 (by decide) .r11 (by decide)
  have base5 := skip 16 0 (by unfold chacha20poly1305asm.Sep; decide)
  have base6 := skip 32 0 (by unfold chacha20poly1305asm.Sep; decide)
  have base7 := skip 48 0 (by unfold chacha20poly1305asm.Sep; decide)
  simp only [add_zero] at base0 base1 base2 base3 base4 base5 base6 base7
  simp only [add_zero, reduceCtorEq, ↓reduceIte] at a0 w0 r0 h10 h11
  have finish (g : State) (t : List Leak)
      (hv : ∀ r, r ≠ .xmm6 → g.xmm r = work (rounds p) (g.xmm .xmm6) r)
      (hy : g.ymmHi = s.vg.ymmHi) (hz : g.zmmHi = s.vg.zmmHi)
      (hn : novec g = novec (s.vg.withMem (roundMem s.vg.mem (s.vg.gpr .rsp) p))) :
      ∃ tmp' tr, (some (({s with vg := g} : S), t)).bind
        (fun q => (execBlock I [.dec32 .rax] q.1).map fun z => (z.1, q.2 ++ z.2)) =
        some ({s with vg := decEax {s.vg with
          xmm := work (rounds p) tmp'
          mem := roundMem s.vg.mem (s.vg.gpr .rsp) p }}, tr) := by
    have eq : g = {s.vg with
        xmm := work (rounds p) (g.xmm .xmm6)
        mem := roundMem s.vg.mem (s.vg.gpr .rsp) p } := by
      refine eq_of_vec ?_ hy hz hn
      funext r
      by_cases h : r = .xmm6
      · subst r; rfl
      exact hv r h
    refine ⟨g.xmm .xmm6, t ++ [], ?_⟩
    conv => lhs; rw [eq]
    rfl
  unfold doubleRound
  simp only [execBlock_append (M := I) (b := [Rind.X86_64.Instr.dec32 .rax])]
  conv => enter [1, tmp', 1, tr, 1, 1]; rw [execBlock_acc]
  spill_run [doubleRound, pair, x, bin, swapC, List.append_assoc, m, State.ea, BitVec.ofInt_ofNat,
    ← BitVec.ofNat_eq_ofNat, BitVec.add_zero, add_zero, Int.reduceAdd, a10, r10, h10, a11, r11, h11,
    a0,w0,r0,a1,w1,r1,a2,w2,r2,a3,w3,r3,h2,h3, or12, or7, hx, work,
    base0,
    base1,
    base2,
    base3,
    base4,
    base5,
    skip 16 32 (by unfold chacha20poly1305asm.Sep; decide),
    skip 16 48 (by unfold chacha20poly1305asm.Sep; decide),
    skipMask 16 (by decide) .r10 (by decide),
    skipMask 16 (by decide) .r11 (by decide),
    base6,
    skip 32 16 (by unfold chacha20poly1305asm.Sep; decide),
    skip 32 48 (by unfold chacha20poly1305asm.Sep; decide),
    skipMask 32 (by decide) .r10 (by decide),
    skipMask 32 (by decide) .r11 (by decide),
    base7,
    skip 48 16 (by unfold chacha20poly1305asm.Sep; decide),
    skip 48 32 (by unfold chacha20poly1305asm.Sep; decide),
    skipMask 48 (by decide) .r10 (by decide),
    skipMask 48 (by decide) .r11 (by decide)]
  apply finish
  · intro r hr
    simp only [xmm_setXmm, xmm_withMem]
    cases r <;> simp only [reduceCtorEq, ↓reduceIte, work, rounds, vqr, qrV, Nat.reduceEqDiff]
  · simp only [ymmHi_setXmm, ymmHi_withMem]
  · simp only [zmmHi_setXmm, zmmHi_withMem]
  · simp only [novec_setXmm, roundMem, save4, rounds, vqr, qrV, Nat.reduceEqDiff, ↓reduceIte]


/-- The two spilled words and the fourteen register words are one state. -/
structure Working (g : State) (p : Nat → V) : Prop where
  regs : ∃ tmp, g.xmm = work p tmp
  hi : g.mem.readW (g.gpr .rsp + 32) 128 = p 10
  last : g.mem.readW (g.gpr .rsp + 48) 128 = p 11

/-- The double-round loop can write just its four spill slots. -/
structure RoundFrame (s u : S) : Prop where
  regs : ∀ r, r ≠ .rax → u.vg.gpr r = s.vg.gpr r
  rest : others u.vg = others s.vg
  wr : u.vg.wr = s.vg.wr
  lo : u.lo = s.lo
  mem : VG.Frame [⟨s.vg.gpr .rsp, 64⟩] s.vg.mem u.vg.mem

theorem RoundFrame.trans {s t u : S} (h : RoundFrame s t) (j : RoundFrame t u) : RoundFrame s u := by
  refine ⟨fun r hr => (j.regs r hr).trans (h.regs r hr), j.rest.trans h.rest,
    j.wr.trans h.wr, j.lo.trans h.lo, h.mem.trans ?_⟩
  rw [← h.regs .rsp (by decide)]
  exact j.mem

theorem save4_frame (mm : Mem) (sp : Addr) (a b c d : V) :
    VG.Frame [⟨sp, 64⟩] mm (save4 mm sp a b c d) := by
  unfold save4
  repeat' apply VG.Frame.writeW (r := ⟨sp, 64⟩) _ (by simp) _ (by simp [Region.Contains])
  exact VG.Frame.refl _ _

theorem save4_mask (g : State) (ha : RoundAccess g) (a b c d : V) (r : Reg) (hr : r ∈ [Reg.r10, .r11]) :
    (save4 g.mem (g.gpr .rsp) a b c d).readW (g.gpr r) 128 = g.mem.readW (g.gpr r) 128 := by
  have h := ha.sep 0 (by decide) r hr
  rw [add_zero] at h
  rw [save4, skip_store (ha.sep 48 (by decide) r hr), skip_store (ha.sep 32 (by decide) r hr),
    skip_store (ha.sep 16 (by decide) r hr), skip_store h]

theorem round_step (s : S) (p : Nat → V) (ha : RoundAccess s.vg) (hw : Working s.vg p) :
    ∃ u t, Exec I (.block doubleRound) s t u ∧ RoundFrame s u ∧
      RoundAccess u.vg ∧ Working u.vg (rounds p) ∧
      u.vg.gpr .rax = ((s.vg.gpr .rax).setWidth 32 - 1).setWidth 64 ∧
      I.eval (.vg .ne) u = some (u.vg.gpr .rax != 0) := by
  obtain ⟨tmp, hx⟩ := hw.regs
  obtain ⟨tmp', tr, h⟩ := doubleRound_eq s p tmp ha hx hw.hi hw.last
  refine ⟨_, tr, .block h, ⟨?_, rfl, rfl, rfl, save4_frame _ _ _ _ _ _⟩, ⟨?_, ha.slots, ?_⟩, ⟨⟨tmp', rfl⟩, ?_, ?_⟩, rfl, ?_⟩
  · intro r hr; simp only [decEax, State.setReg32, gpr_setReg, hr, ↓reduceIte, gpr_arithFlags]
  · intro r hr
    have eq := ha.masks r hr
    have keep := save4_mask s.vg ha (vqr p 0 4 8 12 8) (vqr p 1 5 9 13 9) (rounds p 10) (rounds p 11) r hr
    rw [← keep] at eq
    rcases List.mem_cons.mp hr with rfl | hr
    · exact eq
    · obtain rfl := List.mem_singleton.mp hr; exact eq
  · intro d hd r hr
    have sep := ha.sep d hd r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact sep
    · obtain rfl := List.mem_singleton.mp hr; exact sep
  · change (roundMem s.vg.mem (s.vg.gpr .rsp) p).readW (s.vg.gpr .rsp + 32) 128 = _
    rw [roundMem, save4, skip_slot _ 48 32 (by unfold chacha20poly1305asm.Sep; decide), readW_writeW_128]
  · change (roundMem s.vg.mem (s.vg.gpr .rsp) p).readW (s.vg.gpr .rsp + 48) 128 = _
    rw [roundMem, save4, readW_writeW_128]
  · let n := (s.vg.gpr .rax).setWidth 32 - 1
    change some (!(n == 0)) = some (n.setWidth 64 != 0)
    generalize n = v
    rw [Option.some.injEq, Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne]
    bv_omega

/-- Ten passes, discharging JNZ from the 32-bit decrement and preserving
the original state in the frame above the four spills. -/
theorem rounds_run (s : S) (f : Four) (hf : ∀ i, (f i).length = 16)
    (ha : RoundAccess s.vg) (hw : Working s.vg (packed f)) (n : Nat)
    (hn : (s.vg.gpr .rax).toNat = n + 1) (hb : n + 1 < 2^32) :
    ∃ u t, Exec I (.loop (.block doubleRound) (.vg .ne)) s t u ∧ RoundFrame s u ∧
      Working u.vg (packed fun i => chacha20.innerBlock^[n+1] (f i)) := by
  induction n generalizing s f with
  | _ =>
    obtain ⟨v, t, h, fr, av, wv, ax, ne⟩ := round_step s _ ha hw
    rw [rounds_packed f hf] at wv
    have count : (v.vg.gpr .rax).toNat = (s.vg.gpr .rax).toNat - 1 := by
      rw [ax]; simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]; omega
    rw [hn, Nat.add_sub_cancel] at count
    first
    | (have z : v.vg.gpr .rax = 0 := BitVec.eq_of_toNat_eq count
       rw [z] at ne
       exact ⟨_, _, .loopExit h ne, fr, wv⟩)
    | (rename_i n ih
       have nz : v.vg.gpr .rax ≠ 0 := by intro e; rw [e] at count; simp at count
       have br : I.eval (.vg .ne) v = some true := by rw [ne, bne_iff_ne.mpr nz]
       obtain ⟨u, _, run, frame, result⟩ := ih v (fun i => chacha20.innerBlock (f i))
         (fun i => by rw [innerBlock_length, hf]) av wv count (by omega)
       exact ⟨u, _, .loopNext h br run, fr.trans frame, result⟩)

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.rounds_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.rounds_run
