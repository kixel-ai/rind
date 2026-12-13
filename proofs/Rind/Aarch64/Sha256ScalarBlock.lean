module
public import Rind.Aarch64.Sha256ScalarInput
public import Rind.Aarch64.Sha256HwAsm
@[expose] public section

/-! The scalar SHA-256 block, including feed-forward and loop control.
Reuse the hardware proof's interpretation of the caller's input and state. -/

open VG VG.AArch64 Rind.AArch64.Sha256Scalar rind.aarch64.asm rind.spec
open rind.aarch64.sha256hw (msgOf words8 be)

namespace rind.aarch64.sha256Scalar

set_option maxRecDepth 8000

theorem rev_read (m : Mem) (a : Addr) : rev32 (m.read a 4) = be m a := by
  rw [sha256hw.read4]
  simp only [rev32, be, rind.spec.vg.be32_eq]
  bv_decide

/-- The only store before the first round is the advanced input pointer. -/
def headTrace (inp base fp : Addr) : List Leak :=
  [.addr inp, .addr (inp + 4), .addr base, .addr (fp + 112)]

def raw (m : Mem) (inp : Addr) (i : Nat) : W := m.read (ptr inp i) 4

private theorem head_ok (s : S) (inp base : Addr)
    (hin : s.vg.gpr .x1 = inp) (hk : s.vg.gpr .x30 = base)
    (rd : InRegions (s.vg.rd ++ s.vg.wr) inp 64)
    (rk : InRegions (s.vg.rd ++ s.vg.wr) base 260)
    (wr : InRegions s.vg.wr (s.x29 + 112) 8) :
    ∃ u, execBlock I head s = some (u, headTrace inp base s.x29) ∧
      u.vg.mem = s.vg.mem.write (s.x29 + 112) 8 (inp + 8) ∧
      u.vg.gpr .x1 = inp + 8 ∧ u.vg.gpr .x30 = base + 4 ∧ word u .x19 = s.vg.mem.read base 4 ∧
      word u .x28 = word u .x21 ^^^ word u .x22 ∧
      snapshot u s.vg.sp (raw s.vg.mem inp) 0 = msgOf s.vg.mem inp ∧
      digest u (alloc 0) = digest s (alloc 0) ∧ Frame s u [] [.x1,.x3,.x4,.x19,.x28,.x30] := by
  have r0 : InRegions (s.vg.rd ++ s.vg.wr) inp 4 := by
    simpa using InRegions.sub rd 0 4 (by decide)
  have r1 : InRegions (s.vg.rd ++ s.vg.wr) (inp + 4) 4 := InRegions.sub rd 4 4 (by decide)
  have r2 : InRegions (s.vg.rd ++ s.vg.wr) base 4 := by
    simpa using InRegions.sub rk 0 4 (by decide)
  apply ex_of_eq
  · rw [execBlock_acc, head]
    a64_run [Rind.AArch64.Sha256Scalar.xor, Rind.AArch64.loadPairW, guard, pure, bind, Option.bind,
      hin, hk, VG.AArch64.State.read, Bool.true_eq, Bool.not_true, Bool.false_eq_true, not_false_eq_true,
      or_true, true_or, narrow, not_true_eq_false, false_or, Rind.AArch64.FrameBase.addr,
      Rind.AArch64.FrameBase.aligned, show (Rind.AArch64.FrameBase.fp == .fp) = true by decide,
      Bool.true_or, Size.bytes, BitVec.setWidth_eq]
    rfl
  · rfl
  · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_⟩
    · simp only [word, gpr_setMem, gpr_write_w, gpr_write, reduceCtorEq, ↓reduceIte, narrow]
    · simp only [word, gpr_setMem, gpr_write_w, gpr_write, reduceCtorEq, ↓reduceIte, narrow]
    · unfold snapshot msgOf
      apply List.map_congr_left
      intro j hj
      replace hj := List.mem_range.mp hj
      rcases j with _ | _ | j
      · simp only [fetch, show ¬count 0 ≤ 0 by decide, show ¬0 < 0 by decide,
          show ¬3 ≤ 0 by decide, false_and, ↓reduceIte]
        change ((rev32 (s.vg.mem.read inp 4)).setWidth 64).setWidth 32 = _
        simp [rev_read]
      · change rev32 (((s.vg.mem.read (inp+4) 4).setWidth 64).setWidth 32) = _
        simp [rev_read]
      · rw [fetch, ite_eq_left (show count 0 ≤ j + 2 by exact Nat.le.intro (Nat.add_comm 2 j))]
        exact rev_read _ _
    · a64_out

/-- Write the eight words in ABI order, as four pairs. -/
def writeDigest (m : Mem) (p : Addr) (h : List W) : Mem :=
  let m := m.write (p + 0) 4 h[0]!
  let m := m.write (p + 4) 4 h[1]!
  let m := m.write (p + 8) 4 h[2]!
  let m := m.write (p + 12) 4 h[3]!
  let m := m.write (p + 16) 4 h[4]!
  let m := m.write (p + 20) 4 h[5]!
  let m := m.write (p + 24) 4 h[6]!
  m.write (p + 28) 4 h[7]!

theorem other_read {m : Mem} {p : Addr} {n : Nat} {v : BitVec (8*n)} {i j : BitVec 64}
    (hi : i.toNat ≤ 128) (hj : j.toNat ≤ 128) (hn : n ≤ 8)
    (hne : i.toNat + n ≤ j.toNat ∨ j.toNat + n ≤ i.toNat) :
    (m.write (p+i) n v).read (p+j) n = m.read (p+j) n := by
  apply Mem.read_write_sep _ (by omega)
  intro x hx hy
  bv_omega

theorem read_digest (m : Mem) (p : Addr) (h : List W) (hl : h.length = 8) :
    words8 (writeDigest m p h) p = h := by
  simp (disch := decide) only [words8, writeDigest, show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
    List.map_cons, List.map_nil, Nat.reduceMul, BitVec.ofNat_eq_ofNat, other_read, read_self]
  exact sha256hw.list8 h hl

theorem write_digest_other (m : Mem) (p : Addr) (h : List W) (x : Addr)
    (hx : ¬(x-p).toNat < 32) : writeDigest m p h x = m x := by
  have diff (i : Addr) (hi : i.toNat ≤ 28) : ¬(x - (p+i)).toNat < 4 := by bv_omega
  unfold writeDigest
  repeat rw [Mem.write_apply (diff _ (by decide))]

def tailTrace (fp p : Addr) : List Leak :=
  let addrs := (List.range 8).map fun i => Leak.addr (ptr p i)
  [.addr (fp+96), .addr (fp+104), .addr (fp+112)] ++ addrs ++ addrs

private theorem ne_iff (x y : Addr) :
    (!decide (x + ~~~y + 1 = 0)) = (x != y) := by
  have h : x + ~~~y + 1 = 0 ↔ x = y := by bv_omega
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, h, ne_eq]

theorem readable {rs : List Region} {a : Addr} {n : Nat} (h : InRegions rs a n) (xs : List Region) :
    InRegions (xs ++ rs) a n := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, List.mem_append_right _ hr, hc⟩


theorem digest_zero (s : S) : digest s (alloc 0) =
    [word s .x20, word s .x21, word s .x22, word s .x23,
     word s .x24, word s .x25, word s .x26, word s .x27] := rfl

private theorem tail_ok (s : S) (p last inp base : Addr)
    (hf : InRegions s.vg.wr s.x29 128) (hw : InRegions s.vg.wr p 32)
    (p0 : s.vg.mem.read (s.x29 + 96) 8 = p)
    (p2 : s.vg.mem.read (s.x29 + 104) 8 = last)
    (p1 : s.vg.mem.read (s.x29 + 112) 8 = inp + 8)
    (pk : s.vg.gpr .x30 = ptr base 65) :
    ∃ u, execBlock I tail s = some (u, tailTrace s.x29 p) ∧
      u.vg.gpr .x1 = inp + 64 ∧ u.vg.gpr .x30 = base ∧
      u.vg.mem = writeDigest s.vg.mem p (digest u (alloc 0)) ∧
      digest u (alloc 0) = (digest s (alloc 0)).zipWith (· + ·) (words8 s.vg.mem p) ∧
      I.eval (.flags .ne) u = some (inp + 64 != last) ∧
      u.vg.v = s.vg.v ∧ u.vg.sp = s.vg.sp ∧ u.x29 = s.x29 ∧ others u.vg = others s.vg := by
  simp only [BitVec.ofNat_eq_ofNat] at p0 p1 p2
  have f0 := readable (InRegions.sub hf 96 8 (by decide)) s.vg.rd
  have f1 := readable (InRegions.sub hf 104 8 (by decide)) s.vg.rd
  have f2 := readable (InRegions.sub hf 112 8 (by decide)) s.vg.rd
  have w0 := InRegions.sub hw 0 4 (by decide)
  have r0 := readable w0 s.vg.rd
  have w1 := InRegions.sub hw 4 4 (by decide)
  have r1 := readable w1 s.vg.rd
  have w2 := InRegions.sub hw 8 4 (by decide)
  have r2 := readable w2 s.vg.rd
  have w3 := InRegions.sub hw 12 4 (by decide)
  have r3 := readable w3 s.vg.rd
  have w4 := InRegions.sub hw 16 4 (by decide)
  have r4 := readable w4 s.vg.rd
  have w5 := InRegions.sub hw 20 4 (by decide)
  have r5 := readable w5 s.vg.rd
  have w6 := InRegions.sub hw 24 4 (by decide)
  have r6 := readable w6 s.vg.rd
  have w7 := InRegions.sub hw 28 4 (by decide)
  have r7 := readable w7 s.vg.rd
  apply ex_of_eq
  · rw [execBlock_acc, tail]
    a64_run [add, Rind.AArch64.loadPairW, guard, pure, bind, Option.bind, p0, p1, p2, pk,
      VG.AArch64.State.read, Bool.true_eq, Bool.not_true, Bool.false_eq_true, not_false_eq_true,
      or_true, true_or, narrow, not_true_eq_false, false_or, Rind.AArch64.FrameBase.addr,
      Rind.AArch64.FrameBase.aligned, show (Rind.AArch64.FrameBase.fp == .fp) = true by decide,
      Bool.true_or, Size.bytes, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
      BitVec.reduceAdd, show (12 : Fin 64).val = 12 by rfl, show (14 : Fin 4096).val = 14 by rfl,
      show (0 : Fin 64).val = 0 by rfl, show (2 : Fin 64).val = 2 by rfl,
      show (4 : Fin 64).val = 4 by rfl, show (6 : Fin 64).val = 6 by rfl]
    rfl
  · rfl
  · refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · change ptr base 65 - 260 = base
      unfold ptr; bv_omega
    · simp only [writeDigest, digest_zero, word, mem_setMem, BitVec.ofNat_eq_ofNat, gpr_setMem,
        gpr_flagsAdd, gpr_write_w, reduceCtorEq, ↓reduceIte, narrow, List.getElem!_cons_zero,
        List.getElem!_cons_succ]
    · simp only [digest_zero, word, gpr_setMem, gpr_flagsAdd, gpr_write_w, reduceCtorEq, ↓reduceIte, narrow]
      rfl
    · exact congrArg some (ne_iff (inp + 64) last)

/-- The loop writes just the spill slots, the saved input pointer and the digest. -/
def Safe (a : Addr) (n : Nat) (fp : Addr) :=
  Mem.Sep a n (fp - 16) 16 ∧ Mem.Sep a n (fp + 112) 8

structure BlockPre (s : S) (p last inp base : Addr) : Prop where
  ctx : Context s (s.x29 - 16) base
  frame : InRegions s.vg.wr s.x29 128
  state : InRegions s.vg.wr p 32
  data : InRegions (s.vg.rd ++ s.vg.wr) inp 64
  stateSafe : Safe p 32 s.x29
  dataSafe : Safe inp 64 s.x29
  tableSafe : Safe base 260 s.x29
  savedP : s.vg.mem.read (s.x29 + 96) 8 = p
  savedEnd : s.vg.mem.read (s.x29 + 104) 8 = last
  next : s.vg.gpr .x1 = inp
  const : s.vg.gpr .x30 = base
  hash : digest s (alloc 0) = words8 s.vg.mem p

structure BlockPost (s u : S) (p last inp base : Addr) : Prop where
  hash : digest u (alloc 0) = s2n.block (msgOf s.vg.mem inp) (digest s (alloc 0))
  state : words8 u.vg.mem p = digest u (alloc 0)
  next : u.vg.gpr .x1 = inp + 64
  const : u.vg.gpr .x30 = base
  flag : I.eval (.flags .ne) u = some (inp + 64 != last)
  mem : ∀ x, ¬(x-p).toNat < 32 → ¬(x-(s.x29-16)).toNat < 16 →
    ¬(x-(s.x29+112)).toNat < 8 → u.vg.mem x = s.vg.mem x
  fp : u.x29 = s.x29
  sp : u.vg.sp = s.vg.sp
  v : u.vg.v = s.vg.v
  rest : others u.vg = others s.vg

theorem sep_off {a b : Addr} {n k : Nat} (h : Mem.Sep a n b k)
    (i m : Nat) (hi : i + m ≤ n) : Mem.Sep (a + BitVec.ofNat 64 i) m b k :=
  fun _ hx => h _ (lt_of_lt_of_le (mem_sub hx) hi)

private theorem load_pre {s : S} {p last inp base : Addr} (a : BlockPre s p last inp base) :
    ∃ u, execBlock I head s = some (u, headTrace inp base s.x29) ∧
      Loading u (s.x29-16) base inp (raw s.vg.mem inp) 0 (msgOf s.vg.mem inp) (digest s (alloc 0)) ∧
      u.vg.mem = s.vg.mem.write (s.x29+112) 8 (inp+8) ∧
      Frame s u [] [.x1,.x3,.x4,.x19,.x28,.x30] := by
  obtain ⟨u, he, hm, hn, hb, hk, hp, hs, hd, hf⟩ :=
    head_ok s inp base a.next a.const a.data a.ctx.constants (InRegions.sub a.frame 112 8 (by decide))
  refine ⟨u, he, ⟨?_, ?_, a.ctx.stack ▸ hs, hd, hp, ?_, ?_⟩, hm, hf⟩
  · refine ⟨hf.sp.trans a.ctx.stack, a.ctx.aligned, ?_, ?_, a.ctx.sep, ?_⟩
    · rw [hf.wr]; exact a.ctx.spill
    · rw [hf.wr, hf.rd]; exact a.ctx.constants
    · intro j hj
      rw [hm, ptr, Mem.read_write_sep (sep_off a.tableSafe.2 (4*j) 4 (by omega)) (by decide)]
      exact a.ctx.k j hj
  · refine ⟨by rw [hf.rd, hf.wr]; exact a.data, a.dataSafe.1, ?_, fun _ => hn⟩
    intro j hj
    rw [hm, ptr, Mem.read_write_sep (sep_off a.dataSafe.2 (4*j) 4 (by omega)) (by decide)]
    rfl
  · have h := a.ctx.k 0 (by decide)
    simp [ptr] at h
    exact hk.trans h
  · exact hb

/-- Trace from the first load to the comparison and final pair of stores. -/
def blockTrace (fp p inp base : Addr) : List Leak :=
  (headTrace inp base fp ++ (loadTrace (fp-16) base inp 15 ++ [.addr (ptr base 16)])) ++
    (trace (fp-16) base ++ tailTrace fp p)

private theorem feed (m h : List W) (hl : h.length = 8) :
    (s2n.compressRounds m h 64).zipWith (· + ·) h = s2n.block m h := by
  have hr := s2n.length_compressRounds m h hl 64
  unfold s2n.block
  generalize s2n.compressRounds m h 64 = r at *
  match r, h, hr, hl with
  | [_,_,_,_,_,_,_,_], [_,_,_,_,_,_,_,_], _, _ => rfl

private theorem join_block {s v w u : S} {th tr tt : List Leak}
    (eh : execBlock I head s = some (v, th)) (er : Exec I rounds v tr w)
    (et : execBlock I tail w = some (u, tt)) :
    Exec I block s (th ++ tr ++ tt) u := by
  cases er with
  | seq e1 e2 =>
    cases e1 with
    | block e =>
      unfold block
      rw [List.append_assoc head, ← List.append_assoc th, List.append_assoc (th ++ _)]
      exact .seq (.block (execBlock_append_of eh e)) (.seq e2 (.block et))

theorem block_correct {s : S} {p last inp base : Addr} (a : BlockPre s p last inp base) :
    ∃ u, Exec I block s (blockTrace s.x29 p inp base) u ∧ BlockPost s u p last inp base := by
  obtain ⟨v, hv, av, mv, fv⟩ := load_pre a
  obtain ⟨w, ew, hw, kw, sw, pw⟩ := rounds_correct av
  have fp := pw.fp.trans fv.x29
  have rest := pw.rest.trans fv.others
  have wr : w.vg.wr = s.vg.wr := congrArg (fun t => t.2.2.1) rest
  have saved (i : Addr) (hi : i.toNat ≤ 112) :
      w.vg.mem.read (s.x29+i) 8 = v.vg.mem.read (s.x29+i) 8 := by
    apply Mem.read_congr
    intro j hj
    apply pw.mem
    bv_omega
  have hs : words8 w.vg.mem p = words8 s.vg.mem p := by
    unfold words8
    apply List.map_congr_left
    intro i hi
    replace hi := List.mem_range.mp hi
    apply Mem.read_congr
    intro j hj
    have bound : (p + BitVec.ofNat 64 (4*i) + BitVec.ofNat 64 j - p).toNat < 32 := by
      rw [add_ofNat, Mem.sub_ofNat_toNat _ (by omega)]; omega
    rw [pw.mem _ (a.stateSafe.1 _ bound), mv, Mem.write_apply (a.stateSafe.2 _ bound)]
  obtain ⟨u, hu, nu, ku, mu, du, bu, vu, su, fu, ou⟩ := tail_ok w p last inp base
    (by rw [wr, fp]; exact a.frame) (by rw [wr]; exact a.state)
    (by rw [fp, saved _ (by decide), mv, other_read (by decide) (by decide) (by decide) (by decide), a.savedP])
    (by rw [fp, saved _ (by decide), mv, other_read (by decide) (by decide) (by decide) (by decide), a.savedEnd])
    (by rw [fp, saved _ (by decide), mv, rind.asm.read_write8]) kw
  rw [fp] at hu
  refine ⟨u, ?_, ⟨?_, ?_, nu, ku, bu, ?_, fu.trans fp, su.trans (sw.trans a.ctx.stack.symm),
    vu.trans (pw.v.trans (funext fun r => fv.v r (by simp))), ou.trans rest⟩⟩
  · simpa only [roundsTrace, blockTrace, List.append_assoc] using join_block hv ew hu
  · rw [du, hw, hs, ← a.hash]
    exact feed _ _ rfl
  · rw [mu, read_digest _ _ _ rfl]
  · intro x hx hy hz
    rw [mu, write_digest_other _ _ _ _ hx, pw.mem _ hy, mv, Mem.write_apply hz]

end rind.aarch64.sha256Scalar

/-- info: 'rind.aarch64.sha256Scalar.block_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.sha256Scalar.block_correct
