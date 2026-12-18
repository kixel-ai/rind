module
public import Rind.Rust.Common
public import Rind.Aarch64.Asm
@[expose] public section

namespace Rind.Rust.Arm
open VG VG.AArch64
abbrev S := Rind.AArch64.State
abbrev I := Rind.AArch64.isa

def Saved (s u : S) :=
  u.x29 = s.x29 ∧
  (∀ r ∈ [Reg.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x30], u.vg.gpr r = s.vg.gpr r) ∧
  (∀ r ∈ [VReg.v8,.v9,.v10,.v11,.v12,.v13,.v14,.v15], u.vg.v r = s.vg.v r)

def Preserved (s u : S) := Saved s u ∧ u.vg.sp = s.vg.sp

abbrev base (s : S) := s.vg.sp - 16
abbrev scratch (s : S) : Region := ⟨base s, 16⟩

structure Pre (s : S) (src dst : Addr) (n : Nat) extends Buffers src dst n (scratch s) where
  align : (base s).toNat % 16 = 0
  rd : s.vg.rd = [⟨src,32⟩]
  wr : s.vg.wr = [scratch s, ⟨dst,n⟩]

abbrev CopyPre (s : S) := Pre s (s.vg.gpr .x2) (s.vg.gpr .x1) 32

def copyTrace (sp src dst : Addr) : List Leak :=
  [sp-16+8, sp-16+8, dst, dst+16, src, src+16, dst, dst+16].map Leak.addr

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option pp.maxSteps 800

theorem spAligned (s : S) : Rind.AArch64.FrameBase.sp.aligned s = (s.vg.sp.toNat % 16 == 0) := rfl

open rind.aarch64.asm hiding S I

syntax "arm_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| arm_run [$xs,*]) => `(tactic|
    simp (config := { maxSteps := 300000 }) (disch := first | assumption | decide) only
      [$xs,*, execAcc_cons, execAcc_nil, Rind.AArch64.exec, Rind.AArch64.addrs,
       Rind.AArch64.FrameBase.addr, spAligned, (show (8 : Fin 4096).val = 8 by rfl), (show (3 : Fin 4096).val = 3 by rfl), Fin.val_one, Fin.val_zero, beq_iff_eq, Rind.AArch64.stQ,
       Rind.AArch64.ldQ, VG.AArch64.exec, VG.AArch64.addrs, State.read,
       gpr_write, gpr_write_w, v_write, mem_write, sp_write, rd_write, wr_write,
       v_setV, gpr_setV, mem_setV, sp_setV, rd_setV, wr_setV, State.load, State.store, VOp.eval, Size.bytes, Size.bits,
       Option.map_some, Option.bind_some, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
       BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT,
       Int.reduceMod, Int.reduceLE, Int.reduceLT, Int.reduceAdd, Int.reduceNeg, Nat.reduceMod,
       and_true, true_and, beq_self_eq_true, Bool.false_or, Bool.true_eq, reduceCtorEq,
       ↓reduceIte, List.map_nil, List.map_cons, List.cons_append, List.nil_append, List.append_nil])

theorem spillByte (m : Mem) (a : Addr) (c : Addr) :
    (m.write a 8 c).read a 1 = c.setWidth 8 := by
  simp [Mem.read, Mem.write]
  bv_decide

theorem copy_run (s : S) (h : CopyPre s) :
    ∃ u, Exec I armCopy s (copyTrace s.vg.sp (s.vg.gpr .x2) (s.vg.gpr .x1)) u ∧
      Preserved s u ∧ Copy (s.vg.gpr .x0) (s.vg.gpr .x2) (s.vg.gpr .x1) s.vg.mem u.vg.mem := by
  let a := base s + 8
  have al := h.align
  have w : InRegions s.vg.wr a 8 := by rw [h.wr]; exact access (n:=16) (i:=8) (by simp [scratch]) (by decide)
  have r : InRegions (s.vg.rd ++ s.vg.wr) a 1 := by
    rw [h.wr]; exact access (a:=base s) (n:=16) (i:=8) (by simp [scratch]) (by decide)
  have w0 : InRegions s.vg.wr (s.vg.gpr .x1) 16 := by
    rw [h.wr]; exact atBase (n:=32) (by simp) (by decide)
  have w1 : InRegions s.vg.wr (s.vg.gpr .x1+16) 16 := by
    rw [h.wr]; exact access (n:=32) (i:=16) (by simp) (by decide)
  have read0 (p : Addr) (hp : p = s.vg.gpr .x1 ∨ p = s.vg.gpr .x2) :
      InRegions (s.vg.rd ++ s.vg.wr) p 16 := by
    rw [h.rd, h.wr]; exact atBase (n:=32) (by rcases hp with rfl|rfl <;> simp) (by decide)
  have read1 (p : Addr) (hp : p = s.vg.gpr .x1 ∨ p = s.vg.gpr .x2) :
      InRegions (s.vg.rd ++ s.vg.wr) (p+16) 16 := by
    rw [h.rd, h.wr]; exact access (n:=32) (i:=16) (by rcases hp with rfl|rfl <;> simp) (by decide)
  have d0 := read0 _ (.inl rfl)
  have d1 := read1 _ (.inl rfl)
  have s0 := read0 _ (.inr rfl)
  have s1 := read1 _ (.inr rfl)
  simp only [a, base, BitVec.ofNat_eq_ofNat] at al w r w1 d1 s1
  unfold armCopy
  apply runBlock
  · rw [execBlock_acc]
    arm_run [copyTrace, al, w, r, w0, w1, s0, s1, d0, d1, spillByte]
    rfl
  · refine ⟨⟨⟨rfl, ?_, ?_⟩, BitVec.sub_add_cancel _ _⟩, ?_⟩
    · intro r hr; simp at hr; rcases hr with (_|_|_|_|_|_|_|_|_|_|_) <;> subst r <;> rfl
    · intro r hr; simp at hr; rcases hr with (_|_|_|_|_|_|_|_) <;> subst r <;> rfl
    · have sep (p : Addr) (hd : Region.Disjoint ⟨p,32⟩ (scratch s)) (k : Nat) (hk : k+16 ≤ 32) :
          (s.vg.mem.write a 8 (s.vg.gpr .x0)).read (p + off k) 16 = s.vg.mem.read (p + off k) 16 :=
        Mem.read_write_sep (hd.sep (contains hk) (contains (i:=8) (by decide))) (by decide)
      have dl := sep _ h.ds 0 (by decide)
      have sl := sep _ h.ss 0 (by decide)
      have dh := sep _ h.ds 16 (by decide)
      have sh := sep _ h.ss 16 (by decide)
      simp only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero, a, base] at dl sl dh sh
      apply copy_out
      all_goals
        intro p hp hc
        subst p
        simp only [dl, sl, dh, sh, VSelOp.eval, VG.VectorCrypto.ofVBytes]
        rcases hc with hc|hc <;> simp [hc]
      all_goals exact (show ∀ x y : vec, x ^^^ ((x ^^^ y) &&& 0xffffffffffffffffffffffffffffffff) = y by
        intro x y; bv_decide) _ _

theorem copy_ct : ConstantTime I CopyPre
    (fun s u => s.vg.sp = u.vg.sp ∧ s.vg.gpr .x2 = u.vg.gpr .x2 ∧ s.vg.gpr .x1 = u.vg.gpr .x1)
    armCopy := by
  intro s u _ _ _ _ hs hu hp e f
  rw [(e.det (copy_run s hs).choose_spec.1).1, (f.det (copy_run u hu).choose_spec.1).1,
    hp.1, hp.2.1, hp.2.2]

abbrev src (s : S) := s.vg.gpr .x1
abbrev dst (s : S) := s.vg.gpr .x0
abbrev tmp (s : S) := base s + 12
abbrev MessagePre (s : S) := Pre s (src s) (dst s) 512

structure Inv (s : S) (i : Nat) (u : S) : Prop where
  saved : Saved s u
  sp : u.vg.sp = base s
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  r : u.vg.gpr .x1 = src s
  d : u.vg.gpr .x0 = dst s
  index : u.vg.gpr .x8 = off i
  ptr : u.vg.gpr .x9 = tmp s
  mask : u.vg.v .v0 = 0x06810681068106810681068106810681
  zero : u.vg.v .v1 = 0
  input : Same ⟨src s,32⟩ s.vg.mem u.vg.mem
  out : Correct (src s) (dst s) s.vg.mem u.vg.mem i

theorem getByte (m : Mem) (a : Addr) : m.read a 1 = m a := by
  simp only [Mem.read]
  exact (show ∀ b : Byte, (0#0 ++ b : Byte) = b by intro b; bv_decide) _

theorem shift (i : Nat) : (off i <<< 4) = off (16*i) := by
  apply BitVec.eq_of_toNat_eq
  simp [off, Nat.shiftLeft_eq, Nat.mul_comm]

theorem row_run (s : S) (h : MessagePre s) (i : Nat) (hi : i < 32) (u : S) (v : Inv s i u) :
    ∃ z, Exec I (.block armRow) u (rowTrace (src s) (dst s) (tmp s) i) z ∧
      Inv s (i+1) z ∧ I.eval (.flags .ne) z = some (decide (i+1 ≠ 32)) := by
  have al := h.align
  have load : InRegions (s.vg.rd ++ s.vg.wr) (src s + off i) 1 := by
    rw [h.rd]; exact access (n:=32) (by simp) hi
  have st : InRegions s.vg.wr (tmp s) 4 := by
    rw [h.wr]; exact access (n:=16) (i:=12) (by simp [scratch]) (by decide)
  have ld : InRegions (s.vg.rd ++ s.vg.wr) (tmp s) 4 := by
    rw [h.wr]; exact access (n:=16) (i:=12) (by simp [scratch]) (by decide)
  have out : InRegions s.vg.wr (row (dst s) i) 16 := by
    rw [h.wr]; exact access (n:=512) (by simp) (by omega)
  have b := v.input (src s + off i) (contains hi)
  have ptr := v.ptr
  simp only [tmp, row, BitVec.ofNat_eq_ofNat] at ptr st ld out
  unfold armRow
  apply runBlock
  · rw [execBlock_acc]
    arm_run [Rind.AArch64.dreg, rowTrace, tmp, row, v.sp, v.rd, v.wr, v.r, v.d, v.index, ptr, v.zero, v.mask,
      al, load, st, ld, out, shift, getByte, b, readBack, overwrite]
    rfl
  · have ds := h.ds.sub_right (r₂' := ⟨tmp s,4⟩) (fun _ hx =>
      (contains (a:=base s) (by decide : 12+4 ≤ 16)).byte (show _ < 4 from hx))
    refine ⟨⟨⟨v.saved.1, ?_, ?_⟩, rfl, rfl, rfl, v.r, v.d, ?_, v.ptr, v.mask, v.zero, ?_, ?_⟩, ?_⟩
    · intro r hr; refine Eq.trans ?_ (v.saved.2.1 r hr)
      simp at hr; rcases hr with (_|_|_|_|_|_|_|_|_|_|_) <;> subst r <;> rfl
    · intro r hr; refine Eq.trans ?_ (v.saved.2.2 r hr)
      simp at hr; rcases hr with (_|_|_|_|_|_|_|_) <;> subst r <;> rfl
    · exact (BitVec.ofNat_add (n:=64) i 1).symm
    · exact (v.input.write h.ss (contains (i:=12) (by decide : 12+4 ≤ 16)) _).write h.sd
        (contains (by omega : 16*i+16 ≤ 512)) _
    · refine v.out.next hi ds _ _ ?_
      simp only [setLane, vword, packed, ofVHalves, Nat.reduceMul, Nat.reducePow, Nat.reduceSub,
        BitVec.ofNat_eq_ofNat]
      bv_decide
    · change some (!(decide (off i + 1 + ~~~(32#64) + 1 = 0))) = _
      have e : off i + 1 + ~~~(32#64) + 1 = off (i+1) - 32 := by
        rw [off, off, BitVec.ofNat_add]; bv_omega
      rw [e]
      have : off (i+1) = 32 ↔ i+1 = 32 := by
        rw [BitVec.toNat_eq]; simp [off]; omega
      simp only [show off (i+1) - 32 = 0 ↔ off (i+1) = 32 by bv_omega, this, ne_eq, decide_not]

def fills (d : Addr) (xs : List (Fin 16)) : List Leak :=
  xs.flatMap fun k => [.addr (row d (2*k.val)), .addr (row d (2*k.val) + 16)]

/-- The fill every row then overwrites. -/
theorem fill_run (s : S) (h : MessagePre s) (xs : List (Fin 16)) (u : S) (v : Inv s 0 u) :
    ∃ z, execBlock I (xs.map fun k => .stpQ .v0 .v0 .x0 ⟨2*k.val, by omega⟩) u =
      some (z, fills (dst s) xs) ∧ Inv s 0 z := by
  induction xs generalizing u with
  | nil => exact ⟨_, rfl, v⟩
  | cons k xs ih =>
    let a := row (dst s) (2*k.val)
    have p : Region.Contains ⟨dst s,512⟩ a 16 := contains (by omega)
    have q : Region.Contains ⟨dst s,512⟩ (a+16) 16 := by
      unfold a row
      rw [BitVec.add_assoc, show off (16*(2*k.val)) + 16 = off (16*(2*k.val)+16) from
        (BitVec.ofNat_add (n:=64) _ 16).symm]
      exact contains (by omega)
    have w : InRegions u.vg.wr a 16 := ⟨_, by rw [v.wr,h.wr]; simp, p⟩
    have w' : InRegions u.vg.wr (a+16) 16 := ⟨_, by rw [v.wr,h.wr]; simp, q⟩
    let fill : vec := 0x06810681068106810681068106810681
    let m := (u.vg.mem.write a 16 fill).write (a+16) 16 fill
    let t : S := { u with vg := { u.vg with mem := m } }
    have vt : Inv s 0 t :=
      { v with input := (v.input.write h.sd p fill).write h.sd q fill, out := fun _ hj => by omega }
    obtain ⟨z, ez, vz⟩ := ih t vt
    refine ⟨_, execBlock_append_of (a:=[.stpQ .v0 .v0 .x0 ⟨2*k.val, by omega⟩])
        (t₁:=[.addr a,.addr (a+16)]) ?_ ez, vz⟩
    rw [execBlock_acc]
    simp only [a, row, off, BitVec.ofNat_eq_ofNat] at w w'
    arm_run [v.d, v.mask, w, w']
    rfl

theorem init_run (s : S) (h : MessagePre s) :
    ∃ u, Exec I (.block armInit) s (fills (dst s) (List.finRange 16)) u ∧ Inv s 0 u := by
  unfold armInit
  suffices ∃ u, Exec I (.block [.subSp16, .vg (.movz .w .x9 1665 0), .vg (.vop (.movi0 .v1)),
      .movZero .x8, .vg (.vop (.dup .h8 .v0 .x9)), .vg (.addSp .x9 12)]) s [] u ∧ Inv s 0 u by
    obtain ⟨u,e,v⟩ := this
    obtain ⟨z,f,w⟩ := fill_run s h (List.finRange 16) u v
    cases e with
    | block e => exact ⟨_, .block (execBlock_append_of (t₁:=[]) (t₂:=fills (dst s) (List.finRange 16)) e f), w⟩
  apply runBlock
  · rw [execBlock_acc]
    arm_run [ofVHalves]
    rfl
  · refine ⟨⟨rfl, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ hj => by omega⟩
    · intro r hr; simp at hr; rcases hr with (_|_|_|_|_|_|_|_|_|_|_) <;> subst r <;> rfl
    · intro r hr; simp at hr; rcases hr with (_|_|_|_|_|_|_|_) <;> subst r <;> rfl

def messageTrace (r d slot : Addr) :=
  fills d (List.finRange 16) ++ (iterations (rowTrace r d slot) 0 31 ++ [])

theorem message_run (s : S) (h : MessagePre s) :
    ∃ z, Exec I armMessage s (messageTrace (src s) (dst s) (tmp s)) z ∧
      Preserved s z ∧ Correct (src s) (dst s) s.vg.mem z.vg.mem 32 := by
  obtain ⟨u,e,v⟩ := init_run s h
  obtain ⟨t,f,w⟩ := loop_run (M:=I) _ (Inv s) (row_run s h) v
  let z : S := { t with vg := { t.vg with sp := t.vg.sp + 16 } }
  have endsp : t.vg.sp + 16 = s.vg.sp := by rw [w.sp]; exact BitVec.sub_add_cancel _ _
  exact ⟨z, .seq e (.seq f (.block rfl)), ⟨w.saved, endsp⟩, w.out⟩

theorem message_ct : ConstantTime I MessagePre
    (fun s u => src s = src u ∧ dst s = dst u ∧ s.vg.sp = u.vg.sp) armMessage := by
  intro s u _ _ _ _ hs hu hp e f
  rw [(e.det (message_run s hs).choose_spec.1).1, (f.det (message_run u hu).choose_spec.1).1,
    hp.1, hp.2.1, show tmp s = tmp u by unfold tmp base; rw [hp.2.2]]

end Rind.Rust.Arm
