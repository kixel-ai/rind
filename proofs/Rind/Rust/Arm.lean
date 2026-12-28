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

structure Pre (s : S) (src dst : Addr) (n : Nat) : Prop where
  sd : Region.Disjoint ⟨src,32⟩ ⟨dst,n⟩
  rd : s.vg.rd = [⟨src,32⟩]
  wr : s.vg.wr = [⟨dst,n⟩]

abbrev CopyPre (s : S) := Pre s (s.vg.gpr .x2) (s.vg.gpr .x1) 32

def copyTrace (src dst : Addr) : List Leak :=
  [dst, dst+16, src, src+16, dst, dst+16].map Leak.addr

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option pp.maxSteps 800

open rind.aarch64.asm hiding S I

syntax "arm_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| arm_run [$xs,*]) => `(tactic|
    simp (config := { maxSteps := 300000 }) (disch := first | assumption | decide) only
      [$xs,*, execAcc_cons, execAcc_nil, Rind.AArch64.exec, Rind.AArch64.addrs,
       Fin.val_one, Fin.val_zero, beq_iff_eq, Rind.AArch64.stQ,
       Rind.AArch64.ldQ, VG.AArch64.exec, VG.AArch64.addrs, State.read,
       gpr_write, gpr_write_w, v_write, mem_write, sp_write, rd_write, wr_write,
       gpr_flagsAdd, v_flagsAdd, mem_flagsAdd, sp_flagsAdd, rd_flagsAdd, wr_flagsAdd,
       v_setV, gpr_setV, mem_setV, sp_setV, rd_setV, wr_setV, State.load, State.store, VOp.eval, Size.bytes, Size.bits,
       Option.map_some, Option.bind_some, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
       BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT,
       Int.reduceMod, Int.reduceLE, Int.reduceLT, Int.reduceAdd, Int.reduceNeg, Nat.reduceMod,
       and_true, true_and, beq_self_eq_true, Bool.false_or, Bool.true_eq, reduceCtorEq,
       ↓reduceIte, List.map_nil, List.map_cons, List.cons_append, List.nil_append, List.append_nil])

theorem copy_run (s : S) (h : CopyPre s) :
    ∃ u, Exec I armCopy s (copyTrace (s.vg.gpr .x2) (s.vg.gpr .x1)) u ∧
      Preserved s u ∧ Copy (s.vg.gpr .x0) (s.vg.gpr .x2) (s.vg.gpr .x1) s.vg.mem u.vg.mem := by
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
  simp only [BitVec.ofNat_eq_ofNat] at w1 d1 s1
  unfold armCopy
  apply runBlock
  · rw [execBlock_acc]
    arm_run [copyTrace, w0, w1, s0, s1, d0, d1]
    rfl
  · refine ⟨⟨⟨rfl, ?_, ?_⟩, rfl⟩, ?_⟩
    · intro r hr; simp at hr; rcases hr with (_|_|_|_|_|_|_|_|_|_|_) <;> subst r <;> rfl
    · intro r hr; simp at hr; rcases hr with (_|_|_|_|_|_|_|_) <;> subst r <;> rfl
    · apply copy_out
      all_goals
        intro p hp hc
        subst p
        simp only [VSelOp.eval, VG.VectorCrypto.ofVBytes]
        rcases hc with hc|hc <;> simp [hc, show (7 : Fin 31).val = 7 from rfl]
      all_goals exact (show ∀ x y : vec, x ^^^ ((x ^^^ y) &&& 0xffffffffffffffffffffffffffffffff) = y by
        intro x y; bv_decide) _ _

theorem copy_ct : ConstantTime I CopyPre
    (fun s u => s.vg.gpr .x2 = u.vg.gpr .x2 ∧ s.vg.gpr .x1 = u.vg.gpr .x1) armCopy := by
  intro s u _ _ _ _ hs hu hp e f
  rw [(e.det (copy_run s hs).choose_spec.1).1, (f.det (copy_run u hu).choose_spec.1).1,
    hp.1, hp.2]

abbrev src (s : S) := s.vg.gpr .x1
abbrev dst (s : S) := s.vg.gpr .x0
abbrev MessagePre (s : S) := Pre s (src s) (dst s) 512
abbrev maskVec : vec := 0x06810681068106810681068106810681

structure Inv (s : S) (i : Nat) (u : S) : Prop where
  saved : Preserved s u
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  r : u.vg.gpr .x1 = src s
  d : u.vg.gpr .x10 = row (dst s) i + 8
  index : u.vg.gpr .x8 = off i
  half : u.vg.gpr .x9 = 1665
  input : Same ⟨src s,32⟩ s.vg.mem u.vg.mem
  out : Correct (src s) (dst s) s.vg.mem u.vg.mem i

theorem getByte (m : Mem) (a : Addr) : m.read a 1 = m a := by
  simp only [Mem.read]
  exact (show ∀ b : Byte, (0#0 ++ b : Byte) = b by intro b; bv_decide) _

theorem slice (x : vec) {a b : Nat} (h : b + 8 ≤ 16) :
    (x.extractLsb' a 16).extractLsb' b 8 = x.extractLsb' (a+b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [hj, show b + j < 16 by omega, Nat.add_assoc]

/-- A row's coefficients, one halfword at a time from the lowest. -/
def halves (m : Mem) (a : Addr) (x : vec) : Nat → Mem
  | 0 => m
  | k+1 => (halves m a x k).write (a + off (2*k)) 2 (x.extractLsb' (16*k) 16)

theorem halves_eq (m : Mem) (a : Addr) (x : vec) : halves m a x 8 = m.write a 16 x := by
  have step : ∀ k ≤ 8, ∀ y, halves m a x k y =
      if (y - a).toNat < 2*k then x.extractLsb' (8*(y - a).toNat) 8 else m y := by
    intro k
    induction k with
    | zero => intro _ y; simp [halves]
    | succ k ih =>
      intro hk y
      have e : (y - (a + off (2*k))).toNat = ((y - a).toNat + (2^64 - 2*k)) % 2^64 := by
        simp only [off, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have lt := (y - a).isLt
      simp only [halves, Mem.write, ih (by omega) y]
      by_cases c : 2*k ≤ (y - a).toNat ∧ (y - a).toNat < 2*k+2
      · rw [ite_eq_left (by omega), ite_eq_left (by omega),
          show (y - (a + off (2*k))).toNat = (y - a).toNat - 2*k by omega,
          slice _ (by omega), show 16*k + 8*((y - a).toNat - 2*k) = 8*(y - a).toNat by omega]
      · rw [ite_eq_right (by omega)]
        by_cases c' : (y - a).toNat < 2*k
        · rw [ite_eq_left c', ite_eq_left (by omega)]
        · rw [ite_eq_right c', ite_eq_right (by omega)]
  funext y
  rw [step 8 (by decide) y]; rfl

theorem stores (m : Mem) (a : Addr) (x : vec) {y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 16}
    (h0 : y0 = x.extractLsb' (16*0) 16) (h1 : y1 = x.extractLsb' (16*1) 16)
    (h2 : y2 = x.extractLsb' (16*2) 16) (h3 : y3 = x.extractLsb' (16*3) 16)
    (h4 : y4 = x.extractLsb' (16*4) 16) (h5 : y5 = x.extractLsb' (16*5) 16)
    (h6 : y6 = x.extractLsb' (16*6) 16) (h7 : y7 = x.extractLsb' (16*7) 16) :
    (((((((m.write a 2 y0).write (a + 2#64) 2 y1).write (a + 4#64) 2 y2).write (a + 6#64) 2 y3).write
      (a + 8#64) 2 y4).write (a + 10#64) 2 y5).write (a + 12#64) 2 y6).write (a + 14#64) 2 y7 =
      m.write a 16 x := by
  subst_vars
  have h := halves_eq m a x
  simp only [halves, off, Nat.reduceMul, BitVec.add_zero] at h
  exact h

def rowTrace (src dst : Addr) (i : Nat) : List Leak :=
  [src + off i, row dst i, row dst i + 2#64, row dst i + 4#64, row dst i + 6#64, row dst i + 8#64,
    row dst i + 10#64, row dst i + 12#64, row dst i + 14#64].map Leak.addr

theorem bit1 : (1 : Fin 32).val = 1 := rfl
theorem bit2 : (2 : Fin 32).val = 2 := rfl
theorem bit3 : (3 : Fin 32).val = 3 := rfl
theorem bit4 : (4 : Fin 32).val = 4 := rfl
theorem bit5 : (5 : Fin 32).val = 5 := rfl
theorem bit6 : (6 : Fin 32).val = 6 := rfl
theorem back8 : (8 : Fin 257).val = 8 := rfl
theorem back6 : (6 : Fin 257).val = 6 := rfl
theorem back4 : (4 : Fin 257).val = 4 := rfl
theorem back2 : (2 : Fin 257).val = 2 := rfl
theorem half0 : (0 : Fin 4096).val = 0 := rfl
theorem half1 : (1 : Fin 4096).val = 1 := rfl
theorem half2 : (2 : Fin 4096).val = 2 := rfl
theorem half3 : (3 : Fin 4096).val = 3 := rfl

theorem row_run (s : S) (h : MessagePre s) (i : Nat) (hi : i < 32) (u : S) (v : Inv s i u) :
    ∃ z, Exec I (.block armRow) u (rowTrace (src s) (dst s) i) z ∧
      Inv s (i+1) z ∧ I.eval (.flags .ne) z = some (decide (i+1 ≠ 32)) := by
  have load : InRegions (s.vg.rd ++ s.vg.wr) (src s + off i) 1 := by
    rw [h.rd]; exact access (n:=32) (by simp) hi
  have rows : Region.Contains ⟨dst s,512⟩ (row (dst s) i) 16 := contains (by omega)
  have out (k : Nat) (hk : k < 15) : InRegions s.vg.wr (row (dst s) i + off k) 2 := by
    rw [h.wr, row, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact access (n:=512) (by simp) (by omega)
  have o0 : InRegions s.vg.wr (row (dst s) i) 2 := by simpa [off] using out 0 (by decide)
  have o1 : InRegions s.vg.wr (row (dst s) i + 2#64) 2 := out 2 (by decide)
  have o2 : InRegions s.vg.wr (row (dst s) i + 4#64) 2 := out 4 (by decide)
  have o3 : InRegions s.vg.wr (row (dst s) i + 6#64) 2 := out 6 (by decide)
  have o4 : InRegions s.vg.wr (row (dst s) i + 8#64) 2 := out 8 (by decide)
  have o5 : InRegions s.vg.wr (row (dst s) i + 10#64) 2 := out 10 (by decide)
  have o6 : InRegions s.vg.wr (row (dst s) i + 12#64) 2 := out 12 (by decide)
  have o7 : InRegions s.vg.wr (row (dst s) i + 14#64) 2 := out 14 (by decide)
  have b := v.input (src s + off i) (contains hi)
  have a0 (p : Addr) : p + 8#64 - 8#64 = p := by bv_decide
  have a1 (p : Addr) : p + 8#64 - 6#64 = p + 2#64 := by bv_decide
  have a2 (p : Addr) : p + 8#64 - 4#64 = p + 4#64 := by bv_decide
  have a3 (p : Addr) : p + 8#64 - 2#64 = p + 6#64 := by bv_decide
  have a5 (p : Addr) : p + 8#64 + 2#64 = p + 10#64 := by bv_decide
  have a6 (p : Addr) : p + 8#64 + 4#64 = p + 12#64 := by bv_decide
  have a7 (p : Addr) : p + 8#64 + 6#64 = p + 14#64 := by bv_decide
  have d := v.d
  simp only [BitVec.ofNat_eq_ofNat] at d
  have bits (k : Nat) (hk : k < 8) (y : BitVec 16)
      (e : y = if (s.vg.mem (src s + off i)).getLsbD k then 1665 else 0) :
      y = (packed (s.vg.mem (src s + off i))).extractLsb' (16*k) 16 := by
    rw [e]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with (_|_|_|_|_|_|_|_) <;> subst k <;>
      simp only [packed, ofVHalves, Nat.reduceMul] <;> bv_decide
  apply runBlock
  · unfold armRow
    rw [execBlock_acc]
    arm_run [rowTrace, back8, back6, back4, back2, half0, half1, half2, half3, bit1, bit2, bit3, bit4, bit5, bit6, v.rd, v.wr, v.r, d, v.index, v.half,
      load, o0, o1, o2, o3, o4, o5, o6, o7, a0, a1, a2, a3, a5, a6, a7, getByte, b]
    rfl
  · have mem (y : Mem) (e : y = u.vg.mem.write (row (dst s) i) 16 (packed (s.vg.mem (src s + off i)))) :
        Same ⟨src s,32⟩ s.vg.mem y ∧ Correct (src s) (dst s) s.vg.mem y (i+1) := by
      subst e
      exact ⟨v.input.write h.sd rows _, v.out.next hi _ rfl⟩
    refine ⟨⟨⟨⟨v.saved.1.1, ?_, ?_⟩, v.saved.2⟩, rfl, rfl, v.r, ?_, ?_, v.half, ?_, ?_⟩, ?_⟩
    · intro r hr; refine Eq.trans ?_ (v.saved.1.2.1 r hr)
      simp at hr; rcases hr with (_|_|_|_|_|_|_|_|_|_|_) <;> subst r <;> rfl
    · intro r hr; refine Eq.trans ?_ (v.saved.1.2.2 r hr)
      simp at hr; rcases hr with (_|_|_|_|_|_|_|_) <;> subst r <;> rfl
    · change row (dst s) i + 8 + 16 = row (dst s) (i+1) + 8
      rw [row, row, Nat.mul_add, Nat.mul_one, off, off, BitVec.ofNat_add]
      bv_decide
    · exact (BitVec.ofNat_add (n:=64) i 1).symm
    · -- The stores fill the row in order.
      refine (mem _ (stores _ _ _ (bits 0 (by decide) _ ?_) (bits 1 (by decide) _ ?_)
        (bits 2 (by decide) _ ?_) (bits 3 (by decide) _ ?_) (bits 4 (by decide) _ ?_)
        (bits 5 (by decide) _ ?_) (bits 6 (by decide) _ ?_) (bits 7 (by decide) _ ?_))).1
      all_goals bv_decide
    · -- The stores fill the row in order.
      refine (mem _ (stores _ _ _ (bits 0 (by decide) _ ?_) (bits 1 (by decide) _ ?_)
        (bits 2 (by decide) _ ?_) (bits 3 (by decide) _ ?_) (bits 4 (by decide) _ ?_)
        (bits 5 (by decide) _ ?_) (bits 6 (by decide) _ ?_) (bits 7 (by decide) _ ?_))).2
      all_goals bv_decide
    · change some (!(decide (off i + 1 + ~~~(32#64) + 1 = 0))) = _
      have e : off i + 1 + ~~~(32#64) + 1 = off (i+1) - 32 := by
        rw [off, off, BitVec.ofNat_add]; bv_omega
      rw [e]
      have : off (i+1) = 32 ↔ i+1 = 32 := by
        rw [BitVec.toNat_eq]; simp [off]; omega
      simp only [show off (i+1) - 32 = 0 ↔ off (i+1) = 32 by bv_omega, this, ne_eq, decide_not]

/-- The fill's invariant: no row is done, and the loop's registers are set. -/
structure Fill (s u : S) : Prop extends Inv s 0 u where
  dst : u.vg.gpr .x0 = dst s
  mask : u.vg.v .v0 = maskVec

def fills (d : Addr) (xs : List (Fin 16)) : List Leak :=
  xs.flatMap fun k => [.addr (row d (2*k.val)), .addr (row d (2*k.val) + 16)]

/-- The fill every row then overwrites. -/
theorem fill_run (s : S) (h : MessagePre s) (xs : List (Fin 16)) (u : S) (v : Fill s u) :
    ∃ z, execBlock I (xs.map fun k => .stpQ .v0 .v0 .x0 ⟨2*k.val, by omega⟩) u =
      some (z, fills (dst s) xs) ∧ Fill s z := by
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
    let m := (u.vg.mem.write a 16 maskVec).write (a+16) 16 maskVec
    let t : S := { u with vg := { u.vg with mem := m } }
    have vt : Fill s t :=
      { v with input := (v.input.write h.sd p maskVec).write h.sd q maskVec, out := fun _ hj => by omega }
    obtain ⟨z, ez, vz⟩ := ih t vt
    refine ⟨_, execBlock_append_of (a:=[.stpQ .v0 .v0 .x0 ⟨2*k.val, by omega⟩])
        (t₁:=[.addr a,.addr (a+16)]) ?_ ez, vz⟩
    rw [execBlock_acc]
    simp only [a, row, off, BitVec.ofNat_eq_ofNat] at w w'
    arm_run [v.dst, v.mask, w, w']
    rfl

theorem init_run (s : S) (h : MessagePre s) :
    ∃ u, Exec I (.block armInit) s (fills (dst s) (List.finRange 16)) u ∧ Inv s 0 u := by
  unfold armInit
  suffices ∃ u, Exec I (.block [.vg (.movz .w .x9 1665 0), .movZero .x8, .vg (.addImm .x .x10 .x0 8),
      .vg (.vop (.dup .h8 .v0 .x9))]) s [] u ∧ Fill s u by
    obtain ⟨u,e,v⟩ := this
    obtain ⟨z,f,w⟩ := fill_run s h (List.finRange 16) u v
    cases e with
    | block e => exact ⟨_, .block (execBlock_append_of (t₁:=[]) (t₂:=fills (dst s) (List.finRange 16)) e f), w.toInv⟩
  apply runBlock
  · rw [execBlock_acc]
    arm_run [ofVHalves]
    rfl
  · refine ⟨⟨⟨⟨rfl, ?_, ?_⟩, rfl⟩, rfl, rfl, rfl, ?_, rfl, rfl, fun _ _ => rfl, fun _ hj => by omega⟩, rfl, rfl⟩
    · intro r hr; simp at hr; rcases hr with (_|_|_|_|_|_|_|_|_|_|_) <;> subst r <;> rfl
    · intro r hr; simp at hr; rcases hr with (_|_|_|_|_|_|_|_) <;> subst r <;> rfl
    · change s.vg.gpr .x0 + 8 = dst s + off 0 + 8
      rw [show off 0 = 0 from rfl]; simp

def messageTrace (r d : Addr) :=
  fills d (List.finRange 16) ++ iterations (rowTrace r d) 0 31

theorem message_run (s : S) (h : MessagePre s) :
    ∃ z, Exec I armMessage s (messageTrace (src s) (dst s)) z ∧
      Preserved s z ∧ Correct (src s) (dst s) s.vg.mem z.vg.mem 32 := by
  obtain ⟨u,e,v⟩ := init_run s h
  obtain ⟨t,f,w⟩ := loop_run (M:=I) _ (Inv s) (row_run s h) v
  exact ⟨t, .seq e f, w.saved, w.out⟩

theorem message_ct : ConstantTime I MessagePre
    (fun s u => src s = src u ∧ dst s = dst u) armMessage := by
  intro s u _ _ _ _ hs hu hp e f
  rw [(e.det (message_run s hs).choose_spec.1).1, (f.det (message_run u hu).choose_spec.1).1,
    hp.1, hp.2]

end Rind.Rust.Arm
