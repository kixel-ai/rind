module
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.Mem
public import Rind.Aarch64.Asm
public import Rind.S2nSha256
public import RindIsa.AArch64.Sha256Scalar
@[expose] public section

/-! Scalar SHA-256. The working state rotates by one register per round.
Prove the round once for any injective register assignment. The allocation
used in the byte-checked code is a permutation, including at wraparound. -/

open VG VG.AArch64 Rind.AArch64.Sha256Scalar rind.aarch64.asm rind.spec

namespace rind.aarch64.sha256Scalar

set_option maxRecDepth 8000

private def undo (i : Nat) (r : Reg) : Reg :=
  if r.index < 16 then alloc (26 - i) r else alloc (16 - i) r

theorem alloc_injective (i : Nat) (hi : i < 16) : Function.Injective (alloc i) := by
  have h (r : Reg) : ∀ j : Fin 16, undo j (alloc j r) = r := by
    cases r <;> decide +kernel
  exact Function.LeftInverse.injective (g := undo i) (fun r => h r ⟨i, hi⟩)

abbrev W := BitVec 32

/-- The low 32 bits of a register. -/
def word (s : S) (r : Reg) : W := (s.vg.gpr r).setWidth 32

/-- The eight working words in order at the start of the round. -/
def digest (s : S) (r : Reg → Reg) : List W :=
  [word s (r .x20), word s (r .x21), word s (r .x22), word s (r .x23),
   word s (r .x24), word s (r .x25), word s (r .x26), word s (r .x27)]

/-- Read back a–h after the interleaved state update. -/
def rotated (s : S) (r : Reg → Reg) : List W :=
  [word s (r .x27), word s (r .x20), word s (r .x21), word s (r .x22),
   word s (r .x23), word s (r .x24), word s (r .x25), word s (r .x26)]

theorem choice (x y z : W) :
    (y &&& x) ||| (z &&& ~~~x) = s2n.choose x y z := by
  unfold s2n.choose
  ext i hi
  simp
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem majority (x y z : W) :
    ((y ^^^ z) &&& (x ^^^ y)) ^^^ y = s2n.maj x y z := by
  unfold s2n.maj
  ext i hi
  simp
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem narrow (x : W) : (x.setWidth 64).setWidth 32 = x := by simp

/-- The four source words for W[t+16] reside at offsets 1, 2, 10, 15
when the hash consumes W[t+15]. -/
def expand (s : S) (r : Reg → Reg) : W :=
  sha256.smallSigma1 (word s (r .x15)) + word s (r .x10) +
  sha256.smallSigma0 (word s (r .x2)) + word s (r .x1)

set_option maxHeartbeats 2000000 in
/-- Compute one SHA-256 round and expand the next message word. The only
memory access is the unconditional prefetch, even for the final round. -/
theorem lateRound_correct (s : S) (r : Reg → Reg) (hr : Function.Injective r)
    (hp : word s (r .x28) = word s (r .x21) ^^^ word s (r .x22))
    (hl : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr (r .x30)) 4) :
    ∃ u, execBlock I (lateRound r) s = some (u, [.addr (s.vg.gpr (r .x30))]) ∧
      rotated u r = s2n.round (digest s r) (word s (r .x19)) (word s (r .x0)) ∧
      word u (r .x19) = word u (r .x20) ^^^ word u (r .x21) ∧
      word u (r .x28) = s.vg.mem.read (s.vg.gpr (r .x30)) 4 ∧
      u.vg.gpr (r .x30) = s.vg.gpr (r .x30) + 4 ∧
      word u (r .x1) = expand s r ∧ u.vg.mem = s.vg.mem ∧
      Frame s u [] [r .x16, r .x17, r .x19, r .x28, r .x30, r .x23, r .x27,
        r .x1, r .x6, r .x7, r .x8] := by
  unfold word at hp
  apply ex_of_eq
  · rw [execBlock_acc, lateRound]
    a64_run [add, Rind.AArch64.Sha256Scalar.xor, rot, eorRot, VG.AArch64.State.read,
      hr.eq_iff, narrow, hp]
    rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rotated, digest, word, s2n.round, List.getElem!_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, gpr_write,
        gpr_write_w, hr.eq_iff, reduceCtorEq, ↓reduceIte, narrow, choice, majority,
        s2n.hashSigma0, s2n.hashSigma1, BitVec.xor_assoc, List.cons.injEq, and_true, true_and]
      constructor <;> ac_rfl
    · simp only [word, gpr_write, gpr_write_w, hr.eq_iff, reduceCtorEq, ↓reduceIte, narrow]
    · simp only [word, gpr_write, gpr_write_w, hr.eq_iff, reduceCtorEq, ↓reduceIte, narrow]
    · simp only [gpr_write, gpr_write_w, hr.eq_iff, reduceCtorEq, ↓reduceIte]
    · simp only [word, expand, gpr_write_w, ↓reduceIte,
        narrow, sha256.smallSigma0, sha256.smallSigma1]
      ac_rfl
    · a64_out

/-- The four stack words mirror the slots of the register ring modulo four. -/
def slot (sp : Addr) (i : Nat) := sp + BitVec.ofNat 64 (4 * (i % 4))

/-- A table index is a word offset. -/
def ptr (base : Addr) (i : Nat) := base + BitVec.ofNat 64 (4 * i)

theorem ptr_next (b : Addr) (i : Nat) : ptr b i + 4 = ptr b (i + 1) := by
  unfold ptr
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

/-- What the round loop can observe outside the working registers. -/
structure Context (s : S) (sp base : Addr) : Prop where
  stack : s.vg.sp = sp
  aligned : sp.toNat % 16 = 0
  spill : InRegions s.vg.wr sp 16
  constants : InRegions (s.vg.rd ++ s.vg.wr) base 260
  sep : Mem.Sep base 260 sp 16
  k : ∀ j ≤ 64, s.vg.mem.read (ptr base j) 4 = table[j]!

/-- The V registers, frame pointer and access rights are unchanged.
Only the sixteen bytes of spill slots can change in memory. -/
structure Preserved (s u : S) (sp : Addr) : Prop where
  v : u.vg.v = s.vg.v
  fp : u.x29 = s.x29
  rest : others u.vg = others s.vg
  mem : ∀ x, ¬(x - sp).toNat < 16 → u.vg.mem x = s.vg.mem x

theorem Preserved.trans {s u v : S} {sp : Addr} (a : Preserved s u sp) (b : Preserved u v sp) :
    Preserved s v sp :=
  ⟨b.v.trans a.v, b.fp.trans a.fp, b.rest.trans a.rest, fun x h => (b.mem x h).trans (a.mem x h)⟩

theorem mem_sub {a x : Addr} {i n : Nat} (h : (x - (a + BitVec.ofNat 64 i)).toNat < n) :
    (x - a).toNat < i + n := by
  have : (x - a).toNat ≤ (x - (a + BitVec.ofNat 64 i)).toNat + i := by bv_omega
  omega

theorem Context.keep {s u : S} {sp base : Addr} (c : Context s sp base)
    (hp : Preserved s u sp) (hs : u.vg.sp = sp) : Context u sp base := by
  have hr := congrArg (fun t => t.2.1) hp.rest
  have hw := congrArg (fun t => t.2.2.1) hp.rest
  change u.vg.rd = s.vg.rd at hr
  change u.vg.wr = s.vg.wr at hw
  refine ⟨hs, c.aligned, hw.symm ▸ c.spill, by rw [hr, hw]; exact c.constants, c.sep, ?_⟩
  intro j hj
  rw [← c.k j hj]
  apply Mem.read_congr
  intro i hi
  apply hp.mem
  apply c.sep
  have h : ((ptr base j + BitVec.ofNat 64 i) - ptr base j).toNat < 4 := by
    rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hi
  have := mem_sub h
  omega

/-- For round n + 15 the circular schedule holds W[n] through W[n+15].
Before the reload, offsets 5–7 live on the stack. After it, 6–8 do. -/
structure Ring (s : S) (r : Reg → Reg) (sp : Addr) (i n : Nat) (m : List W) (loaded : Bool) : Prop where
  w0 : word s (r .x0) = s2n.msgSchedule m (n + 15)
  w1 : word s (r .x1) = s2n.msgSchedule m n
  w2 : word s (r .x2) = s2n.msgSchedule m (n + 1)
  w3 : word s (r .x3) = s2n.msgSchedule m (n + 2)
  w4 : word s (r .x4) = s2n.msgSchedule m (n + 3)
  w5 : (if loaded then word s (r .x5) else s.vg.mem.read (slot sp (i+1)) 4) = s2n.msgSchedule m (n + 4)
  w6 : s.vg.mem.read (slot sp (i+2)) 4 = s2n.msgSchedule m (n + 5)
  w7 : s.vg.mem.read (slot sp (i+3)) 4 = s2n.msgSchedule m (n + 6)
  w8 : (if loaded then s.vg.mem.read (slot sp i) 4 else word s (r .x8)) = s2n.msgSchedule m (n + 7)
  w9 : word s (r .x9) = s2n.msgSchedule m (n + 8)
  w10 : word s (r .x10) = s2n.msgSchedule m (n + 9)
  w11 : word s (r .x11) = s2n.msgSchedule m (n + 10)
  w12 : word s (r .x12) = s2n.msgSchedule m (n + 11)
  w13 : word s (r .x13) = s2n.msgSchedule m (n + 12)
  w14 : word s (r .x14) = s2n.msgSchedule m (n + 13)
  w15 : word s (r .x15) = s2n.msgSchedule m (n + 14)

structure Round (s : S) (sp base : Addr) (i n : Nat) (m h : List W) (loaded : Bool) : Prop where
  ctx : Context s sp base
  ring : Ring s (alloc i) sp i n m loaded
  hash : digest s (alloc i) = s2n.compressRounds m h (n + 15)
  prev : word s (alloc i .x28) = word s (alloc i .x21) ^^^ word s (alloc i .x22)
  key : word s (alloc i .x19) = table[n + 15]!
  addr : s.vg.gpr (alloc i .x30) = ptr base (n + 16)

def nextReg : Reg → Reg
  | .x0 => .x1 | .x1 => .x2 | .x2 => .x3 | .x3 => .x4
  | .x4 => .x5 | .x5 => .x6 | .x6 => .x7 | .x7 => .x8
  | .x8 => .x9 | .x9 => .x10 | .x10 => .x11 | .x11 => .x12
  | .x12 => .x13 | .x13 => .x14 | .x14 => .x15 | .x15 => .x0
  | .x19 => .x28 | .x28 => .x19
  | .x20 => .x27 | .x21 => .x20 | .x22 => .x21 | .x23 => .x22
  | .x24 => .x23 | .x25 => .x24 | .x26 => .x25 | .x27 => .x26
  | r => r

theorem next_alloc (i : Nat) (hi : i < 16) :
    alloc ((i + 1) % 16) = alloc i ∘ nextReg := by
  funext r
  cases r <;> interval_cases i <;> rfl

theorem table_eq (j : Nat) (hj : j < 64) : table[j]! = s2n.constants[j]! := by
  change (s2n.constants ++ [0])[j]! = _
  simp only [List.getElem!_eq_getElem?_getD,
    List.getElem?_append_left (show j < s2n.constants.length from hj)]

/-- The pipelined round, from the last input round through the sentinel. -/
theorem late_correct {s : S} {sp base : Addr} {i n : Nat} {m h : List W}
    (hi : i < 16) (hn : n ≤ 48) (a : Round s sp base i n m h true) :
    ∃ u, execBlock I (late i) s = some (u, [.addr (ptr base (n+16))]) ∧
      Round u sp base ((i+1)%16) (n+1) m h false ∧ Preserved s u sp := by
  have hr := alloc_injective i hi
  obtain ⟨u, he, hd, hp, hk, ha, hw, hm, hf⟩ :=
    lateRound_correct s _ hr a.prev (by rw [a.addr]; exact InRegions.sub a.ctx.constants _ _ (by omega))
  rw [a.addr] at he hk ha
  have keep : Preserved s u sp :=
    ⟨funext (fun r => hf.v r (by simp)), hf.x29, hf.others, fun x _ => congrFun hm x⟩
  refine ⟨u, he, ⟨a.ctx.keep keep (hf.sp.trans a.ctx.stack), ?_, ?_, ?_, ?_, ?_⟩, keep⟩
  · have same (r : Reg) (h : r ∉ [.x16, .x17, .x19, .x28, .x30, .x23, .x27, .x1, .x6, .x7, .x8]) :
        word u (alloc i r) = word s (alloc i r) := by
      unfold word
      rw [hf.gpr _ (by simpa only [List.mem_cons, List.not_mem_nil, hr.eq_iff] using h)]
    rw [next_alloc i hi]
    constructor
    · rw [show (alloc i ∘ nextReg) .x0 = alloc i .x1 from rfl, hw, expand, a.ring.w15,
        a.ring.w10, a.ring.w2, a.ring.w1]
      exact (s2n.msgSchedule_add16 m n).symm
    · exact (same .x2 (by decide)).trans a.ring.w2
    · exact (same .x3 (by decide)).trans a.ring.w3
    · exact (same .x4 (by decide)).trans a.ring.w4
    · exact (same .x5 (by decide)).trans a.ring.w5
    · have hslot : slot sp (((i+1)%16)+1) = slot sp (i+2) := by
        unfold slot
        congr 3; omega
      simp only [Bool.false_eq_true, ↓reduceIte, hm, hslot]
      exact a.ring.w6
    · have hslot : slot sp (((i+1)%16)+2) = slot sp (i+3) := by
        unfold slot
        congr 3; omega
      simp only [hm, hslot]
      exact a.ring.w7
    · have hslot : slot sp (((i+1)%16)+3) = slot sp i := by
        unfold slot
        congr 3; omega
      simp only [hm, hslot]
      exact a.ring.w8
    · exact (same .x9 (by decide)).trans a.ring.w9
    · exact (same .x10 (by decide)).trans a.ring.w10
    · exact (same .x11 (by decide)).trans a.ring.w11
    · exact (same .x12 (by decide)).trans a.ring.w12
    · exact (same .x13 (by decide)).trans a.ring.w13
    · exact (same .x14 (by decide)).trans a.ring.w14
    · exact (same .x15 (by decide)).trans a.ring.w15
    · exact (same .x0 (by decide)).trans a.ring.w0
  · rw [next_alloc i hi]
    change rotated u (alloc i) = s2n.compressRounds m h (n + 15 + 1)
    rw [hd, a.hash, a.key, table_eq _ (by omega), a.ring.w0]
    rfl
  · rw [next_alloc i hi]
    exact hp
  · rw [next_alloc i hi]
    exact hk.trans (a.ctx.k _ (by omega))
  · rw [next_alloc i hi]
    exact ha.trans (ptr_next _ _)

theorem slot_sep (sp : Addr) (i j : Nat) (h : i%4 ≠ j%4) :
    Mem.Sep (slot sp i) 4 (slot sp j) 4 := by
  intro x hx hy
  unfold slot at hx hy
  have ha : i%4 < 4 := by omega
  have hb : j%4 < 4 := by omega
  generalize i % 4 = a at *
  generalize j % 4 = b at *
  bv_omega

theorem read_self (m : Mem) (a : Addr) (v : W) : (m.write a 4 v).read a 4 = v := by
  simpa only [Mem.readW, Mem.writeW, BitVec.setWidth_eq] using Mem.readW_writeW_self32 m a v

private def reload (i : Nat) : List Ins :=
  [.ldrFrame .w (alloc i .x5) .sp ⟨(i+1)%4, by omega⟩,
   .strFrame .w (alloc i .x8) .sp ⟨i%4, by omega⟩]

private theorem reload_correct {s : S} {sp base : Addr} {i n : Nat} {m h : List W}
    (hi : i < 16) (a : Round s sp base i n m h false) :
    ∃ u, execBlock I (reload i) s = some (u, [.addr (slot sp (i+1)), .addr (slot sp i)]) ∧
      Round u sp base i n m h true ∧ Preserved s u sp := by
  have hr := alloc_injective i hi
  have hl : InRegions (s.vg.rd ++ s.vg.wr) (slot sp (i+1)) 4 := by
    obtain ⟨r, hr, hc⟩ := InRegions.sub a.ctx.spill (4*((i+1)%4)) 4 (by omega)
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  have hw : InRegions s.vg.wr (slot sp i) 4 := InRegions.sub a.ctx.spill _ _ (by omega)
  let u : S := {s with vg := (setMem
    (s.vg.write .w (alloc i .x5) (s.vg.mem.read (slot sp (i+1)) 4))
    (s.vg.mem.write (slot sp i) 4 (word s (alloc i .x8))))}
  have keep : Preserved s u sp := by
    refine ⟨rfl, rfl, rfl, fun x hx => Mem.write_apply fun hh => hx ?_⟩
    have := mem_sub hh
    omega
  refine ⟨u, ?_, ⟨a.ctx.keep keep a.ctx.stack, ?_, ?_, ?_, ?_, ?_⟩, keep⟩
  · rw [execBlock_acc, reload]
    unfold slot at hl hw
    a64_run [Rind.AArch64.FrameBase.addr, Rind.AArch64.FrameBase.aligned,
      a.ctx.stack, a.ctx.aligned, show (Rind.AArch64.FrameBase.sp == .fp) = false by decide, Bool.false_or, beq_self_eq_true, Size.bytes,
      VG.AArch64.State.read, hr.eq_iff, BitVec.setWidth_eq]
    rfl
  · have same (r : Reg) (h : r ≠ .x5) : word u (alloc i r) = word s (alloc i r) := by
      simp only [word, u, gpr_setMem, gpr_write_w, hr.eq_iff, h, ↓reduceIte]
    constructor
    · exact (same _ (by decide)).trans a.ring.w0
    · exact (same _ (by decide)).trans a.ring.w1
    · exact (same _ (by decide)).trans a.ring.w2
    · exact (same _ (by decide)).trans a.ring.w3
    · exact (same _ (by decide)).trans a.ring.w4
    · simp only [word, u, gpr_setMem, gpr_write_w, ↓reduceIte, narrow]
      exact a.ring.w5
    · exact (Mem.read_write_sep (slot_sep sp (i+2) i (by omega)) (by decide)).trans a.ring.w6
    · exact (Mem.read_write_sep (slot_sep sp (i+3) i (by omega)) (by decide)).trans a.ring.w7
    · exact (read_self _ _ _).trans a.ring.w8
    · exact (same _ (by decide)).trans a.ring.w9
    · exact (same _ (by decide)).trans a.ring.w10
    · exact (same _ (by decide)).trans a.ring.w11
    · exact (same _ (by decide)).trans a.ring.w12
    · exact (same _ (by decide)).trans a.ring.w13
    · exact (same _ (by decide)).trans a.ring.w14
    · exact (same _ (by decide)).trans a.ring.w15
  · simpa only [digest, word, u, gpr_setMem, gpr_write_w, hr.eq_iff, reduceCtorEq, ↓reduceIte] using a.hash
  · simpa only [word, u, gpr_setMem, gpr_write_w, hr.eq_iff, reduceCtorEq, ↓reduceIte] using a.prev
  · simpa only [word, u, gpr_setMem, gpr_write_w, hr.eq_iff, reduceCtorEq, ↓reduceIte] using a.key
  · simpa only [u, gpr_setMem, gpr_write_w, hr.eq_iff, reduceCtorEq, ↓reduceIte] using a.addr

/-- Addresses for the first j rounds of one pass. -/
def passTrace (sp base : Addr) (n j : Nat) : List Leak :=
  (List.range j).flatMap fun i =>
    [.addr (slot sp (i+1)), .addr (slot sp i), .addr (ptr base (n+i+16))]

private theorem pass_correct {s : S} {sp base : Addr} {m h : List W} {n : Nat}
    (a : Round s sp base 0 n m h false) (hn : n ≤ 33) (j : Nat) (hj : j ≤ 16) :
    ∃ u, execBlock I ((List.range j).flatMap step) s = some (u, passTrace sp base n j) ∧
      Round u sp base (j%16) (n+j) m h false ∧ Preserved s u sp := by
  induction j with
  | zero => exact ⟨s, rfl, a, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨v, hv, av, pv⟩ := ih (by omega)
    rw [Nat.mod_eq_of_lt hj] at av
    obtain ⟨w, hw, aw, pw⟩ := reload_correct hj av
    obtain ⟨u, hu, au, pu⟩ := late_correct hj (by omega) aw
    have hs : execBlock I (step j) v = some (u, [.addr (slot sp (j+1)), .addr (slot sp j),
        .addr (ptr base (n+j+16))]) := execBlock_append_of hw hu
    refine ⟨u, ?_, au, pv.trans (pw.trans pu)⟩
    simp only [passTrace, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact execBlock_append_of hv hs

/-- The loop reads K[32], K[48], K[64] before testing w19. -/
def trace (sp base : Addr) : List Leak :=
  loopTrace (fun n => passTrace sp base n 16) 16 1 2

/-- Rounds 16–63. Two taken branches, then exit on the zero sentinel.
The trace depends only on the stack and constant table addresses. -/
theorem inner_correct {s : S} {sp base : Addr} {m h : List W}
    (a : Round s sp base 0 1 m h false) :
    ∃ u, Exec I inner s (trace sp base) u ∧
      Round u sp base 0 49 m h false ∧ Preserved s u sp := by
  let inv := fun n u => Round u sp base 0 n m h false ∧ Preserved s u sp
  let go := fun n : Nat => table[n+31]! != 0
  apply loop_ok inv (· ≤ 33) go (fun n => passTrace sp base n 16) 16 _ 2 1 s
  · exact ⟨a, rfl, rfl, rfl, fun _ _ => rfl⟩
  · intro i hi; omega
  · intro i hi; interval_cases i <;> decide +kernel
  · decide +kernel
  · intro n v hv hn
    obtain ⟨u, hu, au, pu⟩ := pass_correct hv.1 hn 16 le_rfl
    refine ⟨u, .block hu, ?_, au, hv.2.trans pu⟩
    change some (word u .x19 != 0) = some (table[n+31]! != 0)
    exact congrArg (fun x : W => some (x != 0)) au.key

/-- Public inputs for the inner loop. Message, working hash and spill
contents may differ arbitrarily between the two executions. -/
theorem inner_constant_time (sp base : Addr) :
    ConstantTime I (fun s => ∃ m h, Round s sp base 0 1 m h false) (fun _ _ => True) inner := by
  rintro s v t t' u u' ⟨_, _, hs⟩ ⟨_, _, hv⟩ _ es ev
  obtain ⟨_, e, _⟩ := inner_correct hs
  obtain ⟨_, e', _⟩ := inner_correct hv
  exact (es.det e).1.trans (e'.det ev).1

end rind.aarch64.sha256Scalar

/-- info: 'rind.aarch64.sha256Scalar.inner_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.sha256Scalar.inner_correct

/-- info: 'rind.aarch64.sha256Scalar.inner_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.sha256Scalar.inner_constant_time
