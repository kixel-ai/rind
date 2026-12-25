module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.KeccakRound
public import Rind.X86_64.KeccakWordsProof
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
@[expose] public section

/-!
# `permute8`

It runs `KeccakLanes.round` 24 times on eight states in ZMM registers. `KeccakRound` proves the round
on terms, and `run_ops` that each register holds its term's value in all eight states.
`KeccakWords.run` follows the loads before the rounds and the stores after.
-/

open VG VG.X86_64 Rind.X86_64.KeccakLanes rind.spec rind.x86_64.asm rind.x86_64.taint
open rind.x86_64.keccakWords (Bufs W run Ctx Rel run_sound add_ofNat inRegions_left inRegions_right eval_ne)
open VG.Proof.Bignum.X86_64.Ifma (qz qz_setVz vi)
open VG.Proof.Sha3.X86_64.X4R (qword_tern96 ternlogD2 qword_ror)

namespace rind.x86_64.keccakLanes

/-! ## The round constants -/

/-- Four 64-bit elements as half a ZMM register holds them, element 0 lowest. -/
def pack (f : Nat → BitVec 64) : BitVec 256 := (f 3 ++ f 2) ++ (f 1 ++ f 0)

theorem pack_lo (f : Nat → BitVec 64) : (pack f).extractLsb' 0 128 = f 1 ++ f 0 :=
  BitVec.extractLsb'_append_eq_right

theorem pack_hi (f : Nat → BitVec 64) : (pack f).extractLsb' 128 128 = f 3 ++ f 2 :=
  BitVec.extractLsb'_append_eq_left

theorem pack_congr {f g : Nat → BitVec 64} (h : ∀ i < 4, f i = g i) : pack f = pack g := by
  simp only [pack, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem pack_extract (v : BitVec 256) : v = pack fun i => v.extractLsb' (64 * i) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> split <;> (simp (disch := omega) only [decide_eq_true, Bool.true_and]; congr 1; omega)

theorem word_of {mem : Mem} {a : Addr} (h : words mem a = constants) {i : Nat} (hi : i < 96) :
    mem.readW (a + BitVec.ofNat 64 (8 * i)) 64 = constants[i]! := by
  have := congrArg (·[i]!) h
  simp only [words] at this
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi] at this
  exact this

def rcs (j : Nat) : BitVec 64 := keccakRoundConstants[j]!

theorem rc_words : ∀ j < 24, ∀ i < 4, constants[4 * j + i]! = rcs j := by decide

/-- The 32 bytes round `j` broadcasts. -/
theorem read_rc {mem : Mem} {a : Addr} (h : words mem a = constants) {j : Nat} (hj : j < 24) :
    mem.readW (a + BitVec.ofNat 64 (32 * j)) 256 = pack fun _ => rcs j := by
  rw [pack_extract (mem.readW _ 256)]
  refine pack_congr fun i hi => ?_
  rw [show 64 * i = 8 * (8 * i) by omega, readW_extract _ _ (k := 8 * i) (n := 8) (by omega), add_ofNat,
    show 32 * j + 8 * i = 8 * (4 * j + i) by omega]
  exact (word_of h (by omega)).trans (rc_words j hj i hi)

/-! ## The machine -/

theorem v_inj : ∀ r < 32, ∀ d < 32, v r = v d → r = d := by decide

/-- Register `d` with lanes `F`. -/
def put (g : VG.X86_64.State) (d : Nat) (F : Nat → BitVec 128) : VG.X86_64.State :=
  g.setVz (v d) (F 0) (F 1) (F 2) (F 3)

theorem qz_put (g : VG.X86_64.State) {d r : Nat} (hd : d < 32) (hr : r < 32) (F : Nat → BitVec 128)
    {j : Nat} (hj : j < 8) :
    qz (put g d F) (v r) j = if r = d then qword (F (j / 2)) (j % 2) else qz g (v r) j := by
  have e : (v r = v d) = (r = d) := propext ⟨v_inj r hr d hd, fun h => h ▸ rfl⟩
  rw [put, qz_setVz _ _ _ F hj]
  simp only [e]

/-- What a round's vector instructions leave alone. -/
structure Quiet (s t : S) : Prop where
  gpr : t.vg.gpr = s.vg.gpr
  mem : t.vg.mem = s.vg.mem
  other : other t = other s

theorem quiet_put (s : S) (d : Nat) (F : Nat → BitVec 128) : Quiet s { s with vg := put s.vg d F } := by
  simp only [put]; cases v d <;> exact ⟨rfl, rfl, rfl⟩

/-- The lanes an instruction writes, `k` being the 256 bits at RSI. -/
def Op.lanes (g : VG.X86_64.State) (k : BitVec 256) : Op → Nat → BitVec 128
  | .mov _ a, i => g.vz (v a) i
  | .xor _ a b, i => XBinOp.eval .pxor (g.vz (v a) i) (g.vz (v b) i)
  | .xor3 d a b, i => ternlog (g.vz (v d) i) (g.vz (v a) i) (g.vz (v b) i) 0x96
  | .chi d a b, i => ternlog (g.vz (v d) i) (g.vz (v a) i) (g.vz (v b) i) 0xD2
  | .ror _ a n, i => rorQwords (g.vz (v a) i) (BitVec.ofNat 8 n)
  | .rc _, i => k.extractLsb' (128 * (i % 2)) 128

theorem ea_rsi (g : VG.X86_64.State) : g.ea (m .rsi 0) = g.gpr .rsi := by
  simp [State.ea, m]

theorem exec_op (op : Op) (s : S) {k : BitVec 256} (hk : s.vg.load256 (s.vg.gpr .rsi) = some k) :
    Rind.X86_64.exec op.instr s = some { s with vg := put s.vg (Op.dst op) (Op.lanes s.vg k op) } := by
  cases op with
  | rc d =>
    change ((s.vg.load256 (s.vg.ea (m .rsi 0))).map _).map _ = _
    rw [ea_rsi, hk]
    rfl
  | _ => rfl

theorem rotateRight_eq (x : BitVec 64) {n : Nat} (h0 : 0 < n) (h : n < 64) : x.rotateRight n = x.rotateLeft (64 - n) := by
  rw [BitVec.rotateRight_def, BitVec.rotateLeft_def, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega),
    show 64 - (64 - n) = n by omega, BitVec.or_comm]

theorem qword_pack (c : BitVec 64) (i : Nat) {q : Nat} (hq : q < 2) :
    qword ((pack fun _ => c).extractLsb' (128 * (i % 2)) 128) q = c := by
  have : (pack fun _ => c).extractLsb' (128 * (i % 2)) 128 = c ++ c := by
    rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with h | h <;> rw [h]
    · exact pack_lo fun _ => c
    · exact pack_hi fun _ => c
  rw [this]
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · exact VG.Proof.Sha3.X86_64.X4.qword_app0 ..
  · exact VG.Proof.Sha3.X86_64.X4.qword_app1 ..

/-- Each state's lanes are the values of the terms `e`, given `L`'s. -/
def Holds (L : Nat → Nat → BitVec 64) (c : BitVec 64) (e : Nat → T) (s : S) : Prop :=
  ∀ r < 32, ∀ j < 8, qz s.vg (v r) j = (e r).eval (L j) c

theorem op_val {L : Nat → Nat → BitVec 64} {c : BitVec 64} {e : Nat → T} {s : S}
    (h : Holds L c e s) {op : Op} (ok : Op.ok op = true) {j : Nat} (hj : j < 8) :
    qword (Op.lanes s.vg (pack fun _ => c) op (j / 2)) (j % 2) = (Op.term e op).eval (L j) c := by
  have hq : j % 2 < 2 := Nat.mod_lt _ (by decide)
  have R (r : Nat) (hr : r < 32) : qword (s.vg.vz (v r) (j / 2)) (j % 2) = (e r).eval (L j) c := h r hr j hj
  cases op <;> simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at ok <;>
    simp only [Op.lanes, Op.term, T.eval]
  · exact R _ ok.2
  · rw [XBinOp.eval, VG.Proof.Sha3.X86_64.X4R.qword_xor, R _ ok.1.2, R _ ok.2]
  · rw [qword_tern96, R _ ok.1.1, R _ ok.1.2, R _ ok.2]
  · rw [ternlogD2, VG.Proof.Sha3.X86_64.X4R.qword_xor, R _ ok.1.1, BitVec.xor_comm, ← R _ ok.1.2, ← R _ ok.2]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [qword, hi, show 64 * (j % 2) + i < 128 by omega]
  · rename_i d a n
    rw [qword_ror _ _ hq, R _ ok.1.1.2, show (BitVec.ofNat 8 n).toNat % 64 = n by simp; omega]
    exact rotateRight_eq _ ok.1.2 ok.2
  · exact qword_pack c _ hq

/-- The round's instructions do what their terms say. -/
theorem run_ops {L : Nat → Nat → BitVec 64} {c : BitVec 64} :
    ∀ (ops : List Op) (e : Nat → T) (s : S), ops.all Op.ok = true → Holds L c e s →
      s.vg.load256 (s.vg.gpr .rsi) = some (pack fun _ => c) →
      ∃ t tr, execBlock I (ops.map Op.instr) s = some (t, tr) ∧ Quiet s t ∧ Holds L c (runT e ops) t
  | [], e, s, _, h, _ => ⟨s, [], rfl, ⟨rfl, rfl, rfl⟩, h⟩
  | op :: ops, e, s, ok, h, hk => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have hx := exec_op op s hk
    have q := quiet_put s (Op.dst op) (Op.lanes s.vg (pack fun _ => c) op)
    have hd : Op.dst op < 32 := by
      have := ok.1
      cases op <;> simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at this <;> simp only [Op.dst] <;> omega
    have h' : Holds L c (set e (Op.dst op) (Op.term e op))
        { s with vg := put s.vg (Op.dst op) (Op.lanes s.vg (pack fun _ => c) op) } := by
      intro r hr j hj
      rw [qz_put s.vg hd hr _ hj]
      simp only [set, Bool.cond_eq_ite, Nat.beq_eq]
      split
      · exact op_val h ok.1 hj
      · exact h r hr j hj
    have ho := q.other
    simp only [other, Prod.mk.injEq] at ho
    have hg : (put s.vg (Op.dst op) (Op.lanes s.vg (pack fun _ => c) op)).gpr = s.vg.gpr := q.gpr
    have hm : (put s.vg (Op.dst op) (Op.lanes s.vg (pack fun _ => c) op)).mem = s.vg.mem := q.mem
    obtain ⟨t, tr, ht, q', hh⟩ := run_ops ops _ _ ok.2 h' (by
      rw [← hk]
      simp only [State.load256, hg, hm, ho.1, ho.2.1])
    refine ⟨t, (Rind.X86_64.addrs op.instr s).map Leak.addr ++ tr, ?_,
      ⟨q'.gpr.trans q.gpr, q'.mem.trans q.mem, q'.other.trans q.other⟩, hh⟩
    simp only [List.map_cons, execBlock, hx, ht, Option.map_some]

/-! ## 24 rounds -/

/-- State `j`'s lanes, after some rounds, in registers 0 to 24. -/
def InRegs (L : Nat → List (BitVec 64)) (s : S) : Prop :=
  ∀ k < 25, ∀ j < 8, qz s.vg (v k) j = (L j)[k]!

/-- After `j` rounds on the entry `e`'s states `S0`. -/
structure Inv (e : S) (S0 : Nat → List (BitVec 64)) (j : Nat) (s : S) : Prop where
  gpr : ∀ r, r ∉ [.rax, .rsi] → s.vg.gpr r = e.vg.gpr r
  other : other s = other e
  mem : s.vg.mem = e.vg.mem
  rax : s.vg.gpr .rax = BitVec.ofNat 64 (24 - j)
  rsi : s.vg.gpr .rsi = e.vg.gpr .rsi + BitVec.ofNat 64 (32 * j)
  regs : InRegs (fun i => keccak j (S0 i)) s

theorem sub_rax (j : Nat) (hj : j < 24) :
    (((BitVec.ofNat 64 (24 - j)).setWidth 32 - (1#32)).setWidth 64 = BitVec.ofNat 64 (23 - j)) ∧
      ((((BitVec.ofNat 64 (24 - j)).setWidth 32 - (1#32)) == 0) = decide (j = 23)) := by
  interval_cases j <;> decide

theorem length_keccak (n : Nat) (l : List (BitVec 64)) (h : l.length = 25) : (keccak n l).length = 25 := by
  cases n with
  | zero => exact h
  | succ n => simp [keccak, keccakRound, keccakRoundWith]

theorem map_range_get (l : List (BitVec 64)) (h : l.length = 25) : (List.range 25).map (fun k => l[k]!) = l := by
  apply List.ext_getElem (by simp [h])
  intro n h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  exact getElem!_pos l n (by omega)

theorem permute_pass {e s : S} {S0 : Nat → List (BitVec 64)} (he : PermutePre e)
    (hS : ∀ i, (S0 i).length = 25) {j : Nat} (hj : j < 24) (h : Inv e S0 j s) :
    ∃ s' tr, Exec I (.block pass) s tr s' ∧
      Rind.X86_64.isa.eval (.vg .ne) s' = some (decide (j + 1 < 24)) ∧ Inv e S0 (j + 1) s' := by
  have ho := h.other
  simp only [keccakLanes.other, Prod.mk.injEq] at ho
  have hk : s.vg.load256 (s.vg.gpr .rsi) = some (pack fun _ => rcs j) := by
    have hin : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi) 32 := by
      rw [h.rsi, ho.1, he.rd]
      exact inRegions_left (inRegions_sub (len := 768) ⟨_, List.mem_singleton_self _, by simp [Region.Contains]⟩ (by omega))
    simp only [State.load256, hin, ↓reduceIte, Option.some.injEq]
    rw [h.rsi, h.mem]
    exact read_rc he.table hj
  obtain ⟨t, tr, ht, q, hh⟩ := run_ops (L := fun i k => qz s.vg (v k) i) (c := rcs j) round .lane s round_ok
    (fun r _ i _ => rfl) hk
  obtain ⟨hrax, hzf⟩ := sub_rax j hj
  let x := t.vg.gpr .rsi + (32#32).signExtend 64
  let t₁ : S := { t with vg := (arithFlags t.vg x (2 ^ 64 ≤ (t.vg.gpr .rsi).toNat + ((32#32).signExtend 64).toNat)
    (addOverflow (t.vg.gpr .rsi) ((32#32).signExtend 64) x)).setReg .rsi x }
  let a := (t₁.vg.gpr .rax).setWidth 32
  let y := a - 1#32
  let u : S := { t₁ with vg := (arithFlags t₁.vg y (a.toNat < (1#32).toNat) (subOverflow a 1#32 y)).setReg32 .rax y }
  have hax : t₁.vg.gpr .rax = BitVec.ofNat 64 (24 - j) := by
    show t.vg.gpr .rax = _
    rw [q.gpr]; exact h.rax
  refine ⟨u, tr ++ ([] ++ []), .block ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Rind.X86_64.KeccakLanes.pass, rind.asm.execBlock_append, ht]; rfl
  · rw [eval_ne]
    simp only [u, State.setReg32, State.setReg, arithFlags, State.setFlags, y, a, hax, hzf, Option.map_some,
      Option.some.injEq]
    rw [← decide_not]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [← h.gpr r (by simp [hr]), ← q.gpr]
    simp [u, t₁, State.setReg32, State.setReg, hr]
  · exact q.other.trans h.other
  · exact q.mem.trans h.mem
  · simp only [u, State.setReg32, State.setReg, ↓reduceIte, y, a, hax]
    rw [hrax]; congr 1; omega
  · show x = _
    simp only [x]
    rw [q.gpr, h.rsi, show (32#32).signExtend 64 = BitVec.ofNat 64 32 by decide, add_ofNat]
    congr 2
  · intro k hk' i hi
    have hr := round_run
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hr
    refine (hh k (by omega) i hi).trans ?_
    rw [hr k hk', outT_eval _ _ hk']
    have : (List.range 25).map (fun k => qz s.vg (v k) i) = keccak j (S0 i) := by
      rw [← map_range_get _ (length_keccak j _ (hS i))]
      exact List.map_congr_left fun k hk => h.regs k (List.mem_range.mp hk) i hi
    rw [this]; rfl

/-! ## The loads and stores -/

/-- The buffers of the loads, and of the stores. -/
def inBufs : Bufs := ⟨.rdi, .rdi, 200, 0⟩
def outBufs : Bufs := ⟨.rdi, .rdi, 0, 200⟩

/-- Whether the loads leave row `k` in register `k`. -/
def loaded : Bool :=
  match run inBufs keccakWords.init loads with
  | some σ => (List.range 25).all fun k => (List.range 8).all fun j => σ.reg (vi (v k)) j == .src (8 * k + j)
  | none => false

/-- Whether the stores write register `k` to row `k`. -/
def stored : Bool :=
  match run outBufs keccakWords.init stores with
  | some σ => (List.range 25).all fun k => (List.range 8).all fun j =>
      σ.out (8 * k + j) == some (.reg (vi (v k)) j)
  | none => false

set_option maxRecDepth 100000 in
theorem loaded_checked : loaded = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem stored_checked : stored = true := by decide +kernel

/-- The states at RDI. -/
def states (e : S) (j : Nat) : List (BitVec 64) := state (rows e.vg.mem (e.vg.gpr .rdi) 8 25) j

theorem length_states (e : S) (j : Nat) : (states e j).length = 25 := by simp [states, state]

theorem states_get {e : S} {j k : Nat} (hj : j < 8) (hk : k < 25) :
    (states e j)[k]! = e.vg.mem.readW (e.vg.gpr .rdi + BitVec.ofNat 64 (8 * (8 * k + j))) 64 := by
  have : (states e j)[k]! = ((rows e.vg.mem (e.vg.gpr .rdi) 8 25)[k]!)[j]! := by
    simp [states, state, List.getElem!_eq_getElem?_getD, hk]
  rw [this]
  exact rows_get _ _ hk hj

theorem setup {e : S} (he : PermutePre e) :
    ∃ s tr, execBlock I (loads ++ [.vg (.mov32 .rax (.imm 24))]) e = some (s, tr) ∧ Inv e (states e) 0 s := by
  have h := loaded_checked
  unfold loaded at h
  split at h
  · rename_i σ er
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have ctx : Ctx inBufs e := {
      srcIn := fun _ => inRegions_right ⟨_, by rw [he.wr]; exact List.mem_singleton_self _, by simp [Region.Contains, inBufs]⟩
      dstIn := fun h => absurd h (by simp [inBufs])
      apart := fun x _ hy => by simp [Region.Contains, Bufs.dst, inBufs] at hy
      small := by decide
      notRax := by decide }
    obtain ⟨t, tr, ht, R⟩ := run_sound ctx _ _ σ e (Rel.init _ e) er
    have key := R.eq
    refine ⟨{ t with vg := t.vg.setReg32 .rax 24#32 }, tr ++ [], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rind.asm.execBlock_append, ht]; rfl
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [← R.gpr hr.1]
      simp [State.setReg32, State.setReg, hr]
    · show keccakLanes.other t = _
      rw [← key]; rfl
    · funext a
      exact R.mem a (by simp [Region.Contains, Bufs.dst, inBufs])
    · simp [State.setReg32, State.setReg]
    · simp only [State.setReg32, State.setReg, reduceCtorEq, ↓reduceIte]
      rw [R.gpr (by decide)]; simp
    · intro k hk j hj
      show qz t.vg (v k) j = (states e j)[k]!
      rw [R.reg _ j hj, h k hk j hj, states_get hj hk]
      rfl
  · cases h

theorem finish {e s : S} {S0 : Nat → List (BitVec 64)} (he : PermutePre e) (hi : Inv e S0 24 s) :
    ∃ u tr, execBlock I (stores ++ [.vg (.vop .vzeroupper)]) s = some (u, tr) ∧ Frame [.rax, .rsi] 1600 e u ∧
      ∀ k < 25, (rows u.vg.mem (e.vg.gpr .rdi) 8 25)[k]! =
        (List.range 8).map fun j => (keccak 24 (S0 j))[k]! := by
  have h := stored_checked
  unfold stored at h
  split at h
  · rename_i σ er
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have hdi : s.vg.gpr .rdi = e.vg.gpr .rdi := hi.gpr _ (by decide)
    have hoth := hi.other
    simp only [keccakLanes.other, Prod.mk.injEq] at hoth
    have ctx : Ctx outBufs s := {
      srcIn := fun h => absurd h (by simp [outBufs])
      dstIn := fun _ => ⟨_, by rw [hoth.2.1, he.wr]; exact List.mem_singleton_self _, by
        simp [Region.Contains, outBufs, hdi]⟩
      apart := fun x hx _ => by simp [Region.Contains, Bufs.src, outBufs] at hx
      small := by decide
      notRax := by decide }
    obtain ⟨t, tr, ht, R⟩ := run_sound ctx _ _ σ s (Rel.init _ s) er
    have key := R.eq
    refine ⟨{ t with vg := { t.vg with ymmHi := fun _ => 0, zmmHi := fun _ => 0 } }, tr ++ [], ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [rind.asm.execBlock_append, ht]; rfl
    · intro r hr
      have := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      exact (R.gpr this.1).trans (hi.gpr r hr)
    · refine Eq.trans ?_ hi.other
      show keccakLanes.other t = _
      rw [← key]; rfl
    · intro x hx
      have hx := hx _ (List.mem_singleton_self _)
      refine (R.mem x fun hc => hx ?_).trans (by rw [hi.mem])
      simpa only [Region.Contains, Bufs.dst, outBufs, hdi] using hc
    · intro k hk
      rw [rows, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
      simp only [Option.map_some, Option.getD_some]
      apply List.map_congr_left
      intro j hj
      have hj := List.mem_range.mp hj
      have hout := (R.out _ _ (h k hk j hj)).2
      rw [show s.vg.gpr outBufs.db = e.vg.gpr .rdi from hdi] at hout
      refine hout.trans ?_
      rw [W.eval, VG.Proof.Bignum.X86_64.Ifma.vreg_vi]
      exact hi.regs k hk j hj
  · cases h

/-! ## The block -/

theorem permute8_run {e : S} (he : PermutePre e) : ∃ tr u, Exec I permute8 e tr u ∧ Permuted e u := by
  obtain ⟨s, tr₁, e₁, h₀⟩ := setup he
  obtain ⟨t, tr₂, e₂, h₁⟩ := loop_run (Inv e (states e)) (· < 24) (fun j => decide (j + 1 < 24))
    (fun j s hi hj => permute_pass he (length_states e) hj hi) 23 0 s h₀ (fun i hi => by omega)
    (fun i hi => by simp; omega) (by decide)
  obtain ⟨u, tr₃, e₃, hf, hv⟩ := finish he h₁
  exact ⟨_, u, .seq (.block e₁) (.seq e₂ (.block e₃)), hf, hv⟩

set_option maxRecDepth 100000 in
theorem permute8_checked : (check [] permute8 entry).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem initial_table (dst : Nat) :
    words (initial 768 dst).vg.mem ((initial 768 dst).vg.gpr .rsi) = constants := by
  show words (initial 768 0).vg.mem 0 = _
  decide +kernel

theorem permute8_correct :
    (∀ s, PermutePre s → ∃ tr u, Exec I permute8 s tr u ∧ Permuted s u) ∧
      ConstantTime I PermutePre Public permute8 ∧ ∃ s, PermutePre s :=
  ⟨fun _ => permute8_run, ct permute8_checked _, _, initial_pre (by decide) (by decide), initial_table _⟩

/-- info: 'rind.x86_64.keccakLanes.permute8_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms permute8_correct

end rind.x86_64.keccakLanes
