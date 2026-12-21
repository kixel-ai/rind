module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.KeccakPermuteLoop
public import Rind.X86_64.KeccakPermuteCt
public import Rind.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Avx
@[expose] public section

/-!
# `sha3_keccak4x_avx2::permute`

The block takes the caller's 25 vectors at RDI and `CONSTANTS` at R8,
reserves and aligns 800 bytes of stack below RSP, runs the 24 rounds
(`rounds`), and restores RSP from R11. Its first five vectors are then those
of the four permuted states.
-/

open VG VG.X86_64 Rind.X86_64.KeccakPermute rind.spec rind.x86_64.asm

namespace rind.x86_64.keccakPermute

/-- State `i`'s lanes: element `i` of each vector. -/
def lanesOf (v : List (BitVec 256)) (i : Nat) : List (BitVec 64) :=
  (List.range 25).map fun k => (v[k]!).extractLsb' (64 * i) 64

/-- Rust's entry: the caller's vectors writable, the constants readable, the
two apart, and room below RSP apart from both. -/
structure Pre (s : S) : Prop where
  rd : s.vg.rd = [bufK s]
  wr : s.vg.wr = [⟨s.vg.gpr .rsp, 0⟩, bufA s]
  room : s.lo.toNat + 832 ≤ (s.vg.gpr .rsp).toNat
  sepA : (tmp s).Disjoint (bufA s)
  sepK : (tmp s).Disjoint (bufK s)
  sepAK : (bufK s).Disjoint (bufA s)
  table : words s.vg.mem (s.vg.gpr .r8) = constants

/-- The declared clobbers, the stack restored, memory written only in the
caller's vectors and below RSP, and the first five vectors those of the four
permuted states. -/
structure Post (s u : S) : Prop where
  gpr : ∀ r, r ∉ [.rax, .rdx, .rsi, .rdi, .r11] → u.vg.gpr r = s.vg.gpr r
  other : other u = other s
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  mem : abi.Outside [tmp s, bufA s] s.vg.mem u.vg.mem
  out : ∀ j < 5, (vectors u.vg.mem (s.vg.gpr .rdi))[j]! =
    pack fun i => (keccak 24 (lanesOf (vectors s.vg.mem (s.vg.gpr .rdi)) i))[j]!

/-! ## Words and vectors -/

theorem pack_extract (v : BitVec 256) : v = pack fun i => v.extractLsb' (64 * i) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pack, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> split <;> (simp (disch := omega) only [decide_eq_true, Bool.true_and]; congr 1; omega)

theorem read256 (mem : Mem) (a : Addr) :
    mem.readW a 256 = pack fun i => mem.readW (a + BitVec.ofNat 64 (8 * i)) 64 := by
  rw [pack_extract (mem.readW a 256)]
  apply pack_congr
  intro i hi
  have := readW_extract mem a (w := 256) (k := 8 * i) (n := 8) (by omega)
  rw [show 8 * (8 * i) = 64 * i by omega] at this
  exact this

theorem add_ofNat (a : Addr) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem word_of {mem : Mem} {a : Addr} (h : words mem a = constants) {i : Nat} (hi : i < 104) :
    mem.readW (a + BitVec.ofNat 64 (8 * i)) 64 = constants[i]! := by
  have := congrArg (·[i]!) h
  simp only [words] at this
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi] at this
  exact this

theorem read_words {mem : Mem} {a : Addr} (h : words mem a = constants) {o : Nat} (ho : o + 4 ≤ 104) :
    mem.readW (a + BitVec.ofNat 64 (8 * o)) 256 = pack fun i => constants[o + i]! := by
  rw [read256]
  apply pack_congr
  intro i hi
  rw [add_ofNat, show 8 * o + 8 * i = 8 * (o + i) by omega]
  exact word_of h (by omega)

theorem rc_words : ∀ j < 24, ∀ i < 4, constants[8 + 4 * j + i]! = rcs j := by decide

theorem lanes_of (v : List (BitVec 256)) (k : Nat) :
    pack (fun i => (lanesOf v i)[k]!) = if k < 25 then v[k]! else pack fun _ => 0 := by
  split
  · rename_i hk
    conv => rhs; rw [pack_extract (v[k]!)]
    apply pack_congr
    intro i _
    simp only [lanesOf]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    rfl
  · rename_i hk
    apply pack_congr
    intro i _
    simp only [lanesOf]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by simp; omega)]
    rfl

/-! ## The stack -/

theorem and_mask (x : BitVec 64) :
    (x &&& (0xffffffe0#32).signExtend 64).toNat = x.toNat / 32 * 32 := by
  rw [show ((0xffffffe0#32).signExtend 64 : BitVec 64) = BitVec.ofNat 64 (2^64 - 32) by decide]
  rw [BitVec.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show x.toNat / 32 * 32 = x.toNat / 2^5 * 2^5 by rfl, Nat.testBit_mul_two_pow,
    BitVec.toNat_ofNat, show (2 ^ 64 - 32) % 2 ^ 64 = 2^64 - 32 by decide]
  by_cases h5 : 5 ≤ i
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel h5, decide_eq_true h5, Bool.true_and]
    by_cases h : i < 64
    · have : (2 ^ 64 - 32 : Nat).testBit i = true := by interval_cases i <;> decide
      rw [this, Bool.and_true]
    · have hx : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hx, Bool.false_and]
  · have : (2 ^ 64 - 32 : Nat).testBit i = false := by interval_cases i <;> decide
    rw [this, Bool.and_false, decide_eq_false h5, Bool.false_and]

/-- The buffer `and rsp, -32; sub rsp, 800` reserves. -/
theorem tBase_bounds {e : S} (h : Pre e) :
    (aligned e).toNat ≤ (e.vg.gpr .rsp).toNat ∧ (e.vg.gpr .rsp).toNat ≤ (aligned e).toNat + 31 ∧
      (tBase e).toNat + 800 = (aligned e).toNat ∧ e.lo.toNat ≤ (tBase e).toNat := by
  have ha := and_mask (e.vg.gpr .rsp)
  have hr := h.room
  have hlt := (e.vg.gpr .rsp).isLt
  unfold tBase
  rw [show aligned e = e.vg.gpr .rsp &&& (0xffffffe0#32).signExtend 64 from rfl] at *
  rw [BitVec.toNat_sub, ha, show (800 : BitVec 64).toNat = 800 from rfl]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-! ## The setup -/

/-- The setup's scalar part: save RSP, reserve and align the buffer, point
RSI at it and RDX at the first round constant, and count 24 rounds. -/
def scalar : List Rind.X86_64.Instr :=
  [.vg (.mov .r11 (.reg .rsp)), .aluRsp .and 0xffffffe0, .aluRsp .sub 800,
   .vg (.mov .rsi (.reg .rsp)), .lea .rdx (m .r8 64), .vg (.mov32 .rax (.imm 24))]

theorem setup_eq : setup = scalar ++ parity := rfl

theorem moveSp_down {s : S} {v : Addr} {n : Nat} {rest : List Region}
    (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest) (hlo : s.lo.toNat ≤ v.toNat) (hv : v.toNat ≤ (s.vg.gpr .rsp).toNat) :
    Rind.X86_64.moveSp s v = some { s with vg := { s.vg.setReg .rsp v with
      wr := ⟨v, n + ((s.vg.gpr .rsp).toNat - v.toNat)⟩ :: rest } } := by
  simp only [Rind.X86_64.moveSp, Rind.X86_64.claimed, hw, ↓reduceIte, Option.bind_some, hlo, hv, and_self,
    List.tail_cons]

/-- What the scalar part leaves. -/
structure Prep (e s : S) : Prop where
  vg : s.vg = { e.vg with gpr := s.vg.gpr, cf := s.vg.cf, zf := s.vg.zf, sf := s.vg.sf, of := s.vg.of, wr := s.vg.wr }
  lo : s.lo = e.lo
  k : s.k = e.k
  gpr : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → r ≠ .r11 → r ≠ .rsp → s.vg.gpr r = e.vg.gpr r
  rax : s.vg.gpr .rax = BitVec.ofNat 64 24
  rdx : s.vg.gpr .rdx = kBase e + BitVec.ofNat 64 64
  rsi : s.vg.gpr .rsi = tBase e
  r11 : s.vg.gpr .r11 = e.vg.gpr .rsp
  rsp : s.vg.gpr .rsp = tBase e
  wr : s.vg.wr = [⟨tBase e, (e.vg.gpr .rsp).toNat - (tBase e).toNat⟩, bufA e]

theorem scalar_run {e : S} (h : Pre e) : ∃ s tr, execBlock I scalar e = some (s, tr) ∧ Prep e s := by
  obtain ⟨ha, ha', hT, hlo⟩ := tBase_bounds h
  let sp := e.vg.gpr .rsp
  let e1 : S := { e with vg := e.vg.setReg .r11 sp }
  let g2 := (arithFlags e1.vg (aligned e) false false).setReg .rsp (aligned e)
  let f2 : S := { e1 with vg := e1.vg.setFlags g2.cf g2.of g2.zf g2.sf }
  have x2 : Rind.X86_64.exec (.aluRsp .and 0xffffffe0) e1 = Rind.X86_64.moveSp f2 (aligned e) := rfl
  have m2 := moveSp_down (s := f2) (v := aligned e) (n := 0) (rest := [bufA e]) h.wr
    (by change e.lo.toNat ≤ _; omega) ha
  let e2 : S := { f2 with vg := { f2.vg.setReg .rsp (aligned e) with
    wr := ⟨aligned e, 0 + (sp.toNat - (aligned e).toNat)⟩ :: [bufA e] } }
  have b800 : ((800#32).signExtend 64 : BitVec 64) = 800 := by decide
  let g3 := (arithFlags e2.vg (aligned e - (800#32).signExtend 64)
    ((aligned e).toNat < ((800#32).signExtend 64 : BitVec 64).toNat)
    (subOverflow (aligned e) ((800#32).signExtend 64) (aligned e - (800#32).signExtend 64))).setReg .rsp
    (aligned e - (800#32).signExtend 64)
  let f3 : S := { e2 with vg := e2.vg.setFlags g3.cf g3.of g3.zf g3.sf }
  have x3 : Rind.X86_64.exec (.aluRsp .sub 800) e2 =
      Rind.X86_64.moveSp f3 (aligned e - (800#32).signExtend 64) := rfl
  rw [b800] at x3
  change _ = Rind.X86_64.moveSp f3 (tBase e) at x3
  have m3 := moveSp_down (s := f3) (v := tBase e) (n := 0 + (sp.toNat - (aligned e).toNat)) (rest := [bufA e])
    rfl (by change e.lo.toNat ≤ _; omega) (by change _ ≤ (aligned e).toNat; omega)
  let e3 : S := { f3 with vg := { f3.vg.setReg .rsp (tBase e) with
    wr := ⟨tBase e, 0 + (sp.toNat - (aligned e).toNat) + ((aligned e).toNat - (tBase e).toNat)⟩ :: [bufA e] } }
  let e4 : S := { e3 with vg := e3.vg.setReg .rsi (e3.vg.gpr .rsp) }
  let e5 : S := { e4 with vg := e4.vg.setReg .rdx (e4.vg.ea (m .r8 64)) }
  let e6 : S := { e5 with vg := e5.vg.setReg32 .rax 24 }
  have run : ∃ tr, execBlock I scalar e = some (e6, tr) := ⟨_, by
    simp only [scalar, execBlock]
    rw [show Rind.X86_64.exec (.vg (.mov .r11 (.reg .rsp))) e = some e1 from rfl]
    simp only [x2, m2]
    rw [show ({ f2 with vg := { f2.vg.setReg .rsp (aligned e) with
      wr := ⟨aligned e, 0 + ((f2.vg.gpr .rsp).toNat - (aligned e).toNat)⟩ :: [bufA e] } } : S) = e2 from rfl, x3, m3]
    rfl⟩
  obtain ⟨tr, run⟩ := run
  refine ⟨e6, tr, run, rfl, rfl, rfl, fun r h₁ h₂ h₃ h₄ h₅ => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [e6, e5, e4, e3, f3, e2, f2, e1, State.setReg32, State.setReg, State.setFlags, h₁, h₂, h₃, h₄, h₅]
  · simp [e6, State.setReg32, State.setReg]
  · simp [e6, e5, e4, e3, f3, e2, f2, e1, State.setReg32, State.setReg, State.setFlags, State.ea, m, kBase]
  · simp [e6, e5, e4, e3, State.setReg32, State.setReg]
  · rfl
  · simp [e6, e5, e4, e3, State.setReg32, State.setReg]
  · simp only [e6, e5, e4, e3, sp, State.setReg32, State.setReg, List.cons.injEq, Region.mk.injEq, and_true,
      true_and]
    omega

theorem sub_tmp {e : S} (h : Pre e) : Region.Sub ⟨tBase e, (e.vg.gpr .rsp).toNat - (tBase e).toNat⟩ (tmp e) := by
  obtain ⟨ha, ha', hT, hlo⟩ := tBase_bounds h
  have hr := h.room
  intro a hx
  simp only [Region.Contains, tmp] at *
  bv_omega

theorem Pre.layout {e s₁ : S} (h : Pre e) (hp : Prep e s₁) : Layout e s₁ := by
  obtain ⟨ha, ha', hT, hlo⟩ := tBase_bounds h
  have tSub : Region.Sub (bufT e) (tmp e) := fun a hx => sub_tmp h a (by
    simp only [Region.Contains, bufT] at *; omega)
  have hmem : s₁.vg.mem = e.vg.mem := by rw [hp.vg]
  have hrd : s₁.vg.rd = e.vg.rd := by rw [hp.vg]
  refine ⟨?_, ⟨bufA e, by simp [hp.wr], by simp [Region.Contains, bufA]⟩,
    ⟨⟨tBase e, (e.vg.gpr .rsp).toNat - (tBase e).toNat⟩, by simp [hp.wr], by
      show (tBase e - tBase e).toNat + 800 ≤ _; rw [BitVec.sub_self]; simp; omega⟩,
    ⟨bufK e, by simp [hrd, h.rd], by simp [Region.Contains, bufK]⟩,
    h.sepA.symm.sub_right tSub, h.sepAK, h.sepK.symm.sub_right tSub, ?_, ?_, ?_⟩
  · exact hp.gpr .r8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [hmem]
    have := read_words h.table (o := 0) (by omega)
    rw [show e.vg.gpr .r8 + BitVec.ofNat 64 (8 * 0) = e.vg.gpr .r8 from BitVec.add_zero _] at this
    rw [kBase, this]; decide
  · rw [hmem]
    have := read_words h.table (o := 4) (by omega)
    rw [kBase, show (32 : BitVec 64) = BitVec.ofNat 64 (8 * 4) from rfl, this]; decide
  · intro j hj
    rw [hmem, kBase, show 64 + 32 * j = 8 * (8 + 4 * j) by omega, read_words h.table (by omega)]
    exact pack_congr fun i hi => rc_words j hj i hi

/-- No vectors known. -/
def blank : Abs := ⟨fun _ => none, fun _ => none⟩

theorem parity_some : (arun blank parity).isSome = true := by decide +kernel

/-- The first state's parities. -/
def paritied : Abs := (arun blank parity).get parity_some

theorem arun_parity : arun blank parity = some paritied := (Option.some_get _).symm

theorem paritied_regs : (List.range 5).all (fun x => paritied.regs (c x) == some (parT .lane x)) = true := by
  decide +kernel

/-- The four states the caller's vectors hold. -/
def S0 (e : S) (i : Nat) : List (BitVec 64) := lanesOf (vectors e.vg.mem (e.vg.gpr .rdi)) i

theorem length_S0 (e : S) (i : Nat) : (S0 e i).length = 25 := by simp [S0, lanesOf]

theorem vectors_get (mem : Mem) (a : Addr) {k : Nat} (hk : k < 25) :
    (vectors mem a)[k]! = mem.readW (a + BitVec.ofNat 64 (32 * k)) 256 := by
  simp only [vectors]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem setup_run {e : S} (h : Pre e) :
    ∃ s₁ s tr, execBlock I setup e = some (s, tr) ∧ Prep e s₁ ∧ Layout e s₁ ∧ Start e s₁ (S0 e) 0 s := by
  obtain ⟨s₁, tr₁, e₁, hp⟩ := scalar_run h
  have hl := h.layout hp
  have kept : Kept e s₁ s₁ := ⟨fun _ _ _ _ _ => rfl, rfl, fun _ _ _ => rfl⟩
  have hdi : s₁.vg.gpr .rdi = inBuf e 0 := hp.gpr .rdi (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsi : s₁.vg.gpr .rsi = outBuf e 0 := hp.rsi
  have hmem : s₁.vg.mem = e.vg.mem := by rw [hp.vg]
  have lanes : ∀ k < 25, s₁.vg.mem.readW (inBuf e 0 + BitVec.ofNat 64 (32 * k)) 256 =
      pack fun i => St (S0 e) 0 i k := by
    intro k hk
    simp only [St, keccak, S0]
    rw [lanes_of]; simp only [hk, ↓reduceIte]; rw [vectors_get _ _ hk, hmem]
    rfl
  have ctx := mkCtx hl kept (S0 := S0 e) (j := 0) (by decide) hdi hsi hp.rdx lanes
  have rel₀ : Rel (St (S0 e) 0) (rcs 0) s₁ blank s₁ :=
    ⟨Same.refl s₁, fun _ _ => rfl, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  obtain ⟨s, tr₂, e₂, hr⟩ := arun_sound ctx parity blank paritied s₁ rel₀ arun_parity
  refine ⟨s₁, s, tr₁ ++ tr₂, by rw [setup_eq, rind.asm.execBlock_append, e₁]; simp [e₂], hp, hl,
    ⟨kept_step kept hsi hr ⟨rfl, rfl, rfl⟩ fun _ _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hr.same.gpr]; exact hdi
  · rw [hr.same.gpr]; exact hsi
  · rw [hr.same.gpr]; exact hp.rdx
  · rw [hr.same.gpr]; exact hp.rax
  · intro k hk
    rw [← hdi]
    exact (read_apart (n := 32) (slot_contains _ hk) ctx.srcApart hr.mem).trans (by rw [hdi]; exact lanes k hk)
  · intro x hx
    have := paritied_regs
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
    exact hr.regs _ _ (this x hx)

/-! ## The teardown -/

theorem moveSp_up {s : S} {v : Addr} {n : Nat} {rest : List Region}
    (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest) (hv : (s.vg.gpr .rsp).toNat < v.toNat)
    (hn : v.toNat - (s.vg.gpr .rsp).toNat ≤ n) :
    Rind.X86_64.moveSp s v = some { s with vg := { s.vg.setReg .rsp v with
      wr := ⟨v, n - (v.toNat - (s.vg.gpr .rsp).toNat)⟩ :: rest,
      mem := lose s.vg.mem (s.vg.gpr .rsp) (v.toNat - (s.vg.gpr .rsp).toNat) s.vg.unknowns,
      unknowns := fun i => s.vg.unknowns (i + 2 * ((v.toNat - (s.vg.gpr .rsp).toNat + 7) / 8)) } } := by
  have ne : ¬ v.toNat ≤ (s.vg.gpr .rsp).toNat := by omega
  simp only [Rind.X86_64.moveSp, Rind.X86_64.claimed, hw, ↓reduceIte, Option.bind_some, ne, and_false, hv, hn,
    and_self, List.tail_cons]

/-- `mov rsp, r11` releases the buffer, after which the caller's first five
vectors are the permuted states'. -/
theorem teardown {e s₁ s : S} (h : Pre e) (hp : Prep e s₁) (hm : Mid e s₁ (S0 e) 23 s) :
    ∃ u tr, execBlock I [.movRsp .r11] s = some (u, tr) ∧ Post e u := by
  obtain ⟨ha, ha', hT, hlo⟩ := tBase_bounds h
  have g (r : Reg) (h₁ : r ≠ .rax) (h₂ : r ≠ .rdx) (h₃ : r ≠ .rsi) (h₄ : r ≠ .rdi) : s.vg.gpr r = s₁.vg.gpr r :=
    hm.kept.gpr r h₁ h₂ h₃ h₄
  have hsp : s.vg.gpr .rsp = tBase e := (g .rsp (by decide) (by decide) (by decide) (by decide)).trans hp.rsp
  have h11 : s.vg.gpr .r11 = e.vg.gpr .rsp := (g .r11 (by decide) (by decide) (by decide) (by decide)).trans hp.r11
  have hwr : s.vg.wr = ⟨s.vg.gpr .rsp, (e.vg.gpr .rsp).toNat - (tBase e).toNat⟩ :: [bufA e] := by
    rw [hm.kept.wr, hp.wr, hsp]
  have mv := moveSp_up (v := e.vg.gpr .rsp) hwr (by rw [hsp]; omega) (by rw [hsp])
  have hrest := hm.kept.rest
  simp only [restOf, Prod.mk.injEq] at hrest
  obtain ⟨hrd, -, hH, hZ, hmx, -, hsy, hlo', hk⟩ := hrest
  have hv := hp.vg
  refine ⟨_, _, by simp only [execBlock, Rind.X86_64.exec, h11, mv]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hr
    simp only [State.setReg]
    split
    · rename_i hr; rw [hr]
    · rename_i hr
      rw [g r h₁ h₂ h₃ h₄]
      exact hp.gpr r h₁ h₂ h₃ h₅ hr
  · simp only [other, Prod.mk.injEq, State.setReg, hH, hZ, hmx, hsy, hlo', hk, hp.lo, hp.k, and_true]
    rw [hv]; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [State.setReg, hrd]; rw [hv]
  · simp only [hsp, Nat.sub_self, h.wr]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
    obtain ⟨ht, hA⟩ := hx
    have hn : ¬ (x - s.vg.gpr .rsp).toNat < (e.vg.gpr .rsp).toNat - (s.vg.gpr .rsp).toNat := by
      intro hlt; rw [hsp] at hlt
      exact ht (sub_tmp h x (by simp only [Region.Contains]; omega))
    simp only [lose, hn, ↓reduceIte]
    rw [hm.kept.mem x hA (fun hb => ht ((sub_tmp h) x (by simp only [Region.Contains, bufT] at *; omega)))]
    rw [hv]
  · intro k hk
    rw [vectors_get _ _ (by omega)]
    have hA : (bufA e).Disjoint ⟨tBase e, (e.vg.gpr .rsp).toNat - (tBase e).toNat⟩ := fun a h₁ h₂ =>
      h.sepA a (sub_tmp h a h₂) h₁
    have eq : (lose s.vg.mem (s.vg.gpr .rsp) ((e.vg.gpr .rsp).toNat - (s.vg.gpr .rsp).toNat)
        s.vg.unknowns).readW (e.vg.gpr .rdi + BitVec.ofNat 64 (32 * k)) (8 * 32) =
        s.vg.mem.readW (e.vg.gpr .rdi + BitVec.ofNat 64 (32 * k)) (8 * 32) := by
      unfold Mem.readW
      congr 1
      apply rind.asm.read_in (r := bufA e) (contains_offset (by omega))
      intro x hx
      have hn : ¬ (x - s.vg.gpr .rsp).toNat < (e.vg.gpr .rsp).toNat - (s.vg.gpr .rsp).toNat := by
        intro hlt; rw [hsp] at hlt
        exact hA x hx (by simp only [Region.Contains]; omega)
      simp only [lose, hn, ↓reduceIte]
    refine eq.trans ?_
    have hrsi : s.vg.gpr .rsi = aBase e := hm.rsi
    obtain ⟨-, hv⟩ := hm.rel.out k (nextT k) (done_out entered_done k (List.mem_range.mpr hk))
    rw [at_, hrsi] at hv
    refine hv.trans ?_
    congr 1; funext i
    exact eval_nextT (S0 e) (length_S0 e) 23 k (by omega) i

/-! ## The block -/

theorem permute_run {e : S} (h : Pre e) : ∃ tr u, Exec I prog e tr u ∧ Post e u := by
  obtain ⟨s₁, s, tr₁, e₁, hp, hl, hs⟩ := setup_run h
  obtain ⟨s', tr₂, e₂, hm⟩ := rounds hl (length_S0 e) hs
  obtain ⟨u, tr₃, e₃, hu⟩ := teardown h hp hm
  exact ⟨_, u, .seq (.block e₁) (.seq e₂ (.block e₃)), hu⟩

/-- An entry: the constants at 0, the caller's vectors at 2 MiB, and RSP at 1 MiB. -/
def initial : S where
  vg := {
    gpr := fun r => if r = .rsp then 0x100000 else if r = .rdi then 0x200000 else 0
    cf := none, zf := none, of := none, sf := none
    mem := fun a => if a.toNat < 832 then (constants[a.toNat / 8]!).extractLsb' (8 * (a.toNat % 8)) 8 else 0
    rd := [⟨0, 832⟩]
    wr := [⟨0x100000, 0⟩, ⟨0x200000, 800⟩] }
  lo := 0

theorem witness : ∃ s, Pre s := by
  refine ⟨initial, rfl, rfl, by decide, ?_, ?_, ?_, by decide +kernel⟩
  · intro x hx hy
    change (x - (0x100000 - 832)).toNat + 1 ≤ 832 at hx
    change (x - 0x200000).toNat + 1 ≤ 800 at hy
    bv_omega
  · intro x hx hy
    change (x - (0x100000 - 832)).toNat + 1 ≤ 832 at hx
    change (x - 0).toNat + 1 ≤ 832 at hy
    bv_omega
  · intro x hx hy
    change (x - 0).toNat + 1 ≤ 832 at hx
    change (x - 0x200000).toNat + 1 ≤ 800 at hy
    bv_omega

/-- The block computes the permutation, leaks only the addresses it is
given, and has an entry. -/
theorem permute_correct :
    (∀ s, Pre s → ∃ tr u, Exec I prog s tr u ∧ Post s u) ∧ ConstantTime I Pre Public prog ∧ ∃ s, Pre s :=
  ⟨fun _ h => permute_run h, constant_time Pre, witness⟩

/-- info: 'rind.x86_64.keccakPermute.permute_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms permute_correct

end rind.x86_64.keccakPermute
