module
public import Rind.X86_64.VpaesSchedule
import Std.Tactic.BVDecide
@[expose] public section

/-!
# Single-block vpaes encryption

The inversion circuit loads the next key without changing flags. Its
first invocation sees the flags from advancing R9, so the first key
address must not wrap to zero. Later invocations see the round counter.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

/-- The single-block cores keep XMM6–8 and all preheated constants.
The paired core uses extra scratch but preserves XMM9–10 and the CTR
counters in XMM14–15. -/
def coreFrame (s : State) (pair : Bool := false) : State :=
  { s with vg := { s.vg with
    gpr := fun r => match r with
      | .rax | .r9 | .r10 | .r11 => 0
      | _ => s.vg.gpr r
    cf := none, zf := none, of := none, sf := none
    xmm := fun r => match r with
      | .xmm0 | .xmm1 | .xmm2 | .xmm3 | .xmm4 | .xmm5 => 0
      | .xmm6 | .xmm7 | .xmm8 | .xmm11 | .xmm12 | .xmm13 => if pair then 0 else s.vg.xmm r
      | _ => s.vg.xmm r } }

structure Core where
  start : State
  alg : Algorithm
  key : List (BitVec 32)

def Core.addr (c : Core) (i : Nat) := c.start.vg.gpr .rdx + BitVec.ofNat 64 (16 * i)
def Core.count (c : Core) (i : Nat) := BitVec.ofNat 64 (nr c.alg - i)
def Core.value (c : Core) (i : Nat) := encryptState (encKey c.alg c.key) (c.start.vg.xmm .xmm0) i

/-- The round count is stored as the number of middle rounds. -/
structure Core.Schedule (c : Core) (keys : Nat → Quad32) : Prop where
  constants : Constants c.start
  rounds : c.start.vg.load32 (c.start.vg.gpr .rdx + 240) = some (BitVec.ofNat 32 (nr c.alg - 1))
  keysAt : ∀ i ≤ nr c.alg, c.start.vg.load128 (c.addr i) = some (keys i)
  first : c.addr 1 ≠ 0

structure Core.Ready (c : Core) (keys : Nat → Quad32) : Prop extends c.Schedule keys where
  hot : Hot c.start
  dblhi : c.start.vg.xmm .xmm14 = row 8
  dbllo : c.start.vg.xmm .xmm15 = row 7

structure Phase (c : Core) (i : Nat) (s : State) (pair : Bool := false) : Prop where
  keep : coreFrame s pair = coreFrame c.start pair
  ptr : s.vg.gpr .r9 = c.addr i
  base : s.vg.gpr .r10 = c.start.vg.syms constsName + 240
  idx : s.vg.gpr .r11 = shiftIndex (i % 4)
  count : s.vg.gpr .rax = c.count i
  zero : s.vg.zf = some (decide (i = nr c.alg))

private structure Inverted (c : Core) (i : Nat) (s : State) : Prop extends Phase c i s where
  a : s.vg.xmm .xmm2 = (indices (c.value (i - 1))).1
  b : s.vg.xmm .xmm3 = (indices (c.value (i - 1))).2
  key : s.vg.xmm .xmm5 = encKey c.alg c.key i

theorem core_load {s t : State} {pair : Bool} (e : coreFrame s pair = coreFrame t pair) (a : Addr) :
    s.vg.load128 a = t.vg.load128 a := congrArg (fun u => u.vg.load128 a) e

theorem core_xmm {s t : State} (e : coreFrame s = coreFrame t) :
    s.vg.xmm .xmm9 = t.vg.xmm .xmm9 ∧ s.vg.xmm .xmm10 = t.vg.xmm .xmm10 ∧
    s.vg.xmm .xmm11 = t.vg.xmm .xmm11 ∧ s.vg.xmm .xmm12 = t.vg.xmm .xmm12 ∧
    s.vg.xmm .xmm13 = t.vg.xmm .xmm13 ∧ s.vg.xmm .xmm14 = t.vg.xmm .xmm14 ∧
    s.vg.xmm .xmm15 = t.vg.xmm .xmm15 := by
  have h := congrArg (fun u => u.vg.xmm) e
  exact ⟨congrFun h .xmm9, congrFun h .xmm10, congrFun h .xmm11, congrFun h .xmm12,
    congrFun h .xmm13, congrFun h .xmm14, congrFun h .xmm15⟩

theorem run_key {s : State} {d : XReg} {is : List Instr} {v : Quad32}
    (h : s.vg.load128 (s.vg.gpr .r9) = some v) :
    runBlock isa (.vg (.movdquLoad d (m .r9 0)) :: is : List Instr) s =
      runBlock isa is { s with vg := s.vg.setXmm d v } := by
  rw [runBlock]
  simp only [isa, Rind.X86_64.exec, VG.X86_64.exec, VG.X86_64.State.ea, m,
    show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, h, Option.map_some, Option.bind_some]

theorem move_eq (a b : Quad32) : XBinOp.eval .movdqa a b = b := rfl
theorem xor_eq (a b : Quad32) : XBinOp.eval .pxor a b = a ^^^ b := rfl
theorem and_eq (a b : Quad32) : XBinOp.eval .pand a b = a &&& b := rfl
theorem andn_eq (a b : Quad32) : XBinOp.eval .pandn a b = ~~~a &&& b := rfl

theorem zf_set (g : VG.X86_64.State) (d : XReg) (v : Quad32) :
    (g.setXmm d v).zf = g.zf := rfl

private theorem entry_spec {c : Core} {i : Nat} {s : State}
    (hc : c.Ready (encKey c.alg c.key)) (hp : Phase c i s) (hi : i ≤ nr c.alg)
    (hv : s.vg.xmm .xmm0 = c.value (i - 1)) :
    WP isa (.block encryptCoreEntry) s (Inverted c i) := by
  obtain ⟨h9, h10, h11, _⟩ := core_xmm hp.keep
  have hk : s.vg.load128 (s.vg.gpr .r9) = some (encKey c.alg c.key i) := by
    rw [hp.ptr, core_load hp.keep, hc.keysAt i hi]
  unfold encryptCoreEntry x
  apply WP.of_runBlock
  simp only [run_vector]
  rw [run_key (v := encKey c.alg c.key i)]
  rotate_left
  · simpa only [XOp.exec, gpr_set, load_set] using hk
  simp only [run_vector, run_nil, XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false,
    move_eq, xor_eq, and_eq, andn_eq, h9, h10, h11, hc.hot.mask, hc.hot.inv, hc.hot.inva, hv, high_nibbles]
  refine ⟨_, rfl, ⟨⟨Eq.trans ?_ hp.keep, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · simp only [coreFrame, VG.X86_64.State.setXmm]
    congr 2
    funext r
    cases r <;> rfl
  all_goals simp only [gpr_set, zf_set, xmm_set, ite_true, reduceCtorEq, ite_false,
    hp.ptr, hp.base, hp.idx, hp.count, hp.zero]
  all_goals rfl

theorem indexed_row {c : Core} {s : State} {i : Nat} {pair : Bool} (hc : Constants c.start)
    (hp : Phase c i s pair) (d : Int) (k : Nat) (hk : k + 3 < 52)
    (hd : (240 : Addr) + BitVec.ofInt 64 d = BitVec.ofNat 64 (16 * k)) :
    ReadRow s (s.vg.ea (indexed .r11 .r10 d)) (row (k + i % 4)) := by
  change ReadRow s (s.vg.gpr .r11 + s.vg.gpr .r10 * 1#64 + BitVec.ofInt 64 d) _
  rw [hp.idx, hp.base, BitVec.mul_one, BitVec.add_comm (shiftIndex _),
    BitVec.add_assoc, BitVec.add_comm (shiftIndex _), ← BitVec.add_assoc, BitVec.add_assoc _ 240, hd]
  have e : BitVec.ofNat 64 (16 * k) + shiftIndex (i % 4) = BitVec.ofNat 64 (16 * (k + i % 4)) := by
    rw [Nat.mul_add, BitVec.ofNat_add]; rfl
  rw [BitVec.add_assoc, e, ReadRow, core_load hp.keep]
  exact hc _ (by omega)

theorem run_row {s : State} {d : XReg} {is : List Instr} {a : MemOp} {v : Quad32}
    (hr : ReadRow s (s.vg.ea a) v) :
    runBlock isa (.movdqaLoad d a :: is : List Instr) s =
      runBlock isa is { s with vg := s.vg.setXmm d v } := by
  rw [runBlock, load hr, Option.bind_some]

theorem ea_set (g : VG.X86_64.State) (r : XReg) (v : Quad32) (a : MemOp) :
    (g.setXmm r v).ea a = g.ea a := rfl

theorem run_inc16 {s : State} {r : Reg} {is : List Instr} :
    runBlock isa (.vg (.alu .add r (.imm 16)) :: is : List Instr) s =
      let a := s.vg.gpr r
      runBlock isa is { s with vg := (arithFlags s.vg (a + 16) (2 ^ 64 ≤ a.toNat + 16)
        (addOverflow a 16 (a + 16))).setReg r (a + 16) } := by
  rw [runBlock]; rfl

theorem run_dec1 {s : State} {is : List Instr} :
    runBlock isa (.vg (.alu .sub .rax (.imm 1)) :: is : List Instr) s =
      let a := s.vg.gpr .rax
      runBlock isa is { s with vg := (arithFlags s.vg (a - 1) (a.toNat < 1)
        (subOverflow a 1 (a - 1))).setReg .rax (a - 1) } := by
  rw [runBlock]; rfl

theorem run_mask {s : State} {is : List Instr} :
    runBlock isa (.vg (.alu .and .r11 (.imm 48)) :: is : List Instr) s =
      let a := s.vg.gpr .r11 &&& 48
      runBlock isa is { s with vg := (arithFlags s.vg a false false).setReg .r11 a } := by
  rw [runBlock]; rfl

theorem addr_next (c : Core) (i : Nat) : c.addr i + 16 = c.addr (i + 1) := by
  rw [Core.addr, Core.addr, BitVec.add_assoc, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
  rfl

theorem shift_next (i : Nat) :
    (shiftIndex (i % 4) + 16) &&& 48 = shiftIndex ((i + 1) % 4) := by
  rw [show (i + 1) % 4 = (i % 4 + 1) % 4 by omega]
  have h : i % 4 < 4 := by omega
  generalize i % 4 = j at h ⊢
  interval_cases j <;> decide

theorem count_step {c : Core} {i : Nat} (hi : i < nr c.alg) :
    c.count i - 1 = c.count (i + 1) ∧ (c.count (i + 1) == 0) = decide (i + 1 = nr c.alg) := by
  have hn : nr c.alg ≤ 14 := by cases c.alg <;> decide
  constructor
  · rw [Core.count, Core.count, show nr c.alg - i = nr c.alg - (i + 1) + 1 by omega,
      BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, Core.count,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp; omega

private theorem middle_spec {c : Core} {i : Nat} {s : State}
    (hc : c.Ready (encKey c.alg c.key)) (hp : Inverted c i s) (hi : i < nr c.alg) (hpos : 0 < i) :
    WP isa (.block encryptCoreRound) s fun t =>
      Phase c (i + 1) t ∧ t.vg.xmm .xmm0 = c.value i := by
  obtain ⟨_, _, _, h12, h13, h14, h15⟩ := core_xmm hp.keep
  have hf := indexed_row hc.constants hp.toPhase (-64) 11 (by decide) rfl
  have hg := indexed_row hc.constants hp.toPhase 0 15 (by decide) rfl
  obtain ⟨hcnt, hz⟩ := count_step (c := c) hi
  unfold encryptCoreRound x
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  apply WP.of_runBlock
  simp only [run_vector]
  rw [run_row (v := row (11 + i % 4))]
  rotate_left
  · simpa only [XOp.exec, ReadRow, ea_set, load_set] using hf
  simp only [run_vector]
  rw [run_row (v := row (15 + i % 4))]
  rotate_left
  · simpa only [XOp.exec, ReadRow, ea_set, load_set] using hg
  simp only [run_vector, run_inc16, run_mask, run_dec1, run_nil, XOp.exec, xmm_set, gpr_set,
    VG.X86_64.State.setReg, arithFlags, VG.X86_64.State.setFlags, ite_true, reduceCtorEq, ite_false,
    move_eq, xor_eq, hp.a, hp.b, hp.key, hp.ptr, hp.idx, hp.count, h12, h13, h14, h15,
    hc.hot.sbhi, hc.hot.sblo, hc.dblhi, hc.dbllo, shift_next, addr_next, hcnt]
  refine ⟨_, rfl, ⟨Eq.trans ?_ hp.keep, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [coreFrame, VG.X86_64.State.setXmm]
    congr 2 <;> funext r <;> cases r <;> rfl
  all_goals simp only [xmm_set, gpr_set, zf_set, ite_true, reduceCtorEq, ite_false, hp.base, hz]
  have he : c.value i = forwardMix (row (11 + i % 4)) (row (15 + i % 4))
      (c.value (i - 1)) (encKey c.alg c.key i) := by
    cases i with
    | zero => omega
    | succ i => rfl
  rw [he]
  simp only [forwardMix, substitute, selectRow, BitVec.xor_assoc]

/-- Both branches run the inversion circuit after each middle round.
The circuit preserves the zero flag set by the counter decrement. -/
theorem core_loop {step : Prog isa} {i rounds : Nat} {s : State} (I : Nat → State → Prop)
    (next : ∀ j t, 0 < j → j < rounds → I j t → WP isa step t (I (j + 1)))
    (zero : ∀ j t, I j t → t.vg.zf = some (decide (j = rounds)))
    (hp : I i s) (hi : i < rounds) (hpos : 0 < i) :
    WP isa (.loop step (.vg .ne)) s (I rounds) := by
  refine WP.loop (fun k t => ∃ j, 0 < j ∧ j < rounds ∧ k = rounds - j ∧ I j t)
    ?_ _ _ ⟨i, hpos, hi, rfl, hp⟩
  rintro _ t ⟨j, hj, hn, rfl, ht⟩
  refine WP.mono (next j t hj hn ht) ?_
  intro w hw
  have e : isa.eval (.vg .ne) w = some (!(decide (j + 1 = rounds))) := by
    change w.vg.zf.map (!·) = _
    rw [zero _ _ hw]; rfl
  by_cases he : j + 1 = rounds
  · exact .inl ⟨by simpa [he] using e, he ▸ hw⟩
  · exact .inr ⟨by simpa [he] using e, rounds - (j + 1), by omega, j + 1, by omega, by omega, rfl, hw⟩

private theorem loop_spec {c : Core} {i : Nat} {s : State}
    (hc : c.Ready (encKey c.alg c.key)) (hp : Inverted c i s) (hi : i < nr c.alg) (hpos : 0 < i) :
    WP isa (.loop (.seq (.block encryptCoreRound) (.block encryptCoreEntry)) (.vg .ne))
      s (Inverted c (nr c.alg)) := by
  refine core_loop (Inverted c) ?_ (fun _ _ h => h.zero) hp hi hpos
  intro j t hj hn ht
  apply WP.seq
  exact WP.mono (middle_spec hc ht hn hj) fun _ h => entry_spec hc h.1 (by omega) h.2

theorem final_row {c : Core} {s : State} {i : Nat} {pair : Bool} (hc : Constants c.start)
    (hp : Phase c i s pair) (d : Int) (k : Nat) (hk : k < 52)
    (hd : (240 : Addr) + BitVec.ofInt 64 d = BitVec.ofNat 64 (16 * k)) :
    ReadRow s (s.vg.ea (m .r10 d)) (row k) := by
  change ReadRow s (s.vg.gpr .r10 + BitVec.ofInt 64 d) _
  rw [hp.base, BitVec.add_assoc, hd, ReadRow, core_load hp.keep]
  exact hc _ hk

private theorem last_spec {c : Core} {s : State}
    (hc : c.Ready (encKey c.alg c.key)) (hp : Inverted c (nr c.alg) s) :
    WP isa (.block [.movdqaLoad .xmm4 (m .r10 (-96)), .movdqaLoad .xmm0 (m .r10 (-80)),
      x .pshufb .xmm4 .xmm2, x .pxor .xmm4 .xmm5, x .pshufb .xmm0 .xmm3,
      .movdqaLoad .xmm1 (indexed .r11 .r10 64), x .pxor .xmm0 .xmm4, x .pshufb .xmm0 .xmm1]) s
      fun t => coreFrame t = coreFrame c.start ∧
        t.vg.xmm .xmm0 = aesEncrypt c.alg c.key (c.start.vg.xmm .xmm0) := by
  have hf := final_row hc.constants hp.toPhase (-96) 9 (by decide) rfl
  have hg := final_row hc.constants hp.toPhase (-80) 10 (by decide) rfl
  have hm := indexed_row hc.constants hp.toPhase 64 19 (by decide) rfl
  unfold x
  apply WP.of_runBlock
  rw [run_row hf, run_row (v := row 10)]
  rotate_left
  · exact hg
  simp only [run_vector]
  rw [run_row (v := row (19 + nr c.alg % 4))]
  rotate_left
  · simpa only [ReadRow, XOp.exec, ea_set, load_set] using hm
  simp only [run_vector, run_nil, XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false,
    xor_eq, hp.a, hp.b, hp.key]
  refine ⟨_, rfl, Eq.trans ?_ hp.keep, ?_⟩
  · simp only [coreFrame, VG.X86_64.State.setXmm]
    congr 2
    funext r
    cases r <;> rfl
  rw [← encrypt_result]
  simp only [xmm_set, ite_true, Core.value, permute, substitute, selectRow, BitVec.xor_assoc]

theorem count_load {s : State} {n : BitVec 32}
    (h : s.vg.load32 (s.vg.gpr .rdx + 240) = some n) :
    isa.exec (.vg (.mov32 .rax (.mem (m .rdx 240)))) s =
      some { s with vg := s.vg.setReg .rax (n.setWidth 64) } := by
  change ((s.vg.load32 (s.vg.gpr .rdx + 240)).map _).map _ = _
  rw [h]; rfl

private theorem start_spec (c : Core) (hc : c.Ready (encKey c.alg c.key)) :
    WP isa (.seq (loadRounds true)
      (.block [x .movdqa .xmm1 .xmm9,
        .xload .movdqa .xmm2 (.sym ⟨constsName, 48⟩), x .pandn .xmm1 .xmm0,
        .vg (.movdquLoad .xmm5 (m .r9 0)), .vg (.xop (.shift .psrld .xmm1 4)),
        x .pand .xmm0 .xmm9, x .pshufb .xmm2 .xmm0,
        .xload .movdqa .xmm0 (.sym ⟨constsName, 64⟩), x .pshufb .xmm0 .xmm1,
        x .pxor .xmm2 .xmm5, .vg (.alu .add .r9 (.imm 16)), x .pxor .xmm0 .xmm2,
        .leaSym .r10 ⟨constsName, 240⟩])) c.start fun s =>
      Phase c 1 s ∧ s.vg.xmm .xmm0 = c.value 0 := by
  have hk : c.start.vg.load128 (c.start.vg.gpr .rdx) = some (encKey c.alg c.key 0) := by
    simpa [Core.addr] using hc.keysAt 0 (Nat.zero_le _)
  have hz : (c.start.vg.gpr .rdx + 16 == 0) = decide (1 = nr c.alg) := by
    have hn : 1 ≠ nr c.alg := by cases c.alg <;> decide
    rw [decide_eq_false hn, beq_eq_false_iff_ne]
    exact hc.first
  apply WP.seq
  unfold loadRounds x
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, count_load (n := BitVec.ofNat 32 (nr c.alg - 1)) ?_, WP.block_nil ?_⟩
  · exact hc.rounds
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load_static (i := 3) ?_ (by decide) rfl, ?_⟩
  · exact hc.constants
  apply WP.of_runBlock
  simp only [run_vector]
  rw [run_key (v := encKey c.alg c.key 0)]
  rotate_left
  · exact hk
  simp only [run_vector]
  rw [run_static (disp := 64) (i := 4) (by decide) rfl]
  rotate_left
  · exact hc.constants
  simp only [run_vector, run_inc16, XOp.exec, xmm_set, gpr_set, VG.X86_64.State.setReg,
    arithFlags, VG.X86_64.State.setFlags, ite_true, reduceCtorEq, ite_false, move_eq, xor_eq, and_eq,
    andn_eq, hc.hot.mask, high_nibbles, lookup_eq]
  refine ⟨_, rfl, ⟨?_, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
  · simp only [coreFrame, VG.X86_64.State.setXmm, VG.X86_64.State.setReg]
    congr 2 <;> funext r <;> cases r <;> rfl
  · change (BitVec.ofNat 32 (nr c.alg - 1)).setWidth 64 = c.count 1
    unfold Core.count
    cases c.alg <;> decide
  · exact congrArg some hz
  · change lookup (row 4) (c.start.vg.xmm .xmm0 >>> 4) ^^^
      (lookup (row 3) (c.start.vg.xmm .xmm0) ^^^ encKey c.alg c.key 0) = _
    rw [← BitVec.xor_assoc, transform_encode]; rfl

/-- The preheated single-block core implements FIPS 197 for all key sizes. -/
theorem encrypt_core_spec (c : Core) (hc : c.Ready (encKey c.alg c.key)) :
    WP isa encryptCore c.start fun t =>
      coreFrame t = coreFrame c.start ∧ t.vg.xmm .xmm0 = aesEncrypt c.alg c.key (c.start.vg.xmm .xmm0) := by
  have hn : 1 < nr c.alg := by cases c.alg <;> decide
  obtain ⟨_, _, run, hs, hv⟩ := start_spec c hc
  cases run with
  | seq ra rb =>
    unfold encryptCore
    apply WP.seq
    refine ⟨_, _, ra, WP.seq ?_⟩
    refine ⟨_, _, rb, WP.seq ?_⟩
    apply WP.seq
    refine WP.mono (entry_spec hc hs (by omega) hv) ?_
    intro s hi
    refine WP.ite true ?_ ?_ (by simp)
    · change s.vg.zf.map (!·) = _
      rw [hi.zero, decide_eq_false (by omega)]; rfl
    · intro _
      exact WP.mono (loop_spec hc hi hn (by decide)) fun _ hw => last_spec hc hw

end Rind.X86_64.Vpaes
