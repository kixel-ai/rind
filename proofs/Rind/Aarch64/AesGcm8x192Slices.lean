module
public import Rind.Aarch64.AesGcm8x192Vector
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

/-!
# The prepretail's independent computations

Both prepretails run AES-192's rounds on eight counter blocks, load the
round keys by turns, step the counter, and hash the eight blocks the last
group left, each on registers of its own. The checks below, which the
kernel runs, show each computation closed, every instruction one `vrun`
runs, and every load one of the round keys, the table, or the reduction
constant. The hash ends in the same seven-instruction reduction as each
main loop.
-/

namespace rind.aarch64.gcm8x192

/-- The registers of AES lane `i`: its counter block, the round keys, and
the counter and step the last three lanes start from. -/
def laneRegs (i : Nat) : List VReg := [ctrReg i, .v26, .v27, .v28, .v30, .v31]

/-- The registers of the hash. -/
def ghashRegs : List VReg :=
  [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25,
   .v29]

/-- A load of a round key at `x11`, a table entry at `x6`, or the reduction constant at `x10`. -/
def roundLoad (l : Reg × Int × Nat) : Bool :=
  (l.1 = .x11 && l.2.2 = 16 && (List.range 13).any fun i => l.2.1 = 16 * (i : Int)) ||
  (l.1 = .x6 && l.2.2 = 16 && (List.range 12).any fun i => l.2.1 = 16 * (i : Int)) ||
  (l.1 = .x10 && l.2.1 = 0 && l.2.2 = 8)

/-- Every instruction is one `vrun` runs, whose loads `roundLoad` allows. -/
def roundOk (i : Ins) : Bool :=
  match VI.of i with
  | some v => v.ok && v.loads.all roundLoad
  | none => false

/-- The prepretail's reduction of the three Karatsuba sums in encryption. -/
def encReduce : List Ins :=
  [AesGcm8x192.vop (.eor3 .v18 .v18 .v17 .v19), AesGcm8x192.vop (.ext .v29 .v17 .v17 8),
   AesGcm8x192.vop (.pmull false .v21 .v17 .v16), AesGcm8x192.vop (.eor3 .v18 .v18 .v29 .v21),
   AesGcm8x192.vop (.ext .v21 .v18 .v18 8), AesGcm8x192.vop (.pmull false .v17 .v18 .v16),
   AesGcm8x192.vop (.eor3 .v19 .v19 .v17 .v21)]

/-- The prepretail's reduction in decryption. -/
def decReduce : List Ins :=
  [AesGcm8x192.vop (.eor3 .v18 .v18 .v17 .v19), AesGcm8x192.vop (.ext .v21 .v17 .v17 8),
   AesGcm8x192.vop (.pmull false .v29 .v17 .v16), AesGcm8x192.vop (.eor3 .v18 .v18 .v29 .v21),
   AesGcm8x192.vop (.pmull false .v17 .v18 .v16), AesGcm8x192.vop (.ext .v21 .v18 .v18 8),
   AesGcm8x192.vop (.eor3 .v19 .v19 .v17 .v21)]

theorem enc_ok : AesGcm8x192.encPrepretail.all roundOk = true := by decide +kernel
theorem dec_ok : AesGcm8x192.decPrepretail.all roundOk = true := by decide +kernel

theorem enc_lanes : (List.range 8).all (fun i => AesGcm8x192.encPrepretail.all (closed (laneRegs i))) = true := by
  decide +kernel
theorem dec_lanes : (List.range 8).all (fun i => AesGcm8x192.decPrepretail.all (closed (laneRegs i))) = true := by
  decide +kernel

theorem enc_ghash : AesGcm8x192.encPrepretail.all (closed ghashRegs) = true := by decide +kernel
theorem dec_ghash : AesGcm8x192.decPrepretail.all (closed ghashRegs) = true := by decide +kernel

theorem enc_split : (AesGcm8x192.encPrepretail.filter (writes ghashRegs)).drop 71 = encReduce := by decide +kernel
theorem dec_split : (AesGcm8x192.decPrepretail.filter (writes ghashRegs)).drop 71 = decReduce := by decide +kernel

/-- The prepretail writes all but `v31`. -/
theorem enc_dsts : ∀ i ∈ AesGcm8x192.encPrepretail, ∀ r ∈ vdsts i, r ∈ clobbered := by decide +kernel
theorem dec_dsts : ∀ i ∈ AesGcm8x192.decPrepretail, ∀ r ∈ vdsts i, r ∈ clobbered := by decide +kernel

theorem enc_lane (i : Nat) (hi : i < 8) : AesGcm8x192.encPrepretail.all (closed (laneRegs i)) = true :=
  List.all_eq_true.1 enc_lanes i (List.mem_range.2 hi)
theorem dec_lane (i : Nat) (hi : i < 8) : AesGcm8x192.decPrepretail.all (closed (laneRegs i)) = true :=
  List.all_eq_true.1 dec_lanes i (List.mem_range.2 hi)

/-- Runs a slice: decides which instructions write its registers, then runs them. -/
macro "vslice" : tactic => `(tactic| (
  simp (config := { decide := true }) only [AesGcm8x192.encPrepretail, AesGcm8x192.decPrepretail,
    List.filter_cons, List.filter_nil, ↓reduceIte, List.take_succ_cons, List.take_zero]
  simp only [vrun, vstep, VI.of, VI.exec, AesGcm8x192.vop, v_setV, gpr_setV, mem_setV, reduceCtorEq,
    ↓reduceIte, Int.reduceAdd, BitVec.ofInt_ofNat, add_zero64, Nat.reduceMul, Bool.false_eq_true,
    eq_self_iff_true, ite_true, ite_false]))

/-! ## The reductions -/

theorem encReduce_ok (g : VG.AArch64.State) (h16 : g.v .v16 = (0xc200000000000000#64).setWidth 128) :
    (vrun encReduce g).v .v19 = reduceModel (g.v .v17) (g.v .v18) (g.v .v19) := by
  simp only [encReduce, vrun, vstep, VI.of, VI.exec, AesGcm8x192.vop, v_setV, reduceCtorEq, ↓reduceIte,
    Nat.reduceMul, h16, ext_swap, vdword_zero, polyMul_eq, lo_setWidth, Bool.false_eq_true, ite_false]
  simp only [reduceModel, c64, clmul_c]
  ac_rfl

theorem decReduce_ok (g : VG.AArch64.State) (h16 : g.v .v16 = (0xc200000000000000#64).setWidth 128) :
    (vrun decReduce g).v .v19 = reduceModel (g.v .v17) (g.v .v18) (g.v .v19) := by
  simp only [decReduce, vrun, vstep, VI.of, VI.exec, AesGcm8x192.vop, v_setV, reduceCtorEq, ↓reduceIte,
    Nat.reduceMul, h16, ext_swap, vdword_zero, polyMul_eq, lo_setWidth, Bool.false_eq_true, ite_false]
  simp only [reduceModel, c64, clmul_c]
  ac_rfl

/-! ## The loads -/

theorem roundLoad_ok {s : S} {nonce : BitVec 96} {c : Nat} {k : Nat → BitVec 128} {H : BitVec 128}
    (pre : RoundPre s nonce c k H) (l : Reg × Int × Nat) (h : roundLoad l = true) :
    InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr l.1 + BitVec.ofInt 64 l.2.1) l.2.2 := by
  obtain ⟨r, off, n⟩ := l
  simp only [roundLoad, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at h
  have e (i : Nat) : BitVec.ofInt 64 (16 * (i : Int)) = BitVec.ofNat 64 (16 * i) := by
    rw [show (16 * (i : Int)) = ((16 * i : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]
  rcases h with (h | h) | h
  · obtain ⟨⟨rfl, rfl⟩, i, hi, rfl⟩ := h
    rw [e]; exact pre.rkeys i hi
  · obtain ⟨⟨rfl, rfl⟩, i, hi, rfl⟩ := h
    rw [e]; exact pre.rtable i hi
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simpa using pre.rmod

theorem vok_of {s : S} {nonce : BitVec 96} {c : Nat} {k : Nat → BitVec 128} {H : BitVec 128}
    (pre : RoundPre s nonce c k H) {is : List Ins} (h : is.all roundOk = true) :
    ∀ i ∈ is, vok (s.vg.rd ++ s.vg.wr) s.vg.gpr i := by
  intro i hi
  have h := List.all_eq_true.1 h i hi
  unfold roundOk at h
  split at h
  · next v hv =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨v, hv, h.1, fun l hl => roundLoad_ok pre l (h.2 l hl)⟩
  · cases h

end rind.aarch64.gcm8x192
