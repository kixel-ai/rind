module

public import VerifiedGarbage.Proof.Aes.AArch64.Neon.Crypt8
public import VerifiedGarbage.Proof.Framework.AArch64.CallLink
public import VerifiedGarbage.Proof.Aes.AArch64.Aese.Blocks
public import VerifiedGarbage.Proof.Aes.Vector
public import VerifiedGarbage.Proof.Framework.AArch64.Tbl
import VerifiedGarbage.Proof.Aes.AArch64.OneBlock
import VerifiedGarbage.Proof.Aes.AArch64.Neon.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Aes.AArch64.Neon.Crypt8
meta import VerifiedGarbage.Proof.Aes.AArch64.Aese.Blocks
meta import VerifiedGarbage.Proof.Aes.Vector
meta import VerifiedGarbage.Proof.Framework.AArch64.Tbl
meta import VerifiedGarbage.Proof.Aes.AArch64.OneBlock
meta import VerifiedGarbage.Proof.Aes.AArch64.Neon.Lit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.Reduce
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.Simd
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega

/-!
# AES on whole blocks, bitsliced in AdvSIMD registers, on AArch64

`correct_blocks`: `blocks crypt8` replaces each block of the data with
`f rounds w` of it, for a transformation of eight blocks that `CryptOk`
describes (`encrypt8` and `decrypt8`, `Crypt8.lean`).

* The key loop bitslices each round key: slice `j` of round key `i`, at
  `scratch + 128 + 128 i + 16 j`, is `plane key j`, whose byte `e` is all
  ones when bit `j` of byte `e` of the key is set (`keyRel_plane`): `tbl`s
  of `bitTab` by the halves of the key's bytes (`tbl_lo`, `tbl_hi`).
* A group loads its blocks into the registers `A k` (`loadFrom`), which
  name the states it transforms (`Vector.st`), so that the last group needs
  no padding, and stores the results from `B k` (`storeFrom`). The data's
  invariant is `EcbInv` (`Ecb.lean`): the first `k` blocks hold the
  transformation of the original ones.
-/

@[expose] public section

namespace VG.Proof.Aes.AArch64.Neon

open VG VG.AArch64 VG.AArch64.RegUpd VG.Bitslice VG.Impl.Aes.AArch64.Neon VG.Proof.Aes
open VG.AArch64.StraightV (vAddr addr_slot read16_readW write16_writeW exec_vop_some slot_sep
  slot_contains)
open VG.AArch64.Tbl (runBlock_cat_some const128_ok)
open VG.Impl.Tbl.AArch64 (const128)
open VG.Proof.Aes.Vector (KeyIs keyIs_readW st vbyte_readW)
open VG.Spec.Aes (roundKey bytesAt)

/-! ## The round keys -/

/-- Slice `j` of a round key: every bit of its byte `e` is bit `j` of byte
`e` of the key. -/
def plane (x : BitVec 128) (j : Nat) : BitVec 128 :=
  ofVBytes fun e => if (vbyte x e).getLsbD j then 0xFF else 0

theorem keyRel_plane {key : BitVec 128} {rk : List Byte} (hk : KeyIs key rk) :
    KeyRel (plane key) rk := by
  intro j hj n hn k hk8
  rw [getD_rkState _ hn, ← hk n hn, plane, getLsbD_ofVBytes _ hn hk8]
  cases (vbyte key n).getLsbD j
  · simp
  · rw [ite_eq_left rfl, show (0xFF : BitVec 8) = BitVec.allOnes 8 from rfl, BitVec.getLsbD_allOnes]
    simp [hk8]

theorem B_inj : ∀ i < 8, ∀ j < 8, B i = B j → i = j := by decide

theorem B_ne : ∀ i < 8, B i ≠ .v0 ∧ B i ≠ .v1 ∧ B i ≠ .v2 ∧ B i ≠ .v3 := by decide

theorem vbyte_allBytes (b : BitVec 8) {e : Nat} (he : e < 16) : vbyte (allBytes b) e = b :=
  vbyte_ofVBytes _ he

theorem lo_bit : ∀ j < 4, ∀ x : BitVec 8, (x &&& 0x0F).toNat < 16 ∧
    (x &&& 0x0F).toNat.testBit j = x.getLsbD j := by decide +kernel

theorem hi_bit : ∀ j < 4, ∀ x : BitVec 8, (x >>> 4).toNat < 16 ∧
    (x >>> 4).toNat.testBit j = x.getLsbD (j + 4) := by decide +kernel

/-- `tbl` of `bitTab j` by the low halves of the key's bytes. -/
theorem tbl_lo (x : BitVec 128) {j : Nat} (hj : j < 4) :
    StraightQ.tblSel (bitTab j) (x &&& allBytes 0x0F) = plane x j := by
  refine StraightQ.vbyte_ext fun e he => ?_
  obtain ⟨h1, h2⟩ := lo_bit j hj (vbyte x e)
  rw [StraightQ.tblSel, plane, vbyte_ofVBytes _ he, vbyte_ofVBytes _ he, StraightQ.vbyte_and,
    vbyte_allBytes _ he, ite_eq_left h1, bitTab, vbyte_ofVBytes _ h1, h2]

/-- And by the high halves. -/
theorem tbl_hi (x : BitVec 128) {j : Nat} (hj : j < 4) :
    StraightQ.tblSel (bitTab j) (VArr.b16.map2 (fun _ _ b => b >>> 4) x x) = plane x (j + 4) := by
  refine StraightQ.vbyte_ext fun e he => ?_
  obtain ⟨h1, h2⟩ := hi_bit j hj (vbyte x e)
  obtain hb : vbyte (VArr.b16.map2 (fun _ _ b => b >>> 4) x x) e = vbyte x e >>> 4 := by
    simp only [VArr.map2]
    exact vbyte_ofVBytes _ he
  rw [StraightQ.tblSel, plane, vbyte_ofVBytes _ he, vbyte_ofVBytes _ he]
  simp only [hb]
  rw [ite_eq_left h1, bitTab, vbyte_ofVBytes _ h1, h2]

theorem strq_ok {s : State} {t : VReg} {n : Reg} {k : Nat} (hk : 16 * k < 65536)
    (hin : InRegions s.wr (vAddr (s.gpr n) k) 16) :
    exec (.strq t n (16 * k)) s =
      some { s with mem := s.mem.writeW (vAddr (s.gpr n) k) (s.v t) } := by
  simp [exec, addr_slot hk, State.store, hin, write16_writeW]

theorem ldrq_ok {s : State} {t : VReg} {n : Reg} {k : Nat} (hk : 16 * k < 65536)
    (hin : InRegions (s.rd ++ s.wr) (vAddr (s.gpr n) k) 16) :
    exec (.ldrq t n (16 * k)) s = some (s.setV t (s.mem.readW (vAddr (s.gpr n) k) 128)) := by
  simp [exec, addr_slot hk, State.load, hin, read16_readW]

theorem exec_tbl (s : State) (d n m : VReg) :
    exec (.vop (.tbl d n m)) s = some (s.setV d (StraightQ.tblSel (s.v n) (s.v m))) := rfl

/-- Slices `j` and `j + 4` of the round key `x` stored at `x7`. -/
theorem keySlices_ok {s : State} {a : Addr} {j : Nat} {x : BitVec 128} (hj : j < 4) (ha : s.gpr .x7 = a)
    (hT : s.v (B j) = bitTab j) (hlo : s.v .v1 = x &&& allBytes 0x0F)
    (hhi : s.v .v0 = VArr.b16.map2 (fun _ _ b => b >>> 4) x x)
    (hin : ∀ i < 8, InRegions s.wr (vAddr a i) 16) :
    ∃ s', runBlock isa (keySlices j) s = some s' ∧
      s'.mem = (s.mem.writeW (vAddr a j) (plane x j)).writeW (vAddr a (j + 4)) (plane x (j + 4)) ∧
      (∀ r, r ≠ .v2 → r ≠ .v3 → s'.v r = s.v r) ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.sp = s.sp := by
  obtain ⟨b0, b1, b2, b3⟩ := B_ne j (by omega_using [hj])
  let t := s.setV .v2 (StraightQ.tblSel (s.v (B j)) (s.v .v1))
  let u : State := { t with mem := t.mem.writeW (vAddr a j) (t.v .v2) }
  let w := u.setV .v3 (StraightQ.tblSel (u.v (B j)) (u.v .v0))
  let z : State := { w with mem := w.mem.writeW (vAddr a (j + 4)) (w.v .v3) }
  obtain t2 : t.v .v2 = plane x j := by
    simp only [t, v_setV_self, hT, hlo]; exact tbl_lo x hj
  obtain w3 : w.v .v3 = plane x (j + 4) := by
    obtain e : w.v .v3 = StraightQ.tblSel (s.v (B j)) (s.v .v0) := by
      simp only [w, u, t, v_setV_self, v_setV_of_ne _ _ b2, v_setV_of_ne _ _ (show VReg.v0 ≠ .v2 by decide)]
    rw [e, hT, hhi]; exact tbl_hi x hj
  obtain hu : exec (.strq .v2 .x7 (16 * j)) t = some u := by
    have := strq_ok (s := t) (t := .v2) (n := .x7) (k := j) (by omega_using [hj])
      (by rw [show t.gpr .x7 = a from ha]; exact hin j (by omega_using [hj]))
    rwa [show t.gpr .x7 = a from ha] at this
  obtain hz : exec (.strq .v3 .x7 (16 * (j + 4))) w = some z := by
    have := strq_ok (s := w) (t := .v3) (n := .x7) (k := j + 4) (by omega_using [hj])
      (by rw [show w.gpr .x7 = a from ha]; exact hin (j + 4) (by omega_using [hj]))
    rwa [show w.gpr .x7 = a from ha] at this
  refine ⟨z, ?_, ?_, fun r h2 h3 => ?_, rfl, rfl, rfl, rfl⟩
  · rw [keySlices, runBlock_cons, exec_tbl, runStep_some, runBlock_cons, hu, runStep_some, runBlock_cons,
      exec_tbl, runStep_some, runBlock_cons, hz, runStep_some, runBlock_nil]
  · show (s.mem.writeW _ (t.v .v2)).writeW _ (w.v .v3) = _
    rw [t2, w3]
  · simp only [z, w, u, t, v_setV_of_ne _ _ h3, v_setV_of_ne _ _ h2]

theorem range_flatMap_succ {α : Type} (f : Nat → List α) (k : Nat) :
    (List.range (k + 1)).flatMap f = (List.range k).flatMap f ++ f k := by
  rw [List.range_succ, List.flatMap_append]; simp

/-- The slices `i` and `i + 4`, `i < k`, of the round key `x` stored at `x7`. -/
theorem keyWords_ok (k : Nat) (hk : k ≤ 4) {s : State} {a : Addr} {x : BitVec 128} (ha : s.gpr .x7 = a)
    (hT : ∀ j < 4, s.v (B j) = bitTab j) (hlo : s.v .v1 = x &&& allBytes 0x0F)
    (hhi : s.v .v0 = VArr.b16.map2 (fun _ _ b => b >>> 4) x x)
    (hin : ∀ i < 8, InRegions s.wr (vAddr a i) 16) :
    ∃ s', runBlock isa ((List.range k).flatMap keySlices) s = some s' ∧
      (∀ i < 8, i % 4 < k → s'.mem.readW (vAddr a i) 128 = plane x i) ∧
      Frame [⟨a, 128⟩] s.mem s'.mem ∧ (∀ r, r ≠ .v2 → r ≠ .v3 → s'.v r = s.v r) ∧ s'.gpr = s.gpr ∧
      s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  induction k with
  | zero => exact ⟨s, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _, fun _ _ _ => rfl,
      rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨t, ht, tm, tf, tv, tg, trd, twr, tsp⟩ := ih (by omega_using [hk])
    obtain hk4 : k < 4 := by omega_using [hk]
    obtain ⟨u, hu, um, uv, ug, urd, uwr, usp⟩ := keySlices_ok (s := t) (a := a) (x := x) hk4
      (by rw [tg]; exact ha)
      (by rw [tv _ (B_ne k (by omega_using [hk4])).2.2.1 (B_ne k (by omega_using [hk4])).2.2.2]; exact hT k hk4)
      (by rw [tv _ (by decide) (by decide)]; exact hlo)
      (by rw [tv _ (by decide) (by decide)]; exact hhi) (fun i hi => by rw [twr]; exact hin i hi)
    rw [range_flatMap_succ]
    refine ⟨u, runBlock_cat_some ht hu, fun i hi hik => ?_, ?_, fun r h2 h3 => (uv r h2 h3).trans (tv r h2 h3),
      ug.trans tg, urd.trans trd, uwr.trans twr, usp.trans tsp⟩
    · rw [um]
      by_cases h4 : i = k + 4
      · subst h4
        exact Mem.readW_writeW_self _ (vAddr a (k + 4)) 16 (plane x (k + 4)) (by decide)
      · rw [Mem.readW_writeW_sep (slot_sep a (by omega_using [hi]) (by omega_using [hk4]) h4) (by decide)]
        by_cases h0 : i = k
        · subst h0
          exact Mem.readW_writeW_self _ (vAddr a i) 16 (plane x i) (by decide)
        · rw [Mem.readW_writeW_sep (slot_sep a (by omega_using [hi]) (by omega_using [hk4]) h0) (by decide)]
          exact tm i hi (by omega_using [hi, hik, h4, h0, hk4])
    · rw [um]
      exact (tf.writeW (List.mem_singleton_self _) _ (slot_contains (n := 8) a (by omega_using [hk4]) (by decide))).writeW
        (List.mem_singleton_self _) _ (slot_contains (n := 8) a (by omega_using [hk4]) (by decide))

/-- The constants of the key loop, before round key `j`. -/
def KConsts (j : Nat) (s : State) : Prop :=
  (∀ i < 6, s.v (B i) = keyConst i) ∧ s.v (B 6) = if j = 0 then 0 else allBytes 0x63

/-- One round key bitsliced, and on to the next. -/
theorem keyBody_ok {s : State} {S b : Addr} {j : Nat} (hS : (⟨S, 240⟩ : Region) ∈ s.rd)
    (hb : ScrIn b s.wr) (h0 : s.gpr .x0 = S + BitVec.ofNat 64 (16 * j))
    (h7 : s.gpr .x7 = b + BitVec.ofNat 64 (128 + 128 * j)) (hj : j ≤ 14) (hc : KConsts j s) :
    ∃ s', runBlock isa keyBody s = some s' ∧
      s'.gpr .x0 = S + BitVec.ofNat 64 (16 * (j + 1)) ∧
      s'.gpr .x7 = b + BitVec.ofNat 64 (128 + 128 * (j + 1)) ∧
      s'.gpr kp = s.gpr kp - BitVec.ofNat 64 1 ∧
      (∀ g, g ≠ .x0 → g ≠ .x7 → g ≠ kp → s'.gpr g = s.gpr g) ∧
      KConsts (j + 1) s' ∧
      (∀ i < 8, s'.mem.readW (vAddr (b + BitVec.ofNat 64 (128 + 128 * j)) i) 128 =
        plane (s.mem.readW (S + BitVec.ofNat 64 (16 * j)) 128 ^^^ (if j = 0 then 0 else allBytes 0x63)) i) ∧
      Frame [⟨b + BitVec.ofNat 64 (128 + 128 * j), 128⟩] s.mem s'.mem ∧ s'.rd = s.rd ∧
      s'.wr = s.wr ∧ s'.sp = s.sp := by
  obtain ⟨L, hL, _, hb⟩ := hb
  obtain ⟨hc5, hc6⟩ := hc
  -- The load, and the halves of the bytes.
  obtain hin0 : InRegions (s.rd ++ s.wr) (vAddr (s.gpr .x0) 0) 16 :=
    ⟨⟨S, 240⟩, List.mem_append_left _ hS, by
      rw [h0, key_addr]; exact Offset.contains_base S (by omega_using [hj]) (by omega_using [hj])⟩
  let x := s.mem.readW (S + BitVec.ofNat 64 (16 * j)) 128 ^^^ (if j = 0 then 0 else allBytes 0x63)
  let t₁ := s.setV .v0 (s.mem.readW (vAddr (s.gpr .x0) 0) 128)
  let t₂ := t₁.setV .v0 (t₁.v .v0 ^^^ t₁.v (B 6))
  let t₃ := t₂.setV .v1 (t₂.v .v0 &&& t₂.v (B 4))
  let t := t₃.setV .v0 (VArr.b16.map2 (fun _ _ b => b >>> 4) (t₃.v .v0) (t₃.v .v0))
  obtain x₂ : t₂.v .v0 = x := by
    simp only [t₂, t₁, v_setV_self, v_setV_of_ne _ _ (show B 6 ≠ .v0 by decide), hc6, x, h0, key_addr,
      Nat.mul_zero, Nat.add_zero]
  obtain ht : runBlock isa ([.ldrq .v0 .x0 0, veor .v0 .v0 (B 6), vand .v1 .v0 (B 4),
      .vop (.shift .ushr .b16 .v0 .v0 4)] : List Instr) s = some t := by
    rw [runBlock_cons, show (Instr.ldrq .v0 .x0 0) = .ldrq .v0 .x0 (16 * 0) from rfl,
      ldrq_ok (by decide) hin0, runStep_some, runBlock_cons, veor, exec_vop_some rfl, runStep_some,
      runBlock_cons, vand, exec_vop_some rfl, runStep_some, runBlock_cons, exec_vop_some rfl, runStep_some,
      runBlock_nil]
    rfl
  obtain tB : ∀ i < 8, t.v (B i) = s.v (B i) := fun i hi => by
    obtain ⟨b0, b1, _, _⟩ := B_ne i hi
    simp only [t, t₃, t₂, t₁, v_setV_of_ne _ _ b0, v_setV_of_ne _ _ b1]
  obtain lo : t.v .v1 = x &&& allBytes 0x0F := by
    simp only [t, t₃, v_setV_self, v_setV_of_ne _ _ (show VReg.v1 ≠ .v0 by decide), x₂]
    congr 1
    show (s.setV .v0 _ |>.setV .v0 _).v (B 4) = _
    rw [v_setV_of_ne _ _ (by decide), v_setV_of_ne _ _ (by decide), hc5 4 (by decide)]
    rfl
  obtain hi : t.v .v0 = VArr.b16.map2 (fun _ _ b => b >>> 4) x x := by
    simp only [t, t₃, v_setV_self, v_setV_of_ne _ _ (show VReg.v0 ≠ .v1 by decide), x₂]
  -- The slices.
  obtain ⟨u, hu, um, uf, uv, ug, urd, uwr, usp⟩ := keyWords_ok 4 (Nat.le_refl 4) (s := t)
    (a := b + BitVec.ofNat 64 (128 + 128 * j)) (x := x) h7
    (fun i hi4 => by
      rw [tB i (by omega_using [hi4]), hc5 i (by omega_using [hi4])]
      exact (by decide : ∀ i < 4, keyConst i = bitTab i) i hi4) lo hi
    (fun i hi => ⟨⟨b, L⟩, hb, by
      rw [key_addr]
      exact Offset.contains_base b (by omega_using [hj, hi, hL]) (by omega_using [hj, hi])⟩)
  -- The steps.
  let v := u.setV (B 6) (u.v (B 5))
  let w := ((v.write .x .x0 (v.read .x .x0 + BitVec.ofNat 64 16)).write .x .x7
    ((v.write .x .x0 (v.read .x .x0 + BitVec.ofNat 64 16)).read .x .x7 + BitVec.ofNat 64 128))
  obtain hw : runBlock isa ([.vop (.mov (B 6) (B 5)), .addImm .x .x0 .x0 16, .addImm .x .x7 .x7 128,
      .subImm .x kp kp 1] : List Instr) u = some (w.write .x kp (w.read .x kp - BitVec.ofNat 64 1)) := by
    rw [runBlock_cons, exec_vop_some rfl, runStep_some, runBlock_cons, exec_addImm_x (by decide),
      runStep_some, runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_cons,
      exec_subImm_x (by decide), runStep_some, runBlock_nil]
  obtain ug' : ∀ g, v.gpr g = s.gpr g := fun g => by show u.gpr g = _; rw [ug]; rfl
  obtain vB : ∀ i < 6, v.v (B i) = keyConst i := fun i hi => by
    obtain ⟨_, _, b2, b3⟩ := B_ne i (by omega_using [hi])
    simp only [v, v_setV_of_ne _ _ ((by decide : ∀ i < 6, B i ≠ B 6) i hi)]
    rw [uv _ b2 b3, tB i (by omega_using [hi]), hc5 i hi]
  refine ⟨_, runBlock_cat_some ht (runBlock_cat_some hu hw), ?_, ?_, ?_, fun g g0 g7 gk => ?_,
    ⟨vB, ?_⟩, fun i hi => ?_, ?_, urd, uwr, usp⟩
  · simp only [w, State.write, State.read, BitVec.setWidth_eq, kp]
    simp only [show (Reg.x0 = Reg.x8) = False from by decide, show (Reg.x0 = Reg.x7) = False from by decide,
      ite_false, ite_true]
    rw [ug', h0, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * j + 16 = 16 * (j + 1) by omega_using []]
  · simp only [w, State.write, State.read, BitVec.setWidth_eq, kp]
    simp only [show (Reg.x7 = Reg.x8) = False from by decide, show (Reg.x7 = Reg.x0) = False from by decide,
      ite_false, ite_true]
    rw [ug', h7, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 128 + 128 * j + 128 = 128 + 128 * (j + 1) by omega_using []]
  · simp only [w, State.write, State.read, BitVec.setWidth_eq, kp]
    simp only [show (Reg.x8 = Reg.x7) = False from by decide, show (Reg.x8 = Reg.x0) = False from by decide,
      ite_false, ite_true]
    rw [ug']
  · simp only [w, State.write, g0, g7, gk, ite_false]
    exact ug' g
  · show (u.setV (B 6) (u.v (B 5))).v (B 6) = _
    rw [v_setV_self, ite_eq_right (by omega_using []), uv _ (by decide) (by decide), tB 5 (by decide),
      hc5 5 (by decide)]
    rfl
  · show u.mem.readW _ 128 = _
    rw [um i hi (Nat.mod_lt i (by decide))]
  · exact uf

theorem eval_nz {s : State} {r : Reg} {k : Nat} (h : s.gpr r = BitVec.ofNat 64 k) (hk : k < 2 ^ 64) :
    AArch64.eval (.nonzero .x r) s = some (!decide (k = 0)) := by
  simp only [AArch64.eval, State.read, Size.bits, BitVec.setWidth_eq, h, ofNat_ne_zero hk]

/-- The key with `{63}` added, as `keyBody` has it. -/
theorem keyIs_rkey {x : BitVec 128} {w : List Byte} {j : Nat} (hl : (roundKey w j).length = 16)
    (h : KeyIs x (roundKey w j)) : KeyIs (x ^^^ (if j = 0 then 0 else allBytes 0x63)) (rkey w j) := by
  intro i hi
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left rfl, rkey, ite_eq_left rfl, show x ^^^ 0 = x from BitVec.xor_zero]; exact h i hi
  · rw [ite_eq_right hj, rkey, ite_eq_right hj, StraightQ.vbyte_xor, vbyte_allBytes _ hi, h i hi,
      getD_rk63 _ (by rw [hl]; exact hi)]

/-- Before round key `j` is bitsliced; the key loop starts in `s₂`. -/
structure KInv (s₂ : State) (S b : Addr) (R : Nat) (w : List Byte) (j : Nat) (s : State) : Prop where
  hx0 : s.gpr .x0 = S + BitVec.ofNat 64 (16 * j)
  hx7 : s.gpr .x7 = b + BitVec.ofNat 64 (128 + 128 * j)
  hkp : s.gpr kp = BitVec.ofNat 64 (R + 1 - j)
  keep : ∀ g, g ≠ .x0 → g ≠ .x7 → g ≠ kp → s.gpr g = s₂.gpr g
  consts : KConsts j s
  rd : s.rd = s₂.rd
  wr : s.wr = s₂.wr
  sp : s.sp = s₂.sp
  keys : ∀ i < j, KeyRel (fun k => s.mem.readW (vAddr (b + BitVec.ofNat 64 (128 + 128 * i)) k) 128)
    (rkey w i)
  frame : Frame [⟨b + BitVec.ofNat 64 128, 1920⟩] s₂.mem s.mem

/-- The key loop: every round key bitsliced. -/
theorem keyLoop_ok {s₂ : State} {S b : Addr} {R : Nat} {w : List Byte}
    (hS : (⟨S, 240⟩ : Region) ∈ s₂.rd) (hb : ScrIn b s₂.wr)
    (hd : Region.Disjoint ⟨S, 240⟩ ⟨b, 2048⟩) (hR : R ≤ 14)
    (hw : w = bytesAt s₂.mem S (16 * (R + 1))) {s : State} (hi : KInv s₂ S b R w 0 s) :
    WP isa (.loop (.block keyBody) (.nonzero .x kp)) s (KInv s₂ S b R w (R + 1)) := by
  refine WP.loop (M := isa) (fun n s => ∃ j, n = R - j ∧ j ≤ R ∧ KInv s₂ S b R w j s)
    (fun n s hs => ?_) R s ⟨0, rfl, Nat.zero_le _, hi⟩
  obtain ⟨j, rfl, hj, hk⟩ := hs
  obtain ⟨s', hs', x0', x7', kp', keep', consts', keyj, fr', rd', wr', sp'⟩ :=
    keyBody_ok (S := S) (b := b) (j := j) (by rw [hk.rd]; exact hS) (by rw [hk.wr]; exact hb) hk.hx0
      hk.hx7 (by omega_using [hj, hR]) hk.consts
  refine WP.of_runBlock ⟨s', hs', ?_⟩
  obtain hkp : s'.gpr kp = BitVec.ofNat 64 (R - j) := by
    rw [kp', hk.hkp, Offset.ofNat_sub_ofNat (by omega_using [hj]),
      show R + 1 - j - 1 = R - j by omega_using [hj]]
  obtain inv' : KInv s₂ S b R w (j + 1) s' :=
    { hx0 := x0'
      hx7 := x7'
      hkp := by rw [hkp, show R + 1 - (j + 1) = R - j by omega_using []]
      keep := fun g g0 g7 gk => (keep' g g0 g7 gk).trans (hk.keep g g0 g7 gk)
      consts := consts'
      rd := rd'.trans hk.rd
      wr := wr'.trans hk.wr
      sp := sp'.trans hk.sp
      keys := fun i hi => by
        by_cases hij : i = j
        · subst hij
          obtain hkey : KeyIs (s₂.mem.readW (S + BitVec.ofNat 64 (16 * i)) 128) (roundKey w i) := by
            rw [hw]; exact keyIs_readW _ _ (by omega_using [hj])
          obtain hl : (roundKey w i).length = 16 := by
            rw [hw]
            simp only [roundKey, bytesAt, List.length_take, List.length_drop, List.length_map, List.length_range]
            omega_using [hj]
          obtain hrd : s.mem.readW (S + BitVec.ofNat 64 (16 * i)) 128 =
              s₂.mem.readW (S + BitVec.ofNat 64 (16 * i)) 128 :=
            hk.frame.readW (r := ⟨S, 240⟩)
              (Offset.contains_base S (by omega_using [hj, hR]) (by omega_using [hj, hR]))
              (fun r hr => by
                simp only [List.mem_singleton] at hr; subst hr
                exact hd.sub_right (Offset.sub_base b (by omega_using []))) (by decide)
          exact keyRel_congr (keyRel_plane (keyIs_rkey hl hkey)) fun k hk8 => by rw [keyj k hk8, hrd]
        · have hlt : i < j := by omega_using [hi, hij]
          refine keyRel_congr (hk.keys i hlt) fun k hk8 => ?_
          obtain hc : (⟨b + BitVec.ofNat 64 (128 + 128 * i), 128⟩ : Region).Contains
              (vAddr (b + BitVec.ofNat 64 (128 + 128 * i)) k) (128 / 8) := by
            rw [key_addr]
            exact Offset.contains b (by omega_using []) (by omega_using [hk8]) (by omega_using [hlt, hj, hR])
          refine fr'.readW hc (fun r hr => ?_) (by decide)
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint b (Or.inl (by omega_using [hlt])) (by omega_using [hlt, hj, hR])
            (by omega_using [hj, hR])
      frame := hk.frame.trans (fr'.sub fun r hr => ⟨⟨b + BitVec.ofNat 64 128, 1920⟩, by simp, by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.sub b (by omega_using []) (by omega_using [hj, hR])⟩) }
  obtain hz := eval_nz hkp (by omega_using [hR])
  by_cases hlast : j = R
  · subst hlast
    exact .inl ⟨hz.trans (by simp), inv'⟩
  · exact .inr ⟨hz.trans (by simp [show R - j ≠ 0 by omega_using [hj, hlast]]), R - (j + 1),
      by omega_using [hj, hlast], j + 1, rfl, by omega_using [hj, hlast], inv'⟩

/-! ### The indices and constants -/

/-- Constants to slots of the scratch buffer. -/
theorem setIdx_wp (b : Addr) : ∀ (l : List (Nat × BitVec 128)),
    (∀ e ∈ l, e.1 % 16 = 0 ∧ 64 ≤ e.1 ∧ e.1 < 128) → l.Pairwise (fun e f => e.1 ≠ f.1) → ∀ {s : State},
    s.gpr sb = b → ScrIn b s.wr →
    WP isa (.block (l.flatMap fun e => const128 .v0 e.2 ++ ([.strq .v0 sb e.1] : List Instr))) s fun t =>
      (∀ e ∈ l, t.mem.readW (b + BitVec.ofNat 64 e.1) 128 = e.2) ∧
      (∀ o, o % 16 = 0 → o < 128 → (∀ e ∈ l, e.1 ≠ o) →
        t.mem.readW (b + BitVec.ofNat 64 o) 128 = s.mem.readW (b + BitVec.ofNat 64 o) 128) ∧
      Frame [⟨b, 128⟩] s.mem t.mem ∧ (∀ g, g ≠ .x6 → g ≠ .x7 → t.gpr g = s.gpr g) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp
  | [], _, _, s, _, _ => WP.block_nil ⟨fun _ h => (by cases h), fun _ _ _ _ => rfl, Frame.refl _ _, fun _ _ _ => rfl,
      rfl, rfl, rfl⟩
  | e :: l, hl, hpw, s, hb, hscr => by
    rw [List.flatMap_cons, WP.block_append_iff, WP.block_append_iff]
    obtain ⟨he16, he64, he128⟩ := hl e List.mem_cons_self
    refine WP.mono (const128_ok s .v0 e.2) fun a ⟨av, _, ag, am, ard, awr, asp⟩ => ?_
    obtain hab : a.gpr sb = b := (ag sb (by decide) (by decide)).trans hb
    obtain ⟨L, hL, hL', hm⟩ := hscr
    let k := e.1 / 16
    obtain hk : e.1 = 16 * k := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he16)).symm
    let c : State := { a with mem := a.mem.writeW (vAddr (a.gpr sb) k) (a.v .v0) }
    obtain hcont : (⟨b, L⟩ : Region).Contains (vAddr b k) 16 :=
      Offset.contains_base _ (by omega_using [hk, he128, hL]) (by omega_using [hk, he128])
    obtain hc : exec (.strq .v0 sb e.1) a = some c := by
      rw [hk]
      exact strq_ok (by omega_using [hk, he128]) (by rw [hab, awr]; exact ⟨_, hm, hcont⟩)
    obtain cm : c.mem = a.mem.writeW (vAddr b k) e.2 := by
      show a.mem.writeW (vAddr (a.gpr sb) k) (a.v .v0) = _; rw [hab, av]
    refine WP.of_runBlock ⟨c, by rw [runBlock_cons, hc, runStep_some, runBlock_nil], ?_⟩
    refine WP.mono (setIdx_wp b l (fun f hf => hl f (List.mem_cons_of_mem _ hf)) (List.pairwise_cons.mp hpw).2
      (s := c) hab ⟨L, hL, hL', by show _ ∈ a.wr; rw [awr]; exact hm⟩)
      fun t ⟨tl, to, tf, tg, trd, twr, tsp⟩ => ?_
    obtain hne := (List.pairwise_cons.mp hpw).1
    refine ⟨fun f hf => ?_, fun o h1 h2 h3 => ?_, ?_, fun g h6 h7 => (tg g h6 h7).trans (ag g h6 h7),
      trd.trans ard, twr.trans awr, tsp.trans asp⟩
    · rcases List.mem_cons.mp hf with rfl | hf
      · rw [to _ he16 he128 fun g hg h => hne g hg h.symm, cm, hk]
        exact Mem.readW_writeW_self _ (vAddr b k) 16 f.2 (by decide)
      · exact tl f hf
    · rw [to o h1 h2 fun g hg => h3 g (List.mem_cons_of_mem _ hg), cm,
        show o = 16 * (o / 16) by omega_using [h1],
        Mem.readW_writeW_sep (slot_sep b (by omega_using [h2]) (by omega_using [hk, he128]) (by
          have := h3 e List.mem_cons_self
          omega_using [this, hk, h1])) (by decide), am]
    · refine Frame.trans ?_ tf
      rw [cm, ← am]
      exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
        (slot_contains (n := 8) b (by omega_using [hk, he128]) (by decide))

/-- The key loop's constants. -/
theorem setKeyConsts_wp (k : Nat) (hk : k ≤ 7) (s : State) :
    WP isa (.block ((List.range k).flatMap fun k => const128 (B k) (keyConst k))) s fun t =>
      (∀ j < k, t.v (B j) = keyConst j) ∧ t.mem = s.mem ∧
      (∀ g, g ≠ .x6 → g ≠ .x7 → t.gpr g = s.gpr g) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  induction k with
  | zero => exact WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl, fun _ _ _ => rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rw [range_flatMap_succ, WP.block_append_iff]
    refine WP.mono (ih (by omega_using [hk])) fun a ⟨av, am, ag, ard, awr, asp⟩ => ?_
    refine WP.mono (const128_ok a (B k) (keyConst k)) fun t ⟨tv, to, tg, tm, trd, twr, tsp⟩ => ?_
    refine ⟨fun j hj => ?_, tm.trans am, fun g h6 h7 => (tg g h6 h7).trans (ag g h6 h7), trd.trans ard,
      twr.trans awr, tsp.trans asp⟩
    by_cases hjk : j = k
    · subst hjk; exact tv
    · rw [to _ fun h => hjk (B_inj j (by omega_using [hj, hk]) k (by omega_using [hk]) h)]
      exact av j (by omega_using [hj, hjk])

/-- `keys`: the round keys bitsliced, and the indices, in the scratch buffer. -/
theorem keys_wp {s : State} {S b : Addr} {R : Nat} {w : List Byte}
    (hS : (⟨S, 240⟩ : Region) ∈ s.rd) (hb : ScrIn b s.wr)
    (hd : Region.Disjoint ⟨S, 240⟩ ⟨b, 2048⟩) (hR : R ≤ 14)
    (hw : w = bytesAt s.mem S (16 * (R + 1))) (h0 : s.gpr .x0 = S) (h5 : s.gpr sb = b)
    (h1 : s.gpr .x1 = BitVec.ofNat 64 R) {P : State → Prop}
    (h : ∀ s', KeysAt s'.mem b R w →
      (∀ g, g ≠ .x0 → g ≠ .x6 → g ≠ .x7 → g ≠ kp → s'.gpr g = s.gpr g) →
      Frame [⟨b, 2048⟩] s.mem s'.mem → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → P s') :
    WP isa keys s P := by
  unfold keys
  refine WP.seq ?_
  rw [keySetup, WP.block_append_iff]
  refine WP.mono (setIdx_wp b idxSlots (by decide) (by decide) h5 hb)
    fun a ⟨al, _, af, ag, ard, awr, asp⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (setKeyConsts_wp 7 (Nat.le_refl 7) a) fun c ⟨cv, cm, cg, crd, cwr, csp⟩ => ?_
  let s₃ := c.write .x .x7 (c.read .x sb + BitVec.ofNat 64 128)
  let s₄ := s₃.write .x kp (s₃.read .x .x1 + BitVec.ofNat 64 1)
  refine WP.of_runBlock ⟨s₄, by
    rw [runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_cons,
      exec_addImm_x (by decide), runStep_some, runBlock_nil], ?_⟩
  obtain g₄ : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ kp → s₄.gpr r = s.gpr r := fun r h6 h7 hk => by
    simp [s₄, s₃, State.write, h7, hk, cg r h6 h7, ag r h6 h7]
  obtain x7₄ : s₄.gpr .x7 = b + BitVec.ofNat 64 (128 + 128 * 0) := by
    obtain e : s₄.gpr .x7 = c.gpr sb + BitVec.ofNat 64 128 := by
      simp [s₄, s₃, State.write, State.read, kp]
    rw [e, cg sb (by decide) (by decide), ag sb (by decide) (by decide), h5]
  obtain kp₄ : s₄.gpr kp = BitVec.ofNat 64 (R + 1 - 0) := by
    obtain e : s₄.gpr kp = c.gpr .x1 + BitVec.ofNat 64 1 := by
      simp [s₄, s₃, State.write, State.read, kp]
    rw [e, cg .x1 (by decide) (by decide), ag .x1 (by decide) (by decide), h1, ← BitVec.ofNat_add,
      Nat.sub_zero]
  have m₄ : s₄.mem = a.mem := cm
  obtain fr₄ : Frame [⟨b, 2048⟩] s.mem s₄.mem := by
    rw [m₄]
    exact af.sub fun r hr => ⟨⟨b, 2048⟩, by simp, by
      simp only [List.mem_singleton] at hr; subst hr
      exact Region.sub_prefix (by omega_using [])⟩
  obtain rd₄ : s₄.rd = s.rd := crd.trans ard
  obtain wr₄ : s₄.wr = s.wr := cwr.trans awr
  obtain hw₄ : w = bytesAt s₄.mem S (16 * (R + 1)) := by
    rw [hw]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    exact (fr₄.bytes (R := ⟨S, 240⟩) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hd) (by show 240 ≤ 2 ^ 64; decide)
      (show i < 240 by omega_using [hi, hR])).symm
  obtain hi₀ : KInv s₄ S b R w 0 s₄ :=
    { hx0 := by
        rw [g₄ .x0 (by decide) (by decide) (by decide), h0]; simp
      hx7 := x7₄
      hkp := kp₄
      keep := fun _ _ _ _ => rfl
      consts := ⟨fun i hi => cv i (by omega_using [hi]), cv 6 (by decide)⟩
      rd := rfl
      wr := rfl
      sp := rfl
      keys := fun i hi => absurd hi (by omega_using [])
      frame := Frame.refl _ _ }
  refine WP.mono (keyLoop_ok (S := S) (b := b) (R := R) (w := w) (by rw [rd₄]; exact hS)
    (by rw [wr₄]; exact hb) hd hR hw₄ hi₀) fun s₅ hk₅ => ?_
  refine h s₅ ⟨fun o v hov => ?_, fun j hj => hk₅.keys j (by omega_using [hj])⟩
    (fun g g0 g6 g7 gk => (hk₅.keep g g0 g7 gk).trans (g₄ g g6 g7 gk)) ?_ (hk₅.rd.trans rd₄)
    (hk₅.wr.trans wr₄) (hk₅.sp.trans (csp.trans asp))
  · have ho : o < 112 + 1 :=
      (by decide : ∀ o ∈ idxSlots.map (·.1), o < 112 + 1) o (List.mem_map.mpr ⟨_, hov, rfl⟩)
    rw [hk₅.frame.readW (r := ⟨b, 128⟩) (Offset.contains_base _ (by omega_using [ho]) (by omega_using [ho]))
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (Offset.disjoint_base _ (by omega_using []) (by omega_using [])).symm) (by decide), m₄]
    exact al (o, v) hov
  · exact fr₄.trans (hk₅.frame.sub fun r hr => ⟨⟨b, 2048⟩, by simp, by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.sub_base b (by omega_using [])⟩)

/-! ## Loading and storing the blocks of a group -/

theorem A_inj : ∀ i < 8, ∀ j < 8, A i = A j → i = j := by decide

/-- The blocks `k`, … of a group loaded, while there are blocks left (`c`). -/
theorem loadFrom_wp (fuel : Nat) : ∀ (k : Nat), k + fuel = 7 → ∀ {s : State} {c : Nat}
    {P : State → Prop}, s.gpr .x4 = BitVec.ofNat 64 c → k < c → c < 2 ^ 64 →
    (∀ i < 8, i < c → InRegions (s.rd ++ s.wr) (vAddr (s.gpr .x3) i) 16) →
    (∀ s', (∀ i, k ≤ i → i < 8 → i < c → s'.v (A i) = s.mem.readW (vAddr (s.gpr .x3) i) 128) →
      (∀ r, (∀ i, k ≤ i → i < 8 → r ≠ A i) → s'.v r = s.v r) →
      (∀ g, g ≠ .x6 → s'.gpr g = s.gpr g) → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr →
      s'.sp = s.sp → P s') →
    WP isa (loadFrom fuel k) s P := by
  induction fuel with
  | zero =>
    intro k hk s c P h4 hkc hc hin hP
    obtain hk7 : k = 7 := by omega_using [hk]
    subst hk7
    simp only [loadFrom]
    refine WP.of_runBlock ⟨s.setV (A 7) (s.mem.readW (vAddr (s.gpr .x3) 7) 128), by
      rw [runBlock_cons, ldrq_ok (by decide) (hin 7 (by decide) hkc), runStep_some, runBlock_nil],
      hP _ (fun i hi hi8 _ => ?_) (fun r hr => ?_) (fun _ _ => rfl) rfl rfl rfl rfl⟩
    · have : i = 7 := by omega_using [hi, hi8]
      subst this; exact v_setV_self _ _ _
    · exact v_setV_of_ne _ _ (hr 7 (Nat.le_refl _) (by decide))
  | succ fuel ih =>
    intro k hk s c P h4 hkc hc hin hP
    obtain hk8 : k < 8 := by omega_using [hk]
    simp only [loadFrom]
    let u := s.setV (A k) (s.mem.readW (vAddr (s.gpr .x3) k) 128)
    let t := u.write .x .x6 (u.read .x .x4 - BitVec.ofNat 64 (k + 1))
    obtain ht : runBlock isa [.ldrq (A k) .x3 (16 * k), .subImm .x .x6 .x4 (k + 1)] s = some t := by
      rw [runBlock_cons, ldrq_ok (by omega_using [hk8]) (hin k hk8 hkc), runStep_some, runBlock_cons,
        exec_subImm_x (by omega_using [hk8]), runStep_some, runBlock_nil]
    obtain tg : ∀ g, g ≠ .x6 → t.gpr g = s.gpr g := fun g hg => by
      show (if g = Reg.x6 then _ else s.gpr g) = _
      rw [ite_eq_right hg]
    obtain t6 : t.gpr .x6 = BitVec.ofNat 64 (c - (k + 1)) := by
      obtain e : t.gpr .x6 = s.gpr .x4 - BitVec.ofNat 64 (k + 1) := by
        simp [t, u, State.write, State.read, State.setV]
      rw [e, h4, Offset.ofNat_sub_ofNat (by omega_using [hkc])]
    refine WP.seq (WP.of_runBlock ⟨t, ht, ?_⟩)
    refine WP.ite _ (eval_nz t6 (by omega_using [hc])) (fun hb => ?_) (fun hb => ?_)
    · have hlt : k + 1 < c := by
        have : c - (k + 1) ≠ 0 := by simpa using hb
        omega_using [this]
      refine ih (k + 1) (by omega_using [hk]) (c := c) ((tg .x4 (by decide)).trans h4) hlt hc
        (fun i hi8 hic => by
          rw [tg .x3 (by decide)]; exact hin i hi8 hic)
        fun s' hv ho hg hm hrd hwr hsp => hP s' (fun i hki hi8 hic => ?_) (fun r hr => ?_)
          (fun g hg6 => (hg g hg6).trans (tg g hg6)) hm hrd hwr hsp
      · by_cases hik : i = k
        · subst hik
          rw [ho (A i) fun j hj hj8 => fun e => by
            have := A_inj i hi8 j hj8 e
            omega_using [hj, this]]
          exact v_setV_self _ _ _
        · rw [hv i (by omega_using [hki, hik]) hi8 hic, tg .x3 (by decide)]
          rfl
      · rw [ho r fun i hi hi8 => hr i (by omega_using [hi]) hi8]
        exact v_setV_of_ne _ _ (hr k (Nat.le_refl _) hk8)
    · have heq : c = k + 1 := by
        have : c - (k + 1) = 0 := by simpa using hb
        omega_using [this, hkc]
      refine WP.block_nil (hP t (fun i hki hi8 hic => ?_) (fun r hr => ?_) tg rfl rfl rfl rfl)
      · have : i = k := by omega_using [hki, hic, heq]
        subst this; exact v_setV_self _ _ _
      · exact v_setV_of_ne _ _ (hr k (Nat.le_refl _) hk8)

theorem writeQ_apply (m : Mem) (a x : Addr) (v : BitVec 128) :
    m.writeW a v x = if (x - a).toNat < 16 then vbyte v (x - a).toNat else m x := by
  show (if (x - a).toNat < 128 / 8 then
    (v.setWidth (8 * (128 / 8))).extractLsb' (8 * (x - a).toNat) 8 else m x) = _
  rw [BitVec.setWidth_eq]
  rfl

/-- One more block stored. -/
theorem ecbInv_stepQ {m₀ m : Mem} {D : Addr} {n k : Nat} {F : Nat → Spec.Aes.State} {v : BitVec 128}
    (hn : 16 * n ≤ 2 ^ 64) (hk : k < n) (h : EcbInv m₀ m D n k F)
    (hv : ∀ t < 16, vbyte v t = (F k).getD t 0) :
    EcbInv m₀ (m.writeW (D + BitVec.ofNat 64 (16 * k)) v) D n (k + 1) F ∧
      Frame [⟨D, 16 * n⟩] m (m.writeW (D + BitVec.ofNat 64 (16 * k)) v) := by
  refine ⟨fun i hi => ?_, fun x hx => ?_⟩
  · rw [writeQ_apply, Offset.sub_toNat' D (by omega_using [hn, hk]) (by omega_using [hn, hi])]
    by_cases h1 : 16 * k ≤ i
    · rw [ite_eq_left h1]
      by_cases h2 : i - 16 * k < 16
      · rw [ite_eq_left h2, hv _ h2, ite_eq_left (show i < 16 * (k + 1) by omega_using [h2]),
          show i / 16 = k by omega_using [h1, h2], show i % 16 = i - 16 * k by omega_using [h1, h2]]
      · rw [ite_eq_right h2, h i hi, ite_eq_right (show ¬ i < 16 * k by omega_using [h2]),
          ite_eq_right (show ¬ i < 16 * (k + 1) by omega_using [h2])]
    · rw [ite_eq_right h1, ite_eq_right (show ¬ 2 ^ 64 + i - 16 * k < 16 by omega_using [hn, hk]),
        h i hi, ite_eq_left (show i < 16 * k by omega_using [h1]),
        ite_eq_left (show i < 16 * (k + 1) by omega_using [h1])]
  · have hx' : ¬ (x - D).toNat + 1 ≤ 16 * n := hx ⟨D, 16 * n⟩ (List.mem_singleton_self _)
    rw [writeQ_apply, ite_eq_right]
    have : 16 * k < 2 ^ 64 := by omega_using [hk, hn]
    have : (BitVec.ofNat 64 (16 * k)).toNat = 16 * k := by simp; omega_using [this]
    bv_omega

theorem blk_addr (D : Addr) (g k : Nat) :
    vAddr (D + BitVec.ofNat 64 (16 * (8 * g))) k = D + BitVec.ofNat 64 (16 * (8 * g + k)) := by
  rw [key_addr, Nat.mul_add]

/-- The results `k`, … of group `g` stored, while there are blocks left. -/
theorem storeFrom_wp (fuel : Nat) : ∀ (k : Nat), k + fuel = 7 → ∀ {s : State} {m₀ : Mem} {D : Addr}
    {n g : Nat} {F : Nat → Spec.Aes.State} {P : State → Prop},
    s.gpr .x3 = D + BitVec.ofNat 64 (16 * (8 * g)) → s.gpr .x4 = BitVec.ofNat 64 (n - 8 * g) →
    8 * g + k < n → 16 * n < 2 ^ 64 → (⟨D, 16 * n⟩ : Region) ∈ s.wr →
    EcbInv m₀ s.mem D n (8 * g + k) F →
    (∀ i < 8, 8 * g + i < n → ∀ t < 16, vbyte (s.v (B i)) t = (F (8 * g + i)).getD t 0) →
    (∀ s', EcbInv m₀ s'.mem D n (min n (8 * g + 8)) F → Frame [⟨D, 16 * n⟩] s.mem s'.mem →
      (∀ r, r ≠ .x6 → s'.gpr r = s.gpr r) → s'.v = s.v → s'.rd = s.rd → s'.wr = s.wr →
      s'.sp = s.sp → P s') →
    WP isa (storeFrom fuel k) s P := by
  induction fuel with
  | zero =>
    intro k hk s m₀ D n g F P h3 h4 hkn hn hwr hinv hv hP
    obtain hk7 : k = 7 := by omega_using [hk]
    subst hk7
    simp only [storeFrom]
    obtain hin : InRegions s.wr (vAddr (s.gpr .x3) 7) 16 := ⟨⟨D, 16 * n⟩, hwr, by
      rw [h3, blk_addr]
      exact Offset.contains_base D (by omega_using [hkn]) (by omega_using [hkn, hn])⟩
    obtain ⟨hi', hf'⟩ := ecbInv_stepQ (v := s.v (B 7)) (by omega_using [hn]) hkn hinv
      (hv 7 (by decide) hkn)
    refine WP.of_runBlock ⟨{ s with mem := s.mem.writeW (vAddr (s.gpr .x3) 7) (s.v (B 7)) }, by
      rw [runBlock_cons, strq_ok (by decide) hin, runStep_some, runBlock_nil],
      hP _ ?_ ?_ (fun _ _ => rfl) rfl rfl rfl rfl⟩
    · show EcbInv m₀ (s.mem.writeW (vAddr (s.gpr .x3) 7) (s.v (B 7))) D n _ F
      rw [h3, blk_addr, show min n (8 * g + 8) = 8 * g + 7 + 1 by omega_using [hkn]]
      exact hi'
    · show Frame _ s.mem (s.mem.writeW (vAddr (s.gpr .x3) 7) (s.v (B 7)))
      rw [h3, blk_addr]; exact hf'
  | succ fuel ih =>
    intro k hk s m₀ D n g F P h3 h4 hkn hn hwr hinv hv hP
    obtain hk8 : k < 8 := by omega_using [hk]
    simp only [storeFrom]
    obtain hin : InRegions s.wr (vAddr (s.gpr .x3) k) 16 := ⟨⟨D, 16 * n⟩, hwr, by
      rw [h3, blk_addr]
      exact Offset.contains_base D (by omega_using [hkn]) (by omega_using [hkn, hn])⟩
    obtain ⟨hi', hf'⟩ := ecbInv_stepQ (v := s.v (B k)) (by omega_using [hn]) hkn hinv
      (hv k hk8 hkn)
    let u : State := { s with mem := s.mem.writeW (vAddr (s.gpr .x3) k) (s.v (B k)) }
    let t := u.write .x .x6 (u.read .x .x4 - BitVec.ofNat 64 (k + 1))
    obtain ht : runBlock isa [.strq (B k) .x3 (16 * k), .subImm .x .x6 .x4 (k + 1)] s = some t := by
      rw [runBlock_cons, strq_ok (by omega_using [hk8]) hin, runStep_some, runBlock_cons,
        exec_subImm_x (by omega_using [hk8]), runStep_some, runBlock_nil]
    obtain tg : ∀ r, r ≠ .x6 → t.gpr r = s.gpr r := fun r hr => by
      show (if r = Reg.x6 then _ else s.gpr r) = _
      rw [ite_eq_right hr]
    obtain t6 : t.gpr .x6 = BitVec.ofNat 64 (n - 8 * g - (k + 1)) := by
      obtain e : t.gpr .x6 = s.gpr .x4 - BitVec.ofNat 64 (k + 1) := by
        simp [t, u, State.write, State.read]
      rw [e, h4, Offset.ofNat_sub_ofNat (by omega_using [hkn])]
    obtain tm : EcbInv m₀ t.mem D n (8 * g + k + 1) F := by
      show EcbInv m₀ (s.mem.writeW (vAddr (s.gpr .x3) k) (s.v (B k))) D n _ F
      rw [h3, blk_addr]; exact hi'
    obtain tf : Frame [⟨D, 16 * n⟩] s.mem t.mem := by
      show Frame _ s.mem (s.mem.writeW (vAddr (s.gpr .x3) k) (s.v (B k)))
      rw [h3, blk_addr]; exact hf'
    refine WP.seq (WP.of_runBlock ⟨t, ht, ?_⟩)
    refine WP.ite _ (eval_nz t6 (by omega_using [hn])) (fun hb => ?_) (fun hb => ?_)
    · have hlt : 8 * g + (k + 1) < n := by
        have : n - 8 * g - (k + 1) ≠ 0 := by simpa using hb
        omega_using [this]
      exact ih (k + 1) (by omega_using [hk]) (m₀ := m₀) (D := D) (n := n) (g := g) (F := F)
        ((tg .x3 (by decide)).trans h3) ((tg .x4 (by decide)).trans h4) hlt hn hwr tm hv
        fun s' hi hf hg hv' hrd hwr' hsp => hP s' hi (tf.trans hf)
          (fun r hr => (hg r hr).trans (tg r hr)) hv' hrd hwr' hsp
    · have heq : n = 8 * g + k + 1 := by
        have : n - 8 * g - (k + 1) = 0 := by simpa using hb
        omega_using [this, hkn]
      refine WP.block_nil (hP t ?_ tf tg rfl rfl rfl rfl)
      rw [show min n (8 * g + 8) = 8 * g + k + 1 by omega_using [heq, hk8]]
      exact tm

theorem shr3_ne (x : Nat) (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x >>> 3 != 0) = decide (8 ≤ x) := by
  by_cases h : 8 ≤ x
  · have : BitVec.ofNat 64 x >>> 3 ≠ 0 := by
      intro h'; have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow] at this
      simp at this; omega_using [this, h]
    simpa [h] using this
  · have : BitVec.ofNat 64 x >>> 3 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow]
      simp; omega_using [h]
    simp [this, h]

theorem exec_movz_x0 {s : State} {d : Reg} : exec (.movz .x d 0 0) s = some (s.write .x d 0) := by
  simp [reduceExec, Size.bits]

/-- On to the next group, if more than eight blocks were left (`c`). -/
theorem advance_wp {s : State} {c : Nat} (h4 : s.gpr .x4 = BitVec.ofNat 64 c) (hc : 0 < c)
    (hc64 : c < 2 ^ 64) {P : State → Prop}
    (h : ∀ s', (8 < c → s'.gpr .x3 = s.gpr .x3 + BitVec.ofNat 64 128 ∧
        s'.gpr .x4 = BitVec.ofNat 64 (c - 8)) →
      (¬ 8 < c → s'.gpr .x4 = BitVec.ofNat 64 0) →
      (∀ g, g ≠ .x6 → g ≠ .x3 → g ≠ .x4 → s'.gpr g = s.gpr g) → s'.v = s.v → s'.mem = s.mem →
      s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → P s') :
    WP isa advance s P := by
  unfold advance
  let u := s.write .x .x6 (s.read .x .x4 - BitVec.ofNat 64 1)
  let t := u.write .x .x6 (u.read .x .x6 >>> 3)
  obtain ht : runBlock isa [.subImm .x .x6 .x4 1, .lsr .x .x6 .x6 3] s = some t := by
    rw [runBlock_cons, exec_subImm_x (by decide), runStep_some, runBlock_cons,
      exec_lsr_x (by decide), runStep_some, runBlock_nil]
  obtain tg : ∀ r, r ≠ .x6 → t.gpr r = s.gpr r := fun r hr => by
    simp [t, u, State.write, hr]
  obtain t6 : t.gpr .x6 = BitVec.ofNat 64 (c - 1) >>> 3 := by
    obtain e : t.gpr .x6 = (s.gpr .x4 - BitVec.ofNat 64 1) >>> 3 := by
      simp [t, u, State.write, State.read]
    rw [e, h4, Offset.ofNat_sub_ofNat (by omega_using [hc])]
  obtain hev : AArch64.eval (.nonzero .x .x6) t = some (decide (8 ≤ c - 1)) := by
    simp only [AArch64.eval, State.read, Size.bits, BitVec.setWidth_eq, t6,
      shr3_ne _ (show c - 1 < 2 ^ 64 by omega_using [hc64])]
  refine WP.seq (WP.of_runBlock ⟨t, ht, ?_⟩)
  refine WP.ite _ hev (fun hb => ?_) (fun hb => ?_)
  · have h8 : 8 < c := by
      have : 8 ≤ c - 1 := by simpa using hb
      omega_using [this]
    let w := t.write .x .x3 (t.read .x .x3 + BitVec.ofNat 64 128)
    refine WP.of_runBlock ⟨w.write .x .x4 (w.read .x .x4 - BitVec.ofNat 64 8), by
      rw [runBlock_cons, exec_addImm_x (by decide), runStep_some, runBlock_cons,
        exec_subImm_x (by decide), runStep_some, runBlock_nil], h _ (fun _ => ⟨?_, ?_⟩)
      (fun hn => absurd h8 hn) (fun g g6 g3 g4 => ?_) rfl rfl rfl rfl rfl⟩
    · simp [w, State.write, State.read, tg .x3 (by decide)]
    · have e : (w.write .x .x4 (w.read .x .x4 - BitVec.ofNat 64 8)).gpr .x4 =
          s.gpr .x4 - BitVec.ofNat 64 8 := by
        simp [w, State.write, State.read, tg .x4 (by decide)]
      rw [e, h4, Offset.ofNat_sub_ofNat (by omega_using [h8])]
    · simp [w, State.write, g3, g4, tg g g6]
  · have h8 : ¬ 8 < c := by
      have : ¬ 8 ≤ c - 1 := by simpa using hb
      omega_using [this]
    refine WP.of_runBlock ⟨t.write .x .x4 0, by rw [runBlock_cons, exec_movz_x0, runStep_some,
      runBlock_nil], h _ (fun hn => absurd hn h8) (fun _ => ?_) (fun g g6 g3 g4 => ?_) rfl rfl rfl
      rfl rfl⟩
    · simp [State.write]
    · simp [State.write, g4, tg g g6]

/-! ## The groups -/

/-- What a call of one keeps. -/
structure Kept8 (s₀ s : State) : Prop where
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  keep : ∀ r, r ∉ [Reg.x6, .x7, kp, cnt, .x11, .x16, .x17] → s.gpr r = s₀.gpr r
  frame : Frame [⟨s₀.gpr sb, 64⟩] s₀.mem s.mem

/-- What a transformation of eight blocks does: `f R w` to each, with the
round keys as `EncPre` has them. -/
def CryptOk (crypt8 : Prog isa) (f : Nat → List Byte → Spec.Aes.State → Spec.Aes.State) : Prop :=
  ∀ {s₀ : State} {R : Nat} {w : List Byte} {S : Nat → Spec.Aes.State}, EncPre s₀ R w →
    InRel (QA s₀) S → WP isa crypt8 s₀ fun s => Kept8 s₀ s ∧ InRel (QB s) (fun b => f R w (S b))

/-- A transformation, from the code it calls. -/
theorem cryptOk_call {n : String} {c : Prog isa} {f : Nat → List Byte → Spec.Aes.State → Spec.Aes.State}
    (hc : CallLink.Leaf [.x11] c)
    (h : ∀ {s₀ : State} {R : Nat} {w : List Byte} {S : Nat → Spec.Aes.State}, EncPre s₀ R w → InRel (QA s₀) S →
      WP isa c s₀ fun s => Ctx s₀ s ∧ InRel (QB s) (fun b => f R w (S b))) :
    CryptOk (Impl.CallLink.AArch64.viaReg .x11 n c) f := fun {s₀ R w S} hp hin => by
  obtain ht : ∀ r, r ≠ .x11 → r ∉ linkRegs → (s₀.write .x .x11 (s₀.gpr .x30)).callEntry.gpr r = s₀.gpr r :=
    fun r h11 hl => (State.callEntry_gpr _ hl).trans (RegUpd.gpr_write_of_ne s₀ .x _ h11)
  refine CallLink.viaReg_wp (Q := fun s => Ctx (s₀.write .x .x11 (s₀.gpr .x30)).callEntry s ∧
      InRel (QB s) (fun b => f R w (S b))) hc (by decide) ?_
    fun u ⟨hk, hu⟩ => ⟨⟨hk.rd, hk.wr, hk.sp, fun r hr => ?_, ?_⟩, hu⟩
  · obtain hb := ht sb (by decide) (by decide)
    refine h ⟨by rw [hb]; exact hp.scr, hp.rounds, (ht _ (by decide) (by decide)).trans hp.x1,
      by rw [hb]; exact hp.keys, hp.len⟩ (fun b hb i hi j hj => hin b hb i hi j hj)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    by_cases h30 : r = .x30
    · subst h30; rw [RegUpd.gpr_write_self, BitVec.setWidth_eq]
    · rw [RegUpd.gpr_write_of_ne u .x _ h30, hk.keep r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1]
      refine ht r hr.2.2.2.2.1 ?_
      simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hr.2.2.2.2.2.1, hr.2.2.2.2.2.2, h30⟩
  · have e := hk.frame
    rw [ht sb (by decide) (by decide)] at e
    exact e

theorem encrypt8_cryptOk : CryptOk encrypt8Call Spec.Aes.cipher :=
  cryptOk_call ⟨by lit_decide, by lit_decide⟩ encrypt8_ok
theorem decrypt8_cryptOk : CryptOk decrypt8Call Spec.Aes.invCipher :=
  cryptOk_call ⟨by lit_decide, by lit_decide⟩ decrypt8_ok

/-- The words hold the states their bytes make. -/
theorem inRel_st (Q : Nat → BitVec 128) : InRel Q (fun b => st (Q b)) := by
  intro b _ i hi j hj
  rw [Vector.getD_st _ hi]
  simp [vbyte, hj]

theorem vbyte_of_inRel {Q : Nat → BitVec 128} {T : Nat → Spec.Aes.State} (h : InRel Q T) {c t : Nat}
    (hc : c < 8) (ht : t < 16) : vbyte (Q c) t = (T c).getD t 0 :=
  byte_ext fun j hj => by
    rw [← h c hc t ht j hj]
    simp [vbyte, hj]

theorem st_readW (m : Mem) (p : Addr) : st (m.readW p 128) = Spec.Aes.stateAt m p := by
  apply Vector.ext
  intro i hi
  simp only [st, Spec.Aes.stateAt, Vector.getElem_ofFn]
  exact vbyte_readW m p hi

/-- Before group `g`. -/
structure GInv (f : Nat → List Byte → Spec.Aes.State → Spec.Aes.State) (m₀ : Mem) (b D : Addr)
    (n R : Nat) (w : List Byte) (rd wr : List Region) (sp : Addr) (g : Nat) (s : State) : Prop where
  hg : 8 * g < n
  hx3 : s.gpr .x3 = D + BitVec.ofNat 64 (16 * (8 * g))
  hx4 : s.gpr .x4 = BitVec.ofNat 64 (n - 8 * g)
  hx5 : s.gpr sb = b
  hx1 : s.gpr .x1 = BitVec.ofNat 64 R
  hrd : s.rd = rd
  hwr : s.wr = wr
  hsp : s.sp = sp
  keys : KeysAt s.mem b R w
  len : w.length = 16 * (R + 1)
  data : EcbInv m₀ s.mem D n (8 * g) (ecbOut f m₀ D R w)

/-- After the last group. -/
structure GDone (f : Nat → List Byte → Spec.Aes.State → Spec.Aes.State) (m₀ : Mem) (D : Addr)
    (n R : Nat) (w : List Byte) (rd wr : List Region) (sp : Addr) (s : State) : Prop where
  hrd : s.rd = rd
  hwr : s.wr = wr
  hsp : s.sp = sp
  data : EcbInv m₀ s.mem D n n (ecbOut f m₀ D R w)

section Groups

variable {crypt8 : Prog isa} {f : Nat → List Byte → Spec.Aes.State → Spec.Aes.State} {m₀ : Mem}
  {b D : Addr} {n R : Nat} {w : List Byte} {rd wr : List Region} {sp : Addr}

/-- One group: from before group `g`, to after the last group (`x4` zero) or
before group `g + 1`. -/
theorem group_ok (hcr : CryptOk crypt8 f) (hscr : (⟨b, 2048⟩ : Region) ∈ wr)
    (hdat : (⟨D, 16 * n⟩ : Region) ∈ wr) (n16 : 16 * n < 2 ^ 64)
    (hdis : Region.Disjoint ⟨D, 16 * n⟩ ⟨b, 2048⟩) (hR : R = 10 ∨ R = 12 ∨ R = 14) {g : Nat}
    {s : State} (hi : GInv f m₀ b D n R w rd wr sp g s) :
    WP isa (group crypt8) s fun s' =>
      (AArch64.eval (.nonzero .x .x4) s' = some false ∧ GDone f m₀ D n R w rd wr sp s') ∨
      (AArch64.eval (.nonzero .x .x4) s' = some true ∧ GInv f m₀ b D n R w rd wr sp (g + 1) s') := by
  obtain hR14 : R ≤ 14 := by rcases hR with h | h | h <;> omega_using [h]
  have hg := hi.hg
  unfold group
  -- The loads.
  refine WP.seq (loadFrom_wp 7 0 rfl (c := n - 8 * g) hi.hx4 (by omega_using [hg])
    (by omega_using [n16]) (fun i hi8 hic => ⟨⟨D, 16 * n⟩, List.mem_append_right _ (hi.hwr ▸ hdat), by
      rw [hi.hx3, blk_addr]
      exact Offset.contains_base D (by omega_using [hic]) (by omega_using [hic, n16])⟩)
    fun s₁ hv₁ _ hg₁ hm₁ hrd₁ hwr₁ hsp₁ => ?_)
  -- The transformation.
  obtain hb₁ : s₁.gpr sb = b := (hg₁ sb (by decide)).trans hi.hx5
  obtain hp : EncPre s₁ R w :=
    ⟨by rw [hb₁, hwr₁, hi.hwr]; exact .of_mem hscr, hR, (hg₁ .x1 (by decide)).trans hi.hx1,
      by rw [hm₁, hb₁]; exact hi.keys, hi.len⟩
  refine WP.seq (WP.mono (hcr hp (inRel_st (QA s₁))) fun s₂ h₂ => ?_)
  obtain ⟨hc₂, hin₂⟩ := h₂
  obtain keep₂ : ∀ r, r ∉ [Reg.x6, .x7, kp, cnt, .x11, .x16, .x17] → s₂.gpr r = s.gpr r :=
    fun r hr => (hc₂.keep r hr).trans (hg₁ r (by rintro rfl; exact hr (by decide)))
  obtain hx3₂ : s₂.gpr .x3 = D + BitVec.ofNat 64 (16 * (8 * g)) :=
    (keep₂ .x3 (by decide)).trans hi.hx3
  obtain hx4₂ : s₂.gpr .x4 = BitVec.ofNat 64 (n - 8 * g) :=
    (keep₂ .x4 (by decide)).trans hi.hx4
  obtain fr₂ : Frame [⟨b, 64⟩] s.mem s₂.mem := by
    have := hc₂.frame
    rwa [hb₁, hm₁] at this
  obtain dis64 : ∀ r ∈ [(⟨b, 64⟩ : Region)], Region.Disjoint ⟨D, 16 * n⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hdis.sub_right (Region.sub_prefix (by omega_using []))
  obtain data₂ : EcbInv m₀ s₂.mem D n (8 * g) (ecbOut f m₀ D R w) :=
    ecbInv_frame fr₂ dis64 n16 hi.data
  obtain hv₂ : ∀ i < 8, 8 * g + i < n → ∀ t < 16,
      vbyte (s₂.v (B i)) t = (ecbOut f m₀ D R w (8 * g + i)).getD t 0 := by
    intro i hi8 hin t ht
    obtain hst : st (s₁.v (A i)) = Spec.Aes.stateAt m₀ (D + BitVec.ofNat 64 (16 * (8 * g + i))) := by
      rw [hv₁ i (Nat.zero_le _) hi8 (by omega_using [hin]), hi.hx3, blk_addr, st_readW]
      exact ecbInv_orig hi.data (by omega_using []) hin
    rw [vbyte_of_inRel hin₂ hi8 ht]
    show (f R w (st (s₁.v (A i)))).getD t 0 = _
    rw [hst]; rfl
  -- The stores.
  refine WP.seq (storeFrom_wp 7 0 rfl hx3₂ hx4₂ (by omega_using [hg]) n16
    (by rw [hc₂.wr, hwr₁, hi.hwr]; exact hdat) data₂ hv₂
    fun s₃ hi₃ hf₃ hg₃ _ hrd₃ hwr₃ hsp₃ => ?_)
  -- On to the next group.
  refine advance_wp (c := n - 8 * g) ((hg₃ .x4 (by decide)).trans hx4₂) (by omega_using [hg])
    (by omega_using [n16]) fun s₄ hmore hlast hg₄ _ hm₄ hrd₄ hwr₄ hsp₄ => ?_
  obtain rd₄ : s₄.rd = rd := by rw [hrd₄, hrd₃, hc₂.rd, hrd₁, hi.hrd]
  obtain wr₄ : s₄.wr = wr := by rw [hwr₄, hwr₃, hc₂.wr, hwr₁, hi.hwr]
  obtain sp₄ : s₄.sp = sp := by rw [hsp₄, hsp₃, hc₂.sp, hsp₁, hi.hsp]
  by_cases h8 : 8 < n - 8 * g
  · obtain ⟨x3₄, x4₄⟩ := hmore h8
    obtain keep₄ : ∀ r, r ∉ [Reg.x6, .x7, kp, cnt, .x11, .x16, .x17] → r ≠ .x3 → r ≠ .x4 →
        s₄.gpr r = s.gpr r := fun r hr h3 h4 =>
      have h6 : r ≠ .x6 := by rintro rfl; exact hr (by decide)
      (hg₄ r h6 h3 h4).trans ((hg₃ r h6).trans (keep₂ r hr))
    obtain keys₄ : KeysAt s₄.mem b R w := by
      rw [hm₄]
      refine keysAt_frame hR14 hf₃ (fun r hr => ?_) (keysAt_frame hR14 fr₂ (fun r hr => ?_) hi.keys)
      · simp only [List.mem_singleton] at hr; subst hr
        exact (hdis.sub_right (Offset.sub_base b (by omega_using []))).symm
      · simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint_base b (by omega_using []) (by omega_using [])
    refine .inr ⟨(eval_nz x4₄ (by omega_using [n16])).trans (by
        simp [show n - 8 * g - 8 ≠ 0 by omega_using [h8]]),
      { hg := by omega_using [h8]
        hx3 := by
          rw [x3₄, hg₃ .x3 (by decide), hx3₂, BitVec.add_assoc, ← BitVec.ofNat_add,
            show 16 * (8 * g) + 128 = 16 * (8 * (g + 1)) by omega_using []]
        hx4 := by rw [x4₄, show n - 8 * g - 8 = n - 8 * (g + 1) by omega_using []]
        hx5 := (keep₄ sb (by decide) (by decide) (by decide)).trans hi.hx5
        hx1 := (keep₄ .x1 (by decide) (by decide) (by decide)).trans hi.hx1
        hrd := rd₄
        hwr := wr₄
        hsp := sp₄
        keys := keys₄
        len := hi.len
        data := by
          rw [hm₄]
          have := hi₃
          rwa [show min n (8 * g + 8) = 8 * (g + 1) by omega_using [h8]] at this }⟩
  · have x4₄ := hlast h8
    refine .inl ⟨(eval_nz x4₄ (by decide)).trans (by simp), rd₄, wr₄, sp₄, ?_⟩
    rw [hm₄]
    have := hi₃
    rwa [show min n (8 * g + 8) = n by omega_using [h8, hg]] at this

/-- The loop over the groups. -/
theorem groups_ok (hcr : CryptOk crypt8 f) (hscr : (⟨b, 2048⟩ : Region) ∈ wr)
    (hdat : (⟨D, 16 * n⟩ : Region) ∈ wr) (n16 : 16 * n < 2 ^ 64)
    (hdis : Region.Disjoint ⟨D, 16 * n⟩ ⟨b, 2048⟩) (hR : R = 10 ∨ R = 12 ∨ R = 14) {s : State}
    (hi : GInv f m₀ b D n R w rd wr sp 0 s) :
    WP isa (.loop (group crypt8) (.nonzero .x .x4)) s (GDone f m₀ D n R w rd wr sp) := by
  refine WP.loop (M := isa) (fun k s => ∃ g, k = n - 8 * g ∧ GInv f m₀ b D n R w rd wr sp g s)
    (fun k s hs => ?_) n s ⟨0, by simp, hi⟩
  obtain ⟨g, rfl, hi⟩ := hs
  refine WP.mono (group_ok hcr hscr hdat n16 hdis hR hi) fun s' h => ?_
  rcases h with ⟨hz, hd⟩ | ⟨hz, hi'⟩
  · exact .inl ⟨hz, hd⟩
  · exact .inr ⟨hz, n - 8 * (g + 1), by have := hi'.hg; omega_using [this], g + 1, rfl, hi'⟩

end Groups

/-! ## The functions -/

theorem correct_blocks {crypt8 : Prog isa} {f : Nat → List Byte → Spec.Aes.State → Spec.Aes.State}
    (hcr : CryptOk crypt8 f) {s₀ : State} (hp : (Proof.Aes.blocksAArch64 f).pre s₀) :
    WP isa (blocks crypt8) s₀ fun s' => (Proof.Aes.blocksAArch64 f).post s₀ s' := by
  obtain ⟨hrd, hwr, dSD, dSS, dDS, hwrap, hR⟩ := hp
  obtain hwD : (⟨s₀.gpr .x2, 16 * (s₀.gpr .x3).toNat⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp
  obtain hwS : (⟨s₀.gpr .x4, 2048⟩ : Region) ∈ s₀.wr := by rw [hwr]; simp
  obtain hrS : (⟨s₀.gpr .x0, 240⟩ : Region) ∈ s₀.rd := by rw [hrd]; simp
  let n := (s₀.gpr .x3).toNat
  obtain n16 : 16 * n < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun hc => dDS (s₀.gpr .x4) ?_ (by simp [Region.Contains])
    simp only [Region.Contains]
    have := (s₀.gpr .x4 - s₀.gpr .x2).isLt
    omega_using [hc, this]
  obtain hR14 : (s₀.gpr .x1).toNat ≤ 14 := by rcases hR with h | h | h <;> omega_using [h]
  let b := s₀.gpr .x4
  let D := s₀.gpr .x2
  let S := s₀.gpr .x0
  let R := (s₀.gpr .x1).toNat
  let w := bytesAt s₀.mem S (16 * (R + 1))
  unfold blocks
  refine WP.seq ?_
  obtain ⟨s₁, h₁, x5₁, x4₁, x3₁, o₁, m₁, rd₁, wr₁, sp₁⟩ := blocksSetup_ok s₀
  refine WP.of_runBlock ⟨s₁, h₁, ?_⟩
  refine WP.ite (s₀.gpr .x3 == 0) (by simp [AArch64.eval, State.read, x4₁]) (fun h0 => ?_)
    (fun h0 => ?_)
  · have hn0 : (s₀.gpr .x3).toNat = 0 := by simp only [beq_iff_eq] at h0; simp [h0]
    refine WP.block_nil ?_
    show Spec.Aes.statesAt s₁.mem (s₀.gpr .x2) (s₀.gpr .x3).toNat = _
    rw [hn0]; rfl
  · have hn0 : n ≠ 0 := by
      simp only [beq_eq_false_iff_ne, ne_eq] at h0
      intro h; apply h0; exact BitVec.eq_of_toNat_eq (by simpa [n] using h)
    refine WP.seq (keys_wp (S := S) (b := b) (R := R) (w := w) (by rw [rd₁]; exact hrS)
      (by rw [wr₁]; exact .of_mem hwS) dSS hR14 (by rw [m₁])
      (by rw [o₁ .x0 (by decide) (by decide) (by decide)]) x5₁
      (by rw [o₁ .x1 (by decide) (by decide) (by decide)]; simp [R]) fun s₅ hk₅ g₅ f₅ rd₅ wr₅ sp₅ => ?_)
    -- The groups.
    obtain hi : GInv f s₀.mem b D n R w s₀.rd s₀.wr s₀.sp 0 s₅ :=
      { hg := by omega_using [hn0]
        hx3 := by rw [g₅ .x3 (by decide) (by decide) (by decide) (by decide), x3₁]; simp [D]
        hx4 := by
          rw [g₅ .x4 (by decide) (by decide) (by decide) (by decide), x4₁]
          simp [n]
        hx5 := (g₅ sb (by decide) (by decide) (by decide) (by decide)).trans x5₁
        hx1 := by
          rw [g₅ .x1 (by decide) (by decide) (by decide) (by decide),
            o₁ .x1 (by decide) (by decide) (by decide)]
          simp [R]
        hrd := rd₅.trans rd₁
        hwr := wr₅.trans wr₁
        hsp := sp₅.trans sp₁
        keys := hk₅
        len := by simp [w, bytesAt]
        data := ecbInv_frame (m₁ ▸ f₅) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact dDS) n16 fun i hi => by simp }
    refine WP.mono (groups_ok hcr hwS hwD n16 dDS hR hi) fun s₆ hd => ?_
    show Spec.Aes.statesAt s₆.mem D n = _
    rw [statesAt_of_ecbInv hd.data]
    simp only [Spec.Aes.statesAt, List.map_map]
    rfl

/-- `encryptBlocks`: one to four blocks one at a time (`OneBlock.few_wp`), any
other number of blocks bitsliced. -/
theorem encryptBlocks_wp {s₀ : State} (hp : (Proof.Aes.blocksAArch64 Spec.Aes.cipher).pre s₀) :
    WP isa encryptBlocks s₀ fun s' => (Proof.Aes.blocksAArch64 Spec.Aes.cipher).post s₀ s' := by
  unfold encryptBlocks
  refine OneBlock.fewOr_wp OneBlock.enc_coreOk hp (fun s' _ hq => hq) fun s₁ hp₁ _ hpost => ?_
  exact WP.mono (correct_blocks encrypt8_cryptOk hp₁) fun s' hq => by rw [← hpost s']; exact hq

theorem encryptBlocks_correct (s : State) (hs : (Proof.Aes.blocksAArch64 Spec.Aes.cipher).pre s) :
    ∃ t s', Exec isa encryptBlocks s t s' ∧ abiPreserved s s' ∧
      (Proof.Aes.blocksAArch64 Spec.Aes.cipher).post s s' := by
  obtain ⟨t, s', he, h₂, h₃⟩ :=
    CallLink.WP.preservedLink (encryptBlocks_wp hs) (by lit_decide) (by lit_decide)
  exact ⟨t, s', he, ⟨h₃, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, h₂⟩

/-- `decryptBlocks`: one to four blocks one at a time (`OneBlock.few_wp`), any
other number of blocks bitsliced. -/
theorem decryptBlocks_wp {s₀ : State} (hp : (Proof.Aes.blocksAArch64 Spec.Aes.invCipher).pre s₀) :
    WP isa decryptBlocks s₀ fun s' => (Proof.Aes.blocksAArch64 Spec.Aes.invCipher).post s₀ s' := by
  unfold decryptBlocks
  refine OneBlock.fewOr_wp OneBlock.dec_coreOk hp (fun s' _ hq => hq) fun s₁ hp₁ _ hpost => ?_
  exact WP.mono (correct_blocks decrypt8_cryptOk hp₁) fun s' hq => by rw [← hpost s']; exact hq

theorem decryptBlocks_correct (s : State) (hs : (Proof.Aes.blocksAArch64 Spec.Aes.invCipher).pre s) :
    ∃ t s', Exec isa decryptBlocks s t s' ∧ abiPreserved s s' ∧
      (Proof.Aes.blocksAArch64 Spec.Aes.invCipher).post s s' := by
  obtain ⟨t, s', he, h₂, h₃⟩ :=
    CallLink.WP.preservedLink (decryptBlocks_wp hs) (by lit_decide) (by lit_decide)
  exact ⟨t, s', he, ⟨h₃, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, h₂⟩

theorem encryptBlocks_ct : ConstantTime isa (Proof.Aes.blocksAArch64 Spec.Aes.cipher).pre
    (Proof.Aes.blocksAArch64 Spec.Aes.cipher).pub encryptBlocks := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4])
    ?_ (by taint_decide)
  intro s₁ s₂ _ _ ⟨h1, h2, h3, h4, h5, hsp⟩
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem decryptBlocks_ct : ConstantTime isa (Proof.Aes.blocksAArch64 Spec.Aes.invCipher).pre
    (Proof.Aes.blocksAArch64 Spec.Aes.invCipher).pub decryptBlocks := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4])
    ?_ (by taint_decide)
  intro s₁ s₂ _ _ ⟨h1, h2, h3, h4, h5, hsp⟩
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

end VG.Proof.Aes.AArch64.Neon
