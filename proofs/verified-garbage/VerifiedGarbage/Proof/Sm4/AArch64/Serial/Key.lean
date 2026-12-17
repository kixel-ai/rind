module

public import VerifiedGarbage.Impl.Sm4.AArch64.Serial.Key
public import VerifiedGarbage.Proof.Sm4.AArch64.Serial.ModeCore
public import VerifiedGarbage.Proof.Sm4.Rounds
public import VerifiedGarbage.Spec.Sm4.Contract
import VerifiedGarbage.Proof.Sm4.Layout
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.CallLink
meta import VerifiedGarbage.Proof.Framework.AArch64.CallLink
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Aes.Bitsliced
import VerifiedGarbage.Proof.Sm4.AArch64.Lit
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.Sm4.AArch64.Serial.Key
meta import VerifiedGarbage.Proof.Sm4.AArch64.Serial.ModeCore
meta import VerifiedGarbage.Proof.Sm4.Rounds
meta import VerifiedGarbage.Spec.Sm4.Contract
meta import VerifiedGarbage.Proof.Sm4.Layout
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.Framework.Interleave
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.Proof.Aes.Bitsliced
meta import VerifiedGarbage.Proof.Sm4.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# SM4 key expansion on AArch64, one word at a time, meets its contract

`keyRound_run`: a round of the key schedule is `sround .key` with `CK`'s
word, and stores its round key. `keyRounds_run`: the rounds in turn
(`ksteps`), with the round keys stored so far; a round key is the word of the
group of four rounds it was computed in (`ksteps_rk`), which is `rkOf`.
`expandKey_verified`: `vg_sm4_expand_key` meets `Spec.Sm4.expandKeyContract`
with no stack, and is constant time by the taint analysis with the pointers
public.
-/

@[expose] public section

namespace VG.Proof.Sm4.AArch64.Serial

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl
open VG.Impl.Sm4.AArch64.Serial
open VG.Impl.Sm4 (Lin)
open VG.Proof.Sm4 (sround quad quads rkOf keyInit)

/-! ## Constants and the linear layer -/

theorem movzk32 (x : BitVec 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (x.extractLsb' 0 16))) &&& (0xFFFF : BitVec 32) |||
        BitVec.setWidth 32 (x.extractLsb' 16 16) <<< 16) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.ofNat_eq_ofNat, BitVec.getLsbD_ofNat,
    VG.AArch64.testBit_65535, hi, decide_true, Bool.true_and, Nat.zero_add]
  rcases (by omega_using [] : i < 16 ∨ 16 ≤ i) with h | h <;>
  simp (disch := omega_arith) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.or_false, Bool.false_or, Bool.and_true, Bool.not_true, Bool.not_false]
  all_goals exact congrArg _ (by omega_using [h])

theorem const32_run (s : State) (v : BitVec 32) :
    ∃ t, runBlock isa (const32 v) s = some t ∧ t.gpr .x10 = v.setWidth 64 ∧
      (∀ r, r ≠ .x10 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let a := s.write .w .x10 ((v.extractLsb' 0 16).setWidth 32)
  let b := a.write .w .x10 ((a.gpr .x10).setWidth 32 &&& (0xFFFF : BitVec 32) |||
    (v.extractLsb' 16 16).setWidth 32 <<< 16)
  refine ⟨b, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · rw [const32, runBlock_cons, exec_movz_w, runStep_some, runBlock_cons, exec_movk_w, runStep_some,
      runBlock_nil]
  · simp only [b, a, gpr_write_self]
    exact congrArg (BitVec.setWidth 64) (movzk32 v)
  · intro r hr
    simp only [b, a, gpr_write_of_ne _ _ _ hr]

theorem keyLinear_eq (x : BitVec 32) :
    x ^^^ x.rotateRight 19 ^^^ x.rotateRight 9 = Spec.Sm4.keyLinear x := by
  rw [show 19 = 32 - 13 by rfl, rotate_complement x 13 (by decide) (by decide),
    show 9 = 32 - 23 by rfl, rotate_complement x 23 (by decide) (by decide)]
  rfl

theorem keyLinear_run (s : State) :
    ∃ t, runBlock isa keyLinear s = some t ∧
      t.gpr .x11 = (Spec.Sm4.keyLinear ((s.gpr .x10).setWidth 32)).setWidth 64 ∧
      (∀ r, r ≠ .x11 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let x := (s.gpr .x10).setWidth 32
  let a := s.write .w .x11 (x ^^^ x.rotateRight 19)
  let b := a.write .w .x11 ((a.read .w .x11) ^^^ x.rotateRight 9)
  refine ⟨b, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [keyLinear, runBlock_cons, exec_logicRor (sz := .w) (sh := 19) (by decide),
      exec_logicRor (sz := .w) (sh := 9) (by decide), runStep_some, runBlock_nil]
    rfl
  · simp only [b, a, gpr_write_self, State.read, Size.bits]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [keyLinear_eq]
  · intro r hr
    simp only [b, a, gpr_write_of_ne _ _ _ hr]

/-! ## The key's words -/

theorem wordReg_ne_args : ∀ j < 4, wordReg j ≠ .x0 ∧ wordReg j ≠ .x1 := by decide

theorem wordReg_ne_key : ∀ j < 4, wordReg j ≠ .x12 ∧ wordReg j ≠ .x15 := by decide

theorem exec_movz_x8 (s : State) : exec (.movz .x .x12 8 0) s = some (s.write .x .x12 (BitVec.ofNat 64 8)) := rfl

theorem loadKeyWord_run {s : State} {i : Nat} (hi : i < 4)
    (hread : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (4 * i)) 4) :
    ∃ t, runBlock isa (loadKeyWord i) s = some t ∧
      words t i = rev32 (s.mem.readW (s.gpr .x0 + BitVec.ofNat 64 (4 * i)) 32) ^^^ Spec.Sm4.fk.getD i 0 ∧
      (∀ q, q ≠ wordReg i → q ≠ .x10 → t.gpr q = s.gpr q) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  have hr10 : wordReg i ≠ .x10 := (wordReg_ne i hi).1
  let a := s.write .w (wordReg i) (s.mem.readW (s.gpr .x0 + BitVec.ofNat 64 (4 * i)) 32)
  let b := a.write .w (wordReg i) (rev32 (a.read .w (wordReg i)))
  obtain ⟨c, ce, cv, cg, cm, crd, cwr, csp, cvec⟩ := const32_run b (Spec.Sm4.fk.getD i 0)
  let t := c.write .w (wordReg i) (c.read .w (wordReg i) ^^^ c.read .w .x10)
  refine ⟨t, ?_, ?_, ?_, cm, crd, cwr, csp, cvec⟩
  · rw [loadKeyWord, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
      runBlock_cons, exec_ldr_w ⟨by omega_using [], by omega_using [hi]⟩ hread, runStep_some,
      runBlock_cons, exec_rev32, runStep_some, VG.Interleave.runBlock_append, ce, Option.bind_some,
      runBlock_cons, exec_logic, runStep_some, runBlock_nil]
  · simp only [words, t, gpr_write_self, State.read, Size.bits, cv, cg _ hr10, b, a,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  · intro q hq h10
    simp only [t, gpr_write_of_ne _ _ _ hq, cg _ h10, b, a]

theorem keyLoads_run (s : State) (n : Nat) (hn : n ≤ 4)
    (hread : ∀ i < 4, InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (4 * i)) 4) :
    ∃ t, runBlock isa ((List.range n).flatMap loadKeyWord) s = some t ∧
      (∀ j < n, words t j =
        rev32 (s.mem.readW (s.gpr .x0 + BitVec.ofNat 64 (4 * j)) 32) ^^^ Spec.Sm4.fk.getD j 0) ∧
      (∀ r, r ∉ written → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  induction n with
  | zero => exact ⟨s, rfl, fun _ h => absurd h (by omega_using []), fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, ae, aw, ag, am, ard, awr, asp, avec⟩ := ih (by omega_using [hn])
    have ab : a.gpr .x0 = s.gpr .x0 := ag _ (by decide)
    have ar : InRegions (a.rd ++ a.wr) (a.gpr .x0 + BitVec.ofNat 64 (4 * n)) 4 := by
      rw [ard, awr, ab]
      exact hread n (by omega_using [hn])
    obtain ⟨b, be, bv, bg, bm, brd, bwr, bsp, bvec⟩ := loadKeyWord_run (by omega_using [hn]) ar
    refine ⟨b, ?_, ?_, ?_, bm.trans am, brd.trans ard, bwr.trans awr, bsp.trans asp, bvec.trans avec⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        VG.Interleave.runBlock_append, ae, Option.bind_some, be]
    · intro j hj
      by_cases h : j = n
      · subst j
        simpa only [am, ab] using bv
      · rw [words, bg _ (fun e => h (wordReg_inj _ (by omega_using [hn, hj]) _ (by omega_using [hn]) e))
          (wordReg_ne j (by omega_using [hn, hj])).1]
        exact aw j (by omega_using [hj, h])
    · intro r hr
      have hreg : r ≠ wordReg n := fun he => hr (he ▸ wordReg_mem _ (by omega_using [hn]))
      have h10 : r ≠ .x10 := fun he => hr (by simp [written, he])
      exact (bg r hreg h10).trans (ag r hr)

/-! ## A round -/

theorem exec_umov4 (s : State) (d : Reg) (n : VReg) {r : Nat} (hr : r < 4) :
    exec (.umov .w d n r) s = some (s.write .w d (vword (s.v n) r)) := by
  simp [exec, Size.bits, vword, show r * 32 < 128 by omega_using [hr]]

theorem vword_ckV (k : Nat) {r : Nat} (hr : r < 4) : vword (ckV k) r = Spec.Sm4.ck (4 * k + r) := by
  rw [ckV, vword_ofVWords _ _ _ _ hr]
  rcases (by omega_using [hr] : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem keyInput_run {s : State} {k r : Nat} (hr : r < 4) (hck : s.v .v7 = ckV k) :
    ∃ t, runBlock isa (keyInput r) s = some t ∧
      t.gpr .x10 = (((Spec.Sm4.ck (4 * k + r) ^^^ words s ((r + 1) % 4)) ^^^ words s ((r + 2) % 4)) ^^^
        words s ((r + 3) % 4)).setWidth 64 ∧
      (∀ r, r ≠ .x10 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  have hb := (wordReg_ne ((r + 1) % 4) (Nat.mod_lt _ (by decide))).1
  have hc := (wordReg_ne ((r + 2) % 4) (Nat.mod_lt _ (by decide))).1
  have hd := (wordReg_ne ((r + 3) % 4) (Nat.mod_lt _ (by decide))).1
  let a := s.write .w .x10 (Spec.Sm4.ck (4 * k + r))
  have av : a.gpr .x10 = (Spec.Sm4.ck (4 * k + r)).setWidth 64 := gpr_write_self _ _ _ _
  have ag : ∀ q, q ≠ .x10 → a.gpr q = s.gpr q := fun q h => gpr_write_of_ne _ _ _ h
  let e := a.write .w .x10 (a.read .w .x10 ^^^ a.read .w (wordReg ((r + 1) % 4)))
  let f := e.write .w .x10 (e.read .w .x10 ^^^ e.read .w (wordReg ((r + 2) % 4)))
  let g := f.write .w .x10 (f.read .w .x10 ^^^ f.read .w (wordReg ((r + 3) % 4)))
  refine ⟨g, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · rw [keyInput, runBlock_cons, exec_umov4 _ _ _ hr, runStep_some, hck, vword_ckV k hr, runBlock_cons, exec_logic,
      runStep_some, runBlock_cons, exec_logic, runStep_some, runBlock_cons, exec_logic, runStep_some,
      runBlock_nil]
  · simp only [g, f, e, gpr_write_self, State.read, Size.bits,
      gpr_write_of_ne _ _ _ hc, gpr_write_of_ne _ _ _ hd, av, ag _ hb, ag _ hc, ag _ hd, words]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  · intro r hr
    simp only [g, f, e, gpr_write_of_ne _ _ _ hr, ag _ hr]

theorem keyRound_run {s : State} {k i : Nat} (hi : i < 4) (hc : Constants s) (ht : Table s) (hck : s.v .v7 = ckV k)
    (hw : InRegions s.wr (s.gpr .x1 + BitVec.ofNat 64 (4 * i)) 4) :
    ∃ t, runBlock isa (keyRound i) s = some t ∧
      (∀ w < 4, words t w = sround .key (Spec.Sm4.ck (4 * k + i)) (i % 4) (words s) w) ∧
      Constants t ∧ Table t ∧ t.v .v7 = ckV k ∧
      (∀ r, r ∉ written → t.gpr r = s.gpr r) ∧
      t.mem = s.mem.writeW (s.gpr .x1 + BitVec.ofNat 64 (4 * i))
        (sround .key (Spec.Sm4.ck (4 * k + i)) (i % 4) (words s) (i % 4)) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.gpr .x12 = s.gpr .x12 := by
  let ra := wordReg (i % 4)
  have hlt : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have ha10 : ra ≠ .x10 := (wordReg_ne _ hlt).1
  have ha11 : ra ≠ .x11 := (wordReg_ne _ hlt).2.1
  have ha1 : ra ≠ .x1 := (wordReg_ne_args _ hlt).2
  obtain ⟨a, ae, av, ag, am, ard, awr, asp, avec⟩ := keyInput_run hi hck
  have ac : Constants a := by simpa only [Constants, avec] using hc
  have atab : Table a := by simpa only [Table, avec] using ht
  obtain ⟨b, be, bv, bg, bm, brd, bwr, bsp, bvec⟩ := substitute_run a ac atab
  obtain ⟨c, ce, cv, cg, cm, crd, cwr, csp, cvec⟩ := keyLinear_run b
  let d := c.write .w ra (c.read .w ra ^^^ c.read .w .x11)
  let t : State := { d with mem := d.mem.writeW (d.gpr .x1 + BitVec.ofNat 64 (4 * i)) ((d.gpr ra).setWidth 32) }
  have cra : c.read .w ra = words s (i % 4) := by
    simp only [State.read, Size.bits, cg _ ha11, bg _ ha10, ag _ ha10, words, ra]
  have val : c.read .w .x11 = Lin.key.t
      (words s ((i % 4 + 1) % 4) ^^^ words s ((i % 4 + 2) % 4) ^^^ words s ((i % 4 + 3) % 4) ^^^
        Spec.Sm4.ck (4 * k + i)) := by
    simp only [State.read, Size.bits, cv, bv, av,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [show (i % 4 + 1) % 4 = (i + 1) % 4 by omega_using [],
      show (i % 4 + 2) % 4 = (i + 2) % 4 by omega_using [],
      show (i % 4 + 3) % 4 = (i + 3) % 4 by omega_using [], Lin.t_key]
    unfold Spec.Sm4.keyT
    congr 2
    ac_rfl
  have dra : (d.gpr ra).setWidth 32 = sround .key (Spec.Sm4.ck (4 * k + i)) (i % 4) (words s) (i % 4) := by
    simp only [d, gpr_write_self, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq]
    rw [cra, val]
    simp only [sround, ite_true]
  have d1 : d.gpr .x1 = s.gpr .x1 := by
    rw [gpr_write_of_ne _ _ _ (Ne.symm ha1), cg _ (by decide), bg _ (by decide), ag _ (by decide)]
  have other : ∀ r, r ≠ ra → r ≠ .x10 → r ≠ .x11 → t.gpr r = s.gpr r := by
    intro r hra h10 h11
    change d.gpr r = s.gpr r
    rw [gpr_write_of_ne _ _ _ hra, cg _ h11, bg _ h10, ag _ h10]
  have tv : ∀ v, v ∉ [.v0, .v1, .v2, .v3] → t.v v = s.v v := by
    intro v hv
    rw [show t.v v = c.v v from rfl, cvec, bvec _ hv, avec]
  have dwr : InRegions d.wr (d.gpr .x1 + BitVec.ofNat 64 (4 * i)) 4 := by
    rw [d1, show d.wr = s.wr from cwr.trans (bwr.trans awr)]
    exact hw
  refine ⟨t, ?_, ?_, hc.of_preserved tv, ht.of_preserved tv, (tv _ (by decide)).trans hck, ?_, ?_, crd.trans (brd.trans ard),
    cwr.trans (bwr.trans awr), csp.trans (bsp.trans asp),
    other _ (Ne.symm (wordReg_ne_key _ hlt).1) (by decide) (by decide)⟩
  · rw [keyRound, VG.Interleave.runBlock_append, VG.Interleave.runBlock_append,
      VG.Interleave.runBlock_append, VG.Interleave.runBlock_append, ae, Option.bind_some, be,
      Option.bind_some, ce, Option.bind_some]
    have e1 : runBlock isa (roundOutput i) c = some d := by
      rw [roundOutput, runBlock_cons, exec_logic, runStep_some, runBlock_nil]
    rw [e1, Option.bind_some, runBlock_cons, exec_str_w ⟨by omega_using [], by omega_using [hi]⟩ dwr,
      runStep_some, runBlock_nil]
  · intro w hw'
    by_cases h : w = i % 4
    · subst w
      exact dra
    · have hreg : wordReg w ≠ ra := fun e => h (wordReg_inj w hw' _ hlt e)
      rw [words, other _ hreg (wordReg_ne w hw').1 (wordReg_ne w hw').2.1]
      simp only [sround, h, ite_false, words]
  · intro r hr
    have hreg : r ≠ ra := fun he => hr (he ▸ wordReg_mem _ hlt)
    have h10 : r ≠ .x10 := fun he => hr (by simp [written, he])
    have h11 : r ≠ .x11 := fun he => hr (by simp [written, he])
    exact other r hreg h10 h11
  · change d.mem.writeW _ _ = _
    rw [d1, dra]
    exact congrArg (fun m => Mem.writeW m _ _) (cm.trans (bm.trans am))

/-! ## The rounds -/

/-- The first `n` rounds of the key schedule, in place. -/
def ksteps (n : Nat) (x : Nat → BitVec 32) : Nat → BitVec 32 :=
  (List.range n).foldl (fun z i => sround .key (Spec.Sm4.ck i) (i % 4) z) x

theorem ksteps_succ (n : Nat) (x : Nat → BitVec 32) :
    ksteps (n + 1) x = sround .key (Spec.Sm4.ck n) (n % 4) (ksteps n x) := by
  simp only [ksteps, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ksround_congr (k : BitVec 32) {a w : Nat} {x y : Nat → BitVec 32}
    (ha : a < 4) (h : ∀ j < 4, x j = y j) (hw : w < 4) :
    sround .key k a x w = sround .key k a y w := by
  unfold sround
  split
  · rw [h a ha, h _ (Nat.mod_lt _ (by decide)), h _ (Nat.mod_lt _ (by decide)),
      h _ (Nat.mod_lt _ (by decide))]
  · exact h w hw

theorem ksteps_congr (n : Nat) (x y : Nat → BitVec 32) (hx : ∀ j < 4, x j = y j) :
    ∀ w < 4, ksteps n x w = ksteps n y w := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    intro w hw
    rw [ksteps_succ, ksteps_succ]
    exact ksround_congr _ (Nat.mod_lt _ (by decide)) ih hw

theorem ksteps_quads (x : Nat → BitVec 32) (n : Nat) :
    ksteps (4 * n) x = quads .key Spec.Sm4.ck n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ksteps, VG.Proof.Sm4.range_four, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change sround .key (Spec.Sm4.ck (4 * n + 3)) ((4 * n + 3) % 4)
      (sround .key (Spec.Sm4.ck (4 * n + 2)) ((4 * n + 2) % 4)
        (sround .key (Spec.Sm4.ck (4 * n + 1)) ((4 * n + 1) % 4)
          (sround .key (Spec.Sm4.ck (4 * n)) ((4 * n) % 4) (ksteps (4 * n) x)))) = _
    rw [ih, show (4 * n) % 4 = 0 by omega_using [], show (4 * n + 1) % 4 = 1 by omega_using [],
      show (4 * n + 2) % 4 = 2 by omega_using [], show (4 * n + 3) % 4 = 3 by omega_using []]
    rfl

/-- The rounds after round `i` of its group of four leave its word alone. -/
theorem ksteps_stable (x : Nat → BitVec 32) (i j : Nat) (hij : i < j) (hj : j ≤ 4 * (i / 4 + 1)) :
    ksteps j x (i % 4) = ksteps (i + 1) x (i % 4) := by
  induction j with
  | zero => exact absurd hij (by omega_using [])
  | succ j ih =>
    by_cases h : j = i
    · subst h; rfl
    · rw [ksteps_succ]
      have hne : ¬i % 4 = j % 4 := by omega_using [hij, hj, h]
      simp only [sround, hne, ↓reduceIte]
      exact ih (by omega_using [hij, h]) (by omega_using [hj])

/-- Round key `i` is its word after round `i`. -/
theorem ksteps_rk (key : Spec.Sm4.Block) (i : Nat) :
    ksteps (i + 1) (keyInit key) (i % 4) = rkOf key i := by
  rw [rkOf, ← ksteps_quads]
  exact (ksteps_stable _ i _ (by omega_using []) (Nat.le_refl _)).symm

theorem keyRounds_run {s : State} {k : Nat} {x : Nat → BitVec 32} {base : Addr} (hk : k < 8) (n : Nat) (hn : n ≤ 4)
    (hc : Constants s) (ht : Table s) (hck : s.v .v7 = ckV k) (hx : ∀ w < 4, words s w = ksteps (4 * k) x w)
    (h1 : s.gpr .x1 = base + BitVec.ofNat 64 (16 * k))
    (hmem : ∀ i < 4 * k, s.mem.readW (base + BitVec.ofNat 64 (4 * i)) 32 = ksteps (i + 1) x (i % 4))
    (hw : ∀ i < 32, InRegions s.wr (base + BitVec.ofNat 64 (4 * i)) 4) :
    ∃ t, runBlock isa ((List.range n).flatMap keyRound) s = some t ∧
      (∀ w < 4, words t w = ksteps (4 * k + n) x w) ∧
      Constants t ∧ Table t ∧ t.v .v7 = ckV k ∧
      (∀ r, r ∉ written → t.gpr r = s.gpr r) ∧ t.gpr .x12 = s.gpr .x12 ∧
      (∀ i < 4 * k + n, t.mem.readW (base + BitVec.ofNat 64 (4 * i)) 32 = ksteps (i + 1) x (i % 4)) ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  induction n with
  | zero => exact ⟨s, rfl, hx, hc, ht, hck, fun _ _ => rfl, rfl, hmem, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, ae, aw, ac, atab, ack, ag, a12, amem, ard, awr, asp⟩ := ih (by omega_using [hn])
    have ea : a.gpr .x1 + BitVec.ofNat 64 (4 * n) = base + BitVec.ofNat 64 (4 * (4 * k + n)) := by
      rw [ag _ (by decide), h1, VG.Offset.add_add, show 16 * k + 4 * n = 4 * (4 * k + n) by omega_using []]
    have ar : InRegions a.wr (a.gpr .x1 + BitVec.ofNat 64 (4 * n)) 4 := by
      rw [awr, ea]
      exact hw _ (by omega_using [hn, hk])
    obtain ⟨b, be, bw, bc, bt, bck, bg, bm, brd, bwr, bsp, b12⟩ := keyRound_run (by omega_using [hn]) ac atab ack ar
    have hmod : (4 * k + n) % 4 = n % 4 := by omega_using []
    have val : sround .key (Spec.Sm4.ck (4 * k + n)) (n % 4) (words a) (n % 4) = ksteps (4 * k + n + 1) x (n % 4) := by
      rw [ksteps_succ, hmod]
      exact ksround_congr _ (Nat.mod_lt _ (by decide)) aw (Nat.mod_lt _ (by decide))
    refine ⟨b, ?_, ?_, bc, bt, bck, fun r hr => (bg r hr).trans (ag r hr), b12.trans a12, ?_, brd.trans ard,
      bwr.trans awr, bsp.trans asp⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        VG.Interleave.runBlock_append, ae, Option.bind_some, be]
    · intro w hw'
      rw [bw w hw', ← Nat.add_assoc, ksteps_succ, hmod]
      exact ksround_congr _ (Nat.mod_lt _ (by decide)) aw hw'
    · intro i hi
      rw [bm, ea, val]
      by_cases h : i = 4 * k + n
      · subst i
        rw [Mem.readW_writeW_self32, hmod]
      · rw [(frame_write_word _ _ _).readW (w := 32) (Region.contains_self _ _) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst r
          exact VG.Offset.disjoint base (by omega_using [h]) (by omega_using [hn, hi, hk])
            (by omega_using [hn, hk])) (by decide)]
        exact amem i (by omega_using [hi, h])

theorem ckV_next : ∀ k < 8, VArr.b16.map2 (fun _ x y => x + y) (ckV k) (bc 112) = ckV (k + 1) := by decide

theorem keyNext_run {s : State} {k : Nat} (hk : k < 8) (hck : s.v .v7 = ckV k) :
    ∃ t, runBlock isa keyNext s = some t ∧ t.v .v7 = ckV (k + 1) ∧ (∀ v, v ≠ .v0 → v ≠ .v7 → t.v v = s.v v) ∧
      t.gpr .x1 = s.gpr .x1 + BitVec.ofNat 64 16 ∧ t.gpr .x12 = s.gpr .x12 - BitVec.ofNat 64 1 ∧
      (∀ r, r ≠ .x1 → r ≠ .x12 → r ≠ .x15 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  let a := s.write .w .x15 112
  let b := a.setV .v0 (bc 112)
  let c := b.setV .v7 (VArr.b16.map2 (fun _ x y => x + y) (b.v .v7) (b.v .v0))
  let d := c.write .x .x1 (c.gpr .x1 + BitVec.ofNat 64 16)
  let e := d.write .x .x12 (d.gpr .x12 - BitVec.ofNat 64 1)
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · rw [keyNext, runBlock_cons, exec_movz_w, runStep_some, runBlock_cons, exec_dupb, runStep_some]
    show runBlock isa _ b = some e
    rw [runBlock_cons, show exec (.vop (.add .b16 .v7 .v7 .v0)) b = some c from rfl, runStep_some, runBlock_cons,
      exec_addImm_x (by decide), runStep_some, runBlock_cons, exec_subImm_x (by decide), runStep_some, runBlock_nil]
    simp only [State.read, Size.bits, BitVec.setWidth_eq]
    rfl
  · show c.v .v7 = _
    simp only [c, b, v_setV_self, v_setV_of_ne _ _ (by decide : VReg.v7 ≠ .v0)]
    rw [show a.v .v7 = s.v .v7 from rfl, hck]
    exact ckV_next k hk
  · intro v h0 h7
    show c.v v = _
    simp only [c, b, v_setV_of_ne _ _ h7, v_setV_of_ne _ _ h0]
    rfl
  · show (d.write .x .x12 _).gpr .x1 = _
    rw [gpr_write_of_ne _ _ _ (by decide), gpr_write_self, BitVec.setWidth_eq]
    show (s.write .w .x15 112).gpr .x1 + _ = _
    rw [gpr_write_of_ne _ _ _ (by decide)]
  · show (d.write .x .x12 _).gpr .x12 = _
    rw [gpr_write_self, BitVec.setWidth_eq, gpr_write_of_ne _ _ _ (by decide)]
    show (s.write .w .x15 112).gpr .x12 - _ = _
    rw [gpr_write_of_ne _ _ _ (by decide)]
  · intro r h1 h12 h15
    show (d.write .x .x12 _).gpr r = _
    rw [gpr_write_of_ne _ _ _ h12, gpr_write_of_ne _ _ _ h1]
    exact gpr_write_of_ne _ _ _ h15

/-- The loop's state after `k` groups of four rounds, from words `x`. -/
structure KInv (s₀ : State) (x : Nat → BitVec 32) (base : Addr) (k : Nat) (s : State) : Prop where
  consts : Constants s
  tab : Table s
  ck : s.v .v7 = ckV k
  words : ∀ w < 4, words s w = ksteps (4 * k) x w
  x1 : s.gpr .x1 = base + BitVec.ofNat 64 (16 * k)
  x12 : s.gpr .x12 = BitVec.ofNat 64 (8 - k)
  mem : ∀ i < 4 * k, s.mem.readW (base + BitVec.ofNat 64 (4 * i)) 32 = ksteps (i + 1) x (i % 4)
  regs : ∀ r, r ∉ written → r ≠ .x1 → r ≠ .x15 → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp

theorem keyGroup_run {s₀ s : State} {x : Nat → BitVec 32} {base : Addr} {k : Nat} (hk : k < 8) (h : KInv s₀ x base k s)
    (hw : ∀ i < 32, InRegions s₀.wr (base + BitVec.ofNat 64 (4 * i)) 4) :
    ∃ t, runBlock isa keyGroup s = some t ∧ KInv s₀ x base (k + 1) t := by
  obtain ⟨a, ae, aw, ac, atab, ack, ag, a12, amem, ard, awr, asp⟩ := keyRounds_run hk 4 (Nat.le_refl _) h.consts h.tab h.ck
    h.words h.x1 h.mem (by rw [h.wr]; exact hw)
  obtain ⟨t, te, tck, tv, t1, t12, tg, tm, trd, twr, tsp⟩ := keyNext_run hk ack
  have keepV : ∀ v, v ∉ [.v0, .v1, .v2, .v3, .v7] → t.v v = a.v v := fun v hv => tv v (fun e => hv (by simp [e]))
    (fun e => hv (by simp [e]))
  refine ⟨t, by rw [keyGroup, VG.Interleave.runBlock_append, ae, Option.bind_some, te], ?_, ?_, tck, ?_, ?_, ?_, ?_, ?_,
    trd.trans (ard.trans h.rd), twr.trans (awr.trans h.wr), tsp.trans (asp.trans h.sp)⟩
  · exact ⟨(keepV _ (by decide)).trans ac.1, (keepV _ (by decide)).trans ac.2.1, (keepV _ (by decide)).trans ac.2.2⟩
  · intro j hj
    rw [tbyte_congr' (fun i hi => tv _ (treg_ne8 i hi).1 (treg_ne8 i hi).2.2.2.2.2.2.2) j hj]
    exact atab j hj
  · intro w hw'
    rw [show 4 * (k + 1) = 4 * k + 4 by omega_using [], ← aw w hw']
    have hn := wordReg_ne w hw'
    have hm := wordReg_ne_args w hw'
    simp only [words]
    rw [tg _ hm.2 (wordReg_ne_key w hw').1 (wordReg_ne_key w hw').2]
  · rw [t1, ag _ (by decide), h.x1, VG.Offset.add_add, show 16 * k + 16 = 16 * (k + 1) by omega_using []]
  · rw [t12, a12, h.x12, VG.Offset.ofNat_sub_ofNat (by omega_using [hk]), show 8 - k - 1 = 8 - (k + 1) by omega_using []]
  · intro i hi
    rw [tm]
    exact amem i (by omega_using [hi])
  · intro r hr h1 h15
    rw [tg r h1 (fun e => hr (by simp [written, e])) h15, ag r hr]
    exact h.regs r hr h1 h15

theorem keyLoop_wp {s₀ s : State} {x : Nat → BitVec 32} {base : Addr} (h : KInv s₀ x base 0 s)
    (hw : ∀ i < 32, InRegions s₀.wr (base + BitVec.ofNat 64 (4 * i)) 4) :
    WP isa (.loop (.block keyGroup) (.nonzero .x .x12)) s (KInv s₀ x base 8) := by
  refine WP.loop (M := isa) (fun n u => ∃ k, n = 8 - k ∧ k < 8 ∧ KInv s₀ x base k u) (fun n u hu => ?_) 8 s
    ⟨0, rfl, by decide, h⟩
  obtain ⟨k, rfl, hk, hu⟩ := hu
  obtain ⟨t, te, ht⟩ := keyGroup_run hk hu hw
  refine WP.of_runBlock ⟨t, te, ?_⟩
  have he : isa.eval (.nonzero .x .x12) t = some (decide (k + 1 < 8)) := by
    show some (t.read .x .x12 != 0) = _
    rw [show t.read .x .x12 = t.gpr .x12 from BitVec.setWidth_eq _, ht.x12]
    have : ∀ k < 8, (BitVec.ofNat 64 (8 - (k + 1)) != 0) = decide (k + 1 < 8) := by decide
    rw [this k hk]
  by_cases h8 : k + 1 < 8
  · exact .inr ⟨by rw [he, decide_eq_true h8], 8 - (k + 1), by omega_using [h8], k + 1, rfl, h8, ht⟩
  · refine .inl ⟨by rw [he, decide_eq_false h8], ?_⟩
    rwa [show 8 = k + 1 by omega_using [h8, hk]]

/-! ## The function -/

/-- `vg_sm4_expand_key`'s contract on the machine. -/
def keyContract : Contract AArch64.isa where
  pre s := s.rd = [⟨s.gpr .x0, 16⟩] ∧ s.wr = [⟨s.gpr .x1, 128⟩]
  post s s' :=
    Spec.Sm4.scheduleAt s'.mem (s.gpr .x1) = Spec.Sm4.expandKey (Spec.Sm4.blockAt s.mem (s.gpr .x0))
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.sp = s₂.sp

theorem expandKey_wp {s : State} (hp : keyContract.pre s) :
    WP isa expandKey s fun s' => (∀ r, r ∉ written → r ≠ .x1 → r ≠ .x15 → s'.gpr r = s.gpr r) ∧ s'.sp = s.sp ∧
      keyContract.post s s' := by
  obtain ⟨hrd, hwr⟩ := hp
  have hread : ∀ i < 4, InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (4 * i)) 4 := fun i hi =>
    ⟨⟨s.gpr .x0, 16⟩, by rw [hrd]; simp, VG.Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  have hwrite : ∀ i < 32, InRegions s.wr (s.gpr .x1 + BitVec.ofNat 64 (4 * i)) 4 := fun i hi =>
    ⟨⟨s.gpr .x1, 128⟩, by rw [hwr]; simp, VG.Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  unfold expandKey
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadTable_ok s _) fun a ⟨atab, av, ag, am, ard, awr, asp⟩ => ?_
  obtain ⟨b, be, bc, bg, bm, brd, bwr, bsp, bv⟩ := quarterConstants_run a
  rw [WP.block_append_iff]
  refine WP.of_runBlock ⟨b, be, ?_⟩
  rw [WP.block_append_iff]
  refine WP.mono (const128_ok b .v7 (ckV 0)) fun b' ⟨b7, bv', bg', bm', brd', bwr', bsp'⟩ => ?_
  have btab : Table b' := fun k hk => by
    rw [tbyte_congr' (fun j hj => (bv' _ (treg_ne8 j hj).2.2.2.2.2.2.2).trans (bv _ (treg_ne8 j hj).2.2.2.2.1
      (treg_ne8 j hj).2.2.2.2.2.1 (treg_ne8 j hj).2.2.2.2.2.2.1)) k hk]
    exact atab k hk
  have bc' : Constants b' := ⟨(bv' _ (by decide)).trans bc.1, (bv' _ (by decide)).trans bc.2.1, (bv' _ (by decide)).trans bc.2.2⟩
  have b0 : b'.gpr .x0 = s.gpr .x0 := (bg' _ (by decide) (by decide)).trans ((bg _ (by decide)).trans (ag _ (by decide) (by decide)))
  obtain ⟨c, ce, cw, cg, cm, crd, cwr, csp, cvec⟩ := keyLoads_run b' 4 (Nat.le_refl _) (fun i hi => by
    rw [brd', bwr', brd, bwr, ard, awr, b0]
    exact hread i hi)
  let d := c.write .x .x12 (BitVec.ofNat 64 8)
  have dg : ∀ r, r ≠ .x12 → d.gpr r = c.gpr r := fun r h => gpr_write_of_ne _ _ _ h
  have c1 : c.gpr .x1 = s.gpr .x1 :=
    (cg _ (by decide)).trans ((bg' _ (by decide) (by decide)).trans ((bg _ (by decide)).trans (ag _ (by decide) (by decide))))
  have hk : ∀ j < 4, words d j = keyInit (Spec.Sm4.blockAt s.mem (s.gpr .x0)) j := fun j hj => by
    rw [show words d j = words c j by simp only [words]; rw [dg _ (wordReg_ne_key j hj).1], cw j hj, bm', bm, am, b0,
      readBE_word _ _ j hj]
    rfl
  have inv : KInv s (keyInit (Spec.Sm4.blockAt s.mem (s.gpr .x0))) (s.gpr .x1) 0 d := by
    refine ⟨?_, ?_, ?_, hk, ?_, gpr_write_self _ _ _ _, fun i hi => absurd hi (by omega_using []), ?_, ?_, ?_, ?_⟩
    · show Constants c
      simpa only [Constants, cvec] using bc'
    · show Table c
      simpa only [Table, cvec] using btab
    · show c.v .v7 = _
      rw [cvec, b7]
    · rw [dg _ (by decide), c1, Nat.mul_zero, BitVec.add_zero]
    · intro r hr h1 h15
      rw [dg r (fun e => hr (by simp [written, e])), cg r hr, bg' r (fun he => hr (by simp [written, he]))
        (fun he => hr (by simp [written, he])), bg r h15,
        ag r (fun he => hr (by simp [written, he])) (fun he => hr (by simp [written, he]))]
    · exact crd.trans (brd'.trans (brd.trans ard))
    · exact cwr.trans (bwr'.trans (bwr.trans awr))
    · exact csp.trans (bsp'.trans (bsp.trans asp))
  refine WP.of_runBlock ⟨d, ?_, WP.mono (keyLoop_wp inv hwrite) fun e he => ⟨he.regs, he.sp, ?_⟩⟩
  · rw [VG.Interleave.runBlock_append, ce, Option.bind_some, runBlock_cons, exec_movz_x8, runStep_some, runBlock_nil]
  · change Spec.Sm4.scheduleAt e.mem (s.gpr .x1) = Spec.Sm4.expandKey (Spec.Sm4.blockAt s.mem (s.gpr .x0))
    rw [VG.Proof.Sm4.expandKey_eq]
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    have hm := he.mem i hi
    rw [schedule_readW _ _ i hi, VG.Proof.Aes.getD_eq _ hi] at hm
    rw [hm, ksteps_rk]

theorem expandKey_correct (s : State) (hs : keyContract.pre s) :
    ∃ t s', Exec isa expandKey s t s' ∧ abiPreserved s s' ∧ keyContract.post s s' := by
  obtain ⟨t, s', he, hg, hsp, hpost⟩ := expandKey_wp hs
  refine ⟨t, s', he, ⟨fun r hr => ?_, hsp, Exec.preservedV he (by lit_decide)⟩, hpost⟩
  simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hg _ (by decide) (by decide) (by decide)

theorem keyTaint_agree (s₁ s₂ : State) (_ : keyContract.pre s₁) (_ : keyContract.pre s₂)
    (hp : keyContract.pub s₁ s₂) : VG.AArch64.Taint.Agree (Taint.ofRegs [.x0, .x1]) s₁ s₂ := by
  obtain ⟨h1, h2, hsp⟩ := hp
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> with_reducible assumption

theorem expandKey_ct : ConstantTime isa keyContract.pre keyContract.pub expandKey :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1]) keyTaint_agree (by taint_decide)

/-- A state satisfying the precondition. -/
def keySat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | _ => 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 128⟩]

/-- `vg_sm4_expand_key` meets its contract, with no stack. -/
theorem expandKey_verified : Verified AArch64.target expandKey (Spec.Sm4.expandKeyContract AArch64.abi) :=
  Verified.of_correct expandKey_correct expandKey_ct (by
    sig_implies [Spec.Sm4.expandKeyContract, Spec.Sm4.expandKeySig, keyContract, AArch64.abi,
      AArch64.argRegs] [keySat] using keySat)

/-! ## The call -/

private theorem expandKey_leaf : CallLink.Leaf [.x13] expandKey := ⟨by lit_decide, by lit_decide⟩

theorem expandKeyCall_correct (s : State) (hs : keyContract.pre s) :
    ∃ t s', Exec isa expandKeyCall s t s' ∧ abiPreserved s s' ∧ keyContract.post s s' := by
  let c := (s.write .x .x13 (s.gpr .x30)).callEntry
  have cg : ∀ r, r ≠ .x13 → r ∉ linkRegs → c.gpr r = s.gpr r := fun r h hl => by
    rw [State.callEntry_gpr _ hl, gpr_write_of_ne _ _ _ h]
  have hc : keyContract.pre c := by
    show s.rd = [⟨c.gpr .x0, 16⟩] ∧ s.wr = [⟨c.gpr .x1, 128⟩]
    rw [cg _ (by decide) (by decide), cg _ (by decide) (by decide)]
    exact hs
  obtain ⟨t, s', he, ⟨hg, hpost⟩⟩ : WP isa expandKeyCall s fun s' => (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧
      keyContract.post s s' := by
    refine CallLink.viaReg_wp expandKey_leaf (by decide) (expandKey_wp hc) fun u ⟨ug, _, up⟩ => ⟨fun r hr => ?_, ?_⟩
    · by_cases h30 : r = .x30
      · subst h30; rw [gpr_write_self, BitVec.setWidth_eq]
      · rw [gpr_write_of_ne _ _ _ h30]
        simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact absurd rfl h30
          | exact (ug _ (by decide) (by decide) (by decide)).trans (cg _ (by decide) (by decide))
    · change Spec.Sm4.scheduleAt u.mem (c.gpr .x1) = Spec.Sm4.expandKey (Spec.Sm4.blockAt c.mem (c.gpr .x0)) at up
      rw [cg _ (by decide) (by decide), cg _ (by decide) (by decide)] at up
      exact up
  exact ⟨t, s', he, ⟨hg, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, hpost⟩

theorem expandKeyCall_ct : ConstantTime isa keyContract.pre keyContract.pub expandKeyCall :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1]) keyTaint_agree (by taint_decide)

/-- `vg_sm4_expand_key` as a call meets its contract, with no stack. -/
theorem expandKeyCall_verified : Verified AArch64.target expandKeyCall (Spec.Sm4.expandKeyContract AArch64.abi) :=
  Verified.of_correct expandKeyCall_correct expandKeyCall_ct (by
    sig_implies [Spec.Sm4.expandKeyContract, Spec.Sm4.expandKeySig, keyContract, AArch64.abi,
      AArch64.argRegs] [keySat] using keySat)

end VG.Proof.Sm4.AArch64.Serial
