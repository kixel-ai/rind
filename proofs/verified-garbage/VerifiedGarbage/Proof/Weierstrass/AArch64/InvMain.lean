module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvBatch
public import VerifiedGarbage.Proof.Weierstrass.InvToM
public import VerifiedGarbage.Proof.Divstep.TcC
public import VerifiedGarbage.Proof.Weierstrass.InvMask
import VerifiedGarbage.Proof.Divstep.Iter
import VerifiedGarbage.Proof.Weierstrass.AArch64.InvRed
import VerifiedGarbage.Proof.Divstep.Tc
import VerifiedGarbage.Proof.Weierstrass.AArch64.InvWords
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch
import VerifiedGarbage.Proof.Mont.AArch64.Blocks
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Inversion by divsteps on AArch64: the whole inversion

`InvCfg.inv P` leaves `[acc]` reading (in Montgomery form) as `[base]^(m - 2)`
for a prime `m` (`invPow_ok`, as `chainPow_ok` for a chain of `m - 2`), given
`InvToM m`, which the variants that supply `InvSound` prove with Mathlib's
algebra (`InvArith.lean`), so that this module does not import it: the
start holds `(d, f, g, a, b) = (1, m, x, 0, 1)` (`init_ok`), each of the `B`
batches takes it to the next `Divstep.invRun` (`batch_ok`), and the end
multiplies `a` by `C` or `m - C` by the sign of `f = ±1` (`finish_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-- The registers the inversion writes, within a power's. -/
theorem invClob_sub {n : Nat} (h4 : 4 ≤ n) (h7 : n < 10) :
    ∀ r ∈ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19],
      r ∈ powClob n := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega_using [h4, h7]
  all_goals decide

/-- `[dst] = [src]` (`n` words) with a zero word on top. -/
theorem copyTop_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    {dst src n : Nat} (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0) (hsrc : src + 8 * n ≤ size)
    (hdst : dst + 8 * (n + 1) ≤ size) (hsep : dst + 8 * (n + 1) ≤ src ∨ src + 8 * n ≤ dst) :
    WP isa (.block (copyW dst src n ++ [st .x12 (dst + 8 * n)])) s fun t =>
      wordsVal t.mem base dst (n + 1) = wordsVal s.mem base src n ∧ KeepRegs [.x2] s t ∧
      Outside base dst (8 * (n + 1)) s.mem t.mem := by
  have hn := hs.nowrap
  rw [WP.block_append_iff]
  refine WP.mono (copyW_ok hs hs8 hd8 n (by omega_using [hsrc]) (by omega_using [hdst]) (by omega_using [hsep])) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  refine WP.mono (st_ok (hs.of_keepRegs k₁ (by decide)) (d := dst + 8 * n) (by omega_using [hdst]) (by omega_using [hd8]) .x12)
    fun t et => ?_
  obtain mt : t.mem = s₁.mem.writeW (off base (dst + 8 * n)) (s₁.gpr .x12) := by rw [et]
  obtain Ot := writeW_outside s₁.mem base (d := dst + 8 * n) (s₁.gpr .x12) (by omega_using [hdst, hn])
  refine ⟨?_, k₁.trans (KeepRegs.of_st et), fun x hx => by rw [mt, Ot x (by omega_using [hx]), O₁ x (by omega_using [hx])]⟩
  rw [wordsVal_succ_top, mt, Ot.wordsVal (by omega_using []) (by omega_using [hdst, hn]), word_writeW_self, e₁, k₁.gpr _ (by decide), h12]
  rfl

/-- `[a] = 0`, `[b] = 1` (`n ≥ 1` words each, `b` after `a`). -/
theorem zeroOne_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    (h11 : s.gpr .x11 = 1) {a b n : Nat} (hn1 : 1 ≤ n) (ha8 : a % 8 = 0) (hb8 : b % 8 = 0) (hab : a + 8 * n ≤ b)
    (hb : b + 8 * n ≤ size) :
    WP isa (.block (zerosW a n ++ zerosW b n ++ [st .x11 b])) s fun t =>
      wordsVal t.mem base a n = 0 ∧ wordsVal t.mem base b n = 1 ∧ KeepRegs [] s t ∧
      Outside base a (b + 8 * n - a) s.mem t.mem := by
  have hn := hs.nowrap
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (zerosW_ok hs h12 ha8 n (by omega_using [hab, hb])) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  refine WP.mono (zerosW_ok hs₁ (by rw [k₁.gpr _ (by decide), h12]) hb8 n hb) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  refine WP.mono (st_ok (hs₁.of_keepRegs k₂ (by decide)) (d := b) (by omega_using [hn1, hb]) hb8 .x11) fun t et => ?_
  obtain mt : t.mem = s₂.mem.writeW (off base b) (s₂.gpr .x11) := by rw [et]
  obtain Ot := writeW_outside s₂.mem base (d := b) (s₂.gpr .x11) (by omega_using [hn1, hb, hn])
  refine ⟨?_, ?_, (k₁.trans k₂).trans (KeepRegs.of_st et), fun x hx => by
    rw [mt, Ot x (by omega_using [hn1, hab, hx]), O₂ x (by omega_using [hab, hx]), O₁ x (by omega_using [hab, hx])]⟩
  · rw [mt, Ot.wordsVal (by omega_using [hab]) (by omega_using [hab, hb, hn]), O₂.wordsVal (by omega_using [hab]) (by omega_using [hab, hb, hn]), e₁]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega_using [hn1]⟩
    have e₂' := e₂
    rw [wordsVal] at e₂'
    obtain h0 : wordsVal s₂.mem base (b + 8) k = 0 := by
      rcases Nat.eq_zero_or_pos (wordsVal s₂.mem base (b + 8) k) with h | h
      · exact h
      · have := Nat.mul_le_mul_left (2 ^ 64) h; omega_using [e₂']
    rw [wordsVal, mt, word_writeW_self, Ot.wordsVal (by omega_using []) (by omega_using [hn, hb]), h0, k₂.gpr _ (by decide),
      k₁.gpr _ (by decide), h11]
    rfl

/-- The start: `x11 = 1`, `x12 = 0`, `d = 1`, the counter, and `(f, g, a, b) = (m, x, 0, 1)`. -/
theorem init_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) (hB : P.B < 2 ^ 16) :
    WP isa (.block P.init) s fun t =>
      IInv P base ⟨1, m, wordsVal s.mem base P.base P.M.n, 0, 1⟩ t ∧ t.gpr .x19 = BitVec.ofNat 64 P.B ∧
      KeepRegs [.x1, .x2, .x11, .x12, .x19] s t ∧ Unch base (batchW P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hbase := hL.base; have hb8 := hL.base8
  obtain hbt := hL.base_tbl; have hmt := hL.mo_tbl; have hmo := hM.mo; have hmo8 := hL.mo8
  simp only [InvCfg.init, List.append_assoc]
  rw [show ([.movz .x .x11 1 0, .movz .x .x12 0 0, .movz .x .x1 1 0, .movz .x .x19 (BitVec.ofNat 16 P.B) 0] :
      List Instr) ++ _ = [.movz .x .x11 1 0] ++ ([.movz .x .x12 0 0] ++ ([.movz .x .x1 1 0] ++
      ([.movz .x .x19 (BitVec.ofNat 16 P.B) 0] ++ _))) from rfl]
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s .x11 1) fun s₁ ⟨c₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s₁ .x12 0) fun s₂ ⟨c₂, k₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s₂ .x1 1) fun s₃ ⟨c₃, k₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (setCounter_ok s₃ hB) fun s₄ ⟨c₄, k₄⟩ => ?_
  obtain hs₄ : Scr s₄ base size :=
    (((hs.of_keeps k₁ (by decide)).of_keeps k₂ (by decide)).of_keeps k₃ (by decide)).of_keeps k₄ (by decide)
  obtain m₄ : s₄.mem = s.mem := by rw [k₄.mem, k₃.mem, k₂.mem, k₁.mem]
  obtain z₄ : s₄.gpr .x12 = 0 := by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), c₂]; rfl
  obtain o₄ : s₄.gpr .x11 = 1 := by
    rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), c₁]; rfl
  obtain K₄ : KeepRegs [.x1, .x2, .x11, .x12, .x19] s s₄ :=
    (((((Keeps.regs k₁).mono (by decide)).trans ((Keeps.regs k₂).mono (by decide))).trans
      ((Keeps.regs k₃).mono (by decide))).trans ((Keeps.regs k₄).mono (by decide)))
  -- `f = m`, `g = x`.
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyTop_ok hs₄ z₄ (dst := P.sF) (src := P.M.mo) (n := P.M.n) hmo8
    (by omega_using [eF, htbl8]) hmo (by omega_using [eF, htbl, n4]) (by omega_using [eF, hmt, n4]))
    fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyTop_ok hs₅ (by rw [k₅.gpr _ (by decide), z₄]) (dst := P.sG) (src := P.base) (n := P.M.n) hb8
    (by omega_using [eG, htbl8]) hbase (by omega_using [eG, htbl, n4]) (by omega_using [eG, hbt, n4]))
    fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  -- `a = 0`, `b = 1`.
  rw [← List.append_assoc]
  refine WP.mono (zeroOne_ok hs₆ (by rw [k₆.gpr _ (by decide), k₅.gpr _ (by decide), z₄])
    (by rw [k₆.gpr _ (by decide), k₅.gpr _ (by decide), o₄]) (a := P.sA) (b := P.sB) (n := P.M.n)
    (by omega_using [n4]) (by omega_using [eA, htbl8]) (by omega_using [eB, htbl8]) (by omega_using [eA, eB])
    (by omega_using [eB, htbl, n4])) fun t ⟨eA₇, eB₇, k₇, O₇⟩ => ?_
  obtain g₇ : ∀ r, r ∉ [Reg.x2] → t.gpr r = s₄.gpr r := fun r hr => by
    rw [k₇.gpr _ (by simp), k₆.gpr _ hr, k₅.gpr _ hr]
  obtain rF : wordsVal t.mem base P.sF (P.M.n + 1) = m := by
    rw [O₇.wordsVal (by omega_using [eF, eA]) (by omega_using [eF, htbl, n4, hn]),
      O₆.wordsVal (by omega_using [eF, eG]) (by omega_using [eF, htbl, n4, hn]), e₅,
      m₄, hM.val]
  obtain rG : wordsVal t.mem base P.sG (P.M.n + 1) = wordsVal s.mem base P.base P.M.n := by
    rw [O₇.wordsVal (by omega_using [eG, eA]) (by omega_using [eG, htbl, n4, hn]), e₆,
      O₅.wordsVal (by omega_using [hbt, eF, n4]) (by omega_using [hbase, hn]), m₄]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [g₇ _ (by decide), k₄.gpr _ (by decide), c₃]
    show (1 : BitVec 16).setWidth 64 = BitVec.ofInt 64 1
    decide
  · rw [eL, rF]
  · rw [eL, rG]
  · rw [eA₇]; rfl
  · rw [eB₇]; rfl
  · rw [g₇ _ (by decide), c₄]
  · exact K₄.trans ((k₅.trans (k₆.trans (k₇.mono (by decide)))).mono (by decide))
  · rw [← m₄]
    refine (((O₅.unch.trans O₆.unch).trans O₇.unch).outside fun w hw => ?_).unch
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega_using [eF, eG, eA, eB]

/-- What `b` starts at: `1`, or the seed. -/
def seedVal (P : InvCfg) (mem : Mem) (base : Addr) : Nat :=
  match P.seed with
  | none => 1
  | some (sd, _) => wordsVal mem base sd P.M.n

/-- The start of `a` and `b`. -/
theorem initAB_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (h12 : s.gpr .x12 = 0) (h11 : s.gpr .x11 = 1) (hSd : SeedOk P size m s.mem base) :
    WP isa (.block P.initAB) s fun t =>
      wordsVal t.mem base P.sA P.L = 0 ∧ wordsVal t.mem base P.sBS P.L = seedVal P s.mem base ∧
      KeepRegs [.x2] s t ∧ Outside base P.sA (P.sBS + 8 * P.L - P.sA) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, -, -, eA, -, -, -, -⟩ := slots P
  obtain ⟨eB, -, -, -⟩ := slotsS P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8
  cases hsd : P.seed with
  | none =>
    simp only [InvCfg.initAB, seedVal, hsd]
    rw [← List.append_assoc]
    exact WP.mono (zeroOne_ok hs h12 h11 (a := P.sA) (b := P.sBS) (n := P.L)
      (by omega_using [eL]) (by omega_using [eA, htbl8]) (by omega_using [eB, htbl8]) (by omega_using [eL, eA, eB])
      (by omega_using [eL, eB, htbl, n4])) fun t ⟨a, b, k, O⟩ => ⟨a, b, k.mono (by simp), O⟩
  | some sm =>
    obtain ⟨sd, md⟩ := sm
    obtain ⟨h1, h2, -, -, h5, -, -, -⟩ := hSd sd md hsd
    simp only [InvCfg.initAB, seedVal, hsd]
    rw [WP.block_append_iff]
    refine WP.mono (zerosW_ok hs h12 (by omega_using [eA, htbl8]) P.L (by omega_using [eL, eA, htbl, n4]))
      fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
    refine WP.mono (copyTop_ok (hs.of_keepRegs k₁ (by decide)) (by rw [k₁.gpr _ (by decide), h12]) (dst := P.sBS)
      (src := sd) (n := P.M.n) h2 (by omega_using [eB, htbl8]) h1 (by omega_using [eB, htbl, n4])
      (by omega_using [eB, h5, n4])) fun t ⟨e₂, k₂, O₂⟩ => ⟨?_, ?_, (k₁.mono (by simp)).trans k₂, fun x hx => ?_⟩
    · rw [O₂.wordsVal (by omega_using [eL, eA, eB]) (by omega_using [eL, eA, htbl, n4, hn]), e₁]
    · rw [eL, e₂, O₁.wordsVal (by omega_using [eL, eA, h5, n4]) (by omega_using [h1, hn])]
    · rw [O₂ x (by omega_using [eL, eA, eB, hx]), O₁ x (by omega_using [eL, eA, eB, hx])]

/-- The signed start: `x11 = 1`, `x12 = 0`, `d = 1`, the counter, and `(f, g, a, b) = (m, x, 0, c)`,
all of `n + 1` words, for `c` one or the seed. -/
theorem initS_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) (hB : P.B < 2 ^ 16) (hSd : SeedOk P size m s.mem base) :
    WP isa (.block P.initS) s fun t =>
      IInvS P base ⟨1, m, wordsVal s.mem base P.base P.M.n, 0, seedVal P s.mem base⟩ t ∧ t.gpr .x19 = BitVec.ofNat 64 P.B ∧
      KeepRegs [.x1, .x2, .x11, .x12, .x19] s t ∧ Unch base (batchWS P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, -, -, -, -⟩ := slots P
  obtain ⟨eB, -, -, -⟩ := slotsS P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hbase := hL.base; have hb8 := hL.base8
  obtain hbt := hL.base_tbl; have hmt := hL.mo_tbl; have hmo := hM.mo; have hmo8 := hL.mo8
  simp only [InvCfg.initS, List.append_assoc]
  rw [show ([.movz .x .x11 1 0, .movz .x .x12 0 0, .movz .x .x1 1 0, .movz .x .x19 (BitVec.ofNat 16 P.B) 0] :
      List Instr) ++ _ = [.movz .x .x11 1 0] ++ ([.movz .x .x12 0 0] ++ ([.movz .x .x1 1 0] ++
      ([.movz .x .x19 (BitVec.ofNat 16 P.B) 0] ++ _))) from rfl]
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s .x11 1) fun s₁ ⟨c₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s₁ .x12 0) fun s₂ ⟨c₂, k₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s₂ .x1 1) fun s₃ ⟨c₃, k₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (setCounter_ok s₃ hB) fun s₄ ⟨c₄, k₄⟩ => ?_
  obtain hs₄ : Scr s₄ base size :=
    (((hs.of_keeps k₁ (by decide)).of_keeps k₂ (by decide)).of_keeps k₃ (by decide)).of_keeps k₄ (by decide)
  obtain m₄ : s₄.mem = s.mem := by rw [k₄.mem, k₃.mem, k₂.mem, k₁.mem]
  obtain z₄ : s₄.gpr .x12 = 0 := by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), c₂]; rfl
  obtain o₄ : s₄.gpr .x11 = 1 := by
    rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), k₂.gpr _ (by decide), c₁]; rfl
  obtain K₄ : KeepRegs [.x1, .x2, .x11, .x12, .x19] s s₄ :=
    (((((Keeps.regs k₁).mono (by decide)).trans ((Keeps.regs k₂).mono (by decide))).trans
      ((Keeps.regs k₃).mono (by decide))).trans ((Keeps.regs k₄).mono (by decide)))
  -- `f = m`, `g = x`.
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyTop_ok hs₄ z₄ (dst := P.sF) (src := P.M.mo) (n := P.M.n) hmo8
    (by omega_using [eF, htbl8]) hmo (by omega_using [eF, htbl, n4]) (by omega_using [eF, hmt, n4]))
    fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (copyTop_ok hs₅ (by rw [k₅.gpr _ (by decide), z₄]) (dst := P.sG) (src := P.base) (n := P.M.n) hb8
    (by omega_using [eG, htbl8]) hbase (by omega_using [eG, htbl, n4]) (by omega_using [eG, hbt, n4]))
    fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  -- `a` and `b`.
  have sd₆ : ∀ sd md, P.seed = some (sd, md) → wordsVal s₆.mem base sd P.M.n = wordsVal s.mem base sd P.M.n ∧
      word s₆.mem base md = word s.mem base md := fun sd md e => by
    obtain ⟨h1, -, h3, -, h5, h6, -, -⟩ := hSd sd md e
    constructor
    · rw [O₆.wordsVal (by omega_using [eG, h5, n4]) (by omega_using [h1, hn]),
        O₅.wordsVal (by omega_using [eF, h5, n4]) (by omega_using [h1, hn]), m₄]
    · rw [O₆.word (by omega_using [eG, h6, n4]) (by omega_using [h3, hn]),
        O₅.word (by omega_using [eF, h6, n4]) (by omega_using [h3, hn]), m₄]
  have hSd₆ : SeedOk P size m s₆.mem base := fun sd md e => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hSd sd md e
    exact ⟨h1, h2, h3, h4, h5, h6, by rw [(sd₆ sd md e).1, h7], by rw [(sd₆ sd md e).2, h8]⟩
  have eS₆ : seedVal P s₆.mem base = seedVal P s.mem base := by
    cases e : P.seed with
    | none => simp only [seedVal, e]
    | some sm => simp only [seedVal, e]; exact (sd₆ sm.1 sm.2 e).1
  refine WP.mono (initAB_ok hL hs₆ (by rw [k₆.gpr _ (by decide), k₅.gpr _ (by decide), z₄])
    (by rw [k₆.gpr _ (by decide), k₅.gpr _ (by decide), o₄]) hSd₆) fun t ⟨eA₇, eB₇, k₇, O₇⟩ => ?_
  rw [eS₆] at eB₇
  obtain g₇ : ∀ r, r ∉ [Reg.x2] → t.gpr r = s₄.gpr r := fun r hr => by
    rw [k₇.gpr _ hr, k₆.gpr _ hr, k₅.gpr _ hr]
  obtain rF : wordsVal t.mem base P.sF (P.M.n + 1) = m := by
    rw [O₇.wordsVal (by omega_using [eF, eA]) (by omega_using [eF, htbl, n4, hn]),
      O₆.wordsVal (by omega_using [eF, eG]) (by omega_using [eF, htbl, n4, hn]), e₅,
      m₄, hM.val]
  obtain rG : wordsVal t.mem base P.sG (P.M.n + 1) = wordsVal s.mem base P.base P.M.n := by
    rw [O₇.wordsVal (by omega_using [eG, eA]) (by omega_using [eG, htbl, n4, hn]), e₆,
      O₅.wordsVal (by omega_using [hbt, eF, n4]) (by omega_using [hbase, hn]), m₄]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [g₇ _ (by decide), k₄.gpr _ (by decide), c₃]
    show (1 : BitVec 16).setWidth 64 = BitVec.ofInt 64 1
    decide
  · rw [eL, rF]
  · rw [eL, rG]
  · rw [eA₇]; rfl
  · rw [eB₇]
  · rw [g₇ _ (by decide), c₄]
  · exact K₄.trans ((k₅.trans (k₆.trans k₇)).mono (by decide))
  · rw [← m₄]
    refine (((O₅.unch.trans O₆.unch).trans O₇.unch).outside fun w hw => ?_).unch
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega_using [eL, eF, eG, eA, eB]

/-- The signed batches, counted down in `x19`, from `invRunC 0` to `invRunC B`. -/
theorem loopS_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) {X : Nat} (hX : X < m) (hm2 : m % 2 = 1) (hm1 : 1 < m)
    (hB1 : 1 ≤ P.B) (hB : P.B < 2 ^ 16) {c : Int} (hc0 : -(m : Int) < c) (hc1 : c < 2 * m)
    (hmd : MdOk P.M P.md size s.mem base) (hda : MdApart P)
    (hI : IInvS P base (Divstep.invRunC 59 m P.M.minv.toNat X c 0) s) (h19 : s.gpr .x19 = BitVec.ofNat 64 P.B) :
    WP isa (.loop P.batchS (.nonzero .x .x19)) s fun t =>
      IInvS P base (Divstep.invRunC 59 m P.M.minv.toNat X c P.B) t ∧
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19] s t ∧
      Unch base (batchWS P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain hmt := hL.mo_tbl; have hmo := hM.mo; have n4 := hL.n4
  obtain hmi : ((m : Int) * (P.M.minv.toNat : Int) + 1) % 2 ^ 64 = 0 := by exact_mod_cast hM.inv
  refine countLoop_ok (n := P.B) (by omega_using [hB])
    (Inv := fun j t => IInvS P base (Divstep.invRunC 59 m P.M.minv.toNat X c (P.B - j)) t ∧
      t.gpr .x19 = BitVec.ofNat 64 j ∧ Scr t base size ∧ ModOkA P.M size m t.mem base ∧
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19] s t ∧
      Unch base (batchWS P) s.mem t.mem)
    (fun j t hj1 hjB ⟨It, xt, St, Mt, Kt, Ut⟩ => ?_) (fun t ⟨It, _, _, _, Kt, Ut⟩ => ⟨by simpa using It, Kt, Ut⟩)
    hB1 ⟨by rw [Nat.sub_self]; exact hI, h19, hs, hM, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Unch.refl _ _ _⟩
  obtain ⟨bd, bf1, bf, bg, -, -, -, -⟩ := Divstep.invRun_bounds (N := 59) (by decide) (p := m)
    (m := P.M.minv.toNat) (x := X) (by exact_mod_cast hm2) (by exact_mod_cast hm1) hmi (by omega_using [])
    (by exact_mod_cast hX) (P.B - j)
  obtain ⟨rd, rf, rg, -, -⟩ := Divstep.invRunC_rel (N := 59) (x := X) (c := c) (p := m) (m := P.M.minv.toNat)
    (by exact_mod_cast hm2) (by omega_using [hm1]) hmi (P.B - j)
  obtain ⟨a0, a1, b0, b1⟩ := Divstep.invRunC_range (N := 59) (by decide) (p := m) (m := P.M.minv.toNat) (x := X) (c := c)
    (by exact_mod_cast hm1) hmi hc0 hc1 (P.B - j)
  rw [← rd] at bd; rw [← rf] at bf1 bf; rw [← rg] at bg
  refine WP.mono (batchS_ok hL St Mt It (by
      have : (59 * (P.B - j) : Nat) ≤ 59 * 2 ^ 16 := Nat.mul_le_mul_left _ (by omega_using [hB])
      obtain h2 : ((59 * (P.B - j) : Nat) : Int) ≤ 59 * 2 ^ 16 := by exact_mod_cast this
      omega_using [bd, h2]) bf1 bf bg (abs_le.mpr ⟨by omega_using [a0], by omega_using [a1]⟩)
      (abs_le.mpr ⟨by omega_using [b0], by omega_using [b1]⟩)
    hj1 (by omega_using [hB, hjB]) xt (hmd.congr fun d e => Ut.word (fun w hw => by
      have := hda d e
      simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; dsimp only; omega_using [this, n4]) (by have := (hmd d e).1; omega_using [this, hn])) hda) fun u ⟨Iu, xu, Ku, Uu⟩ => ⟨⟨?_, xu, ?_, ?_, Kt.trans Ku, (Ut.trans Uu).mono ?_⟩, xu⟩
  · rw [show P.B - (j - 1) = P.B - j + 1 by omega_using [hj1, hjB]]; exact Iu
  · exact St.of_keepRegs Ku (by decide)
  · refine ⟨Mt.n0, Mt.n10, Mt.mo, Mt.tmp, Mt.sep, ?_, Mt.inv, Mt.red, Mt.call⟩
    rw [Uu.wordsVal (fun w hw => by
      simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; dsimp only; omega_using [hmt, n4]) (by omega_using [hmo, hn])]
    exact Mt.val
  · intro w hw; simp only [batchWS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hw ⊢
    exact hw

/-- The selection's three instructions: `x2 = x9 ? x3 : x2`. -/
theorem selIns_ok (s : State) (hm : IsMask (s.gpr .x9)) :
    WP isa (.block [.logic .eor .x .x3 .x3 .x2, .logic .and .x .x3 .x3 .x9, .logic .eor .x .x2 .x2 .x3]) s fun t =>
      t.gpr .x2 = (if s.gpr .x9 = BitVec.allOnes 64 then s.gpr .x3 else s.gpr .x2) ∧ Keeps [.x2, .x3] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left']
  refine ⟨sel_eq hm, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr.1, hr.2, ↓reduceIte]

/-- Words `0 … j - 1` of the constant `C` or `Cn`, by the mask in `x9`. -/
theorem selRows_ok {P : InvCfg} {c : Nat} {s : State} {base : Addr} {size : Nat} (hs : Scr s base size)
    (hm : IsMask (s.gpr .x9)) (hC8 : c % 8 = 0) :
    ∀ j, c + 8 * j ≤ size → WP isa (.block ((List.range j).flatMap fun i =>
      const64 .x2 (BitVec.ofNat 64 (P.C >>> (64 * i))) ++ const64 .x3 (BitVec.ofNat 64 (P.Cn >>> (64 * i))) ++
      ([.logic .eor .x .x3 .x3 .x2, .logic .and .x .x3 .x3 .x9, .logic .eor .x .x2 .x2 .x3, st .x2 (c + 8 * i)] :
        List Instr)))
      s fun t =>
        wordsVal t.mem base c j = (if s.gpr .x9 = BitVec.allOnes 64 then P.Cn else P.C) % 2 ^ (64 * j) ∧
        KeepRegs [.x2, .x3] s t ∧ Outside base c (8 * j) s.mem t.mem
  | 0, _ => WP.block_nil ⟨by simp only [wordsVal, Nat.mul_zero, Nat.pow_zero, Nat.mod_one],
      ⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Outside.refl _ _ _ _⟩
  | j + 1, hj => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (selRows_ok hs hm hC8 j (by omega_using [hj])) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
    obtain hs₁ := hs.of_keepRegs k₁ (by decide)
    obtain x9₁ : s₁.gpr .x9 = s.gpr .x9 := k₁.gpr _ (by decide)
    rw [WP.block_append_iff, WP.block_append_iff]
    refine WP.mono (const64_ok s₁ .x2 _) fun s₂ ⟨c₂, k₂⟩ => ?_
    refine WP.mono (const64_ok s₂ .x3 _) fun s₃ ⟨c₃, k₃⟩ => ?_
    rw [show ([.logic .eor .x .x3 .x3 .x2, .logic .and .x .x3 .x3 .x9, .logic .eor .x .x2 .x2 .x3,
        st .x2 (c + 8 * j)] : List Instr) = [.logic .eor .x .x3 .x3 .x2, .logic .and .x .x3 .x3 .x9,
        .logic .eor .x .x2 .x2 .x3] ++ [st .x2 (c + 8 * j)] from rfl, WP.block_append_iff]
    obtain x9₃ : s₃.gpr .x9 = s.gpr .x9 := by rw [k₃.gpr _ (by decide), k₂.gpr _ (by decide), x9₁]
    refine WP.mono (selIns_ok s₃ (by rw [x9₃]; exact hm)) fun s₄ ⟨c₄, k₄⟩ => ?_
    obtain hs₄ : Scr s₄ base size := ((hs₁.of_keeps k₂ (by decide)).of_keeps k₃ (by decide)).of_keeps k₄ (by decide)
    refine WP.mono (st_ok hs₄ (d := c + 8 * j) (by omega_using [hj]) (by omega_using [hC8]) .x2) fun t et => ?_
    obtain mt : t.mem = s₄.mem.writeW (off base (c + 8 * j)) (s₄.gpr .x2) := by rw [et]
    obtain Ot := writeW_outside s₄.mem base (d := c + 8 * j) (s₄.gpr .x2) (by omega_using [hj, hn])
    obtain m₄ : s₄.mem = s₁.mem := by rw [k₄.mem, k₃.mem, k₂.mem]
    refine ⟨?_, k₁.trans (((((Keeps.regs k₂).mono (by decide)).trans ((Keeps.regs k₃).mono (by decide))).trans
      ((Keeps.regs k₄).mono (by decide))).trans (KeepRegs.of_st et)), fun x hx => by
        rw [mt, Ot x (by omega_using [hx]), m₄, O₁ x (by omega_using [hx])]⟩
    rw [wordsVal_succ_top, mt, word_writeW_self, Ot.wordsVal (by omega_using []) (by omega_using [hj, hn]), m₄, e₁, c₄, x9₃,
      k₃.gpr .x2 (by decide), c₂, c₃, pow64_succ, Nat.mul_comm (2 ^ 64), Nat.mod_mul]
    split <;> rw [const_word]

/-- The end: `[c] = C` or `Cn` by the sign of `f` (`±1`), and `acc = a [c] / R`, for `[c]`
in the table past `a`'s low words. -/
theorem finishAt_ok {P : InvCfg} {c : Nat} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State}
    (hs : Scr s base size) (hc8 : c % 8 = 0) (hca : P.sA + 8 * P.M.n ≤ c)
    (hce : c + 8 * P.M.n ≤ P.tbl + 9 * (8 * P.M.n))
    (hM : ModOkA P.M size m s.mem base) {f : Int}
    (hF : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hC : P.C < m) (hCn : P.Cn < m) :
    WP isa (.block (P.finishAt c)) s fun t =>
      ∃ Cs, (f = 1 → Cs = P.C) ∧ (f = -1 → Cs = P.Cn) ∧
        wordsVal t.mem base P.acc P.M.n < m ∧
        wordsVal t.mem base P.acc P.M.n * 2 ^ (64 * P.M.n) % m = wordsVal s.mem base P.sA P.M.n * Cs % m ∧
        KeepRegs (powClob P.M.n) s t ∧ Unch base (invW P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have n7 := hL.n10; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hmt := hL.mo_tbl
  obtain hmo := hM.mo; have hacc := hL.acc; have hat := hL.acc_tbl; have htt := hL.tbl_tmp
  rw [InvCfg.finishAt, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, ← List.singleton_append,
    WP.block_append_iff]
  refine WP.mono (movzI_ok s .x12 0) fun s₁ ⟨c₁, k₁⟩ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  refine WP.mono (ld_ok hs₁ (d := P.sF) (by omega_using [eF, htbl, n4]) (by omega_using [eF, htbl8]) .x3)
    fun s₂ ⟨c₂, k₂, _⟩ => ?_
  refine WP.mono (sgnMask_ok s₂ (by rw [k₂.gpr _ (by decide), c₁]; rfl)) fun s₃ ⟨g₃, mk₃, k₃, _⟩ => ?_
  obtain hs₃ := (hs₁.of_keeps k₂ (by decide)).of_keeps k₃ (by decide)
  have hC8 : c % 8 = 0 := hc8
  have hCl : c + 8 * P.M.n ≤ P.tbl + 9 * (8 * P.M.n) := hce
  refine WP.mono (selRows_ok hs₃ mk₃ hC8 P.M.n (by omega_using [htbl, hCl])) fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  obtain m₃ : s₃.mem = s.mem := by rw [k₃.mem, k₂.mem, k₁.mem]
  obtain hCt : P.tbl ≤ c := by omega_using [eA, hca]
  obtain M₄ : ModOkA P.M size m s₄.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by rw [O₄.wordsVal (by omega_using [hmt, hCl, hCt]) (by omega_using [hn, hmo]), m₃]; exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain hmP : m < 2 ^ (64 * P.M.n) := hM.val ▸ wordsVal_lt _ _ _ _
  obtain hCs : (if s₃.gpr .x9 = BitVec.allOnes 64 then P.Cn else P.C) < m := by split; exacts [hCn, hC]
  obtain e₄' : wordsVal s₄.mem base c P.M.n = if s₃.gpr .x9 = BitVec.allOnes 64 then P.Cn else P.C := by
    rw [e₄, Nat.mod_eq_of_lt (by omega_using [hmP, hCs])]
  refine WP.mono (mul_ok hs₄ M₄ hL.mod (o := P.acc) (a := P.sA) (b := c) hacc
    (by omega_using [eA, htbl, n4]) (by omega_using [htbl, hCl]) hL.acc8 (by omega_using [eA, htbl8]) hC8 (by rw [e₄']; exact hCs))
    fun t ⟨Kt, lt, ev⟩ =>
      ⟨if s₃.gpr .x9 = BitVec.allOnes 64 then P.Cn else P.C, ?_, ?_, lt, ?_, ?_, ?_⟩
  -- The sign of `f`, from its low word.
  · intro hf
    obtain hw : ((s₂.gpr .x3).toNat : Int) % 2 ^ 64 = 1 := by
      obtain hdvd : ((2 : Int) ^ 64) ∣ ((2 ^ (64 * P.L) : Nat) : Int) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_dvd_pow 2 (by omega_using [eL])
      rw [c₂, k₁.mem, low_word _ _ _ P.L (by omega_using [eL]), ← Int.emod_emod_of_dvd _ hdvd, hF,
        Int.emod_emod_of_dvd _ hdvd, hf]; rfl
    obtain h1 : (s₂.gpr .x3).toNat = 1 := by have := (s₂.gpr .x3).isLt; omega_using [hw]
    obtain h0 : s₃.gpr .x9 ≠ BitVec.allOnes 64 := fun h => by
      rw [h, BitVec.toNat_allOnes, sgnW, h1] at g₃; simp at g₃
    simp only [h0, ↓reduceIte]
  · intro hf
    obtain hw : ((s₂.gpr .x3).toNat : Int) % 2 ^ 64 = 2 ^ 64 - 1 := by
      obtain hdvd : ((2 : Int) ^ 64) ∣ ((2 ^ (64 * P.L) : Nat) : Int) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_dvd_pow 2 (by omega_using [eL])
      rw [c₂, k₁.mem, low_word _ _ _ P.L (by omega_using [eL]), ← Int.emod_emod_of_dvd _ hdvd, hF,
        Int.emod_emod_of_dvd _ hdvd, hf]; rfl
    obtain h1 : (s₂.gpr .x3).toNat = 2 ^ 64 - 1 := by have := (s₂.gpr .x3).isLt; omega_using [hw]
    obtain h0 : s₃.gpr .x9 = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by
      rw [g₃, sgnW, h1, BitVec.toNat_allOnes]; rfl)
    simp only [h0, ↓reduceIte]
  · rw [ev, e₄', O₄.wordsVal (by omega_using [hca]) (by omega_using [hn, eA, n4, htbl]), m₃]
  · refine ⟨fun r hr => ?_, Kt.rd.trans (k₄.rd.trans (k₃.rd.trans (k₂.rd.trans k₁.rd))),
      Kt.wr.trans (k₄.wr.trans (k₃.wr.trans (k₂.wr.trans k₁.wr))),
      Kt.sp.trans (k₄.sp.trans (k₃.sp.trans (k₂.sp.trans k₁.sp)))⟩
    obtain h7 : r ∉ clob P.M.n := fun h => hr (List.mem_cons_of_mem _ h)
    obtain hsub : ∀ q, q ∈ [Reg.x2, .x3, .x9, .x12] → q ∈ powClob P.M.n := fun q h =>
      invClob_sub n4 n7 q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> decide)
    rw [Kt.gpr r h7,
      k₄.gpr r (fun h => hr (hsub r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide))),
      k₃.gpr r (fun h => hr (hsub r (by rw [List.mem_singleton] at h; subst h; decide))),
      k₂.gpr r (fun h => hr (hsub r (by rw [List.mem_singleton] at h; subst h; decide))),
      k₁.gpr r (fun h => hr (hsub r (by rw [List.mem_singleton] at h; subst h; decide)))]
  · intro x hx
    obtain h1 := hx _ (List.mem_cons_self ..)
    obtain h2 := hx (P.tbl, 9 * (8 * P.M.n)) (by simp [invW])
    obtain h3 := hx (P.M.tmp, 8 * P.M.n) (by simp [invW])
    dsimp only at h1 h2 h3
    rw [Kt.mem x h1 h3, O₄ x (by omega_using [hCl, hCt, h2]), m₃]

/-- The end: `[C] = C` or `Cn` by the sign of `f` (`±1`), and `acc = a [C] / R`. -/
theorem finish_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) {I : Divstep.IState} (hI : IInv P base I s) (hC : P.C < m)
    (hCn : P.Cn < m) :
    WP isa (.block P.finish) s fun t =>
      ∃ Cs, (I.f = 1 → Cs = P.C) ∧ (I.f = -1 → Cs = P.Cn) ∧
        wordsVal t.mem base P.acc P.M.n < m ∧
        wordsVal t.mem base P.acc P.M.n * 2 ^ (64 * P.M.n) % m = wordsVal s.mem base P.sA P.M.n * Cs % m ∧
        KeepRegs (powClob P.M.n) s t ∧ Unch base (invW P) s.mem t.mem := by
  obtain ⟨-, -, -, eA, -, eNF, -, -⟩ := slots P
  obtain n4 := hL.n4; have htbl8 := hL.tbl8
  rw [InvCfg.finish]
  exact finishAt_ok hL hs (by simp only [InvCfg.sC]; omega_using [eNF, htbl8])
    (by simp only [InvCfg.sC]; omega_using [eA, eNF]) (by simp only [InvCfg.sC]; omega_using [eNF, n4]) hM hI.f hC hCn

/-- The signed end: `a` into `[0, p)` (`norm`), then `finish` with the constant in `f'`'s place. -/
theorem finishS_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) {I : Divstep.IState} (hI : IInvS P base I s)
    (ha0 : -(m : Int) < I.a) (ha1 : I.a < 2 * m) (hC : P.C < m) (hCn : P.Cn < m) (hSd : P.seed = none) :
    WP isa (.block P.finishS) s fun t =>
      ∃ A Cs : Nat, (A : Int) = Divstep.norm m I.a ∧ (I.f = 1 → Cs = P.C) ∧ (I.f = -1 → Cs = P.Cn) ∧
        wordsVal t.mem base P.acc P.M.n < m ∧
        wordsVal t.mem base P.acc P.M.n * 2 ^ (64 * P.M.n) % m = A * Cs % m ∧
        KeepRegs (powClob P.M.n) s t ∧ Unch base (invW P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, -, -, -, -⟩ := slots P
  obtain ⟨eB, eNF, -, -⟩ := slotsS P
  obtain n4 := hL.n4; have n7 := hL.n10; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hmt := hL.mo_tbl
  have hmo := hM.mo
  simp only [InvCfg.finishS, hSd]
  rw [← List.singleton_append, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (movzI_ok s .x12 0) fun s₁ ⟨c₁, k₁⟩ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have m₁ : s₁.mem = s.mem := k₁.mem
  obtain e8 : P.sA - 8 + 8 = P.sA := by omega_using [eA]
  obtain M₁ : ModOkA P.M size m s₁.mem base := by rw [m₁]; exact hM
  refine WP.mono (normC_ok hs₁ M₁ hL.mo8 (by rw [c₁]; rfl) (t := P.sA - 8) (by omega_arith) (by omega_arith)
    (by omega_arith) ha0 ha1 (by rw [e8, m₁, ← eL]; exact hI.a)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  rw [e8] at e₂ O₂
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain M₂ : ModOkA P.M size m s₂.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by rw [O₂.wordsVal (by omega_arith) (by omega_arith), m₁]; exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain hF₂ : (wordsVal s₂.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
      I.f % ((2 ^ (64 * P.L) : Nat) : Int) := by
    rw [O₂.wordsVal (by omega_arith) (by omega_arith), m₁]; exact hI.f
  obtain ⟨r0, r1⟩ := Divstep.norm_range ha0 ha1
  refine WP.mono (finishAt_ok hL hs₂ (c := P.sNFS) (by omega_arith) (by omega_arith) (by omega_arith) M₂ hF₂ hC hCn)
    fun t ⟨Cs, hf1, hfm1, lt, ev, K₃, U₃⟩ => ⟨wordsVal s₂.mem base P.sA P.M.n, Cs, ?_, hf1, hfm1, lt, ev, ?_, ?_⟩
  · have hpA : m < 2 ^ (64 * P.M.n) := hM.val ▸ wordsVal_lt _ _ _ _
    obtain hR₃ : wordsVal s₂.mem base P.sA (P.M.n + 1) < 2 ^ (64 * P.M.n) := by
      have : (wordsVal s₂.mem base P.sA (P.M.n + 1) : Int) < m := by rw [e₂]; exact r1
      omega_using [this, hpA]
    obtain hlow : wordsVal s₂.mem base P.sA P.M.n = wordsVal s₂.mem base P.sA (P.M.n + 1) := by
      obtain h := congrArg (· % 2 ^ (64 * P.M.n)) (wordsVal_succ_top s₂.mem base P.sA P.M.n)
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordsVal_lt _ _ _ _), Nat.mod_eq_of_lt hR₃] at h
      exact h.symm
    rw [hlow, e₂]
  · have hsub := invClob_sub n4 n7
    refine (((Keeps.regs k₁).mono fun r h => hsub r ?_).trans (k₂.mono fun r h => hsub r ?_)).trans K₃
    · rw [List.mem_singleton] at h; subst h; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl <;> simp
  · intro x hx
    obtain h2 := hx (P.tbl, 9 * (8 * P.M.n)) (by simp [invW])
    dsimp only at h2
    rw [U₃ x hx, O₂ x (by omega_arith), m₁]

/-- The seeded end's product-free part: `acc = -a mod m`, or `a` if `f ≥ 0`. -/
theorem finishSeed_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (h12 : s.gpr .x12 = 0) (hM : ModOkA P.M size m s.mem base) {f : Int}
    (hF : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hf0 : -((2 ^ (64 * P.M.n) : Nat) : Int) < f) (hf1 : f < ((2 ^ (64 * P.M.n) : Nat) : Int))
    (hA : wordsVal s.mem base P.sA P.M.n < m) :
    WP isa (.block P.finishSeed) s fun t =>
      wordsVal t.mem base P.acc P.M.n = (if f < 0 then (m - wordsVal s.mem base P.sA P.M.n) % m
        else wordsVal s.mem base P.sA P.M.n) ∧
      KeepRegs (powClob P.M.n) s t ∧ Unch base (invW P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, -, -, -, -⟩ := slots P
  obtain n4 := hL.n4; have n7 := hL.n10; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hmt := hL.mo_tbl
  have hmo := hM.mo; have hacc := hL.acc; have hat := hL.acc_tbl; have htt := hL.tbl_tmp; have hct := hL.acc_tmp
  have hsub := invClob_sub n4 n7
  rw [InvCfg.finishSeed, WP.block_append_iff]
  refine WP.mono (zerosW_ok hs h12 (o := P.sG) (by omega_using [eG, htbl8]) P.M.n (by omega_using [eG, htbl, n4]))
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain hM₁ : ModOkA P.M size m s₁.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by rw [O₁.wordsVal (by omega_using [hmt, eG, n4]) (by omega_using [hmo, hn])]; exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain a₁ : wordsVal s₁.mem base P.sA P.M.n = wordsVal s.mem base P.sA P.M.n :=
    O₁.wordsVal (by omega_using [eG, eA]) (by omega_using [eA, htbl, n4, hn])
  rw [WP.block_append_iff]
  refine WP.mono (sub_ok hs₁ hM₁ hL.mod (o := P.acc) (a := P.sG) (b := P.sA) hacc (by omega_using [eG, htbl, n4])
    (by omega_using [eA, htbl, n4]) hL.acc8 (by omega_using [eG, htbl8]) (by omega_using [eA, htbl8])
    (by rw [e₁]; omega_using [hA]) (by rw [a₁]; exact hA)) fun s₂ ⟨K₂, e₂⟩ => ?_
  rw [e₁, a₁, Nat.zero_add] at e₂
  obtain hs₂ := K₂.scr hs₁
  obtain U₂ := K₂.unch
  obtain rd₂ : ∀ {d k : Nat}, P.tbl ≤ d → d + 8 * k ≤ P.tbl + 9 * (8 * P.M.n) →
      wordsVal s₂.mem base d k = wordsVal s₁.mem base d k := fun h1 h2 =>
    U₂.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_using [hat, htt, h1, h2])
      (by omega_using [htbl, hn, h2])
  rw [WP.block_append_iff]
  refine WP.mono (movzI_ok s₂ .x12 0) fun s₃ ⟨c₃, k₃⟩ => ?_
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ld_ok hs₃ (d := P.sF + 8 * P.M.n) (by omega_using [eF, htbl, n4]) (by omega_using [eF, htbl8]) .x3)
    fun s₄ ⟨c₄, k₄, _⟩ => ?_
  obtain hs₄ := hs₃.of_keeps k₄ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (maskOf_ok s₄ (d := .x3) (r := .x3) (by rw [k₄.gpr _ (by decide), c₃]; rfl) (by decide))
    fun s₅ ⟨g₅, _, k₅, _⟩ => ?_
  obtain hs₅ := hs₄.of_keeps k₅ (by decide)
  obtain m₅ : s₅.mem = s₂.mem := by rw [k₅.mem, k₄.mem, k₃.mem]
  obtain hsgn : 2 ^ 63 ≤ (s₄.gpr .x3).toNat ↔ f < 0 := by
    rw [c₄, k₃.mem, sgn_iff, rd₂ (by omega_using [eF]) (by omega_using [eF, n4]),
      O₁.wordsVal (by omega_using [eF, eG]) (by omega_using [eF, htbl, n4, hn])]
    rw [eL] at hF
    exact top_sign (wordsVal_lt _ _ _ _) hF hf0 hf1
  refine WP.mono (sel_ok (decide (f < 0)) P.M.n hs₅ (o := P.acc) (a := P.sA) (b := P.acc) ?_ hacc
    (by omega_using [eA, htbl, n4]) hacc hL.acc8 (by omega_using [eA, htbl8]) hL.acc8
    (by omega_using [hat, eA, n4]) (Or.inl (Nat.le_refl _))) fun t ⟨e₆, k₆, O₆⟩ => ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [g₅, sgnW]
    by_cases h : f < 0
    · simp only [hsgn.mpr h, h, ↓reduceIte, decide_true, BitVec.toNat_allOnes]
    · rw [ite_eq_right fun e => h (hsgn.mp e)]
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · rw [e₆, m₅, e₂, rd₂ (by omega_using [eA]) (by omega_using [eA, n4]), a₁]
    simp only [decide_eq_true_eq]
  · have h3 : ∀ q ∈ [Reg.x3], q ∈ powClob P.M.n := fun q h => hsub q (by
      rw [List.mem_singleton] at h; subst h; decide)
    refine ((((k₁.mono (by simp)).trans ⟨fun r hr => K₂.gpr r fun h => hr (List.mem_cons_of_mem _ h), K₂.rd, K₂.wr,
      K₂.sp⟩).trans ((Keeps.regs k₃).mono fun q h => hsub q (by rw [List.mem_singleton] at h; subst h; decide))).trans
      ((Keeps.regs k₄).mono h3)).trans (((Keeps.regs k₅).mono h3).trans (k₆.mono fun q h => hsub q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)))
  · intro x hx
    obtain h1 := hx _ (List.mem_cons_self ..)
    obtain h2 := hx (P.tbl, 9 * (8 * P.M.n)) (by simp [invW])
    obtain h3 := hx (P.M.tmp, 8 * P.M.n) (by simp [invW])
    dsimp only at h1 h2 h3
    rw [O₆ x h1, m₅, K₂.mem x h1 h3, O₁ x (by omega_using [h2, eG, n4])]

/-- The seeded end: `a` into `[0, m)`, then `acc = -a mod m`, or `a` if `f ≥ 0`. -/
theorem finishSS_ok {P : InvCfg} {base : Addr} {size m : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) {I : Divstep.IState} (hI : IInvS P base I s)
    (ha0 : -(m : Int) < I.a) (ha1 : I.a < 2 * m) (hf0 : -((2 ^ (64 * P.M.n) : Nat) : Int) < I.f)
    (hf1 : I.f < ((2 ^ (64 * P.M.n) : Nat) : Int)) {sd : Nat × Nat} (hSd : P.seed = some sd) :
    WP isa (.block P.finishS) s fun t =>
      ∃ A : Nat, (A : Int) = Divstep.norm m I.a ∧
        wordsVal t.mem base P.acc P.M.n = (if I.f < 0 then (m - A) % m else A) ∧
        KeepRegs (powClob P.M.n) s t ∧ Unch base (invW P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, -, -, -, -⟩ := slots P
  obtain n4 := hL.n4; have n7 := hL.n10; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hmt := hL.mo_tbl
  have hmo := hM.mo
  simp only [InvCfg.finishS, hSd]
  rw [← List.singleton_append, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (movzI_ok s .x12 0) fun s₁ ⟨c₁, k₁⟩ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have m₁ : s₁.mem = s.mem := k₁.mem
  obtain e8 : P.sA - 8 + 8 = P.sA := by omega_using [eA]
  obtain M₁ : ModOkA P.M size m s₁.mem base := by rw [m₁]; exact hM
  refine WP.mono (normC_ok hs₁ M₁ hL.mo8 (by rw [c₁]; rfl) (t := P.sA - 8) (by omega_arith) (by omega_arith)
    (by omega_arith) ha0 ha1 (by rw [e8, m₁, ← eL]; exact hI.a)) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  rw [e8] at e₂ O₂
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain M₂ : ModOkA P.M size m s₂.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by rw [O₂.wordsVal (by omega_arith) (by omega_arith), m₁]; exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain hF₂ : (wordsVal s₂.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
      I.f % ((2 ^ (64 * P.L) : Nat) : Int) := by
    rw [O₂.wordsVal (by omega_arith) (by omega_arith), m₁]; exact hI.f
  obtain ⟨r0, r1⟩ := Divstep.norm_range ha0 ha1
  have hpA : m < 2 ^ (64 * P.M.n) := hM.val ▸ wordsVal_lt _ _ _ _
  have hlow : wordsVal s₂.mem base P.sA P.M.n = wordsVal s₂.mem base P.sA (P.M.n + 1) := by
    obtain hR₃ : wordsVal s₂.mem base P.sA (P.M.n + 1) < 2 ^ (64 * P.M.n) := by
      have : (wordsVal s₂.mem base P.sA (P.M.n + 1) : Int) < m := by rw [e₂]; exact r1
      omega_using [this, hpA]
    obtain h := congrArg (· % 2 ^ (64 * P.M.n)) (wordsVal_succ_top s₂.mem base P.sA P.M.n)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordsVal_lt _ _ _ _), Nat.mod_eq_of_lt hR₃] at h
    exact h.symm
  refine WP.mono (finishSeed_ok hL hs₂ (by rw [k₂.gpr _ (by decide), c₁]; rfl) M₂ hF₂ hf0 hf1 (by
    rw [hlow]; have : (wordsVal s₂.mem base P.sA (P.M.n + 1) : Int) < m := by rw [e₂]; exact r1
    exact_mod_cast this)) fun t ⟨e₃, K₃, U₃⟩ => ⟨wordsVal s₂.mem base P.sA P.M.n, by rw [hlow, e₂], e₃, ?_, ?_⟩
  · have hsub := invClob_sub n4 n7
    refine (((Keeps.regs k₁).mono fun r h => hsub r ?_).trans (k₂.mono fun r h => hsub r ?_)).trans K₃
    · rw [List.mem_singleton] at h; subst h; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl <;> simp
  · intro x hx
    obtain h2 := hx (P.tbl, 9 * (8 * P.M.n)) (by simp [invW])
    dsimp only at h2
    rw [U₃ x hx, O₂ x (by omega_arith), m₁]

/-- `[acc] = [base]^(m - 2)` in Montgomery form, for a prime `m > 2`. -/
theorem invPow_ok {P : InvCfg} {base : Addr} {size m : Nat} [NeZero m] (hpr : IsPrime m) (hT : InvToM m)
    (hL : InvLay P size)
    (hm2 : 2 < m) (hR : UnitMod m (2 ^ (64 * P.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) (hX : wordsVal s.mem base P.base P.M.n < m) (hC : InvOk P m)
    (hSd : P.seed = none) :
    WP isa (InvCfg.inv P) s fun s' => KeepRegs (powClob P.M.n) s s' ∧ Unch base (invW P) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc P.M.n < m ∧
      toM m (2 ^ (64 * P.M.n)) (wordsVal s'.mem base P.acc P.M.n) =
        toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base P.base P.M.n) ^ (m - 2) := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have n7 := hL.n10; have htbl := hL.tbl; have hmt := hL.mo_tbl; have hmo := hM.mo
  obtain hbt := hL.base_tbl; have hbase := hL.base
  obtain hm2' : m % 2 = 1 := (hpr.eq_one_or_self_of_dvd 2 |>.mt (by omega_using [hm2]) |> fun h => by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega_using [hk]⟩) (by omega_using [h])
    · omega_using [hk])
  obtain hCm : P.C < m := by rw [hC.C]; exact Nat.mod_lt _ (by omega_using [hm2'])
  obtain hCnm : P.Cn < m := by rw [hC.Cn]; have := hC.Cpos; omega_using [hCm, this]
  -- The mo slot and the input, through writes to the table.
  obtain modU : ∀ {mem' : Mem}, Unch base (batchW P) s.mem mem' → ModOkA P.M size m mem' base := fun U =>
    ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep, by
      rw [U.wordsVal (fun w hw => by
        simp only [batchW, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw; dsimp only; omega_using [hmt, n4]) (by omega_using [hmo, hn])]
      exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain modUS : ∀ {mem' : Mem}, Unch base (batchWS P) s.mem mem' → ModOkA P.M size m mem' base := fun U =>
    ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep, by
      rw [U.wordsVal (fun w hw => by
        simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw; dsimp only; omega_using [hmt, n4]) (by omega_using [hmo, hn])]
      exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain hmi : ((m : Int) * (P.M.minv.toNat : Int) + 1) % 2 ^ 64 = 0 := by exact_mod_cast hM.inv
  rw [InvCfg.inv]
  refine WP.seq (WP.mono (initS_ok hL hs hM hC.B16 (fun _ _ e => by rw [hSd] at e; nomatch e)) fun s₁ ⟨I₁, x₁, K₁, U₁⟩ => ?_)
  obtain hs₁ := hs.of_keepRegs K₁ (by decide)
  refine WP.seq (WP.mono (loopS_ok hL hs₁ (modUS U₁) hX hm2' (by omega_using [hm2]) hC.B1 hC.B16 (c := 1)
      (by omega_using [hm2]) (by omega_using [hm2]) (by rw [InvCfg.md, hSd]; exact .none)
      (fun _ e => by rw [InvCfg.md, hSd] at e; nomatch e)
      (by simpa only [seedVal, hSd, Nat.cast_one, Divstep.invRunC] using I₁) x₁)
    fun s₂ ⟨I₂, K₂, U₂⟩ => ?_)
  rw [Divstep.invRunC_one] at I₂
  obtain hs₂ := hs₁.of_keepRegs K₂ (by decide)
  obtain U₁₂ : Unch base (batchWS P) s.mem s₂.mem := (U₁.trans U₂).mono fun w hw => by
    simp only [batchWS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hw ⊢; exact hw
  obtain ⟨-, rf, -, -, -⟩ := Divstep.invRunS_rel (N := 59) (x := wordsVal s.mem base P.base P.M.n) (p := m)
    (m := P.M.minv.toNat) (by exact_mod_cast hm2') (by omega_using [hm2]) hmi P.B
  obtain ⟨a0, a1, -, -⟩ := Divstep.invRunS_range (N := 59) (by decide) (p := m) (m := P.M.minv.toNat)
    (x := wordsVal s.mem base P.base P.M.n) (by exact_mod_cast (show 1 < m by omega_using [hm2])) hmi P.B
  obtain hna := Divstep.norm_invRunS (N := 59) (by decide) (p := m) (m := P.M.minv.toNat)
    (x := wordsVal s.mem base P.base P.M.n) (by exact_mod_cast hm2') (by exact_mod_cast (show 1 < m by omega_using [hm2]))
    hmi P.B
  refine WP.mono (finishS_ok hL hs₂ (modUS U₁₂) I₂ a0 a1 hCm hCnm hSd) fun t h => ?_
  obtain ⟨A, Cs, hA, hf1, hfm1, lt, ev, K₃, U₃⟩ := h
  rw [rf] at hf1 hfm1
  rw [hna] at hA
  refine ⟨?_, ?_, lt, ?_⟩
  · have hsub := invClob_sub n4 n7
    exact (((K₁.mono fun r h => hsub r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h <;> simp [h])).trans (K₂.mono hsub)).trans K₃)
  · intro x hx
    rw [U₃ x hx, U₁₂ x fun w hw => by
      simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      have := hx (P.tbl, 9 * (8 * P.M.n)) (by simp [invW])
      dsimp only at this ⊢; omega_using [this, n4]]
  -- The arithmetic.
  set X := wordsVal s.mem base P.base P.M.n with hXd
  set I := Divstep.invRun 59 m P.M.minv.toNat X P.B with hId
  have ha : (A : Int) = I.a := hA
  -- The divsteps end.
  obtain done : ∀ x : Int, 0 ≤ x → x < m → (Divstep.divsteps (59 * P.B) (1, m, x)).2.2 = 0 ∧
      (Divstep.divsteps (59 * P.B) (1, m, x)).2.1.natAbs = Int.gcd m x := fun x h0 h1 => by
    obtain hodd : (m : Int) % 2 = 1 := by exact_mod_cast hm2'
    obtain hmP := hM.val ▸ wordsVal_lt s.mem base P.M.mo P.M.n
    obtain hfn : (m : Int) < 2 ^ (64 * P.M.n) := by exact_mod_cast hmP
    exact Divstep.divsteps_modulus hodd h0 h1.le hfn hC.bound
  -- `x ≠ 0`: `f = ±1` and `x f a 2^(5 B) ≡ 1`.
  obtain spec : X ≠ 0 → (I.f = 1 ∨ I.f = -1) ∧ (X : Int) * (I.f * I.a) * 2 ^ ((64 - 59) * P.B) ≡ 1 [ZMOD m] :=
    fun hX0 => Divstep.invRun_spec (N := 59) (B := P.B) (by decide) (by exact_mod_cast hm2') (by exact_mod_cast hpr.one_lt) hmi
      (done X (by omega_using []) (by exact_mod_cast hX)) (by
        rw [Int.gcd_natCast_natCast]
        rcases hpr.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left m X) with h | h
        · exact h
        · have hd := Nat.gcd_dvd_right m X
          rw [h] at hd
          have := Nat.le_of_dvd (by omega_using [hX0]) hd
          omega_using [hX, this])
  refine hT (K := 2 ^ (5 * P.B)) (f := I.f) (a := A) (Cs := Cs) hm2 hR hX
    ?_ ?_ ?_ ev
  · intro hX0
    obtain h := (Divstep.invRun_zero (N := 59) (p := m) (m := P.M.minv.toNat) (by omega_using [hX]) P.B).2
    obtain hIa : I.a = 0 := by rw [hId, hX0, Nat.cast_zero]; exact h
    have : (A : Int) = 0 := by rw [ha, hIa]
    exact_mod_cast this
  · intro hX0
    obtain h := (spec hX0).2
    rw [ha, show (64 - 59) * P.B = 5 * P.B by omega_using []] at *
    push_cast
    exact h
  · intro hX0
    rcases (spec hX0).1 with h | h
    · rw [hf1 h, hC.C, h]; push_cast; rw [Int.emod_emod_of_dvd _ (dvd_refl _)]; ring_nf
    · rw [hfm1 h, hC.Cn, h, Nat.cast_sub hCm.le]
      obtain hc : (P.C : Int) ≡ ((2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 : Nat) : Int) [ZMOD m] := by
        rw [hC.C]; push_cast; exact Int.emod_emod_of_dvd _ (dvd_refl _)
      obtain hm0 : (m : Int) ≡ 0 [ZMOD m] := Int.emod_self.trans (Int.zero_emod _).symm
      have := hm0.sub hc
      push_cast at this ⊢
      rw [show (-1 : Int) * (2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3) =
        0 - 2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 by ring]
      exact this

/-- A shared inversion's `[acc] = [base]^(m - 2)` in Montgomery form, for a prime `m > 2`: `b`
starts at the seed `c ≡ 2^(5 B) R²`, so that `a` ends as `c` times the
inversion's from `b = 1` (`Divstep.invRunC_rel`), which is the result up to
the sign of `f`. -/
theorem invPowS_ok {P : InvCfg} {base : Addr} {size m : Nat} [NeZero m] (hpr : IsPrime m) (hT : InvToM m)
    (hL : InvLay P size) (hm2 : 2 < m) (hR : UnitMod m (2 ^ (64 * P.M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size m s.mem base) (hX : wordsVal s.mem base P.base P.M.n < m) (hC : InvOk P m)
    {sd md : Nat} (hS : P.seed = some (sd, md)) (hSd : SeedOk P size m s.mem base) :
    WP isa (InvCfg.inv P) s fun s' => KeepRegs (powClob P.M.n) s s' ∧ Unch base (invW P) s.mem s'.mem ∧
      wordsVal s'.mem base P.acc P.M.n < m ∧
      toM m (2 ^ (64 * P.M.n)) (wordsVal s'.mem base P.acc P.M.n) =
        toM m (2 ^ (64 * P.M.n)) (wordsVal s.mem base P.base P.M.n) ^ (m - 2) := by
  have hn := hs.nowrap
  obtain ⟨hsd, hsd8, hmd, hmd8, hst, hmt', hseed, hminv⟩ := hSd sd md hS
  have eSV : seedVal P s.mem base = wordsVal s.mem base sd P.M.n := by simp only [seedVal, hS]
  have eMd : P.md = some md := by rw [InvCfg.md, hS]; rfl
  obtain n4 := hL.n4; have n7 := hL.n10; have htbl := hL.tbl; have hmt := hL.mo_tbl; have hmo := hM.mo
  obtain hm2' : m % 2 = 1 := (hpr.eq_one_or_self_of_dvd 2 |>.mt (by omega_using [hm2]) |> fun h => by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd (hpr.eq_one_or_self_of_dvd 2 ⟨k, by omega_using [hk]⟩) (by omega_using [h])
    · omega_using [hk])
  obtain modUS : ∀ {mem' : Mem}, Unch base (batchWS P) s.mem mem' → ModOkA P.M size m mem' base := fun U =>
    ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep, by
      rw [U.wordsVal (fun w hw => by
        simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw; dsimp only; omega_using [hmt, n4]) (by omega_using [hmo, hn])]
      exact hM.val, hM.inv, hM.red, hM.call⟩
  obtain hcm : wordsVal s.mem base sd P.M.n < m := by rw [hseed]; exact Nat.mod_lt _ (by omega_using [hm2])
  rw [InvCfg.inv]
  refine WP.seq (WP.mono (initS_ok hL hs hM hC.B16 hSd) fun s₁ ⟨I₁, x₁, K₁, U₁⟩ => ?_)
  obtain hs₁ := hs.of_keepRegs K₁ (by decide)
  rw [eSV] at I₁
  refine WP.seq (WP.mono (loopS_ok hL hs₁ (modUS U₁) hX hm2' (by omega_using [hm2]) hC.B1 hC.B16
      (c := (wordsVal s.mem base sd P.M.n : Int)) (by omega_using [hm2]) (by omega_using [hcm])
      (fun d e => by
        rw [eMd] at e; cases e
        refine ⟨hmd, hmd8, ?_⟩
        rw [U₁.word (fun w hw => by
          simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
          subst hw; dsimp only; omega_using [hmt', n4]) (by omega_using [hmd, hn]), hminv])
      (fun d e => by rw [eMd] at e; cases e; exact hmt') I₁ x₁)
    fun s₂ ⟨I₂, K₂, U₂⟩ => ?_)
  obtain hs₂ := hs₁.of_keepRegs K₂ (by decide)
  obtain U₁₂ : Unch base (batchWS P) s.mem s₂.mem := (U₁.trans U₂).mono fun w hw => by
    simp only [batchWS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hw ⊢; exact hw
  obtain hmi : ((m : Int) * (P.M.minv.toNat : Int) + 1) % 2 ^ 64 = 0 := by exact_mod_cast hM.inv
  set X := wordsVal s.mem base P.base P.M.n with hXd
  set c := wordsVal s.mem base sd P.M.n with hcd
  obtain ⟨-, rf, -, ra, -⟩ := Divstep.invRunC_rel (N := 59) (x := (X : Int)) (c := (c : Int))
    (by exact_mod_cast hm2') (by omega_using [hm2]) hmi P.B
  obtain ⟨ra0, ra1, -, -⟩ := Divstep.invRunC_range (N := 59) (x := (X : Int)) (c := (c : Int)) (by decide)
    (by exact_mod_cast hpr.one_lt) hmi (by omega_using [hm2]) (by omega_using [hcm]) P.B
  obtain ⟨-, -, bf, -, ba0, -, -, -⟩ := Divstep.invRun_bounds (N := 59) (by decide) (p := m)
    (m := P.M.minv.toNat) (x := X) (by exact_mod_cast hm2') (by exact_mod_cast hpr.one_lt) hmi
    (by omega_using []) (by exact_mod_cast hX) P.B
  obtain hmP : m < 2 ^ (64 * P.M.n) := hM.val ▸ wordsVal_lt _ _ _ _
  obtain hmPi : (m : Int) < ((2 ^ (64 * P.M.n) : Nat) : Int) := by exact_mod_cast hmP
  obtain ⟨f0, f1⟩ := abs_le.mp bf
  refine WP.mono (finishSS_ok hL hs₂ (modUS U₁₂) I₂ ra0 ra1 (by rw [rf]; omega_using [f0, hmPi])
      (by rw [rf]; omega_using [f1, hmPi]) hS)
    fun t ⟨A, hA, hacc, K₃, U₃⟩ => ⟨?_, ?_, ?_⟩
  · have hsub := invClob_sub n4 n7
    exact (((K₁.mono fun r h => hsub r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h <;> simp [h])).trans (K₂.mono hsub)).trans K₃)
  · intro x hx
    rw [U₃ x hx, U₁₂ x fun w hw => by
      simp only [batchWS, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      have := hx (P.tbl, 9 * (8 * P.M.n)) (by simp [invW])
      dsimp only at this ⊢; omega_using [this, n4]]
  -- The arithmetic.
  rw [rf] at hacc
  set I := Divstep.invRun 59 m P.M.minv.toNat X P.B with hId
  obtain ⟨A0, hA0⟩ : ∃ A0 : Nat, (A0 : Int) = I.a := ⟨I.a.toNat, Int.toNat_of_nonneg ba0⟩
  obtain hAc : (A : Int) ≡ c * A0 [ZMOD m] := by rw [hA, hA0]; exact Divstep.norm_cong.trans ra
  obtain hAm : A < m := by
    obtain ⟨-, h⟩ := Divstep.norm_range ra0 ra1
    rw [← hA] at h; exact_mod_cast h
  obtain hc : (c : Int) ≡ 2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 2 [ZMOD m] := by
    rw [hseed, InvCfg.seedOf]; push_cast; exact Int.emod_emod_of_dvd _ (dvd_refl _)
  obtain hm0 : (m : Int) ≡ 0 [ZMOD m] := Int.emod_self.trans (Int.zero_emod _).symm
  -- The divsteps end.
  obtain done : ∀ x : Int, 0 ≤ x → x < m → (Divstep.divsteps (59 * P.B) (1, m, x)).2.2 = 0 ∧
      (Divstep.divsteps (59 * P.B) (1, m, x)).2.1.natAbs = Int.gcd m x := fun x h0 h1 => by
    obtain hodd : (m : Int) % 2 = 1 := by exact_mod_cast hm2'
    obtain hfn : (m : Int) < 2 ^ (64 * P.M.n) := by exact_mod_cast hmP
    exact Divstep.divsteps_modulus hodd h0 h1.le hfn hC.bound
  obtain spec : X ≠ 0 → (I.f = 1 ∨ I.f = -1) ∧ (X : Int) * (I.f * A0) * 2 ^ (5 * P.B) ≡ 1 [ZMOD m] :=
    fun hX0 => by
      obtain h := Divstep.invRun_spec (N := 59) (B := P.B) (by decide) (by exact_mod_cast hm2')
        (by exact_mod_cast hpr.one_lt) hmi (done X (by omega_using []) (by exact_mod_cast hX)) (by
          rw [Int.gcd_natCast_natCast]
          exact hpr.coprime_of_lt (by omega_using [hX0]) hX)
      rw [show (64 - 59) * P.B = 5 * P.B by omega_using [], ← hA0] at h
      exact h
  -- The constant the result is multiplied by.
  set Cs : Nat := ((I.f * (2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3)) % m).toNat with hCsd
  obtain hCs : (Cs : Int) ≡ I.f * (2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3) [ZMOD m] := by
    rw [hCsd, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega_using [hm2]))]; exact Int.mod_modEq _ _
  -- `acc` and its congruence.
  obtain key : wordsVal t.mem base P.acc P.M.n < m ∧
      wordsVal t.mem base P.acc P.M.n * 2 ^ (64 * P.M.n) % m = A0 * Cs % m := by
    by_cases hX0 : X = 0
    · obtain hIa : I.a = 0 := by
        rw [hId, hX0, Nat.cast_zero]; exact (Divstep.invRun_zero (by omega_using [hm2]) P.B).2
      obtain hIf : I.f = m := by
        rw [hId, hX0, Nat.cast_zero]; exact Divstep.invRun_f_zero (by exact_mod_cast hm2') P.B
      obtain e0 : A0 = 0 := by omega_using [hA0, hIa]
      rw [e0, Nat.cast_zero, Int.mul_zero] at hAc
      obtain eA : A = 0 := by
        have hz : (A : Int) % m = 0 % m := hAc
        obtain hAm' : (A : Int) < m := by exact_mod_cast hAm
        rw [Int.zero_emod, Int.emod_eq_of_lt (Int.natCast_nonneg _) hAm'] at hz
        exact_mod_cast hz
      rw [hacc, hIf, eA, e0]
      simp only [show ¬ ((m : Int) < 0) by omega_using [], ↓reduceIte, Nat.zero_mul, Nat.zero_mod]
      exact ⟨by omega_using [hm2], by simp⟩
    · obtain ⟨hf, hsp⟩ := spec hX0
      obtain base₁ : (A : Int) * 2 ^ (64 * P.M.n) ≡
          2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 * A0 [ZMOD m] :=
        calc (A : Int) * 2 ^ (64 * P.M.n) ≡ c * A0 * 2 ^ (64 * P.M.n) [ZMOD m] := hAc.mul_right _
          _ ≡ 2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 2 * A0 * 2 ^ (64 * P.M.n) [ZMOD m] :=
            (hc.mul_right _).mul_right _
          _ = 2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 * A0 := by ring
      rcases hf with hf | hf
      · rw [hacc, hf]
        simp only [show ¬ ((1 : Int) < 0) by decide, ↓reduceIte]
        refine ⟨hAm, ?_⟩
        obtain h : ((A * 2 ^ (64 * P.M.n) : Nat) : Int) ≡ ((A0 * Cs : Nat) : Int) [ZMOD m] := by
          push_cast
          refine base₁.trans ?_
          rw [hf] at hCs
          refine (Int.ModEq.trans ?_ (hCs.symm.mul_left _))
          rw [show (2 : Int) ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 * A0 =
            A0 * (1 * (2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3)) by ring]
        exact Int.natCast_modEq_iff.mp h
      · rw [hacc, hf]
        simp only [show ((-1 : Int) < 0) by decide, ↓reduceIte]
        refine ⟨Nat.mod_lt _ (by omega_using [hm2]), ?_⟩
        obtain h : (((m - A) % m * 2 ^ (64 * P.M.n) : Nat) : Int) ≡ ((A0 * Cs : Nat) : Int) [ZMOD m] := by
          rw [Nat.cast_mul, Int.natCast_emod, Nat.cast_sub hAm.le]
          refine ((Int.mod_modEq _ _).mul_right _).trans ?_
          push_cast
          refine ((hm0.sub_right _).mul_right _).trans ?_
          rw [show ((0 : Int) - A) * 2 ^ (64 * P.M.n) = -((A : Int) * 2 ^ (64 * P.M.n)) by ring]
          refine base₁.neg.trans ?_
          rw [hf] at hCs
          refine (Int.ModEq.trans ?_ (hCs.symm.mul_left _))
          rw [show -((2 : Int) ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3 * A0) =
            A0 * (-1 * (2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 3)) by ring]
        exact Int.natCast_modEq_iff.mp h
  refine ⟨key.1, hT (K := 2 ^ (5 * P.B)) (f := I.f) (a := A0) (Cs := Cs) hm2 hR hX ?_ ?_ ?_ key.2⟩
  · intro hX0
    obtain h := (Divstep.invRun_zero (N := 59) (p := m) (m := P.M.minv.toNat) (by omega_using [hX]) P.B).2
    obtain hIa : I.a = 0 := by rw [hId, hX0, Nat.cast_zero]; exact h
    omega_using [hA0, hIa]
  · intro hX0
    obtain h := (spec hX0).2
    push_cast
    exact h
  · intro _
    push_cast
    exact hCs

/-- A prime modulus's inversion is sound, given `InvToM` for it. -/
theorem invSound_of_toM {m : Nat} [NeZero m] (hp : IsPrime m) (hT : InvToM m) : InvSound m :=
  fun {P _ _} hL hm2 hR _ hs hM hX hC hSd => by
    cases hS : P.seed with
    | none => exact invPow_ok hp hT hL hm2 hR hs hM hX hC hS
    | some sm => exact invPowS_ok hp hT hL hm2 hR hs hM hX hC (sd := sm.1) (md := sm.2) hS hSd

end VG.Proof.Weierstrass.AArch64
