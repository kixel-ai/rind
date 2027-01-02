module
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause
-- Copyright (c) Individual contributors.
public import Rind.X86_64.AesNiLayout
public import Rind.X86_64.HashBlocks
public import RindIsa.X86_64.AesNi
import Rind.CallDescProof
import Rind.VgAes
import VerifiedGarbage.Proof.Aes.X86_64.AesNi.ExpandKey
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.LaneSse
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.Framework.X86_64.Reduce
@[expose] public section

/-!
# The AES-NI key schedules, proven

`expand_run`: a key schedule writes FIPS 197's round keys, and nothing else.

AES-128's and AES-256's are verified-garbage's instructions, so its proof is
theirs. AES-192's compute the same words, but store each round key whole, as
`six.expand192_ok`, adapted from verified-garbage's proof, shows. That proof
writes to room for AES-256's round keys, so `plain_run` carries the run over to
room for the key's own.
-/

open VG VG.X86_64 rind.vale rind.x86_64.asm rind.x86_64.hashBlocks

namespace rind.x86_64.aesNi

/-! ## AES-192's order of stores -/

namespace six
open VG.Proof.Aes.X86_64.AesNi VG.Proof.Aes.X86_64.AesNi.Key
open VG.Impl.Aes.X86_64.AesNi (at_ kgen rc rcReg rcons rotMaskSet)

private theorem dword_unpack (a b : BitVec 128) :
    XBinOp.eval .punpcklqdq a b = ofDwords (dword a 0) (dword a 1) (dword b 0) (dword b 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (qword b 0 ++ qword a 0).getLsbD i = _
  simp only [qword, getLsbD_ofDwords, getLsbD_dword, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 32
  · simp only [h1, show i < 64 by omega, ite_true, decide_true, Bool.true_and]
  by_cases h2 : i < 64
  · simp only [h1, h2, show i - 32 < 32 by omega, ite_true, ite_false, decide_true, Bool.true_and]
    exact congrArg _ (by omega)
  by_cases h3 : i < 96
  · simp only [h1, h2, show ¬ i - 32 < 32 by omega, show i - 32 - 32 < 32 by omega, show i - 64 < 64 by omega, ite_true,
      ite_false, decide_true, Bool.true_and]
    exact congrArg _ (by omega)
  · simp only [h1, h2, show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega, show i - 64 < 64 by omega,
      show i - 32 - 32 - 32 < 32 by omega, ite_false, decide_true, Bool.true_and]
    exact congrArg _ (by omega)

private theorem dword_align (a b : BitVec 128) :
    alignRight a b 8 = ofDwords (dword b 2) (dword b 3) (dword a 0) (dword a 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e : (8 : BitVec 8).toNat * 8 = 64 := rfl
  simp only [alignRight, e, getLsbD_ofDwords, getLsbD_dword, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight, decide_eq_true hi, Bool.true_and, Nat.zero_add]
  by_cases h1 : i < 32
  · simp only [h1, show 64 + i < 128 by omega, ite_true, decide_true, Bool.true_and]
  by_cases h2 : i < 64
  · simp only [h1, show i - 32 < 32 by omega, show 64 + i < 128 by omega, ite_true, ite_false, decide_true, Bool.true_and]
    exact congrArg _ (by omega)
  by_cases h3 : i < 96
  · simp only [h1, show ¬ i - 32 < 32 by omega, show i - 32 - 32 < 32 by omega, show ¬ 64 + i < 128 by omega, ite_true,
      ite_false, decide_true, Bool.true_and]
    exact congrArg _ (by omega)
  · simp only [h1, show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega, show ¬ 64 + i < 128 by omega,
      show i - 32 - 32 - 32 < 32 by omega, ite_false, decide_true, Bool.true_and]
    exact congrArg _ (by omega)

/-- The next four words, in XMM1. -/
private def four (k : Nat) : List VG.X86_64.Instr :=
  kgen .xmm2 0x55 true (rcReg k) ++
    [.xop (.bin .movdqa .xmm4 .xmm1), .xop (.shift .pslldq .xmm4 4), .xop (.bin .pxor .xmm1 .xmm4),
     .xop (.bin .movdqa .xmm4 .xmm1), .xop (.shift .pslldq .xmm4 8), .xop (.bin .pxor .xmm1 .xmm4),
     .xop (.bin .pxor .xmm1 .xmm3)]

/-- The two after them, in XMM2. -/
private def two : List VG.X86_64.Instr :=
  [.xop (.pshufd .xmm3 .xmm1 0xff), .xop (.bin .movdqa .xmm4 .xmm2), .xop (.shift .pslldq .xmm4 4),
   .xop (.bin .pxor .xmm2 .xmm4), .xop (.bin .pxor .xmm2 .xmm3)]

/-- The round key of XMM2's words, then XMM1's first two. -/
private def before (off : Nat) : List VG.X86_64.Instr :=
  [.xop (.bin .movdqa .xmm13 .xmm2), .xop (.bin .punpcklqdq .xmm13 .xmm1), .movdquStore (at_ .rdx off) .xmm13]

/-- The round key of XMM1's last two words, then XMM2's. -/
private def after (off : Nat) : List VG.X86_64.Instr :=
  [.xop (.bin .movdqa .xmm13 .xmm2), .xop (.palignr .xmm13 .xmm1 8), .movdquStore (at_ .rdx off) .xmm13]

private def straddled (k : Nat) : List VG.X86_64.Instr :=
  four k ++ before (24 * k + 16) ++ two ++ after (24 * k + 32)

private def whole (k : Nat) : List VG.X86_64.Instr :=
  four k ++ [.movdquStore (at_ .rdx (24 * k + 24)) .xmm1]

private def enter : List VG.X86_64.Instr :=
  [.movdquLoad .xmm1 (at_ .rdi 0), .mov .rax (.mem (at_ .rdi 16)), .xop (.movq .xmm2 .rax),
   .movdquStore (at_ .rdx 0) .xmm1]

private def expand192 : List VG.X86_64.Instr :=
  rotMaskSet 1 ++ (enter ++
    ((List.range 3).flatMap (fun j => straddled (2 * j) ++ (whole (2 * j + 1) ++ two)) ++ (straddled 6 ++ whole 7)))

/-- Words 0 to `K - 1` are stored, and XMM1 holds words `a` to `a + 3` and XMM2 `b` and `b + 1`. -/
private structure Held (s₀ : State) (a b K : Nat) (st : State) : Prop where
  ks : KS s₀ 6 K st
  one : ∀ j < 4, dword (st.xmm .xmm1) j = W s₀.mem (kp s₀) 6 (a + j)
  two : ∀ j < 2, dword (st.xmm .xmm2) j = W s₀.mem (kp s₀) 6 (b + j)
  rc : RC 8 st

private theorem Held.of_eq {s₀ st : State} {a b K a' b' K' : Nat} (h : Held s₀ a b K st) (ha : a = a') (hb : b = b')
    (hK : K = K') : Held s₀ a' b' K' st := by subst ha hb hK; exact h

private theorem rcReg_low {j : Nat} (h : j < 8) : rcReg j ≠ .xmm13 := by
  match j, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide

private theorem four_ok {s₀ st : State} {k K : Nat} (hk : k < 8) (h : Held s₀ (6 * k) (6 * k + 4) K st) :
    WP isa (.block (four k)) st (Held s₀ (6 * k + 6) (6 * k + 4) K) := by
  have run : WP isa (.block (four k)) st fun u =>
      u.xmm .xmm1 = kv (st.xmm .xmm1) (genT (st.xmm .xmm2) 0x55 true (st.xmm (rcReg k)) (st.xmm .xmm0)) ∧
      u.mem = st.mem ∧ u.gpr = st.gpr ∧ u.rd = st.rd ∧ u.wr = st.wr ∧
      ∀ x, x ≠ .xmm1 → x ≠ .xmm3 → x ≠ .xmm4 → u.xmm x = st.xmm x := by
    apply WP.of_runBlock
    rw [← kv2]
    simp only [reduceCtorEq, ↓reduceIte, four, kgen, List.cons_append, List.nil_append, runBlock_cons, runStep_some,
      runBlock_nil, reduceExec, XOp.exec, isa, State.setXmm, (rcReg_ne k).2.2.1, Option.some.injEq, exists_eq_left',
      eval_movdqa, pslldq4, pslldq8, eval_pxor', genT]
    exact ⟨by first | trivial | rfl, trivial, trivial, trivial, trivial,
      fun x h1 h2 h3 => by simp only [h1, h2, h3, ite_false]⟩
  refine WP.mono run fun u ⟨hx, hm, hg, hrd, hwr, hxo⟩ => ?_
  have last := h.two 1 (by decide)
  have hT := hT55 (s₀ := s₀) (st := st) (b := 6 * k + 6) rfl last (h.rc k hk)
  rw [← h.ks.mask1] at hT
  have v0 : W s₀.mem (kp s₀) 6 (6 * k + 6 + 0) =
      W s₀.mem (kp s₀) 6 (6 * k + 0) ^^^ temp32 6 (6 * k + 6) (W s₀.mem (kp s₀) 6 (6 * k + 6 - 1)) := by
    simp only [Nat.add_zero]
    rw [W_ge (by decide) (by omega), Nat.add_sub_cancel]
  have vj : ∀ j, 0 < j → j < 4 → W s₀.mem (kp s₀) 6 (6 * k + 6 + j) =
      W s₀.mem (kp s₀) 6 (6 * k + j) ^^^ W s₀.mem (kp s₀) 6 (6 * k + 6 + (j - 1)) := fun j h1 h2 => by
    rw [W_plain (by decide) (by omega) (temp_plain (by omega) (by omega)),
      show 6 * k + 6 + j - 6 = 6 * k + j by omega, show 6 * k + 6 + j - 1 = 6 * k + 6 + (j - 1) by omega]
  have v1 := vj 1 (by decide) (by decide)
  have v2 := vj 2 (by decide) (by decide)
  have v3 := vj 3 (by decide) (by decide)
  simp only [Nat.reduceSub] at v1 v2 v3
  obtain ⟨e0, e1, e2, e3⟩ :=
    dword_kv (st.xmm .xmm1) (genT (st.xmm .xmm2) 0x55 true (st.xmm (rcReg k)) (st.xmm .xmm0))
  refine ⟨⟨fun r hr => by rw [hg]; exact h.ks.gpr r hr, hrd.trans h.ks.rd, hwr.trans h.ks.wr, by rw [hm]; exact h.ks.frame,
    by rw [hm]; exact h.ks.good, by rw [hxo _ (by decide) (by decide) (by decide)]; exact h.ks.mask⟩, fun j hj => ?_,
    fun j hj => by rw [hxo _ (by decide) (by decide) (by decide)]; exact h.two j hj, h.rc.keep (.inl rfl) hxo⟩
  rw [hx]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [e0, h.one 0 (by decide), hT 0 (by decide), v0]
  · rw [e1, h.one 1 (by decide), h.one 0 (by decide), hT 1 (by decide), v1, v0]
  · rw [e2, h.one 2 (by decide), h.one 1 (by decide), h.one 0 (by decide), hT 2 (by decide), v2, v1, v0]
  · rw [e3, h.one 3 (by decide), h.one 2 (by decide), h.one 1 (by decide), h.one 0 (by decide), hT 3 (by decide),
      v3, v2, v1, v0]

private theorem two_ok {s₀ st : State} {k K : Nat} (h : Held s₀ (6 * k + 6) (6 * k + 4) K st) :
    WP isa (.block two) st (Held s₀ (6 * k + 6) (6 * k + 10) K) := by
  have run : WP isa (.block two) st fun u =>
      u.xmm .xmm2 = kb (st.xmm .xmm2) (shufDwords (st.xmm .xmm1) 0xff) ∧
      u.mem = st.mem ∧ u.gpr = st.gpr ∧ u.rd = st.rd ∧ u.wr = st.wr ∧
      ∀ x, x ≠ .xmm2 → x ≠ .xmm3 → x ≠ .xmm4 → u.xmm x = st.xmm x := by
    apply WP.of_runBlock
    simp only [reduceCtorEq, ↓reduceIte, two, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, isa,
      State.setXmm, Option.some.injEq, exists_eq_left', eval_movdqa, pslldq4, eval_pxor']
    exact ⟨rfl, trivial, trivial, trivial, trivial, fun x h1 h2 h3 => by simp only [h1, h2, h3, ite_false]⟩
  refine WP.mono run fun u ⟨hx, hm, hg, hrd, hwr, hxo⟩ => ?_
  have v0 : W s₀.mem (kp s₀) 6 (6 * k + 10 + 0) = W s₀.mem (kp s₀) 6 (6 * k + 4 + 0) ^^^ W s₀.mem (kp s₀) 6 (6 * k + 6 + 3) := by
    rw [W_plain (by decide) (by omega) (temp_plain (by omega) (by omega)),
      show 6 * k + 10 + 0 - 6 = 6 * k + 4 + 0 by omega, show 6 * k + 10 + 0 - 1 = 6 * k + 6 + 3 by omega]
  have v1 : W s₀.mem (kp s₀) 6 (6 * k + 10 + 1) =
      W s₀.mem (kp s₀) 6 (6 * k + 4 + 1) ^^^ W s₀.mem (kp s₀) 6 (6 * k + 10 + 0) := by
    rw [W_plain (by decide) (by omega) (temp_plain (by omega) (by omega)),
      show 6 * k + 10 + 1 - 6 = 6 * k + 4 + 1 by omega, show 6 * k + 10 + 1 - 1 = 6 * k + 10 + 0 by omega]
  obtain ⟨e0, e1⟩ := dword_kb (st.xmm .xmm2) (shufDwords (st.xmm .xmm1) 0xff)
  have t : ∀ j < 4, dword (shufDwords (st.xmm .xmm1) 0xff) j = W s₀.mem (kp s₀) 6 (6 * k + 6 + 3) :=
    fun j hj => by rw [shuf_ff, dword_bcast _ hj, h.one 3 (by decide)]
  refine ⟨⟨fun r hr => by rw [hg]; exact h.ks.gpr r hr, hrd.trans h.ks.rd, hwr.trans h.ks.wr, by rw [hm]; exact h.ks.frame,
    by rw [hm]; exact h.ks.good, by rw [hxo _ (by decide) (by decide) (by decide)]; exact h.ks.mask⟩,
    fun j hj => by rw [hxo _ (by decide) (by decide) (by decide)]; exact h.one j hj, fun j hj => ?_,
    h.rc.keep (.inr rfl) hxo⟩
  rw [hx]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rw [e0, h.two 0 (by decide), t 0 (by decide), v0]
  · rw [e1, h.two 1 (by decide), h.two 0 (by decide), t 1 (by decide), v1, v0]

/-- Storing words `K` to `K + 3`, whichever register holds them. -/
private theorem put_ok {s₀ st : State} {is : List VG.X86_64.Instr} {a b K off : Nat} {v : BitVec 128}
    (hoff : off = 4 * K) (h : Held s₀ a b K st)
    (hv : ∀ j < 4, dword v j = W s₀.mem (kp s₀) 6 (K + j)) (hK : 4 * K + 16 ≤ 240)
    (run : WP isa (.block is) st fun u => u.mem = st.mem.writeW (st.gpr .rdx + BitVec.ofInt 64 (off : Int)) v ∧
      u.gpr = st.gpr ∧ u.rd = st.rd ∧ u.wr = st.wr ∧ ∀ x, x ≠ .xmm13 → u.xmm x = st.xmm x) :
    WP isa (.block is) st (Held s₀ a b (K + 4)) := by
  refine WP.mono run fun u ⟨hm, hg, hrd, hwr, hxo⟩ => ?_
  obtain ⟨f, g⟩ := store_mem h.ks.frame h.ks.good v off hoff (Nat.le_refl 4) hv hK
  rw [h.ks.gpr _ (by decide)] at hm
  exact ⟨⟨fun r hr => by rw [hg]; exact h.ks.gpr r hr, hrd.trans h.ks.rd, hwr.trans h.ks.wr, by rw [hm]; exact f,
    by rw [hm]; exact g, by rw [hxo _ (by decide)]; exact h.ks.mask⟩,
    fun j hj => by rw [hxo _ (by decide)]; exact h.one j hj, fun j hj => by rw [hxo _ (by decide)]; exact h.two j hj,
    fun j hj => by rw [hxo _ (rcReg_low hj)]; exact h.rc j hj⟩

private theorem before_ok {s₀ : State} (hp : Key.Pre s₀) {st : State} {k : Nat} (hk : k ≤ 7)
    (h : Held s₀ (6 * k + 6) (6 * k + 4) (6 * k + 4) st) :
    WP isa (.block (before (24 * k + 16))) st (Held s₀ (6 * k + 6) (6 * k + 4) (6 * k + 8)) := by
  have hw := sched_in hp h.ks.wr (h.ks.gpr _ (by decide)) (off := 24 * k + 16) (by omega)
  refine put_ok (off := 24 * k + 16) (v := XBinOp.eval .punpcklqdq (st.xmm .xmm2) (st.xmm .xmm1)) (by omega) h (fun j hj => ?_) (by omega) ?_
  · rw [dword_unpack]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [dword_ofDwords_0, h.two 0 (by decide)]
    · rw [dword_ofDwords_1, h.two 1 (by decide)]
    · rw [dword_ofDwords_2, h.one 0 (by decide)]
    · rw [dword_ofDwords_3, h.one 1 (by decide)]
  · apply WP.of_runBlock
    simp only [reduceCtorEq, ↓reduceIte, before, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, isa,
      State.setXmm, State.store128, ea_at, hw, Option.some.injEq, exists_eq_left', eval_movdqa]
    exact ⟨trivial, trivial, trivial, trivial, fun x hx => by simp only [hx, ite_false]⟩

private theorem after_ok {s₀ : State} (hp : Key.Pre s₀) {st : State} {k : Nat} (hk : k ≤ 7)
    (h : Held s₀ (6 * k + 6) (6 * k + 10) (6 * k + 8) st) :
    WP isa (.block (after (24 * k + 32))) st (Held s₀ (6 * k + 6) (6 * k + 10) (6 * k + 12)) := by
  have hw := sched_in hp h.ks.wr (h.ks.gpr _ (by decide)) (off := 24 * k + 32) (by omega)
  refine put_ok (off := 24 * k + 32) (v := alignRight (st.xmm .xmm2) (st.xmm .xmm1) 8) (by omega) h (fun j hj => ?_) (by omega) ?_
  · rw [dword_align]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [dword_ofDwords_0, h.one 2 (by decide)]
    · rw [dword_ofDwords_1, h.one 3 (by decide)]
    · rw [dword_ofDwords_2, h.two 0 (by decide)]
    · rw [dword_ofDwords_3, h.two 1 (by decide)]
  · apply WP.of_runBlock
    simp only [reduceCtorEq, ↓reduceIte, after, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec, isa,
      State.setXmm, State.store128, ea_at, hw, Option.some.injEq, exists_eq_left', eval_movdqa]
    exact ⟨trivial, trivial, trivial, trivial, fun x hx => by simp only [hx, ite_false]⟩

private theorem straddled_ok {s₀ : State} (hp : Key.Pre s₀) {st : State} {k : Nat} (hk : k ≤ 7)
    (h : Held s₀ (6 * k) (6 * k + 4) (6 * k + 4) st) :
    WP isa (.block (straddled k)) st (Held s₀ (6 * k + 6) (6 * k + 10) (6 * k + 12)) := by
  rw [straddled, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  exact WP.mono (four_ok (by omega) h) fun _ h => WP.mono (before_ok hp hk h) fun _ h =>
    WP.mono (two_ok h) fun _ h => after_ok hp hk h

private theorem whole_ok {s₀ : State} (hp : Key.Pre s₀) {st : State} {k : Nat} (hk : k ≤ 7)
    (h : Held s₀ (6 * k) (6 * k + 4) (6 * k + 6) st) :
    WP isa (.block (whole k)) st (Held s₀ (6 * k + 6) (6 * k + 4) (6 * k + 10)) := by
  rw [whole, WP.block_append_iff]
  refine WP.mono (four_ok (by omega) h) fun st h => ?_
  have hw := sched_in hp h.ks.wr (h.ks.gpr _ (by decide)) (off := 24 * k + 24) (by omega)
  refine put_ok (off := 24 * k + 24) (v := st.xmm .xmm1) (by omega) h h.one (by omega) ?_
  apply WP.of_runBlock
  simp only [↓reduceIte, runBlock_cons, runStep_some, runBlock_nil, reduceExec, isa, State.store128, ea_at, hw,
    Option.some.injEq, exists_eq_left']
  exact ⟨trivial, trivial, trivial, trivial, fun _ _ => trivial⟩

/-- XMM2's words are the key's last eight bytes. -/
private theorem dword_movq (m : Mem) (a : Addr) {j : Nat} (hj : j < 2) :
    dword ((0 : BitVec 64) ++ m.readW a 64) j = m.readW (a + BitVec.ofNat 64 (4 * j)) 32 := by
  rw [← readW_extract m a (w := 64) (k := 4 * j) (n := 4) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_dword, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, show 32 * j + i < 64 by omega,
    show 8 * (4 * j) = 32 * j by omega, ite_true]

private theorem expand192_ok {s₀ : State} (hp : Key.Pre s₀) (hl : len s₀ = 24) {rs : List XReg} {st : State}
    (hf : XFrame rs s₀ st) (hrc : RC 8 st) : WP isa (.block expand192) st (KS s₀ 6 52) := by
  rw [expand192, WP.block_append_iff]
  refine WP.mono (rotMaskSet_ok (.inl rfl) st) fun stm ⟨hm0, hgm, hmm, hrdm, hwrm, hxm⟩ => ?_
  rw [WP.block_append_iff]
  have hin0 := key_in hp (s := s₀) rfl rfl (off := 0) (by omega)
  have hin16 : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi + BitVec.ofInt 64 ((16 : Nat) : Int)) 8 :=
    ⟨⟨kp s₀, len s₀⟩, by simp [hp.rd], by rw [ofInt_natCast]; exact contains_offset (by omega) (by omega)⟩
  have hw0 := sched_in hp (s := s₀) rfl rfl (off := 0) (by omega)
  refine WP.mono (Q := Held s₀ 0 4 4) ?_ fun st₁ h₁ => WP.block_append_iff.mpr (WP.mono
    (wp_range_flatMap (fun j => Held s₀ (12 * j) (12 * j + 4) (12 * j + 4)) (fun j st hj h => ?_) 3 (Nat.le_refl _) st₁ h₁)
      fun st₂ h => ?_)
  · apply WP.of_runBlock
    simp (config := {decide := true}) only [enter, runBlock_cons, runStep_some, runBlock_nil, reduceExec, isa, readSrc,
      XOp.exec, State.setXmm, State.setReg, State.load128, State.load64, State.store128, ea_at, hgm .rdi (by decide),
      hgm .rdx (by decide), hrdm, hwrm, hmm, hf.gpr, hf.rd, hf.wr, hf.mem, hin0, hin16, hw0, ite_true, ite_false,
      Option.map_some, Option.some.injEq, exists_eq_left']
    have hv : ∀ j < 4, dword (s₀.mem.readW (s₀.gpr .rdi + BitVec.ofInt 64 ((0 : Nat) : Int)) 128) j =
        W s₀.mem (kp s₀) 6 (0 + j) := fun j hj => by
      rw [dword_key _ _ 0 j (0 + j) hj (by omega), W_lt (by omega)]
    have hB : ∀ j < 2, dword ((0 : BitVec 64) ++ s₀.mem.readW (s₀.gpr .rdi + BitVec.ofInt 64 ((16 : Nat) : Int)) 64) j =
        W s₀.mem (kp s₀) 6 (4 + j) := fun j hj => by
      rw [dword_movq _ _ hj, ofInt_natCast, W_lt (by omega), ← ofNat_add', show 16 + 4 * j = 4 * (4 + j) by omega]
    obtain ⟨f₁, g₁⟩ := store_mem (Frame.refl _ _) (good_zero _ _ _) _ 0 rfl (Nat.le_refl 4) hv (by decide)
    refine ⟨⟨fun r hr => ?_, rfl, rfl, f₁, g₁, by simp only [reduceCtorEq, ite_false]; exact hm0⟩, hv, hB, fun j hj => ?_⟩
    · simp only [hr, ite_false]; exact (hgm r hr).trans (congrFun hf.gpr r)
    · simp only [(rcReg_ne j).1, (rcReg_ne j).2.1, ite_false]; rw [hxm _ (rcReg_ne0 j)]; exact hrc j hj
  · rw [WP.block_append_iff]
    exact WP.mono (straddled_ok hp (k := 2 * j) (by omega) (h.of_eq (by omega) (by omega) (by omega))) fun _ h =>
      WP.block_append_iff.mpr <| WP.mono (whole_ok hp (k := 2 * j + 1) (by omega) (h.of_eq (by omega) (by omega) (by omega))) fun _ h =>
      WP.mono (two_ok (k := 2 * j + 1) h) fun _ h => h.of_eq (by omega) (by omega) (by omega)
  · rw [WP.block_append_iff]
    exact WP.mono (straddled_ok hp (k := 6) (by decide) h) fun _ h => WP.mono (whole_ok hp (k := 7) (by decide) h)
      fun _ h => h.ks

end six

/-! ## Every key size -/

/-- `g` with the length and the stack pointer that verified-garbage's proof asks
for, which the schedules do not read, and 240 bytes to write at `p`. -/
private def patch (len : Nat) (p : Addr) (g : VG.X86_64.State) : VG.X86_64.State :=
  { g with
    gpr := fun r => if r = .rsi then BitVec.ofNat 64 len else if r = .rsp then p + 240 else g.gpr r
    wr := [⟨p, 240⟩] }

/-- Instructions that read no general register but RAX, RDI and RDX, and write
none but RAX, that load from within the `len` bytes at RDI, and store within
the `out` at RDX. -/
private def plain (len out : Nat) : VG.X86_64.Instr → Bool
  | .xop (.movq _ r) => r = .rax
  | .xop _ => true
  | .movImm64 r _ => r = .rax
  | .mov r (.mem a) => r = .rax && a.base = .rdi && a.index.isNone && 0 ≤ a.disp && a.disp + 8 ≤ len
  | .movdquLoad _ a => a.base = .rdi && a.index.isNone && 0 ≤ a.disp && a.disp + 16 ≤ len
  | .movdquStore a _ => a.base = .rdx && a.index.isNone && 0 ≤ a.disp && a.disp + 16 ≤ out
  | _ => false

/-- What `plain` instructions leave alone. -/
private structure Kept (out : Nat) (g u : VG.X86_64.State) : Prop where
  gpr : ∀ r, r ≠ .rax → u.gpr r = g.gpr r
  rest : u.ymmH = g.ymmH ∧ u.zmmHiH = g.zmmHiH ∧ u.mxcsr = g.mxcsr
  rd : u.rd = g.rd
  wr : u.wr = g.wr
  mem : abi.Outside [⟨g.gpr .rdx, out⟩] g.mem u.mem

private theorem contained {base : Addr} {n k : Nat} {disp : Int} (h : 0 ≤ disp) (hn : disp + k ≤ n) (small : n ≤ 240) :
    (⟨base, n⟩ : Region).Contains (base + BitVec.ofInt 64 disp) k := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [VG.Proof.Aes.X86_64.AesNi.ofInt_natCast]
  exact VG.Proof.Aes.X86_64.AesNi.contains_offset (by omega) (by omega)

private theorem plain_exec {len out : Nat} (hl : len ≤ 32) (ho : out ≤ 240) {i : VG.X86_64.Instr}
    (h : plain len out i = true) {g : VG.X86_64.State} (rd : g.rd = [⟨g.gpr .rdi, len⟩])
    (wr : g.wr = [⟨g.gpr .rdx, out⟩]) :
    exec i (patch len (g.gpr .rdx) g) = (exec i g).map (patch len (g.gpr .rdx)) ∧
      ∀ u, exec i g = some u → Kept out g u := by
  have reads {a : Addr} {k : Nat} (h : (⟨g.gpr .rdi, len⟩ : Region).Contains a k) (w : List Region) :
      InRegions (g.rd ++ w) a k := ⟨_, by rw [rd]; exact List.mem_cons_self, h⟩
  cases i <;> simp only [plain, Bool.false_eq_true] at h
  case xop op =>
    refine ⟨?_, fun u hu => ?_⟩
    · cases op <;> first | rfl | (simp only [decide_eq_true_eq] at h; subst h; rfl)
    · cases hu
      cases op <;> exact ⟨fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl⟩
  case movImm64 r v =>
    simp only [decide_eq_true_eq] at h
    subst h
    refine ⟨congrArg some ?_, fun u hu => ?_⟩
    · simp only [patch, State.setReg]
      congr 1
      funext r
      by_cases h₁ : r = .rax
      · subst h₁; simp
      · simp [h₁]
    · cases hu
      exact ⟨fun r hr => by simp [State.setReg, hr], ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl⟩
  case mov r src =>
    cases src <;> simp only [plain, Bool.false_eq_true] at h
    case mem a =>
    obtain ⟨base, index, scale, disp⟩ := a
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, low⟩, high⟩ := h
    have c := contained (base := g.gpr .rdi) low high (by omega)
    change ((if InRegions (g.rd ++ [⟨g.gpr .rdx, 240⟩]) (g.gpr .rdi + BitVec.ofInt 64 disp) 8 then _ else none : Option _).map _ =
      ((if InRegions (g.rd ++ g.wr) (g.gpr .rdi + BitVec.ofInt 64 disp) 8 then _ else none : Option _).map _).map _) ∧
      ∀ u, (if InRegions (g.rd ++ g.wr) (g.gpr .rdi + BitVec.ofInt 64 disp) 8 then _ else none : Option _).map _ =
        some u → _
    simp only [ite_eq_left (reads c _)]
    refine ⟨congrArg some ?_, fun u hu => ?_⟩
    · simp only [patch, State.setReg]
      congr 1
      funext r
      by_cases h₁ : r = .rax
      · subst h₁; simp; rfl
      · simp [h₁]
    · cases hu
      exact ⟨fun r hr => by simp [State.setReg, hr], ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl⟩
  case movdquLoad d a =>
    obtain ⟨base, index, scale, disp⟩ := a
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨rfl, rfl⟩, low⟩, high⟩ := h
    have c := contained (base := g.gpr .rdi) low high (by omega)
    change ((if InRegions (g.rd ++ [⟨g.gpr .rdx, 240⟩]) (g.gpr .rdi + BitVec.ofInt 64 disp) 16 then _ else none : Option _).map _ =
      ((if InRegions (g.rd ++ g.wr) (g.gpr .rdi + BitVec.ofInt 64 disp) 16 then _ else none : Option _).map _).map _) ∧
      ∀ u, (if InRegions (g.rd ++ g.wr) (g.gpr .rdi + BitVec.ofInt 64 disp) 16 then _ else none : Option _).map _ =
        some u → _
    simp only [ite_eq_left (reads c _)]
    exact ⟨rfl, fun u hu => by cases hu; exact ⟨fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl⟩⟩
  case movdquStore a d =>
    obtain ⟨base, index, scale, disp⟩ := a
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨rfl, rfl⟩, low⟩, high⟩ := h
    have c := contained (base := g.gpr .rdx) low high ho
    have mine : InRegions g.wr (g.gpr .rdx + BitVec.ofInt 64 disp) 16 := ⟨_, by rw [wr]; exact List.mem_cons_self, c⟩
    have theirs : InRegions [⟨g.gpr .rdx, 240⟩] (g.gpr .rdx + BitVec.ofInt 64 disp) 16 :=
      ⟨_, List.mem_cons_self, contained low (by omega) (Nat.le_refl _)⟩
    change (if InRegions [⟨g.gpr .rdx, 240⟩] (g.gpr .rdx + BitVec.ofInt 64 disp) 16 then _ else none : Option _) =
      (if InRegions g.wr (g.gpr .rdx + BitVec.ofInt 64 disp) 16 then _ else none : Option _).map _ ∧
      ∀ u, (if InRegions g.wr (g.gpr .rdx + BitVec.ofInt 64 disp) 16 then _ else none : Option _) = some u → _
    simp only [ite_eq_left mine, ite_eq_left theirs]
    refine ⟨rfl, fun u hu => ?_⟩
    cases hu
    exact ⟨fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, fun x hx =>
      Mem.write_apply fun inside => hx _ (List.mem_singleton_self _) (c.byte inside)⟩

private theorem plain_run {len out : Nat} (hl : len ≤ 32) (ho : out ≤ 240) :
    ∀ {is : List VG.X86_64.Instr}, is.all (plain len out) = true → ∀ (g : VG.X86_64.State) {v},
      g.rd = [⟨g.gpr .rdi, len⟩] → g.wr = [⟨g.gpr .rdx, out⟩] →
      runBlock VG.X86_64.isa is (patch len (g.gpr .rdx) g) = some v →
      ∃ u, runBlock VG.X86_64.isa is g = some u ∧ v = patch len (g.gpr .rdx) u ∧ Kept out g u
  | [], _, g, v, _, _, hv => ⟨g, rfl, (Option.some.inj hv).symm, fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl⟩
  | i :: is, h, g, v, rd, wr, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨same, kept⟩ := plain_exec hl ho h.1 rd wr
    change (exec i (patch len _ g)).bind _ = _ at hv
    rw [same] at hv
    cases first : exec i g with
    | none => rw [first] at hv; cases hv
    | some w =>
      rw [first] at hv
      have k' := kept w first
      have rdx := k'.gpr .rdx (by decide)
      rw [← rdx] at hv
      obtain ⟨u, run, eq, k⟩ := plain_run hl ho h.2 w (by rw [k'.rd, rd, k'.gpr _ (by decide)])
        (by rw [k'.wr, wr, rdx]) hv
      refine ⟨u, ?_, by rw [eq, rdx], fun r hr => (k.gpr r hr).trans (k'.gpr r hr), ⟨k.rest.1.trans k'.rest.1,
        k.rest.2.1.trans k'.rest.2.1, k.rest.2.2.trans k'.rest.2.2⟩, k.rd.trans k'.rd, k.wr.trans k'.wr,
        fun x hx => (k.mem x (by rw [rdx]; exact hx)).trans (k'.mem x hx)⟩
      change (exec i g).bind _ = _
      rw [first]
      exact run

/-- Wrapped instructions run as verified-garbage's do. -/
private theorem wrapped_run (s : S) : ∀ (is : List VG.X86_64.Instr) (g : VG.X86_64.State),
    runBlock I (is.map .vg) (on s g) = (runBlock VG.X86_64.isa is g).map (on s)
  | [], g => rfl
  | i :: is, g => by
    change ((exec i g).map (on s)).bind (runBlock I (is.map .vg)) = ((exec i g).bind (runBlock VG.X86_64.isa is)).map (on s)
    cases exec i g with
    | none => rfl
    | some u => exact wrapped_run s is u

/-- A key schedule's program. -/
def expand : Algorithm → Prog I
  | .AES_128 => Rind.X86_64.AesNi.expand128
  | .AES_192 => Rind.X86_64.AesNi.expand192
  | .AES_256 => Rind.X86_64.AesNi.expand256

open VG.Impl.Aes.X86_64.AesNi in
/-- Its instructions, unwrapped. -/
private def code : Algorithm → List VG.X86_64.Instr
  | .AES_128 => rcons ++ expand128
  | .AES_192 => rcons ++ six.expand192
  | .AES_256 => rcons ++ expand256

set_option maxRecDepth 100000 in
private theorem expand_eq (alg : Algorithm) : expand alg = .block ((code alg).map .vg) := by cases alg <;> rfl

set_option maxRecDepth 100000 in
private theorem expand_plain (alg : Algorithm) : (code alg).all (plain (4 * nk alg) (16 * (nr alg + 1))) = true := by
  cases alg <;> decide +kernel

open VG.Proof.Aes.X86_64.AesNi.Key in
private theorem code_run (alg : Algorithm) {g : VG.X86_64.State} (h : VG.Proof.Aes.X86_64.AesNi.Key.Pre g)
    (hl : (g.gpr .rsi).toNat = 4 * nk alg) :
    ∃ v, runBlock VG.X86_64.isa (code alg) g = some v ∧ KS g (nk alg) (4 * (nk alg + 7)) v := by
  apply VG.X86_64.WP.runBlock_of
  cases alg <;>
    refine WP.block_append_iff.mpr (WP.mono (rcons_ok g) fun _ ⟨frame, constants⟩ => ?_)
  · exact expand128_ok h hl frame constants
  · exact six.expand192_ok h hl frame constants
  · exact expand256_ok h hl frame constants

open rind.abi (le read_le) in
theorem expand_run {alg : Algorithm} {s : S} (h : ExpandPre alg s) : WP I (expand alg) s (ExpandPost alg s) := by
  have size : 4 * nk alg = 16 ∨ 4 * nk alg = 24 ∨ 4 * nk alg = 32 := by cases alg <;> decide
  have room : 16 * (nr alg + 1) ≤ 240 := by cases alg <;> decide
  have len : (BitVec.ofNat 64 (4 * nk alg)).toNat = 4 * nk alg := by rw [BitVec.toNat_ofNat]; omega
  have pre : VG.Proof.Aes.X86_64.AesNi.Key.Pre (patch (4 * nk alg) (s.vg.gpr .rdx) s.vg) := by
    refine ⟨?_, ?_, fun a h₁ h₂ => ?_, ?_⟩
    · change s.vg.rd = [⟨s.vg.gpr .rdi, (BitVec.ofNat 64 (4 * nk alg)).toNat⟩]
      rw [len, h.rd]
    · exact List.mem_singleton_self _
    · change (⟨s.vg.gpr .rdx + 240, 8⟩ : Region).Contains a 1 at h₁
      change (⟨s.vg.gpr .rdx, 240⟩ : Region).Contains a 1 at h₂
      simp only [Region.Contains] at h₁ h₂
      bv_omega
    · change (BitVec.ofNat 64 (4 * nk alg)).toNat = 16 ∨ (BitVec.ofNat 64 (4 * nk alg)).toNat = 24 ∨
        (BitVec.ofNat 64 (4 * nk alg)).toNat = 32
      rw [len]; exact size
  obtain ⟨v, run, post⟩ := code_run alg pre len
  obtain ⟨u, mine, rfl, kept⟩ := plain_run (by omega) room (expand_plain alg) s.vg h.rd h.wr run
  rw [expand_eq]
  refine start ⟨on s u, by rw [wrapped_run, mine]; rfl, kept.gpr, ?_, kept.mem, fun i hi => ?_⟩
  · simp only [rest, vg_on, kept.rest.1, kept.rest.2.1, kept.rest.2.2]
    rfl
  · have bytes := (VG.Proof.Aes.X86_64.AesNi.Key.fin pre (by cases alg <;> decide) len post).2
    change memoryBytes u.mem (s.vg.gpr .rdx) (16 * (Spec.Aes.rounds ((BitVec.ofNat 64 (4 * nk alg)).toNat / 4) + 1)) =
      Spec.Aes.expandKey (memoryBytes s.vg.mem (s.vg.gpr .rdi) (BitVec.ofNat 64 (4 * nk alg)).toNat) at bytes
    rw [len, show Spec.Aes.rounds (4 * nk alg / 4) = nr alg by cases alg <;> rfl,
      rind.vale.vg.expandKey_eq alg _ (by simp [memoryBytes]), leSeqQuad32ToBytes] at bytes
    have written : memoryBytes u.mem (s.vg.gpr .rdx) (16 * (nr alg + 1)) =
        le (keyToRoundKeys alg (seqNat8ToSeqNat32LE (memoryBytes s.vg.mem (s.vg.gpr .rdi) (4 * nk alg)))) :=
      bytes.trans (List.flatMap_congr fun x _ => (rind.vale.toLEBytes_eq x).symm)
    have count (raw) : (keyToRoundKeys alg raw).length = nr alg + 1 := by simp [keyToRoundKeys_eq]
    rw [getElem!_pos _ i (by rw [count]; omega)]
    exact read_le (k := 16) (by decide) written i (by rw [count]; omega)

end rind.x86_64.aesNi
