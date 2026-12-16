module

public import VerifiedGarbage.Proof.Mont.X86_64.MulP
import VerifiedGarbage.Proof.Mont.X86_64.Blocks
import VerifiedGarbage.Proof.Mont.X86_64.Sub256
import VerifiedGarbage.Proof.Mont.X86_64.SqrPX
import VerifiedGarbage.Proof.Mont.X86_64.WideOps
import VerifiedGarbage.Proof.Mont.X86_64.CsubS
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Mont.X86_64.Friendly
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.Mont.X86_64.Chain
public import VerifiedGarbage.Proof.Mont.X86_64.Reloc
public import VerifiedGarbage.Impl.X86_64Scal

/-!
# Montgomery arithmetic on x86-64: the operations

For a modulus `m` of any number of words in the working space (`ModOkW`):
`mul o a b` writes `[a] [b] R⁻¹ mod m` to `[o]` (`mul_ok`), `add` writes
`[a] + [b] mod m` (`add_ok`) and `sub` writes `[a] - [b] mod m` (`sub_ok`),
for `[a]`, `[b]` below `m`, and `[o]`, `[a]`, `[b]` apart from the
temporary area. Each changes only the registers `clob n`, the result and the
temporary area (`OpKeep`). With at most six words they are the operations
with the accumulator in registers (`mulR_ok`, …, `OpsReg.lean`); with more,
those with the accumulator in the temporary area (`mulW_ok`, …, here), but
the multiplications by columns: for P-521's `p` (`mulP_ok`, `MulP.lean`, and
its squares, `sqrP_ok`, `SqrP.lean`; with BMI2 and ADX by rows, `mulPX_ok`,
`MulPX.lean`, and `sqrPX_ok`, `SqrPX.lean`) and
for any other modulus of nine words (`mulF_ok`, `MulF.lean`), and the sums and
differences for P-521's `p` in registers (`addMer_ok`, `subMer_ok`, `AddSubP.lean`).
-/

@[expose] public section

namespace VG.Proof.Mont.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)

/-- The registers the operations with the accumulator in memory use are
among `clob n`. -/
theorem wide_clob {n : Nat} (hn : 0 < n) : ∀ r ∈ [Reg.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10], r ∈ clob n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega_arith⟩
  intro r hr
  refine mem_clob ?_
  simp only [acc, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rw [show n' + 1 + 2 = n' + 3 by omega_arith]
  simp only [List.take_succ_cons, List.mem_cons]
  rcases hr with h | h | h | h | h | h | h <;> simp [h]

theorem in_wide {r : Reg} {l : List Reg} (hl : ∀ q ∈ l, q ∈ [Reg.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10])
    (h : r ∈ l) : r ∈ [Reg.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10] := hl r h

/-! ## The operations with the accumulator in memory -/

/-- `[o] = [a] [b] R⁻¹ mod m`, for any number of words. -/
theorem mulW_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkW M size m s.mem base) {o a b : Nat} (ho : o + 8 * M.n ≤ size)
    (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size)
    (hoT : o + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ o) (haT : a + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ a)
    (hbT : b + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ b) (hoM : o + 8 * M.n ≤ M.mo ∨ M.mo + 8 * M.n ≤ o)
    (hB : wordsVal s.mem base b M.n < m) :
    WP isa (.block (mulW M o a b)) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n < m ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a M.n * wordsVal s.mem base b M.n % m := by
  have hnw := hs.nowrap
  have hn := hM.n0
  have hmo := hM.mo
  have htmp := hM.tmp
  have hsep := hM.sep
  have hmX : m < 2 ^ (64 * M.n) := hM.val ▸ wordsVal_lt _ _ _ _
  have hcl := wide_clob hn
  rw [mulW, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (zeroWords_ok hs htmp) fun s₁ ⟨z₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff, show ([.alu32 .xor .r9 (.reg .r9), .alu32 .xor .r10 (.reg .r10)] : List Instr) =
    zeros [.r9, .r10] from rfl]
  refine WP.mono (zeros_ok s₁ [.r9, .r10]) fun s₂ ⟨z₂, k₂⟩ => ?_
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  have hm₂ : s₂.mem = s₁.mem := k₂.2.1
  have hmo₂ : wordsVal s₂.mem base M.mo M.n = m := by
    rw [hm₂, O₁.wordsVal hsep (by omega_arith), hM.val]
  have hB₂ : wordsVal s₂.mem base b M.n = wordsVal s.mem base b M.n := by
    rw [hm₂, O₁.wordsVal hbT (by omega_arith)]
  have hA₂ : wordsVal s₂.mem base a M.n = wordsVal s.mem base a M.n := by
    rw [hm₂, O₁.wordsVal haT (by omega_arith)]
  have h0 : accW s₂ base M = 0 := by
    simp only [accW, hm₂, z₁, z₂ .r9 (by simp), z₂ .r10 (by simp)]
    rfl
  rw [WP.block_append_iff]
  refine WP.mono (roundsW_ok hn ha hb hmo htmp haT hbT hsep hM.inv M.n (Nat.le_refl _) hs₂ hmo₂
    (by rw [hB₂]; exact hB) h0 (z₂ .r10 (by simp))) fun s₃ ⟨⟨U, eU⟩, hT, h10, k₃, O₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [hA₂, hB₂] at eU
  have hT' : accW s₃ base M = wordsVal s₃.mem base M.tmp M.n + 2 ^ (64 * M.n) * (s₃.gpr .r9).toNat := by
    simp only [accW, h10]; rfl
  have hmo₃ : wordsVal s₃.mem base M.mo M.n = m := by rw [O₃.wordsVal hsep (by omega_arith), hmo₂]
  refine WP.mono (csubW_ok hs₃ hn hmo htmp ho hoT hoM hmo₃ (by rw [← hT']; exact hT))
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  rw [← hT'] at e₄
  refine ⟨⟨fun r hr => ?_, ?_, ?_, fun x hx hx' => ?_⟩, ?_, ?_⟩
  · rw [k₄.gpr r (fun h => hr (hcl r (in_wide (by decide) h))),
      k₃.gpr r (fun h => hr (hcl r (in_wide (by decide) h))),
      k₂.1 r (fun h => hr (hcl r (in_wide (by decide) h))),
      k₁.gpr r (fun h => hr (hcl r (in_wide (by decide) h)))]
  · rw [k₄.rd, k₃.rd, k₂.2.2.1, k₁.rd]
  · rw [k₄.wr, k₃.wr, k₂.2.2.2, k₁.wr]
  · rw [O₄ x hx, O₃ x hx', hm₂, O₁ x hx']
  · rw [e₄]; exact Nat.mod_lt _ (m_pos hB)
  · rw [e₄, Nat.mod_mul_mod, Nat.mul_comm, eU]
    simp only [Nat.add_mul_mod_self_right]

/-- `[o] = [a] + [b] mod m`, for any number of words. -/
theorem addW_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkW M size m s.mem base) {o a b : Nat} (ho : o + 8 * M.n ≤ size)
    (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size)
    (hoT : o + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ o) (haT : a + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ a)
    (hbT : b + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ b) (hoM : o + 8 * M.n ≤ M.mo ∨ M.mo + 8 * M.n ≤ o)
    (hAB : wordsVal s.mem base a M.n + wordsVal s.mem base b M.n < 2 * m) :
    WP isa (.block (addW M o a b)) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n = (wordsVal s.mem base a M.n + wordsVal s.mem base b M.n) % m := by
  have hnw := hs.nowrap
  have hn := hM.n0
  have htmp := hM.tmp
  have hmo := hM.mo
  have hcl := wide_clob hn
  rw [addW, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (xorzero_ok s .r9) fun s₁ ⟨z₁, k₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (chainWAdd_ok M.n hs₁ (op := .add) (c := false) (.inl ⟨rfl, rfl⟩) (.inl hn)
    (t := M.tmp) (a := a) (b := b) htmp ha hb (by unfold Near; omega_arith) (by unfold Near; omega_arith))
    fun s₂ ⟨c, c₂, e₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (adcZero_ok s₂ .r9 c₂ (by rw [k₂.gpr .r9 (by decide), z₁])) fun s₃ ⟨e₃, k₃⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  rw [hm₁] at e₂
  simp only [Bool.toNat_false, Nat.add_zero] at e₂
  have hV : wordsVal s₃.mem base M.tmp M.n + 2 ^ (64 * M.n) * (s₃.gpr .r9).toNat =
      wordsVal s.mem base a M.n + wordsVal s.mem base b M.n := by rw [k₃.2.1, e₃, e₂]
  have hmo₃ : wordsVal s₃.mem base M.mo M.n = m := by
    rw [k₃.2.1, O₂.wordsVal hM.sep (by omega_arith), hm₁, hM.val]
  refine WP.mono (csubW_ok hs₃ hn hM.mo htmp ho hoT hoM hmo₃ (by rw [hV]; exact hAB))
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  refine ⟨⟨fun r hr => ?_, ?_, ?_, fun x hx hx' => ?_⟩, by rw [e₄, hV]⟩
  · rw [k₄.gpr r (fun h => hr (hcl r (in_wide (by decide) h))),
      k₃.1 r (fun h => hr (hcl r (in_wide (by decide) h))),
      k₂.gpr r (fun h => hr (hcl r (in_wide (by decide) h))),
      k₁.1 r (fun h => hr (hcl r (in_wide (by decide) h)))]
  · rw [k₄.rd, k₃.2.2.1, k₂.rd, k₁.2.2.1]
  · rw [k₄.wr, k₃.2.2.2, k₂.wr, k₁.2.2.2]
  · rw [O₄ x hx, k₃.2.1, O₂ x hx', hm₁]

/-- `[o] = [a] - [b] mod m`, for any number of words. -/
theorem subW_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkW M size m s.mem base) {o a b : Nat} (ho : o + 8 * M.n ≤ size)
    (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size)
    (hoT : o + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ o) (haT : a + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ a)
    (hbT : b + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ b) (hoM : o + 8 * M.n ≤ M.mo ∨ M.mo + 8 * M.n ≤ o)
    (hA : wordsVal s.mem base a M.n < m) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (.block (subW M o a b)) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n = (wordsVal s.mem base a M.n + m - wordsVal s.mem base b M.n) % m := by
  have hnw := hs.nowrap
  have hn := hM.n0
  have htmp := hM.tmp
  have hmo := hM.mo
  have hcl := wide_clob hn
  have hmX : m < 2 ^ (64 * M.n) := hM.val ▸ wordsVal_lt _ _ _ _
  rw [subW, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (chainWSub_ok M.n hs (op := .sub) (c := false) (.inl ⟨rfl, rfl⟩) (.inl hn)
    (t := M.tmp) (a := a) (b := b) htmp ha hb (by unfold Near; omega_arith) (by unfold Near; omega_arith))
    fun s₁ ⟨c, c₁, e₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sbbMask_ok s₁ c₁) fun s₂ ⟨x₂, k₂⟩ => ?_
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (masked_ok M.n c hs₂ (mo := M.mo) (tmp := o) hM.mo ho (by omega_arith) x₂)
    fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  have hs₃ := hs₂.of_keepRegs k₃ (by decide)
  refine WP.mono (chainWAdd_ok M.n hs₃ (op := .add) (c := false) (.inl ⟨rfl, rfl⟩) (.inl hn)
    (t := o) (a := M.tmp) (b := o) ho htmp ho (by unfold Near; omega_arith) (by unfold Near; omega_arith))
    fun s₄ ⟨c', _, e₄, k₄, O₄⟩ => ?_
  have hmo₂ : wordsVal s₂.mem base M.mo M.n = m := by
    rw [k₂.2.1, O₁.wordsVal hM.sep (by omega_arith), hM.val]
  have hD₃ : wordsVal s₃.mem base M.tmp M.n = wordsVal s₁.mem base M.tmp M.n := by
    rw [O₃.wordsVal (by omega_arith) (by omega_arith), k₂.2.1]
  rw [e₃, hD₃, hmo₂] at e₄
  simp only [Bool.toNat_false, Nat.add_zero] at e₁ e₄
  refine ⟨⟨fun r hr => ?_, ?_, ?_, fun x hx hx' => ?_⟩, ?_⟩
  · rw [k₄.gpr r (fun h => hr (hcl r (in_wide (by decide) h))),
      k₃.gpr r (fun h => hr (hcl r (in_wide (by decide) h))),
      k₂.1 r (fun h => hr (hcl r (in_wide (by decide) h))),
      k₁.gpr r (fun h => hr (hcl r (in_wide (by decide) h)))]
  · rw [k₄.rd, k₃.rd, k₂.2.2.1, k₁.rd]
  · rw [k₄.wr, k₃.wr, k₂.2.2.2, k₁.wr]
  · rw [O₄ x hx, O₃ x hx, k₂.2.1, O₁ x hx']
  · have hD := wordsVal_lt s₁.mem base M.tmp M.n
    have hO := wordsVal_lt s₄.mem base o M.n
    cases c <;> cases c' <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero,
      Nat.mul_one, Nat.add_zero, Bool.false_eq_true, ite_false, ite_true] at e₁ e₄
    · rw [show wordsVal s.mem base a M.n + m - wordsVal s.mem base b M.n =
        (wordsVal s.mem base a M.n - wordsVal s.mem base b M.n) + m by omega_arith, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega_arith)]
      omega_arith
    · omega_arith
    · omega_arith
    · rw [Nat.mod_eq_of_lt (by omega_arith)]
      omega_arith

/-! ## The operations -/

/-! ## Products whose operands are offsets in registers -/

section Ptr

open VG.Proof.Weierstrass.X86_64.Mont (unidx IdxAt keepsPtrs wp_unidx relocIdx_unidx)

/-- What the kernel evaluates of each modulus of `ptrMods`: the relocated code
is the inline code, with its operands indexed by registers it does not change,
and changes no vector register. -/
structure PtrOk (P : Mod) : Prop where
  n : P.n = 4 ∨ P.n = 5 ∨ P.n = 6 ∨ P.n = 8
  red : P.red = .general
  adx : P.adx = false
  sparse : P.sparse = false
  ok : ∀ m, P.ok m = true
  wide : P.n = 8 → (∀ o a b, (mulF P mO mA mB).map (Instr.mapMem
      (unidx [(.r12, a), (.r13, b), (.r14, o)] ∘ relocIdxTo [(mA, .r12), (mB, .r13), (mO, .r14)])) = mulF P o a b) ∧
    (relocIdx [(mA, .r12), (mB, .r13), (mO, .r14)] (mulF P mO mA mB)).all (keepsPtrs [.r12, .r13, .r14]) = true
  four : P.n = 4 → (∀ a b, (mulCore P mA mB).map (Instr.mapMem
      (unidx [(.r14, a), (.r15, b)] ∘ relocIdxTo [(mA, .r14), (mB, .r15)])) = mulCore P a b) ∧
    (relocIdx [(mA, .r14), (mB, .r15)] (mulCore P mA mB)).all (keepsPtrs [.r14, .r15]) = true
  core : P.n ≠ 8 → P.n ≠ 4 → (∀ a b, (mulCore P mA mB).map (Instr.mapMem
      (unidx [(.rbx, a), (.rsi, b)] ∘ relocIdxTo [(mA, .rbx), (mB, .rsi)])) = mulCore P a b) ∧
    (relocIdx [(mA, .rbx), (mB, .rsi)] (mulCore P mA mB)).all (keepsPtrs [.rbx, .rsi]) = true ∧
    scalCode (.block (relocIdx [(mA, .rbx), (mB, .rsi)] (mulCore P mA mB))) = true

theorem ptrMods_ok : ∀ P ∈ ptrMods, PtrOk P := by
  simp only [ptrMods, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil⟩
  all_goals refine ⟨by decide, rfl, rfl, rfl, fun _ => rfl, fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  all_goals first
    | exact absurd h (by decide)
    | exact absurd h' (by decide)
    | exact ⟨fun o a b => by kernel_rfl, by decide +kernel⟩
    | exact ⟨fun a b => by kernel_rfl, by decide +kernel⟩
    | exact ⟨fun a b => by kernel_rfl, by decide +kernel, by decide +kernel⟩

theorem ptrOf_some {M P : Mod} (h : ptrOf M = some P) :
    PtrOk P ∧ M.red = .general ∧ P.n = M.n ∧ P.mo = M.mo ∧ P.tmp = M.tmp ∧ P.minv = M.minv := by
  unfold ptrOf at h
  split at h
  · rename_i hc
    have hp := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨ptrMods_ok P (List.mem_of_find?_eq_some h), hc.1, hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2⟩
  · cases h

theorem xmm_setXmm' (s : State) (r r' : XReg) (v : BitVec 128) :
    (s.setXmm r v).xmm r' = if r' = r then v else s.xmm r' := by
  split
  · rename_i h; subst h; exact RegUpd.xmm_setXmm_self ..
  · exact RegUpd.xmm_setXmm_of_ne s v ‹_›

theorem qword_lo' (hi lo : BitVec 64) : qword (hi ++ lo) 0 = lo := by
  ext i h; simp only [qword, BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_append]; simp [h]

theorem movqR_ok (s : State) (r : Reg) (x : XReg) :
    WP isa (.block [.movqR r x]) s fun s' => s'.gpr r = qword (s.xmm x) 0 ∧ s'.xmm = s.xmm ∧ Keeps [r] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
  refine ⟨rfl, rfl, fun q hq => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hq
  exact RegUpd.gpr_setReg_of_ne _ _ hq

theorem rbx_rsi_not_low : ∀ n < 7, ∀ r ∈ [Reg.rbx, .rsi], r ∉ (List.range n).map (win n n) := by decide

theorem rbx_rsi_not_clob (n : Nat) (h : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8) : Reg.rbx ∉ clob n ∧ Reg.rsi ∉ clob n ∧
    Reg.r8 ∈ clob n ∧ Reg.r9 ∈ clob n := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- The offsets of eight words. -/
theorem ptrArgs8_ok (s : State) (o a b : Nat) :
    WP isa (.block (ptrArgs 8 o a b)) s fun s' =>
      IdxAt [(.r12, a), (.r13, b), (.r14, o)] s' ∧ Keeps [.r12, .r13, .r14] s s' := by
  apply WP.of_runBlock
  simp only [ptrArgs, ite_true, runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · refine IdxAt.cons ?_ (IdxAt.cons ?_ (IdxAt.cons ?_ (IdxAt.nil _))) <;>
      simp only [RegUpd.gpr_setReg, reduceCtorEq, ite_true, ite_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, hr.1, hr.2.1, hr.2.2, ite_false]

/-- The offsets of four words. -/
theorem ptrArgs4_ok (s : State) (o a b : Nat) :
    WP isa (.block (ptrArgs 4 o a b)) s fun s' =>
      IdxAt [(.r14, a), (.r15, b)] s' ∧ Keeps [.r14, .r15] s s' := by
  apply WP.of_runBlock
  simp only [ptrArgs, Nat.reduceEqDiff, ite_true, ite_false, runBlock_cons, runStep_some,
    runBlock_nil, exec, Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · refine IdxAt.cons ?_ (IdxAt.cons ?_ (IdxAt.nil _)) <;>
      simp only [RegUpd.gpr_setReg, reduceCtorEq, ite_true, ite_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, hr.1, hr.2, ite_false]

/-- The offsets of five or six words, and the registers kept in `xmm6` and `xmm7`. -/
theorem ptrIn6_ok (s : State) {n : Nat} (hn : n ≠ 8) (hn4 : n ≠ 4) (o a b : Nat) :
    WP isa (.block (ptrArgs n o a b ++ ptrIn6)) s fun s' =>
      IdxAt [(.rbx, a), (.rsi, b)] s' ∧ qword (s'.xmm .xmm6) 0 = s.gpr .rbx ∧ qword (s'.xmm .xmm7) 0 = s.gpr .rsi ∧
        Keeps [.r8, .r9, .rbx, .rsi] s s' := by
  apply WP.of_runBlock
  simp only [ptrArgs, ptrIn6, hn, hn4, ite_false, List.cons_append, List.nil_append, runBlock_cons, runStep_some,
    runBlock_nil, exec, XOp.exec, readSrc, Option.map_some, RegUpd.gpr_setReg,
    RegUpd.gpr_setXmm, reduceCtorEq, ite_false, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · refine IdxAt.cons ?_ (IdxAt.cons ?_ (IdxAt.nil _)) <;>
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_setXmm, reduceCtorEq, ite_true, ite_false]
  · simp only [RegUpd.xmm_setReg, xmm_setXmm', reduceCtorEq, ite_true, ite_false, qword_lo']
  · simp only [RegUpd.xmm_setReg, xmm_setXmm', reduceCtorEq, ite_true, ite_false, qword_lo']
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setXmm, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]

/-- The product in registers of at most six words, its offsets in registers. -/
theorem ptrCore_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat} (hP : PtrOk M)
    (h8 : M.n ≠ 8) (hM : ModOk M size m s.mem base) (o : Nat) {a b : Nat}
    (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (.block (ptrArgs M.n o a b ++ ptrBody M)) s fun s' =>
      regsVal s' ((List.range M.n).map (win M.n M.n)) < m ∧
      regsVal s' ((List.range M.n).map (win M.n M.n)) * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a M.n * wordsVal s.mem base b M.n % m ∧
      KeepRegs (clob M.n) s s' ∧ Outside base M.tmp (8 * M.n) s.mem s'.mem := by
  have hn7 := hM.n7
  by_cases h4 : M.n = 4
  · obtain ⟨hr, hk⟩ := hP.four h4
    rw [ptrBody, ite_eq_right_of_eq_false _ _ (eq_false h8), ite_eq_left_of_eq_true _ _ (eq_true h4), ptrBody4,
      WP.block_append_iff, show ptrArgs M.n = ptrArgs 4 by rw [h4]]
    refine WP.mono (ptrArgs4_ok s o a b) fun s₁ ⟨p₁, k₁⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by decide)
    have hm₁ : s₁.mem = s.mem := k₁.2.1
    have w := mulCore_ok hs₁ (hm₁ ▸ hM) hP.red hP.sparse (a := a) (b := b) ha hb (hm₁ ▸ hB)
    rw [← hr, ← relocIdx_unidx] at w
    refine WP.mono (wp_unidx (rs := [.r14, .r15]) (by simp) _ hk p₁ w) fun s₂ ⟨l₂, e₂, k₂, O₂⟩ => ?_
    rw [hm₁] at e₂ O₂
    refine ⟨l₂, e₂, ⟨fun r hr => ?_, by rw [k₂.rd, k₁.2.2.1], by rw [k₂.wr, k₁.2.2.2]⟩, O₂⟩
    rw [k₂.gpr r hr, k₁.1 r (fun h => hr (h4 ▸ (by decide : ∀ q ∈ [Reg.r14, .r15], q ∈ clob 4) r h))]
  · obtain ⟨hr, hk, hsc⟩ := hP.core h8 h4
    rw [ptrBody, ite_eq_right_of_eq_false _ _ (eq_false h8), ite_eq_right_of_eq_false _ _ (eq_false h4), ptrBody6]
    simp only [List.append_assoc]
    rw [← List.append_assoc (ptrArgs _ _ _ _), WP.block_append_iff]
    refine WP.mono (ptrIn6_ok s h8 h4 o a b) fun s₁ ⟨p₁, x6, x7, k₁⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by decide)
    have hm₁ : s₁.mem = s.mem := k₁.2.1
    have w := mulCore_ok hs₁ (hm₁ ▸ hM) hP.red hP.sparse (a := a) (b := b) ha hb (hm₁ ▸ hB)
    rw [← hr, ← relocIdx_unidx] at w
    rw [WP.block_append_iff]
    refine WP.mono (WP.vecKeep hsc (wp_unidx (rs := [.rbx, .rsi]) (by simp) _ hk p₁ w))
      fun s₂ ⟨⟨l₂, e₂, k₂, O₂⟩, x₂, _⟩ => ?_
    rw [show ([.movqR .rbx .xmm6, .movqR .rsi .xmm7] : List Instr) = [.movqR .rbx .xmm6] ++ [.movqR .rsi .xmm7] from rfl,
      WP.block_append_iff]
    refine WP.mono (movqR_ok s₂ .rbx .xmm6) fun s₃ ⟨g₃, x₃, k₃⟩ => ?_
    refine WP.mono (movqR_ok s₃ .rsi .xmm7) fun s₄ ⟨g₄, _, k₄⟩ => ?_
    have hreg : regsVal s₄ ((List.range M.n).map (win M.n M.n)) = regsVal s₂ ((List.range M.n).map (win M.n M.n)) :=
      regsVal_congr fun q hq => by
        have h := rbx_rsi_not_low M.n hn7
        rw [k₄.1 q (by simp only [List.mem_singleton]; rintro rfl; exact h _ (by simp) hq),
          k₃.1 q (by simp only [List.mem_singleton]; rintro rfl; exact h _ (by simp) hq)]
    have hm₄ : s₄.mem = s₂.mem := by rw [k₄.2.1, k₃.2.1]
    rw [hm₁] at e₂ O₂
    refine ⟨by rw [hreg]; exact l₂, by rw [hreg]; exact e₂, ⟨fun r hr => ?_,
      by rw [k₄.2.2.1, k₃.2.2.1, k₂.rd, k₁.2.2.1], by rw [k₄.2.2.2, k₃.2.2.2, k₂.wr, k₁.2.2.2]⟩, by rw [hm₄]; exact O₂⟩
    by_cases hb : r = .rbx
    · subst hb; rw [k₄.1 _ (by decide), g₃, x₂, x6]
    by_cases hi : r = .rsi
    · subst hi; rw [g₄, x₃, x₂, x7]
    rw [k₄.1 r (by simpa using hi), k₃.1 r (by simpa using hb), k₂.gpr r hr, k₁.1 r (by
        have := rbx_rsi_not_clob M.n hP.n
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hr (h ▸ this.2.2.1), fun h => hr (h ▸ this.2.2.2), hb, hi⟩)]

/-- `[o] = [a] [b] R⁻¹ mod m` by `mulPtr`. -/
theorem mulPtr_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat} (hP : PtrOk M)
    (hM : ModOkW M size m s.mem base) {o a b : Nat} (ho : o + 8 * M.n ≤ size)
    (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size)
    (hoT : o + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ o) (haT : a + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ a)
    (hbT : b + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ b) (hoM : o + 8 * M.n ≤ M.mo ∨ M.mo + 8 * M.n ≤ o)
    (hB : wordsVal s.mem base b M.n < m) :
    WP isa (.block (mulPtr M o a b)) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n < m ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a M.n * wordsVal s.mem base b M.n % m := by
  by_cases h8 : M.n = 8
  · obtain ⟨hr, hk⟩ := hP.wide h8
    rw [mulPtr, ite_eq_left_of_eq_true _ _ (eq_true h8), List.append_nil, ptrBody,
      ite_eq_left_of_eq_true _ _ (eq_true h8), ptrBody8, WP.block_append_iff]
    rw [show ptrArgs M.n = ptrArgs 8 by rw [h8]]
    refine WP.mono (ptrArgs8_ok s o a b) fun s₁ ⟨p₁, k₁⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by decide)
    have hm₁ : s₁.mem = s.mem := k₁.2.1
    have w := mulF_ok hs₁ (hm₁ ▸ hM) rfl (Or.inl h8) ho ha hb hoT haT hbT hoM (hm₁ ▸ hB)
    rw [← hr, ← relocIdx_unidx] at w
    refine WP.mono (wp_unidx (rs := [.r12, .r13, .r14]) (by simp) _ hk p₁ w) fun s₂ ⟨k₂, l₂, e₂⟩ => ?_
    rw [hm₁] at e₂
    refine ⟨⟨fun r hr => ?_, by rw [k₂.rd, k₁.2.2.1], by rw [k₂.wr, k₁.2.2.2], fun x hx hx' => by
      rw [k₂.mem x hx hx', hm₁]⟩, l₂, e₂⟩
    rw [k₂.gpr r hr, k₁.1 r (fun h => hr (h8 ▸ (by decide : ∀ q ∈ [Reg.r12, .r13, .r14], q ∈ clob 8) r h))]
  · have hn7 : M.n < 7 := by have := hP.n; omega_arith
    have hl : ((List.range M.n).map (win M.n M.n)).length = M.n := by simp
    rw [mulPtr, ite_eq_right_of_eq_false _ _ (eq_false h8), WP.block_append_iff]
    refine WP.mono (ptrCore_ok hs hP h8 (hM.toModOk hn7) o ha hb hB) fun s₂ ⟨l₂, e₂, k₂, O₂⟩ => ?_
    have hs₂ := hs.of_keepRegs k₂ (rdi_not_clob_of hn7)
    refine WP.mono (stores_ok ((List.range M.n).map (win M.n M.n)) hs₂ (o := o) (by rw [hl]; omega_arith)
      (fresh_low' M.n hn7).1) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
    rw [hl] at e₃ O₃
    exact ⟨⟨fun r hr => by rw [k₃.gpr r (by simp), k₂.gpr r hr], by rw [k₃.rd, k₂.rd], by rw [k₃.wr, k₂.wr],
      fun x hx hx' => by rw [O₃ x hx, O₂ x hx']⟩, by rw [e₃]; exact l₂, by rw [e₃]; exact e₂⟩

end Ptr

/-- `[o] = [a] [b] R⁻¹ mod m`. -/
theorem mul_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkW M size m s.mem base) {o a b : Nat} (ho : o + 8 * M.n ≤ size)
    (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size)
    (hoT : o + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ o) (haT : a + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ a)
    (hbT : b + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ b) (hoM : o + 8 * M.n ≤ M.mo ∨ M.mo + 8 * M.n ≤ o)
    (hB : wordsVal s.mem base b M.n < m) :
    WP isa (.block (mul M o a b)) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n < m ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a M.n * wordsVal s.mem base b M.n % m := by
  rw [mul]; split
  · rename_i P hP
    obtain ⟨hk, hred, hn, hmo, htmp, hinv⟩ := ptrOf_some hP
    have h := mulPtr_ok hs hk (m := m) (o := o) (a := a) (b := b) ⟨by rw [hn]; exact hM.n0, by rw [hmo, hn]; exact hM.mo,
      by rw [htmp, hn]; exact hM.tmp, by rw [hmo, htmp, hn]; exact hM.sep, by rw [hmo, hn]; exact hM.val,
      by rw [hinv]; exact hM.inv, hk.ok m⟩ (by rw [hn]; exact ho) (by rw [hn]; exact ha) (by rw [hn]; exact hb)
      (by rw [hn, htmp]; exact hoT) (by rw [hn, htmp]; exact haT) (by rw [hn, htmp]; exact hbT)
      (by rw [hn, hmo]; exact hoM) (by rw [hn]; exact hB)
    rw [hn] at h
    exact WP.mono h fun s' ⟨k, r⟩ => ⟨⟨by rw [← hn]; exact k.gpr, k.rd, k.wr, by rw [← hn, ← htmp]; exact k.mem⟩, r⟩
  split
  · exact mulR_ok hs (hM.toModOk ‹_›) ho ha hb hoT haT hoM hB
  · split
    · split
      · split
        · rename_i hred _ hab
          subst hab
          exact sqrPX_ok hs hM hred ho ha hoT haT hoM hB
        · exact mulPX_ok hs hM ‹_› ho ha hb hoT haT hbT hoM hB
      · split
        · rename_i hred _ hab
          subst hab
          exact sqrP_ok hs hM hred ho ha hoT haT hoM hB
        · exact mulP_ok hs hM ‹_› ho ha hb hoT haT hbT hoM hB
    · split
      · exact mulF_ok hs hM rfl ‹_› ho ha hb hoT haT hbT hoM hB
      · exact mulW_ok hs hM ho ha hb hoT haT hbT hoM hB

/-- `[o] = [a] + [b] mod m`. -/
theorem add_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkW M size m s.mem base) {o a b : Nat} (ho : o + 8 * M.n ≤ size)
    (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size)
    (hoT : o + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ o) (haT : a + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ a)
    (hbT : b + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ b) (hoM : o + 8 * M.n ≤ M.mo ∨ M.mo + 8 * M.n ≤ o)
    (hAB : wordsVal s.mem base a M.n + wordsVal s.mem base b M.n < 2 * m) :
    WP isa (.block (add M o a b)) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n = (wordsVal s.mem base a M.n + wordsVal s.mem base b M.n) % m := by
  rw [add]; split
  · exact addR_ok hs hM ‹_› ho ha hb hAB
  · split
    · split
      · rename_i hab
        subst hab
        exact dblMer_ok hs hM ‹_› ho ha hAB
      · exact addMer_ok hs hM ‹_› ho ha hb hAB
    · exact addW_ok hs hM ho ha hb hoT haT hbT hoM hAB

/-- `[o] = [a] - [b] mod m`. -/
theorem sub_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkW M size m s.mem base) {o a b : Nat} (ho : o + 8 * M.n ≤ size)
    (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size)
    (hoT : o + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ o) (haT : a + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ a)
    (hbT : b + 8 * M.n ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ b) (hoM : o + 8 * M.n ≤ M.mo ∨ M.mo + 8 * M.n ≤ o)
    (hA : wordsVal s.mem base a M.n < m) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (.block (sub M o a b)) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n = (wordsVal s.mem base a M.n + m - wordsVal s.mem base b M.n) % m := by
  rw [sub]; split
  · obtain ⟨hn, hm⟩ := p256_of_red (show M.red = .friendly p256Ws from ‹_ ∧ _›.2) hM.red
    exact sub256_ok hs hn hm ho ha hb hA hB
  · split
    · obtain ⟨hn, hm⟩ := Mod.ok_sparse hM.red ‹_ ∧ _›.1
      exact sub384_ok hs hn hm ho ha hb hA hB
    split
    · exact subR_ok hs hM ‹_› ho ha hb hA hB
    · split
      · exact subMer_ok hs hM ‹_› ho ha hb hA hB
      · exact subW_ok hs hM ho ha hb hoT haT hbT hoM hA hB

end VG.Proof.Mont.X86_64
