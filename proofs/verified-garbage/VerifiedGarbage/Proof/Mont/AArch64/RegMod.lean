module

-- separate module: Montgomery arithmetic, not field programs
public import VerifiedGarbage.Impl.Mont.AArch64.RegMod
public import VerifiedGarbage.Proof.Mont.AArch64.Ops
import VerifiedGarbage.Proof.Mont.AArch64.Rounds
import VerifiedGarbage.Proof.Mont.AArch64.Chain
import VerifiedGarbage.Proof.Mont.AArch64.Csub
import VerifiedGarbage.Proof.Mont.AArch64.Blocks
import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-!
# The product with the modulus's words in registers, on AArch64

`mulKeep` (`Impl/Mont/AArch64/RegMod.lean`) is `mulR` for a general modulus
whose first words the registers `ms` hold: `mulKeep_ok` is its `mulR_okW`,
by the same rounds, whose reductions multiply by those registers
(`rwVal_mWordsRegs`).
-/

@[expose] public section

namespace VG.Proof.Mont.AArch64

open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Proof.Mont
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono)

/-- What the registers of the modulus's words are apart from. -/
structure MsOk (n : Nat) (ms : List Reg) : Prop where
  ptr : ∀ r ∈ ms, PtrOk n r
  x0 : Reg.x0 ∉ ms

/-- The registers `ms` hold the first words at `mo`. -/
def MRegs (s : State) (base : Addr) (mo : Nat) (ms : List Reg) : Prop :=
  ∀ j r, ms[j]? = some r → s.gpr r = word s.mem base (mo + 8 * j)

theorem MRegs.keep {s s' : State} {base : Addr} {mo : Nat} {ms : List Reg} (h : MRegs s base mo ms)
    (hm : s'.mem = s.mem) (hr : ∀ r ∈ ms, s'.gpr r = s.gpr r) : MRegs s' base mo ms :=
  fun j r hjr => by rw [hr r (List.mem_of_getElem? hjr), hm]; exact h j r hjr

theorem mWordsRegs_length (ms : List Reg) (mo : Nat) : ∀ j k, (mWordsRegs ms mo j k).length = k
  | _, 0 => rfl
  | j, k + 1 => by simp only [mWordsRegs, List.length_cons, mWordsRegs_length ms mo (j + 1) k]

theorem mem_mWordsRegs {ms : List Reg} {mo : Nat} : ∀ {j k : Nat} {w : RWord}, w ∈ mWordsRegs ms mo j k →
    ∃ j', j ≤ j' ∧ j' < j + k ∧ w = .gen (mSrc ms mo j')
  | _, 0, _, h => absurd h List.not_mem_nil
  | j, k + 1, w, h => by
    simp only [mWordsRegs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨j, Nat.le_refl _, by omega_using [], rfl⟩
    · obtain ⟨j', h1, h2, h3⟩ := mem_mWordsRegs h
      exact ⟨j', by omega_using [h1], by omega_using [h2], h3⟩

theorem mSrc_val {s : State} {base : Addr} {mo : Nat} {ms : List Reg} (h : MRegs s base mo ms) (j : Nat) :
    (mSrc ms mo j).val s base = (word s.mem base (mo + 8 * j)).toNat := by
  unfold mSrc
  cases hj : ms[j]? with
  | none => rfl
  | some r => exact congrArg BitVec.toNat (h j r hj)

theorem rwVal_mWordsRegs {s : State} {base : Addr} {mo : Nat} {ms : List Reg} (h : MRegs s base mo ms) :
    ∀ j k, rwVal s base (mWordsRegs ms mo j k) = wordsVal s.mem base (mo + 8 * j) k
  | _, 0 => rfl
  | j, k + 1 => by
    simp only [mWordsRegs, rwVal, wordsVal, RWord.val, mSrc_val h j, rwVal_mWordsRegs h (j + 1) k,
      show mo + 8 * (j + 1) = mo + 8 * j + 8 by omega_using []]

theorem rowOkRegs {size n mo : Nat} {ms : List Reg} (hn : n < 10) (hms : MsOk n ms) (hmo : mo + 8 * n ≤ size)
    (hmo8 : mo % 8 = 0) (i : Nat) : RowOk size .x1 (wins n i) (mWordsRegs ms mo 0 n) where
  nodup := (fresh_wins hn i).1
  regs t ht := by have := wins_regs hn i t ht; exact ⟨this.1, this.2.2.1, this.2.2.2.1,
    this.2.2.2.2.2.2.2.1, this.2.1⟩
  ok w hw := by
    obtain ⟨j, -, hj, rfl⟩ := mem_mWordsRegs hw
    unfold mSrc
    cases h : ms[j]? with
    | none => exact ⟨by omega_using [hmo, hj], by omega_using [hmo8]⟩
    | some r =>
      have hp := hms.ptr r (List.mem_of_getElem? h)
      exact ⟨hp.x2, hp.x3⟩
  reads w hw r hr := by
    obtain ⟨j, -, hj, rfl⟩ := mem_mWordsRegs hw
    unfold mSrc at hr
    cases h : ms[j]? with
    | none => simp [h, RWord.reads, Src.reads] at hr
    | some q =>
      have hp := hms.ptr q (List.mem_of_getElem? h)
      simp only [h, RWord.reads, Src.reads, Option.mem_def, Option.some.injEq] at hr
      subst hr
      exact ⟨fun ht => hp.acc (wins_sub_acc hn i _ ht), hp.x2, hp.x3⟩
  x2 := by decide
  x3 := by decide

/-- A round (`round_ok`). -/
theorem roundRegs_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod}
    (hn : M.n < 10) {ra rb : Reg} {pa pb : Addr} {sa sb : Nat} (hpa : Ptr s ra pa sa)
    (hpb : Ptr s rb pb sb) (hrb : PtrOk M.n rb) (hr : M.red = .general) {ms : List Reg} (hms : MsOk M.n ms)
    (hMR : MRegs s base M.mo ms)
    {a b i m : Nat} (ha : a + 8 * i + 8 ≤ sa) (hb : b + 8 * M.n ≤ sb)
    (hmo : M.mo + 8 * M.n ≤ size) (ha8 : a % 8 = 0) (hb8 : b % 8 = 0) (hmo8 : M.mo % 8 = 0)
    (hz : s.gpr .x7 = 0) (hm : wordsVal s.mem base M.mo M.n = m)
    (hinv : (m * M.minv.toNat + 1) % 2 ^ 64 = 0) (hok : M.ok m = true)
    (hBR : BRegs s pb b M.n) (h6 : ConstOk M s) (hB : wordsVal s.mem pb b M.n < m)
    (hT : accV M s i < 2 * m) (h0 : i = 0 → AccInit M s) :
    WP isa (.block (roundRegs M ra rb ms a b i)) s fun s' =>
      (∃ u, 2 ^ 64 * regsVal s' (wins M.n (i + 1)) = accV M s i +
        (word s.mem pa (a + 8 * i)).toNat * wordsVal s.mem pb b M.n + u * m) ∧
      regsVal s' (wins M.n (i + 1)) < 2 * m ∧
      Keeps (.x1 :: .x2 :: .x3 :: wins M.n i) s s' := by
  obtain hred := Mod.ok_red hok
  obtain hw := wins_regs hn i
  obtain n0 : Reg.x0 ∉ wins M.n i := fun h => (hw _ h).1 rfl
  obtain n6 : Reg.x6 ∉ wins M.n i := fun h => (hw _ h).2.2.2.2.2.2.1 rfl
  obtain n7 : Reg.x7 ∉ wins M.n i := fun h => (hw _ h).2.2.2.2.2.2.2.1 rfl
  obtain hm' : m < 2 ^ (64 * M.n) := hm ▸ wordsVal_lt _ _ _ _
  obtain hcons := wins_cons M.n i
  obtain ht0 : win M.n i 0 ∈ wins M.n i := by rw [hcons]; exact List.mem_cons_self ..
  obtain hlen : (wins M.n i).length = M.n + 2 := wins_length M.n i
  obtain hP : 2 ^ (64 * (M.n + 2)) = 2 ^ (64 * M.n) * 2 ^ 64 * 2 ^ 64 := by
    rw [show 64 * (M.n + 2) = 64 * M.n + 64 + 64 by omega_using [], Nat.pow_add, Nat.pow_add]
  obtain hmP : (2 ^ 64 - 1) * m ≤ 2 ^ (64 * M.n) * 2 ^ 64 := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul (by omega_using [hm']) (by omega_using [])
  obtain hAB : (word s.mem pa (a + 8 * i)).toNat * wordsVal s.mem pb b M.n ≤ (2 ^ 64 - 1) * m :=
    Nat.mul_le_mul (by have := (word s.mem pa (a + 8 * i)).isLt; omega_using []) (by omega_using [hB])
  -- The window after the round, from its value `V` with a zero low word.
  obtain hrot : ∀ t : State, (t.gpr (win M.n i 0)).toNat = 0 →
      2 ^ 64 * regsVal t (wins M.n (i + 1)) = regsVal t (wins M.n i) := by
    intro t h0
    rw [wins_succ, regsVal_append, hcons, regsVal]
    simp only [regsVal, h0, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  obtain hcode : roundRegs M ra rb ms a b i = prodRow M ra rb a b i ++
      (([.mul .x .x1 (win M.n i 0) .x6] : List Instr) ++ row .x0 .x1 (wins M.n i) (mWordsRegs ms M.mo 0 M.n)) := by
    simp only [roundRegs, List.cons_append, List.nil_append]
  obtain h6' : s.gpr .x6 = M.minv := by unfold ConstOk at h6; rw [hr] at h6; exact h6
  rw [hcode, WP.block_append_iff]
  refine WP.mono (prodRow_ok hs hn hpa hpb hrb ha hb ha8 hb8 hz hBR hm' hok hB hT h0) fun s₂ ⟨e₂, k₂⟩ => ?_
  obtain hs₂ := hs.of_keeps k₂ (by simp [n0])
  obtain hz₂ : s₂.gpr .x7 = 0 := by rw [k₂.gpr _ (by simp [n7]), hz]
  obtain h6₂ : s₂.gpr .x6 = M.minv := by
    rw [k₂.gpr _ (by simp [n6]), h6']
  rw [WP.block_append_iff]
  refine WP.mono (mulU_ok s₂ (win M.n i 0)) fun s₃ ⟨u₃, k₃⟩ => ?_
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  obtain hz₃ : s₃.gpr .x7 = 0 := by rw [k₃.gpr .x7 (by decide), hz₂]
  obtain hT₃ : regsVal s₃ (wins M.n i) = regsVal s₂ (wins M.n i) := regsVal_congr fun q hq =>
    k₃.gpr q (by simp [(hw q hq).2.1])
  obtain hmem₃ : s₃.mem = s.mem := by rw [k₃.mem, k₂.mem]
  obtain hu := (s₃.gpr .x1).isLt
  obtain hum : (s₃.gpr .x1).toNat * m ≤ (2 ^ 64 - 1) * m := Nat.mul_le_mul (by omega_using []) (Nat.le_refl _)
  obtain hMR₃ : MRegs s₃ base M.mo ms := hMR.keep hmem₃ fun r hr => by
    obtain hp := hms.ptr r hr
    rw [k₃.gpr r (by simp [hp.x1]), k₂.gpr r (by
      simp only [List.mem_cons, not_or]
      exact ⟨hp.x1, hp.x2, hp.x3, fun h => hp.acc (wins_sub_acc hn i _ h)⟩)]
  obtain hRM : rwVal s₃ base (mWordsRegs ms M.mo 0 M.n) = m := by
    rw [rwVal_mWordsRegs hMR₃, hmem₃, Nat.mul_zero, Nat.add_zero, hm]
  refine WP.mono (row_ok hs₃.ptr hz₃ (rowOkRegs hn hms hmo hmo8 i) (by decide) (by decide) n0 (by rw [mWordsRegs_length, hlen]; omega_using []) (by
      rw [hT₃, e₂, hRM, hlen, hP]; omega_using [hT, hmP, hAB, hum])) fun s₄ ⟨e₄, k₄⟩ => ?_
  rw [hT₃, e₂, hRM] at e₄
  -- The low word is zero.
  obtain ht0₂ : (regsVal s₂ (wins M.n i)) % 2 ^ 64 = (s₂.gpr (win M.n i 0)).toNat := by
    rw [hcons, regsVal]; omega_using []
  obtain h₄ : (regsVal s₄ (wins M.n i)) % 2 ^ 64 = (s₄.gpr (win M.n i 0)).toNat := by
    rw [hcons, regsVal]; omega_using []
  obtain hlow : (s₄.gpr (win M.n i 0)).toNat = 0 := by
    obtain h := mont_low (s₂.gpr (win M.n i 0)).toNat M.minv.toNat m hinv
    rw [h6₂] at u₃
    rw [← u₃] at h
    rw [← h₄, e₄]
    omega_using [e₂, ht0₂, h]
  refine ⟨⟨(s₃.gpr .x1).toNat, by rw [hrot s₄ hlow, e₄]⟩, ?_, ?_⟩
  · have : 2 ^ 64 * regsVal s₄ (wins M.n (i + 1)) < 2 ^ 64 * (2 * m) := by
      rw [hrot s₄ hlow, e₄]; omega_using [hT, hAB, hum]
    exact Nat.lt_of_mul_lt_mul_left this
  · exact (k₂.trans (k₃.mono (by sub_regs))).trans (k₄.mono (by sub_regs))

/-- The rounds (`rounds_ok`). -/
theorem roundsRegs_ok {M : Mod} (hn : M.n < 10) {ra rb : Reg} {pa pb : Addr} {sa sb : Nat}
    (hra : PtrOk M.n ra) (hrb : PtrOk M.n rb) (hr : M.red = .general)
    {ms : List Reg} (hms : MsOk M.n ms) {a b m size : Nat}
    (ha : a + 8 * M.n ≤ sa) (hb : b + 8 * M.n ≤ sb) (hmo : M.mo + 8 * M.n ≤ size)
    (ha8 : a % 8 = 0) (hb8 : b % 8 = 0) (hmo8 : M.mo % 8 = 0)
    (hinv : (m * M.minv.toNat + 1) % 2 ^ 64 = 0) (hok : M.ok m = true) :
    ∀ k ≤ M.n, ∀ {s : State} {base : Addr}, Scr s base size → Ptr s ra pa sa → Ptr s rb pb sb →
      s.gpr .x7 = 0 →
      wordsVal s.mem base M.mo M.n = m → MRegs s base M.mo ms → BRegs s pb b M.n → ConstOk M s →
      wordsVal s.mem pb b M.n < m → AccInit M s →
      WP isa (.block ((List.range k).flatMap (roundRegs M ra rb ms a b))) s fun s' =>
        (∃ U, 2 ^ (64 * k) * accV M s' k =
          wordsVal s.mem pa a k * wordsVal s.mem pb b M.n + U * m) ∧
        accV M s' k < 2 * m ∧
        Keeps (.x1 :: .x2 :: .x3 :: acc M.n) s s' ∧ (k = 0 → AccInit M s')
  | 0, _, s, _, _, _, _, _, _, _, _, _, hB, h0 => WP.block_nil ⟨⟨0, by simp [accV, wordsVal]⟩, by
      simp only [accV, ↓reduceIte]; omega_arith, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, fun _ => h0⟩
  | k + 1, hk, s, base, hs, hpa, hpb, hz, hm, hMR, hBR, h6, hB, h0 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (roundsRegs_ok hn hra hrb hr hms ha hb hmo ha8 hb8 hmo8 hinv hok k (by omega_arith) hs hpa hpb hz hm hMR hBR h6 hB h0)
      fun s₁ ⟨⟨U, eU⟩, hT, k₁, hz0⟩ => ?_
    have hmem : s₁.mem = s.mem := k₁.mem
    have hacc := acc_regs_lt _ hn
    have nk : ∀ r ∈ [Reg.x0, .x4, .x5, .x6, .x7, .x16, .x17],
        r ∉ Reg.x1 :: Reg.x2 :: Reg.x3 :: acc M.n := by
      intro r hr h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr h
      rcases h with h | h | h | h
      · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
      · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
      · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
      · have := hacc r h
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at this
    have hs₁ := hs.of_keeps k₁ (nk .x0 (by simp))
    have pk : ∀ r, PtrOk M.n r → r ∉ Reg.x1 :: Reg.x2 :: Reg.x3 :: acc M.n := fun r hr h => by
      simp only [List.mem_cons] at h
      rcases h with h | h | h | h
      · exact hr.x1 h
      · exact hr.x2 h
      · exact hr.x3 h
      · exact hr.acc h
    have hpa₁ := hpa.of_keeps k₁ (pk ra hra)
    have hpb₁ := hpb.of_keeps k₁ (pk rb hrb)
    have hz₁ : s₁.gpr .x7 = 0 := by rw [k₁.gpr .x7 (nk .x7 (by simp)), hz]
    have hBR₁ : BRegs s₁ pb b M.n := hBR.keep hmem fun r hr => k₁.gpr r (nk r (by
      rcases bRegs_regs r hr with rfl | rfl | rfl | rfl <;> simp))
    have hMR₁ : MRegs s₁ base M.mo ms := hMR.keep hmem fun r hr => k₁.gpr r (pk r (hms.ptr r hr))
    have h6₁ : ConstOk M s₁ := h6.keep (k₁.gpr .x6 (nk .x6 (by simp)))
    refine WP.mono (roundRegs_ok hs₁ hn hpa₁ hpb₁ hrb hr hms hMR₁ (i := k) (by omega_arith) hb hmo ha8 hb8 hmo8 hz₁ (by rw [hmem, hm])
      hinv hok hBR₁ h6₁ (by rw [hmem]; exact hB) hT (fun hk0 => hz0 hk0)) fun s₂ ⟨⟨u, eu⟩, hT₂, k₂⟩ => ?_
    rw [hmem] at eu
    rw [accV_succ]
    refine ⟨⟨U + 2 ^ (64 * k) * u, ?_⟩, hT₂, k₁.trans (k₂.mono fun q hq => ?_), fun h => absurd h (by omega_arith)⟩
    · calc 2 ^ (64 * (k + 1)) * regsVal s₂ (wins M.n (k + 1))
          = 2 ^ (64 * k) * (2 ^ 64 * regsVal s₂ (wins M.n (k + 1))) := by
            rw [Nat.mul_succ, Nat.pow_add, Nat.mul_assoc]
        _ = 2 ^ (64 * k) * accV M s₁ k +
            2 ^ (64 * k) * (word s.mem pa (a + 8 * k)).toNat * wordsVal s.mem pb b M.n +
            2 ^ (64 * k) * u * m := by rw [eu]; simp only [Nat.mul_add, Nat.mul_assoc]
        _ = (wordsVal s.mem pa a k + 2 ^ (64 * k) * (word s.mem pa (a + 8 * k)).toNat) *
            wordsVal s.mem pb b M.n + (U + 2 ^ (64 * k) * u) * m := by
            rw [eU, Nat.add_mul, Nat.add_mul]; omega_arith
        _ = _ := by rw [wordsVal_succ_top]
    · simp only [List.mem_cons] at hq ⊢
      rcases hq with h | h | h | h
      any_goals simp only [h, true_or, or_true]
      exact Or.inr (Or.inr (Or.inr (wins_sub_acc hn k q h)))

/-- What the product keeps: `OpKeepR`'s, but the registers of the modulus. -/
structure OpKeepRegs (n : Nat) (ms : List Reg) (po : Addr) (o : Nat) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ clob n → r ∉ ms → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  mem : Outside po o (8 * n) s.mem s'.mem

theorem mulKeep_eq (M : Mod) (ra rb ro : Reg) (ms : List Reg) (o a b : Nat) :
    mulKeep M ra rb ro ms o a b = loadsR .x0 ms M.mo ++ (mulSetup M rb b ++
      ((List.range M.n).flatMap (roundRegs M ra rb ms a b) ++
      (csubR M ((List.range M.n).map (win M.n M.n)) (win M.n M.n M.n) ++
        storesR ro ((List.range M.n).map (win M.n M.n)) o))) := by
  simp only [mulKeep, List.append_assoc]

/-- The rounds and the rest, after the second factor, the modulus's words and its constant are in registers. -/
private theorem mulTail_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkW M size m s.mem base) (h7 : M.n < 10) (hA : ModA M)
    {ra rb ro : Reg} {pa pb po : Addr} {sa sb so : Nat} (hpa : Ptr s ra pa sa) (hpb : Ptr s rb pb sb)
    (hpo : PtrW s ro po so) (hra : PtrOk M.n ra) (hrb : PtrOk M.n rb) (hro : ro ∉ clob M.n)
    (hr : M.red = .general) {ms : List Reg} (hms : MsOk M.n ms)
    {o a b : Nat} (ho : o + 8 * M.n ≤ so)
    (ha : a + 8 * M.n ≤ sa) (hb : b + 8 * M.n ≤ sb) (ho8 : o % 8 = 0) (ha8 : a % 8 = 0)
    (hb8 : b % 8 = 0) (hB : wordsVal s.mem pb b M.n < m) (hz : s.gpr .x7 = 0) (hMR : MRegs s base M.mo ms)
    (hBR : BRegs s pb b M.n) (h6 : ConstOk M s) (h0 : AccInit M s) :
    WP isa (.block ((List.range M.n).flatMap (roundRegs M ra rb ms a b) ++
      (csubR M ((List.range M.n).map (win M.n M.n)) (win M.n M.n M.n) ++
        storesR ro ((List.range M.n).map (win M.n M.n)) o))) s fun s' => OpKeepRegs M.n ms po o s s' ∧
      wordsVal s'.mem po o M.n < m ∧
      wordsVal s'.mem po o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem pa a M.n * wordsVal s.mem pb b M.n % m := by
  obtain hacc := acc_regs_lt _ h7
  rw [WP.block_append_iff]
  refine WP.mono (roundsRegs_ok h7 hra hrb hr hms ha hb hM.mo ha8 hb8 hA.mo hM.inv hM.red M.n (Nat.le_refl _) hs hpa hpb hz
    hM.val hMR hBR h6 hB h0)
    fun s₂ ⟨⟨U, eU⟩, hT, k₂, _⟩ => ?_
  rw [accV_of_pos M s₂ hM.n0] at eU hT
  obtain nk : ∀ r ∈ [Reg.x0, .x7], r ∉ Reg.x1 :: Reg.x2 :: Reg.x3 :: acc M.n := by
    intro r hr h
    by_cases hr' : r ∈ acc M.n
    · have := hacc _ hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr h
    rcases hr with rfl | rfl <;> simp_all
  obtain hs₂ := hs.of_keeps k₂ (nk .x0 (by simp))
  obtain hpo₂ := hpo.of_keepRegs (Keeps.regs k₂) (fun h => hro (by
    simp only [List.mem_cons] at h
    rcases h with h | h | h | h <;> simp [clob, h]))
  obtain hz₂ : s₂.gpr .x7 = 0 := by rw [k₂.gpr .x7 (nk .x7 (by simp)), hz]
  obtain hmem₂ : s₂.mem = s.mem := k₂.mem
  -- The accumulator's value as `csub` sees it: its top word is zero.
  obtain hsplit := wins_split M.n M.n
  obtain hmX : m < 2 ^ (64 * M.n) := hM.val ▸ wordsVal_lt _ _ _ _
  obtain hlowlen : ((List.range M.n).map (win M.n M.n)).length = M.n := by simp
  obtain hV : regsVal s₂ ((List.range M.n).map (win M.n M.n)) +
      2 ^ (64 * M.n) * (s₂.gpr (win M.n M.n M.n)).toNat = regsVal s₂ (wins M.n M.n) := by
    rw [hsplit, regsVal_append, hlowlen]
    simp only [regsVal, Nat.mul_zero, Nat.add_zero]
    have hT' := hT
    rw [hsplit, regsVal_append, hlowlen] at hT'
    simp only [regsVal, Nat.mul_zero, Nat.add_zero] at hT'
    have : (s₂.gpr (win M.n M.n (M.n + 1))).toNat = 0 := by
      by_contra hne
      have : 2 ^ (64 * M.n) * 2 ^ 64 ≤ 2 ^ (64 * M.n) * ((s₂.gpr (win M.n M.n M.n)).toNat +
          2 ^ 64 * (s₂.gpr (win M.n M.n (M.n + 1))).toNat) :=
        Nat.mul_le_mul_left _ (by omega_using [hne])
      omega_using [hmX, hT', this]
    rw [this, Nat.mul_zero, Nat.add_zero]
  rw [WP.block_append_iff]
  obtain hlow_acc : ∀ r ∈ (List.range M.n).map (win M.n M.n), r ∈ acc M.n := fun r hr =>
    wins_sub_acc h7 M.n r (by rw [hsplit]; exact List.mem_append_left _ hr)
  refine WP.mono (csubR_ok hs₂ (M := M) (m := m) hlowlen hM.n0 h7 (fresh_low M.n h7) hM.mo
    hA.mo hz₂ (by rw [hmem₂]; exact hM.val) (by rw [hV]; exact hT)) fun s₃ ⟨e₃, k₃⟩ => ?_
  obtain hs₃ := hs₂.of_keeps k₃ (fun h => x0_not_clob M.n (csubR_keep h7 hlow_acc _ h))
  obtain hpo₃ := hpo₂.of_keepRegs (Keeps.regs k₃) (fun h => hro (csubR_keep h7 hlow_acc _ h))
  refine WP.mono (storesR_ok _ hpo₃ (o := o) (by rw [hlowlen]; omega_using [ho]) ho8 (fresh_low' M.n h7).1)
    fun s₄ ⟨e₄, k₄, O₄⟩ => ?_
  rw [hlowlen] at e₄ O₄
  refine ⟨⟨fun r hr _ => ?_, ?_, ?_, ?_, fun x hx => ?_⟩, ?_, ?_⟩
  · obtain ⟨hr₁, hr₂⟩ := not_mem_of_clob hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr₁
    rw [k₄.gpr r (by simp), k₃.gpr r (fun h => hr (csubR_keep h7 hlow_acc r h)),
      k₂.gpr r (by simp only [List.mem_cons, not_or]; exact ⟨hr₁.1, hr₁.2.1, hr₁.2.2.1, hr₂⟩)]
  · rw [k₄.rd, k₃.rd, k₂.rd]
  · rw [k₄.wr, k₃.wr, k₂.wr]
  · rw [k₄.sp, k₃.sp, k₂.sp]
  · rw [O₄ x hx, k₃.mem, hmem₂]
  · rw [e₄, e₃, hV]; exact Nat.mod_lt _ (m_pos hB)
  · rw [e₄, e₃, hV, Nat.mod_mul_mod, Nat.mul_comm, eU]
    simp only [Nat.add_mul_mod_self_right]

/-- `[ro + o] = [ra + a] [rb + b] R⁻¹ mod m`, the modulus at `x0` (`mulR_okW`). -/
theorem mulKeep_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkW M size m s.mem base) (h10 : M.n < 10) (hA : ModA M)
    {ra rb ro : Reg} {pa pb po : Addr} {sa sb so : Nat} (hpa : Ptr s ra pa sa) (hpb : Ptr s rb pb sb)
    (hpo : PtrW s ro po so) (hra : PtrOk M.n ra) (hrb : PtrOk M.n rb) (hro : ro ∉ clob M.n)
    (hr : M.red = .general) {ms : List Reg} (hms : MsOk M.n ms) (hmn : ms.length ≤ M.n) (hmd : ms.Nodup)
    (hma : ra ∉ ms) (hmb : rb ∉ ms) (hmr : ro ∉ ms)
    {o a b : Nat} (ho : o + 8 * M.n ≤ so)
    (ha : a + 8 * M.n ≤ sa) (hb : b + 8 * M.n ≤ sb) (ho8 : o % 8 = 0) (ha8 : a % 8 = 0)
    (hb8 : b % 8 = 0) (hB : wordsVal s.mem pb b M.n < m) :
    WP isa (.block (mulKeep M ra rb ro ms o a b)) s fun s' => OpKeepRegs M.n ms po o s s' ∧
      wordsVal s'.mem po o M.n < m ∧
      wordsVal s'.mem po o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem pa a M.n * wordsVal s.mem pb b M.n % m := by
  have h7 := h10
  have hsz := hM.mo
  rw [mulKeep_eq, WP.block_append_iff]
  refine WP.mono (loadsEach_ok ms hs.ptr (a := M.mo) (by omega_using [hsz, hmn]) hA.mo hmd
    (fun h => hms.x0 h)) fun s₀ ⟨l₀, k₀⟩ => ?_
  obtain hs₀ := hs.of_keeps k₀ (fun h => hms.x0 h)
  obtain hpa₀ := hpa.of_keeps k₀ hma
  obtain hpb₀ := hpb.of_keeps k₀ hmb
  obtain hpo₀ := hpo.of_keepRegs (Keeps.regs k₀) hmr
  obtain hMR₀ : MRegs s₀ base M.mo ms := fun j r hj => by rw [l₀ j r hj, k₀.mem]
  have hmem₀ : s₀.mem = s.mem := k₀.mem
  rw [WP.block_append_iff]
  refine WP.mono (setup_ok h7 hpb₀ hrb hb hb8) fun s₁ ⟨z₁, hBR₁, h6₁, h0, k₁⟩ => ?_
  obtain hacc := acc_regs_lt _ h7
  obtain hs₁ := hs₀.of_keeps k₁ (fun h => by
    simp only [List.mem_cons] at h
    rcases h with h | h | h | h | h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact (hacc _ h) (by simp))
  have hmem₁ : s₁.mem = s.mem := k₁.mem.trans hmem₀
  obtain pk : ∀ r, PtrOk M.n r → r ∉ Reg.x4 :: .x5 :: .x6 :: .x7 :: .x16 :: .x17 :: acc M.n := fun r hr h => by
    simp only [List.mem_cons] at h
    rcases h with h | h | h | h | h | h | h
    all_goals first | exact hr.acc h | exact hr.regs (by simp [h])
  obtain sub1 : ∀ r ∈ Reg.x4 :: .x5 :: .x6 :: .x7 :: .x16 :: .x17 :: acc M.n, r ∈ clob M.n := by
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with h | h | h | h | h | h | h <;> simp [clob, h]
  obtain hpa₁ := hpa₀.of_keeps k₁ (pk ra hra)
  obtain hpb₁ := hpb₀.of_keeps k₁ (pk rb hrb)
  obtain hpo₁ := hpo₀.of_keepRegs (Keeps.regs k₁) (fun h => hro (sub1 _ h))
  obtain hMR₁ : MRegs s₁ base M.mo ms := hMR₀.keep k₁.mem fun r hr => k₁.gpr r (pk r (hms.ptr r hr))
  have hB₁ : wordsVal s₁.mem pb b M.n < m := by rw [hmem₁]; exact hB
  refine WP.mono (mulTail_ok hs₁ (by rw [hmem₁]; exact hM) h7 hA hpa₁ hpb₁ hpo₁ hra hrb hro hr hms ho ha hb ho8 ha8
    hb8 hB₁ z₁ hMR₁ hBR₁ h6₁ h0) fun s' ⟨k, lt, e⟩ => ⟨⟨fun r hr hrm => ?_, ?_, ?_, ?_, fun x hx => ?_⟩, lt, ?_⟩
  · rw [k.gpr r hr hrm, k₁.gpr r (fun h => hr (sub1 r h)), k₀.gpr r hrm]
  · rw [k.rd, k₁.rd, k₀.rd]
  · rw [k.wr, k₁.wr, k₀.wr]
  · rw [k.sp, k₁.sp, k₀.sp]
  · rw [k.mem x hx, hmem₁]
  · rw [e, hmem₁]

/-- `mulKeep_ok` for `mulHeld`. -/
theorem mulHeld_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkW M size m s.mem base) (h10 : M.n < 10) (hA : ModA M)
    {ra rb ro : Reg} {pa pb po : Addr} {sa sb so : Nat} (hpa : Ptr s ra pa sa) (hpb : Ptr s rb pb sb)
    (hpo : PtrW s ro po so) (hra : PtrOk M.n ra) (hrb : PtrOk M.n rb) (hro : ro ∉ clob M.n)
    (hr : M.red = .general) {ms : List Reg} (hms : MsOk M.n ms)
    {o a b : Nat} (ho : o + 8 * M.n ≤ so)
    (ha : a + 8 * M.n ≤ sa) (hb : b + 8 * M.n ≤ sb) (ho8 : o % 8 = 0) (ha8 : a % 8 = 0)
    (hb8 : b % 8 = 0) (hB : wordsVal s.mem pb b M.n < m) (hMR : MRegs s base M.mo ms) (h6 : s.gpr .x6 = M.minv) :
    WP isa (.block (mulHeld M ra rb ro ms o a b)) s fun s' => OpKeepRegs M.n ms po o s s' ∧
      wordsVal s'.mem po o M.n < m ∧
      wordsVal s'.mem po o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem pa a M.n * wordsVal s.mem pb b M.n % m := by
  obtain hacc := acc_regs_lt _ h10
  rw [show mulHeld M ra rb ro ms o a b = ([zero7] : List Instr) ++ (loadsR rb (bRegs.take M.n) b ++
      (zeros (accClear M.n) ++ ((List.range M.n).flatMap (roundRegs M ra rb ms a b) ++
      (csubR M ((List.range M.n).map (win M.n M.n)) (win M.n M.n M.n) ++
        storesR ro ((List.range M.n).map (win M.n M.n)) o)))) by simp [mulHeld]]
  rw [WP.block_append_iff]
  refine WP.mono (zero7_ok s) fun s₀ ⟨z₀, k₀⟩ => ?_
  have htake : ∀ r ∈ bRegs.take M.n, r = .x4 ∨ r = .x5 ∨ r = .x16 ∨ r = .x17 :=
    fun r hr => bRegs_regs r (List.mem_of_mem_take hr)
  rw [WP.block_append_iff]
  refine WP.mono (loadsEach_ok _ (hpb.of_keeps k₀ (fun h => hrb.regs (by simp at h; simp [h]))) (a := b) (by
    have := List.length_take_le M.n bRegs; omega_using [hb, this]) hb8 (bRegs_take_nodup M.n)
    (fun h => by rcases htake _ h with e | e | e | e <;> exact hrb.regs (by simp [e]))) fun s₁ ⟨e₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zeros_ok s₁ (accClear M.n)) fun s₂ ⟨z₂, k₂⟩ => ?_
  -- What the three keep.
  have K : Keeps (.x4 :: .x5 :: .x7 :: .x16 :: .x17 :: acc M.n) s s₂ := by
    refine ((k₀.mono (by sub_regs)).trans (k₁.mono fun q hq => ?_)).trans (k₂.mono fun q hq => ?_)
    · rcases htake q hq with rfl | rfl | rfl | rfl <;> simp
    · simp only [List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (accClear_sub q hq)))))
  have nacc : ∀ r ∈ [Reg.x0, .x4, .x5, .x6, .x7, .x16, .x17], r ∉ acc M.n := fun r hr h => by
    have := hacc r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at this
  have ncl : ∀ r ∈ [Reg.x0, .x4, .x5, .x6, .x7, .x16, .x17], r ∉ accClear M.n :=
    fun r hr h => nacc r hr (accClear_sub r h)
  have pk : ∀ r, PtrOk M.n r → r ∉ Reg.x4 :: .x5 :: .x7 :: .x16 :: .x17 :: acc M.n := fun r hr h => by
    simp only [List.mem_cons] at h
    rcases h with h | h | h | h | h | h
    all_goals first | exact hr.acc h | exact hr.regs (by simp [h])
  have sub1 : ∀ r ∈ Reg.x4 :: .x5 :: .x7 :: .x16 :: .x17 :: acc M.n, r ∈ clob M.n := by
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with h | h | h | h | h | h <;> simp [clob, h]
  have hBR₁ : BRegs s₁ pb b M.n := fun j hj r hr => by
    rw [e₁ j r (by rw [List.getElem?_take_of_lt hj]; exact hr), k₁.mem]
  have hBR : BRegs s₂ pb b M.n := hBR₁.keep k₂.mem fun r hr =>
    k₂.gpr r (ncl r (by rcases bRegs_regs r hr with rfl | rfl | rfl | rfl <;> simp))
  have h0 : AccInit M s₂ := by
    refine ⟨fun r hr => z₂ r ?_, fun h4 => regsVal_zero fun r hr => z₂ r ?_⟩
    · rw [wins_zero_lt _ h10] at hr
      unfold accClear; split
      · exact hr
      · exact List.mem_of_mem_drop hr
    · rw [wins_zero_lt _ h10] at hr
      unfold accClear; rw [ite_eq_right h4]; exact hr
  have hm : s₂.mem = s.mem := K.mem
  have hz : s₂.gpr .x7 = 0 := by
    rw [k₂.gpr _ (ncl .x7 (by simp)), k₁.gpr _ (fun h => by
      rcases htake _ h with h | h | h | h <;> exact absurd h (by decide)), z₀]
  have x0K : Reg.x0 ∉ Reg.x4 :: .x5 :: .x7 :: .x16 :: .x17 :: acc M.n := by
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, by decide, by decide, by decide, by decide, nacc .x0 (by simp)⟩
  have x6K : Reg.x6 ∉ Reg.x4 :: .x5 :: .x7 :: .x16 :: .x17 :: acc M.n := by
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, by decide, by decide, by decide, by decide, nacc .x6 (by simp)⟩
  refine WP.mono (mulTail_ok (hs.of_keeps K x0K) (by rw [hm]; exact hM) h10 hA (hpa.of_keeps K (pk ra hra))
    (hpb.of_keeps K (pk rb hrb)) (hpo.of_keepRegs (Keeps.regs K) (fun h => hro (sub1 _ h))) hra hrb hro hr hms ho ha hb
    ho8 ha8 hb8 (by rw [hm]; exact hB) hz (hMR.keep hm fun r hr => K.gpr r (pk r (hms.ptr r hr))) hBR
    (by unfold ConstOk; rw [hr]; exact (K.gpr _ x6K).trans h6) h0)
    fun s' ⟨k, lt, e⟩ => ⟨⟨fun r hr hrm => ?_, ?_, ?_, ?_, fun x hx => ?_⟩, lt, ?_⟩
  · rw [k.gpr r hr hrm, K.gpr r (fun h => hr (sub1 r h))]
  · rw [k.rd, K.rd]
  · rw [k.wr, K.wr]
  · rw [k.sp, K.sp]
  · rw [k.mem x hx, hm]
  · rw [e, hm]

end VG.Proof.Mont.AArch64
