module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.GcmInitAvx512
public import Rind.X86_64.HashBlocks
public import Rind.X86_64.RsazAsm
@[expose] public section

/-!
# `ghash::key_powers`, proven

`key_powers_correct`: from H in the last of the table's eight rows at RDI, the
block fills the others with H^8 down to H^2. It writes those seven alone, and
its time depends on its pointer alone.

Every power is a product of two before it (`mul_spec`), so `Inv` says which are
stored and which are in registers.
-/

open VG VG.X86_64 rind.vale rind.x86_64.asm rind.x86_64.hashBlocks
open rind.x86_64.taint hiding step
open Rind.X86_64.GhashClmul (fold mul power keep keyEnter m)

namespace rind.x86_64.keyPowers

/-- The registers one product writes. -/
def scratch : List XReg := [.xmm2, .xmm3, .xmm4, .xmm5, .xmm6]

theorem mul_run {a b : XReg} (ha : a ∉ scratch) (hb : b ∉ scratch) {s : S} (hc : lo (s.vg.xmm .xmm1) = c64) :
    WP I (.block (mul a b)) s fun t =>
      Only [] scratch s t ∧ t.vg.xmm .xmm2 = mulModel (s.vg.xmm a) (s.vg.xmm b) := by
  simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
  have products : WP I (.block [Rind.X86_64.GhashClmul.x .movdqa .xmm3 a, Rind.X86_64.GhashClmul.clmul .xmm3 b 0x00,
      Rind.X86_64.GhashClmul.x .movdqa .xmm5 a, Rind.X86_64.GhashClmul.clmul .xmm5 b 0x11,
      Rind.X86_64.GhashClmul.swap .xmm4 a, Rind.X86_64.GhashClmul.x .pxor .xmm4 a,
      Rind.X86_64.GhashClmul.swap .xmm6 b, Rind.X86_64.GhashClmul.x .pxor .xmm6 b,
      Rind.X86_64.GhashClmul.clmul .xmm4 .xmm6 0x00]) s fun t =>
        Only [] [.xmm3, .xmm4, .xmm5, .xmm6] s t ∧ sums t = karaTerms (s.vg.xmm a) (s.vg.xmm b) := by
    apply start
    simp only [Rind.X86_64.GhashClmul.x, Rind.X86_64.GhashClmul.clmul, Rind.X86_64.GhashClmul.swap]
    repeat first | rw [run_x] | rw [run_nil]
    refine ⟨_, rfl, ⟨fun r hr => ?_, fun r hr => ?_, by simp⟩, ?_⟩
    · simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [hr]
    · simp only [sums, karaTerms, vg_on, xmm_bin, xmm_clmul, xmm_shuf, ite_true, reduceCtorEq, ite_false, pxor_eq,
        movdqa_eq, gcm_init_avx2.pclmul_00, gcm_init_avx2.pclmul_11, gcm_init_avx2.shuf_4e, ha, hb]
  rw [mul]
  apply WP.block_append
  refine WP.mono products fun t ⟨o, terms⟩ => ?_
  refine WP.mono (fold_run (by rw [o.xmm _ (by simp)]; exact hc)) fun u ⟨o', value⟩ =>
    ⟨⟨fun r _ => (o'.gpr r (by simp)).trans (o.gpr r (by simp)), fun r hr => ?_, o'.fixed.trans o.fixed⟩, ?_⟩
  · simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [o'.xmm r (by simp [hr]), o.xmm r (by simp [hr])]
  · rw [value, terms]
    rfl

/-- `v` is H^n, shifted, for any key whose H is in the last row of `e`'s table. -/
def Is (e : S) (n : Nat) (v : BitVec 128) : Prop :=
  ∀ H, vale.Small H → toPoly (row e.vg.mem (e.vg.gpr .rdi) 7) = shiftKey1 128 gf128ModulusLowTerms (gPower H 1) →
    toPoly v = shiftKey1 128 gf128ModulusLowTerms (gPower H n)

/-- The powers to H^n are stored, and those of `held` are in its registers. -/
structure Inv (e : S) (held : List (Nat × XReg)) (n : Nat) (s : S) : Prop where
  gpr : ∀ r, r ≠ Reg.rax → s.vg.gpr r = e.vg.gpr r
  rest : rest s = rest e
  wr : s.vg.wr = e.vg.wr
  mem : abi.Outside [⟨e.vg.gpr .rdi, 112⟩] e.vg.mem s.vg.mem
  poly : lo (s.vg.xmm .xmm1) = c64
  regs : ∀ p ∈ held, Is e p.1 (s.vg.xmm p.2)
  rows : ∀ i < n, Is e (i + 1) (row s.vg.mem (e.vg.gpr .rdi) (7 - i))

/-- `Q` holds after `is` from any state `P` holds of. -/
def Step (is : List Ins) (P Q : S → Prop) : Prop := ∀ s, P s → WP I (.block is) s Q

theorem Step.append {is js : List Ins} {P Q R : S → Prop} (h : Step is P Q) (h' : Step js Q R) : Step (is ++ js) P R :=
  fun s hs => WP.block_append (WP.mono (h s hs) h')

theorem Step.left {is : List Ins} {P Q R : S → Prop} (h : Step is P fun u => Q u ∧ R u) : Step is P Q :=
  fun s hs => WP.mono (h s hs) fun _ => And.left

section
variable {e : S} {held : List (Nat × XReg)} {n : Nat}

/-- One product makes the next power, from two in registers. -/
theorem power_step (he : Pre e) {j k : Nat} {a b : XReg} (ha : (j, a) ∈ held) (hb : (k, b) ∈ held)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hn : j + k = n + 1) {i : Nat} (hi : n + i = 7)
    (free : ∀ p ∈ held, p.2 ∉ scratch) :
    Step (power a b i) (Inv e held n) fun u => Inv e held (n + 1) u ∧ Is e (n + 1) (u.vg.xmm .xmm2) := by
  intro s h
  rw [power]
  apply WP.block_append
  refine WP.mono (mul_run (free _ ha) (free _ hb) h.poly) fun t ⟨o, value⟩ => ?_
  have tmem : t.vg.mem = s.vg.mem := congrArg (·.1) o.fixed
  have twr : t.vg.wr = e.vg.wr := (congrArg (·.2.2.1) o.fixed).trans h.wr
  have tdi : t.vg.gpr .rdi = e.vg.gpr .rdi := (o.gpr _ (by simp)).trans (h.gpr _ (by simp))
  have made : Is e (n + 1) (t.vg.xmm .xmm2) := fun H hH h1 => by
    rw [value, ← hn]
    exact gcm_init_avx512.spec_mul hH hj hk (h.regs _ ha H hH h1) (h.regs _ hb H hH h1)
  have at_ : BitVec.ofInt 64 (16 * (i : Int)) = BitVec.ofNat 64 (16 * i) := by
    rw [← BitVec.ofInt_natCast]; push_cast; rfl
  have inside : InRegions t.vg.wr (e.vg.gpr .rdi + BitVec.ofNat 64 (16 * i)) 16 := by
    rw [twr, he.wr]
    exact inRegions_sub (len := 128) ⟨_, List.mem_singleton_self _, by simp [Region.Contains]⟩ (by omega)
  have put : runBlock I [.vg (.movdquStore (m .rdi (16 * i)) .xmm2)] (on t t.vg) =
      some (on t { t.vg with mem := t.vg.mem.writeW (e.vg.gpr .rdi + BitVec.ofNat 64 (16 * i)) (t.vg.xmm .xmm2) }) := by
    have : I.exec (.vg (.movdquStore (m .rdi (16 * i)) .xmm2)) (on t t.vg) =
        some (on t { t.vg with mem := t.vg.mem.writeW (e.vg.gpr .rdi + BitVec.ofNat 64 (16 * i)) (t.vg.xmm .xmm2) }) := by
      change (t.vg.store128 (t.vg.gpr .rdi + BitVec.ofInt 64 (16 * (i : Int))) (t.vg.xmm .xmm2)).map _ = _
      rw [at_, tdi, State.store128, ite_eq_left inside]
      rfl
    rw [runBlock, this]; rfl
  refine start ⟨_, put, ⟨fun r hr => (o.gpr r (by simp)).trans (h.gpr r hr), (congrArg (·.2.2.2) o.fixed).trans h.rest, twr,
    fun a ha => ?_, ?_, fun p hp => ?_, fun j hj => ?_⟩, made⟩
  · have ha' := ha _ (List.mem_singleton_self _)
    simp only [Region.Contains] at ha'
    refine (rind.asm.write_other _ _ _ _ _ ?_).trans ((congrFun tmem a).trans (h.mem a ha))
    have : (BitVec.ofNat 64 (16 * i)).toNat = 16 * i := by rw [BitVec.toNat_ofNat]; omega
    bv_omega
  · exact (congrArg lo (o.xmm _ (by simp [scratch]))).trans h.poly
  · change Is e p.1 (t.vg.xmm p.2)
    rw [o.xmm _ (free p hp)]
    exact h.regs p hp
  · change Is e (j + 1) (row (t.vg.mem.writeW _ _) _ _)
    by_cases last : j = n
    · subst last
      rw [show 7 - j = i by omega, row, Mem.readW_writeW_self _ _ 16 _ (by decide)]
      exact made
    · rw [row, asm.readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega), tmem]
      exact h.rows j (by omega)

/-- A copy keeps the last power. -/
theorem keep_step {d : XReg} (h1 : XReg.xmm1 ≠ d) (free : ∀ p ∈ held, p.2 ≠ d) :
    Step (keep d) (fun u => Inv e held n u ∧ Is e n (u.vg.xmm .xmm2)) (Inv e ((n, d) :: held) n) := by
  rintro s ⟨h, last⟩
  apply start
  rw [keep, Rind.X86_64.GhashClmul.x, run_x, run_nil]
  refine ⟨_, rfl, ⟨h.gpr, h.rest, h.wr, h.mem, ?_, ?_, h.rows⟩⟩
  · rw [vg_on, xmm_bin, ite_eq_right h1]
    exact h.poly
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [vg_on, xmm_bin, ite_eq_left rfl, movdqa_eq]
      exact last
    · rw [vg_on, xmm_bin, ite_eq_right (free p hp)]
      exact h.regs p hp
end

theorem enter_run {e : S} (he : Pre e) : WP I (.block keyEnter) e (Inv e [(1, .xmm0)] 1) := by
  have load (d : Nat) {z : Int} (hz : z = d) (hd : d + 8 ≤ 128) (g : VG.X86_64.State) (is : List Ins) (hg : g.gpr .rdi = e.vg.gpr .rdi)
      (hr : g.rd = e.vg.rd) (hw : g.wr = e.vg.wr) (hm : g.mem = e.vg.mem) :
      runBlock I (.vg (.mov .rax (.mem (m .rdi z))) :: is) (on e g) =
        runBlock I is (on e (g.setReg .rax (e.vg.mem.readW (e.vg.gpr .rdi + BitVec.ofNat 64 d) 64))) := by
    have inside : InRegions (g.rd ++ g.wr) (g.gpr .rdi + BitVec.ofNat 64 d) 8 := by
      rw [hr, hw, hg, he.wr]
      exact inRegions_sub (len := 128) ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by simp [Region.Contains]⟩ hd
    have : I.exec (.vg (.mov .rax (.mem (m .rdi z)))) (on e g) =
        some (on e (g.setReg .rax (e.vg.mem.readW (e.vg.gpr .rdi + BitVec.ofNat 64 d) 64))) := by
      change ((g.load64 (g.gpr .rdi + BitVec.ofInt 64 z)).map _).map _ = _
      rw [hz, BitVec.ofInt_natCast, State.load64, ite_eq_left inside, hm, hg]
      rfl
    rw [runBlock, this]; rfl
  have joined (u v : BitVec 64) : XBinOp.eval .punpcklqdq ((0 : BitVec 64) ++ u) ((0 : BitVec 64) ++ v) = v ++ u := by
    change lo ((0 : BitVec 64) ++ v) ++ lo ((0 : BitVec 64) ++ u) = v ++ u
    rw [lo_append, lo_append]
  have words : row e.vg.mem (e.vg.gpr .rdi) 7 = e.vg.mem.readW (e.vg.gpr .rdi + BitVec.ofNat 64 120) 64 ++
      e.vg.mem.readW (e.vg.gpr .rdi + BitVec.ofNat 64 112) 64 := by
    rw [row, rsaz.readW128_words, BitVec.add_assoc]; rfl
  apply start
  simp only [keyEnter, Rind.X86_64.GhashClmul.x]
  rw [run_imm, run_x, load 112 (z := 112) rfl (by decide) _ _ ?_ ?_ ?_ ?_, run_x, load 120 (z := 120) rfl (by decide) _ _ ?_ ?_ ?_ ?_,
    run_x, run_x, run_nil]
  any_goals rfl
  refine ⟨_, rfl, ⟨fun r hr => ?_, rfl, rfl, fun _ _ => rfl, ?_, fun p hp => ?_, fun i hi => ?_⟩⟩
  · simp [hr]
  · have : lo ((0 : BitVec 64) ++ 0xc200000000000000#64) = c64 := lo_append _ _
    simpa using this
  · obtain rfl := List.mem_singleton.mp hp
    refine Eq.mpr (congrArg (Is e 1) ?_) fun H _ h1 => h1
    rw [words, ← joined]
    simp
  · obtain rfl : i = 0 := by omega
    exact fun H _ h1 => h1

theorem run {e : S} (he : Pre e) : WP I Rind.X86_64.GhashClmul.keyPowers e (Post e) := by
  have h : Step keyEnter (· = e) (Inv e [(1, .xmm0)] 1) := by
    rintro s hs; subst hs; exact enter_run he
  have h := h.append (power_step he (j := 1) (k := 1) (a := .xmm0) (b := .xmm0) (i := 6)
    (by simp) (by simp) (by decide) (by decide) rfl rfl (by decide))
  have h := h.append (keep_step (d := .xmm7) (by decide) (by decide))
  have h := h.append (power_step he (j := 2) (k := 1) (a := .xmm7) (b := .xmm0) (i := 5)
    (by simp) (by simp) (by decide) (by decide) rfl rfl (by decide))
  have h := h.append (keep_step (d := .xmm8) (by decide) (by decide))
  have h := h.append (power_step he (j := 2) (k := 2) (a := .xmm7) (b := .xmm7) (i := 4)
    (by simp) (by simp) (by decide) (by decide) rfl rfl (by decide))
  have h := h.append (keep_step (d := .xmm9) (by decide) (by decide))
  have h := h.append (power_step he (j := 4) (k := 1) (a := .xmm9) (b := .xmm0) (i := 3)
    (by simp) (by simp) (by decide) (by decide) rfl rfl (by decide)).left
  have h := h.append (power_step he (j := 4) (k := 2) (a := .xmm9) (b := .xmm7) (i := 2)
    (by simp) (by simp) (by decide) (by decide) rfl rfl (by decide)).left
  have h := h.append (power_step he (j := 4) (k := 3) (a := .xmm9) (b := .xmm8) (i := 1)
    (by simp) (by simp) (by decide) (by decide) rfl rfl (by decide)).left
  have h := h.append (power_step he (j := 4) (k := 4) (a := .xmm9) (b := .xmm9) (i := 0)
    (by simp) (by simp) (by decide) (by decide) rfl rfl (by decide)).left
  exact WP.mono (h e rfl) fun u hu => ⟨hu.gpr, hu.rest, hu.mem, fun H hH h1 i hi => hu.rows i (by omega) H hH h1⟩

/-! ## Constant time -/

set_option maxRecDepth 100000 in
theorem checked : (check [] Rind.X86_64.GhashClmul.keyPowers (entry [.rdi])).isSome = true := by decide +kernel

theorem constant_time : ConstantTime I Pre Public Rind.X86_64.GhashClmul.keyPowers := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp checked
  intro s₁ s₂ t₁ t₂ s₁' s₂' _ _ hp e₁ e₂
  refine constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial ?_ e₁ e₂
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide),
    fun hf => absurd hf (by decide), fun _ hn => absurd hn (by simp)⟩ rfl
  cases r <;> first | exact hp | exact absurd hr (by decide)

/-- A state Rust can enter with, all of its memory zero. -/
def initial : S where
  vg := {
    gpr := fun _ => 0
    cf := none, zf := none, of := none, sf := none
    mem := fun _ => 0
    rd := []
    wr := [⟨0, 128⟩] }
  lo := 0

theorem key_powers_correct :
    (∀ s, Pre s → ∃ t u, Exec I Rind.X86_64.GhashClmul.keyPowers s t u ∧ Post s u) ∧
      ConstantTime I Pre Public Rind.X86_64.GhashClmul.keyPowers ∧ ∃ s, Pre s :=
  ⟨fun _ h => run h, constant_time, initial, rfl, rfl⟩

/-- info: 'rind.x86_64.keyPowers.key_powers_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms key_powers_correct

end rind.x86_64.keyPowers
