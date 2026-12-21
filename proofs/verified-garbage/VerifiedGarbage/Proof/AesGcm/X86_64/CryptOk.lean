module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Crypt
public import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
import VerifiedGarbage.Proof.AesGcm.X86_64.Ghash1
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.AesGcm.X86_64.Flush
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# AES-GCM on x86-64: `crypt`

Untrusted: everything here is checked by Lean (see `Crypt.lean`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt aesWith)
open VG.Proof.Gcm (Ctr xorKs)

/-- `[D, D + j)` and `[D + j, D + n)` are apart. -/
theorem split_disj {D : Addr} {j n : Nat} (hj : j ≤ n) (hn : n < 2 ^ 64) :
    (⟨D, j⟩ : Region).Disjoint ⟨D + BitVec.ofNat 64 j, n - j⟩ := by
  have := Offset.disjoint D (d := 0) (n := j) (e := j) (k := n - j) (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  simpa using this

/-- The bytes done so far and the next ones. -/
theorem done_append {m m₀ : Mem} {ciph : Block → Block} {icb : Block} {P : Nat} {D : Addr} {j l : Nat}
    (h₁ : bytesAt m D j = xorKs ciph icb P (bytesAt m₀ D j))
    (h₂ : bytesAt m (D + BitVec.ofNat 64 j) l = xorKs ciph icb (P + j) (bytesAt m₀ (D + BitVec.ofNat 64 j) l)) :
    bytesAt m D (j + l) = xorKs ciph icb P (bytesAt m₀ D (j + l)) := by
  rw [bytesAt_add, bytesAt_add, Proof.Gcm.xorKs_append, h₁, h₂, length_bytesAt]

/-- The bytes done so far, and the next ones from `X`. -/
theorem done_appendQ {m m₀ : Mem} {ciph : Block → Block} {icb : Block} {P : Nat} {D : Addr} {j l : Nat}
    {X : List Byte} (h₁ : bytesAt m D j = xorKs ciph icb P (bytesAt m₀ D j))
    (h₂ : bytesAt m (D + BitVec.ofNat 64 j) l = xorKs ciph icb (P + j) X) :
    bytesAt m D (j + l) = xorKs ciph icb P (bytesAt m₀ D j ++ X) := by
  rw [bytesAt_add, Proof.Gcm.xorKs_append, h₁, h₂, length_bytesAt]

/-- The regions `crypt` writes, with `sc` bytes of `vg_aes_ctr32`'s working
space at `W + 512` (`crFrame` with all 2048). -/
abbrev crFrameS (St W SP D : Addr) (n sc : Nat) : List Region :=
  [⟨D, n⟩, ⟨St + BitVec.ofNat 64 48, 32⟩, ⟨W + BitVec.ofNat 64 512, sc⟩, below SP 8]

/-- A call of `vg_aes_ctr32` with working space at `S`, without it. -/
theorem CtrCall.noScr {s : State} {K C D S : Addr} {R n : Nat} (h : CtrCall s K C D S R n) :
    CtrCallF s K C D S R n :=
  ⟨h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r9, h.rounds, h.wrap, h.kc, h.kd, h.cd, h.stkK, h.stkC, h.stkD,
    fun a m ⟨r, hr, hc⟩ => h.reads a m ⟨r, by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp, hc⟩,
    fun a m ⟨r, hr, hc⟩ => h.writes a m ⟨r, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp, hc⟩⟩

/-- How `crypt` calls `v`'s `vg_aes_ctr32`: what `ctr_call` leaves, writing
only `sc` bytes of the working space at `S`: all 2048 (`CrCallP.base`), or,
for an implementation that never touches it, none (`CrCallP.free`). -/
def CrCallP (v : GcmImpl) (sc : Nat) : Prop :=
  ∀ {s : State} {K C D S : Addr} {R n : Nat}, CtrCall s K C D S R n →
    WP isa (.call v.ctr.callee.name v.ctr.callee.code) s fun s' => CtrPost s K C D S R n s' ∧
      Frame [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, sc⟩, below (s.gpr .rsp) 8] s.mem s'.mem

theorem CrCallP.base (v : GcmImpl) : CrCallP v 2048 := fun h =>
  WP.mono (ctr_call v.ctr h) fun _ g => ⟨g, g.frame⟩

theorem CrCallP.free (v : GcmImpl) (f : Proof.Aes.X86_64.Ctr32Free v.ctr.callee) : CrCallP v 0 := fun h => by
  obtain ⟨t₁, s₁, e₁, q₁⟩ := ctr_call v.ctr h
  obtain ⟨t₂, s₂, e₂, q₂⟩ := ctr_callF v.ctr f h.noScr
  obtain ⟨_, rfl⟩ := Exec.det e₁ e₂
  refine ⟨t₁, s₁, e₁, q₁, q₂.frame.sub fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
  · exact ⟨_, by simp, fun _ h => h⟩
  · exact ⟨_, by simp, fun _ h => h⟩


/-! ## What callees leave in the scratch of the whole blocks

`KeepZ W z m m'`: from `m` to `m'`, the bytes of `W` from 512 on (where
callees that need working space are given theirs, past the first 64 bytes of
the whole blocks function's `scratch`) at the offsets `z` says are zero, and
the others are as they were. -/

/-- The bytes of `W` from 512 on: zero at the offsets `z` says, else as in `m`. -/
def KeepZ (W : Addr) (z : Nat → Bool) (m m' : Mem) : Prop :=
  ∀ d, 512 ≤ d → d < 2560 → m' (W + BitVec.ofNat 64 d) = if z d then 0 else m (W + BitVec.ofNat 64 d)

/-- `z` where `b`, else nothing. -/
def zIf (b : Bool) (z : Nat → Bool) : Nat → Bool := fun d => b && z d

/-- No offset. -/
def zNo : Nat → Bool := fun _ => false

theorem KeepZ.refl (W : Addr) (m : Mem) : KeepZ W zNo m m := fun _ _ _ => rfl

theorem KeepZ.of_eq {W : Addr} {m m' : Mem} (h : m' = m) : KeepZ W zNo m m' := fun _ _ _ => by rw [h]; rfl

theorem KeepZ.trans {W : Addr} {z₁ z₂ : Nat → Bool} {m₁ m₂ m₃ : Mem} (h₁ : KeepZ W z₁ m₁ m₂) (h₂ : KeepZ W z₂ m₂ m₃) :
    KeepZ W (fun d => z₁ d || z₂ d) m₁ m₃ := fun d a b => by
  rw [h₂ d a b, h₁ d a b]
  show _ = if (z₁ d || z₂ d) = true then 0 else _
  cases z₁ d <;> cases z₂ d <;> rfl

theorem KeepZ.congr {W : Addr} {z z' : Nat → Bool} {m m' : Mem} (h : KeepZ W z m m') (e : ∀ d, z d = z' d) :
    KeepZ W z' m m' := fun d a b => by rw [h d a b, e d]

theorem KeepZ.of_frame {W : Addr} {rs : List Region} {m m' : Mem} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (⟨W + BitVec.ofNat 64 512, 2048⟩ : Region).Disjoint r) : KeepZ W zNo m m' := fun d a b => by
  show m' _ = m _
  exact hf _ fun r hr hc => hd r hr _ (by
    show ((W + BitVec.ofNat 64 d) - (W + BitVec.ofNat 64 512)).toNat + 1 ≤ 2048
    rw [Offset.sub_toNat W a (by omega)]
    omega) hc

theorem zIf_false (z : Nat → Bool) : zIf false z = zNo := rfl

theorem zIf_true (z : Nat → Bool) : zIf true z = z := rfl

theorem crypt_zcond {j n : Nat} (hj : j ≤ n) (z : Nat → Bool) (d : Nat) :
    (zNo d || zIf (!decide ((n - j) / 16 = 0)) z d ||
      zIf (!decide (n - (j + 16 * ((n - j) / 16)) = 0)) z d) = zIf (decide (j < n)) z d := by
  simp only [zNo, zIf, Bool.false_or]
  cases z d
  · simp
  · simp only [Bool.and_true]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega

/-- How `crypt` calls `v`'s `vg_aes_ctr32` with working space at `W + 512`
(`CrCallP`), and what it leaves from `W + 512` (`KeepZ W z`). -/
def CrCallZ (v : GcmImpl) (sc : Nat) (z : Nat → Bool) : Prop :=
  ∀ {s : State} {K C D W : Addr} {R n : Nat}, CtrCall s K C D (W + BitVec.ofNat 64 512) R n →
    WP isa (.call v.ctr.callee.name v.ctr.callee.code) s fun s' => CtrPost s K C D (W + BitVec.ofNat 64 512) R n s' ∧
      Frame [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨W + BitVec.ofNat 64 512, sc⟩, below (s.gpr .rsp) 8] s.mem s'.mem ∧
      KeepZ W z s.mem s'.mem

/-- The head `crypt` takes from the rest of the keystream block (`headLen`). -/
def crHead (P n : Nat) : Nat := if P % 16 = 0 then 0 else min (16 - P % 16) n

section
variable (v : GcmImpl) {Ctx St W SP : Addr} (L : Lay Ctx St W SP)
include L

omit L in
/-- The rest of the keystream block, and what it writes. -/
theorem cryptHead_okF {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {s : State}
    (h : CrIn Ctx St W SP R icb P D n s) (hn : n ≠ 0) (hP : P % 16 ≠ 0) :
    WP isa cryptHead s fun s' => CrMid Ctx St W SP R icb P D n s.mem (min (16 - P % 16) n) s' ∧
      Frame [⟨D, n⟩] s.mem s'.mem := by
  obtain hlt : P % 16 < 16 := Nat.mod_lt _ (by decide)
  have hn' := h.data.ok.lt
  have he := h.env
  refine WP.seq (WP.mono (minLen_ok s h.rbx h.rbp (by omega_arith) hn') fun s₁ ⟨hcx, hg, hm, hrd, hwr⟩ => ?_)
  generalize hk : min (16 - P % 16) n = k at hcx ⊢
  obtain hk1 : 1 ≤ k := by omega_arith
  obtain hk16 : P % 16 + k ≤ 16 := by omega_arith
  obtain hkn : k ≤ n := by omega_arith
  obtain ⟨s₂, run₂, hdi, hsi, hg₂, hm₂, hrd₂, hwr₂⟩ : ∃ s₂, runBlock isa [.mov .rdi (.reg .r12),
      .mov .rsi (.reg .r14), .alu .add .rsi (.reg .rbx), .alu .add .rsi (imm 64)] s₁ = some s₂ ∧
      s₂.gpr .rdi = D ∧ s₂.gpr .rsi = St + BitVec.ofNat 64 (64 + P % 16) ∧
      (∀ r, r ≠ .rdi → r ≠ .rsi → s₂.gpr r = s₁.gpr r) ∧ s₂.mem = s₁.mem ∧ s₂.rd = s₁.rd ∧
      s₂.wr = s₁.wr := by
    refine ⟨_, by xrun [], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, hg _ (by decide : Reg.r12 ≠ .rcx), h.r12]
    · simp only [gpr_setReg, gpr_arithFlags, ite_true, ite_false, reduceCtorEq,
        hg _ (by decide : Reg.r14 ≠ .rcx), hg _ (by decide : Reg.rbx ≠ .rcx), he.r14, h.rbx,
        add_ofNat_assoc, Nat.add_comm]
    · intro r h₁ h₂; simp [gpr_setReg, h₁, h₂]
    all_goals rfl
  refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
  obtain lp : LoopPre s₂ (St + BitVec.ofNat 64 (64 + P % 16)) D k := by
    refine ⟨hsi, hdi, by rw [hg₂ _ (by decide) (by decide), hcx], hk1, by omega_arith, ?_, ?_, ?_⟩
    · rw [hrd₂, hwr₂, hrd, hwr]; exact covers_left (he.perm.stC (by omega_arith))
    · rw [hwr₂, hwr]; exact (h.data.take hkn).wr
    · exact ((h.data.take hkn).ok.st.sub_right (Lay.stSub (by omega_arith))).symm
  refine WP.seq (WP.mono (xorLoop_ok s₂ lp) fun s₃ ⟨hm₃, hg₃, hrd₃, hwr₃⟩ => ?_)
  rw [hm₂, hm] at hm₃
  rw [hrd₂, hrd] at hrd₃
  rw [hwr₂, hwr] at hwr₃
  obtain hreg : ∀ r, r ≠ .rax → r ≠ .r10 → r ≠ .r11 → r ≠ .rdi → r ≠ .rsi → r ≠ .rcx → s₃.gpr r = s.gpr r :=
    fun r a b c d e f => by rw [hg₃ r a b c, hg₂ r d e, hg r f]
  obtain h3rcx : s₃.gpr .rcx = BitVec.ofNat 64 k := by
    rw [hg₃ _ (by decide) (by decide) (by decide), hg₂ _ (by decide) (by decide), hcx]
  obtain hxl := length_xorBytes s.mem D (St + BitVec.ofNat 64 (64 + P % 16)) k
  obtain fw : Frame [⟨D, k⟩] s.mem s₃.mem := by rw [hm₃]; exact writeBytes_frame' _ hxl
  obtain hdisjst : ∀ r ∈ [(⟨D, k⟩ : Region)], (⟨St + BitVec.ofNat 64 48, 16⟩ : Region).Disjoint r ∧
      (⟨St + BitVec.ofNat 64 64, 16⟩ : Region).Disjoint r := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨((h.data.take hkn).ok.st.sub_right (Lay.stSub (by decide))).symm,
      ((h.data.take hkn).ok.st.sub_right (Lay.stSub (by decide))).symm⟩
  obtain ⟨s₄, run₄, h12, hbp, hg₄, hm₄, hrd₄, hwr₄⟩ : ∃ s₄, runBlock isa
      [.alu .add .r12 (.reg .rcx), .alu .sub .rbp (.reg .rcx)] s₃ = some s₄ ∧
      s₄.gpr .r12 = D + BitVec.ofNat 64 k ∧ s₄.gpr .rbp = BitVec.ofNat 64 (n - k) ∧
      (∀ r, r ≠ .r12 → r ≠ .rbp → s₄.gpr r = s₃.gpr r) ∧ s₄.mem = s₃.mem ∧
      s₄.rd = s₃.rd ∧ s₄.wr = s₃.wr := by
    obtain e12 := hreg .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ebp := hreg .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨_, by xrun [], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, e12, h3rcx, h.r12]
    · simp [gpr_setReg, ebp, h3rcx, h.rbp, ofNat_sub hkn hn']
    · intro r h₁ h₂; simp [gpr_setReg, h₁, h₂]
    all_goals rfl
  refine WP.of_runBlock ⟨s₄, run₄, ?_, by
    rw [hm₄]; exact fw.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix hkn⟩⟩
  obtain he₄ : Env Ctx St W SP s₄ := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      rw [hg₄ _ (by decide) (by decide),
        hreg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (hrd₄.trans hrd₃) (hwr₄.trans hwr₃)
  obtain hc₄ : ciphOf s₄.mem Ctx R = ciphOf s.mem Ctx R := by
    rw [hm₄]; exact ciph_frame fw (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (h.data.take hkn).ctx) h.rounds.2
  refine ⟨he₄, hkn, h12, hbp, h.data.of_eq (hrd₄.trans hrd₃) (hwr₄.trans hwr₃), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm₄]; exact rounds_frame fw (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ((h.data.take hkn).ok.w.sub_right (Lay.wSub (by decide))).symm) h.rounds
  · intro hc₀
    rw [hm₄]
    refine (hc₀.head hP hk16).congr (blockAt_frame fw fun r hr => (hdisjst r hr).1)
      (blockAt_frame fw fun r hr => (hdisjst r hr).2)
  · intro hc₀
    obtain e := bytesAt_writeBytes_self s.mem D (xorBytes s.mem D (St + BitVec.ofNat 64 (64 + P % 16)) k)
      (by rw [hxl]; omega_arith)
    rw [hxl] at e
    rw [hm₄, hm₃, e, xorBytes]
    have := Proof.Gcm.ctr_head hc₀ hP (d := bytesAt s.mem D k) (by rw [length_bytesAt]; exact hk16)
    rw [length_bytesAt, add_ofNat_assoc] at this
    exact this
  · rw [hm₄]
    exact bytesAt_frame fw (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact (split_disj hkn hn').symm) (by omega_arith)
  · by_cases hkk : k = n
    · left; omega_arith
    · right; omega_arith
  · rw [hm₄]; exact fw.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., Region.sub_prefix hkn⟩

omit L in
/-- The rest of the keystream block. -/
theorem cryptHead_ok {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {s : State}
    (h : CrIn Ctx St W SP R icb P D n s) (hn : n ≠ 0) (hP : P % 16 ≠ 0) :
    WP isa cryptHead s (CrMid Ctx St W SP R icb P D n s.mem (min (16 - P % 16) n)) :=
  WP.mono (cryptHead_okF h hn hP) fun _ h => h.1

omit L in
/-- The arguments of a call of `vg_aes_ctr32`, from `W + 176` and the state. -/
theorem ctrArgs_ok {R : Nat} {s : State} (he : Env Ctx St W SP s) (hR : RoundsAt s.mem W R) :
    ∃ s', runBlock isa (([.mov .rdi (.reg .r13), .mov .rsi (.mem (at_ .r15 roundsO))] : List Instr) ++ ptr .rdx .r14 48 ++
        ptr .r9 .r15 scrO) s = some s' ∧
      s'.gpr .rdi = Ctx ∧ s'.gpr .rsi = BitVec.ofNat 64 R ∧ s'.gpr .rdx = St + BitVec.ofNat 64 48 ∧
      s'.gpr .r9 = W + BitVec.ofNat 64 512 ∧
      (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .r9 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain h13 := he.r13; have h14 := he.r14; have h15 := he.r15
  obtain r₁ := he.perm.wR (show 176 + 8 ≤ 2560 by decide)
  refine ⟨_, by xrun [h15, r₁], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gpr_setReg, h13]
  · simp [gpr_setReg, hR.1]
  · simp [gpr_setReg, h14]
  · simp [gpr_setReg, h15]
  · intro r a b c d; simp [gpr_setReg, a, b, c, d]
  all_goals rfl

/-- The arguments of `cryptWhole`'s call of `vg_aes_ctr32`. -/
theorem cwCall_of {R : Nat} {D : Addr} {n j nb : Nat} {s₂ : State} (he₂ : Env Ctx St W SP s₂)
    (hd : DataW Ctx St W SP s₂ D n) (hj : j ≤ n) (h16 : 16 * nb ≤ n - j) (hR : R = 10 ∨ R = 12 ∨ R = 14)
    (hdi : s₂.gpr .rdi = Ctx) (hsi : s₂.gpr .rsi = BitVec.ofNat 64 R) (hdx : s₂.gpr .rdx = St + BitVec.ofNat 64 48)
    (hcx : s₂.gpr .rcx = D + BitVec.ofNat 64 j) (h8 : s₂.gpr .r8 = BitVec.ofNat 64 nb)
    (h9 : s₂.gpr .r9 = W + BitVec.ofNat 64 512) :
    CtrCall s₂ Ctx (St + BitVec.ofNat 64 48) (D + BitVec.ofNat 64 j) (W + BitVec.ofNat 64 512) R nb := by
  obtain hdj := (hd.drop hj).take (k := 16 * nb) h16
  have hk := he₂.rsp
  refine ⟨hdi, hsi, hdx, hcx, h8, h9, hR, hdj.ok.wrap,
    (L.cs.sub_left (Region.sub_prefix (by decide))).sub_right (Lay.stSub (by decide)),
    hdj.ctx.sub_left (Region.sub_prefix (by decide)),
    L.cw'.sub_left (Region.sub_prefix (by decide)) |>.sub_right (Lay.wSub (by decide)),
    (hdj.ok.st.sub_right (Lay.stSub (by decide))).symm, L.st_w (by decide) (.inr ⟨by decide, by decide⟩),
    hdj.ok.w.sub_right (Lay.wSub (by decide)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]; exact L.kc.sub_right (Region.sub_prefix (by decide))
  · rw [hk]; exact L.stk_st (by decide)
  · rw [hk]; exact hdj.ok.stk
  · rw [hk]; exact L.stk_w (by decide)
  · refine covers_cons ?_ (covers_cons (covers_left (he₂.perm.stC (by decide))) (covers_cons ?_
      (covers_left (he₂.perm.wC (by decide)))))
    · exact fun a m' ⟨r, hr, hc'⟩ => by
        simp only [List.mem_singleton] at hr; subst hr
        exact he₂.perm.ctx a m' ⟨_, List.mem_singleton_self _, by simp only [Region.Contains] at hc' ⊢; omega_arith⟩
    · exact covers_left hdj.wr
  · exact covers_cons (he₂.perm.stC (by decide)) (covers_cons hdj.wr (he₂.perm.wC (by decide)))

/-- Whole blocks, with the call of `vg_aes_ctr32` `C`, and what they write. -/
theorem cryptWhole_okP {sc : Nat} (C : CrCallP v sc) {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat}
    {m₀ : Mem} {j : Nat} {s : State}
    (h : CrMid Ctx St W SP R icb P D n m₀ j s) (hc : ciphOf s.mem Ctx R = ciphOf m₀ Ctx R) :
    WP isa (cryptWhole v.callees) s fun s' => CrMid Ctx St W SP R icb P D n m₀ (j + 16 * ((n - j) / 16)) s' ∧
      Frame (crFrameS St W SP D n sc) s.mem s'.mem := by
  have hn' := h.data.ok.lt
  have he := h.env
  obtain ⟨s₁, run₁, hcx, h8, h12, hbp, hzf, hg₁, hm₁, hrd₁, hwr₁⟩ :=
    wholeSplit_ok .rcx .r8 (.inr ⟨rfl, rfl⟩) hn' h.le h.r12 h.rbp
  generalize hnb : (n - j) / 16 = nb at *
  obtain h16 : 16 * nb ≤ n - j := by omega_arith
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  obtain he₁ : Env Ctx St W SP s₁ := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₁ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    hrd₁ hwr₁
  obtain hd₁ : DataW Ctx St W SP s₁ D n := h.data.of_eq hrd₁ hwr₁
  refine WP.ite (decide (nb = 0)) (eval_e hzf) (fun ht => ?_) (fun hf => ?_)
  · have h0 : nb = 0 := by simpa using ht
    subst h0
    simp only [Nat.mul_zero, Nat.add_zero]
    refine WP.block_nil ⟨⟨he₁, h.le, by rw [h12]; rfl, by rw [hbp]; rfl, hd₁, by rw [hm₁]; exact h.rounds,
      fun hc₀ => by rw [hm₁]; exact h.ctr hc₀, fun hc₀ => by rw [hm₁]; exact h.done hc₀, by rw [hm₁]; exact h.rest, h.whole,
      by rw [hm₁]; exact h.frame⟩, by rw [hm₁]; exact Frame.refl _ _⟩
  · have h0 : nb ≠ 0 := by simpa using hf
    obtain hw : (P + j) % 16 = 0 := h.whole.resolve_left (by omega_arith)
    obtain hdj := (h.data.drop h.le).take (k := 16 * nb) h16
    obtain ⟨s₂, run₂, hdi, hsi, hdx, h9, hg₂, hm₂, hrd₂, hwr₂⟩ := ctrArgs_ok he₁ (by rw [hm₁]; exact h.rounds)
    refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
    obtain he₂ : Env Ctx St W SP s₂ := he₁.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact hg₂ _ (by decide) (by decide) (by decide) (by decide))
      hrd₂ hwr₂
    have hk := he₂.rsp
    obtain hcall := cwCall_of L he₂ (hd₁.of_eq hrd₂ hwr₂) h.le h16 h.rounds.2 hdi hsi hdx
      (by rw [hg₂ _ (by decide) (by decide) (by decide) (by decide), hcx])
      (by rw [hg₂ _ (by decide) (by decide) (by decide) (by decide), h8]) h9
    refine WP.mono (C hcall) fun s₃ ⟨g, gF⟩ => ?_
    obtain gout := g.out; have gctr := g.ctr; have gframe := g.frame
    rw [hm₂, hm₁] at gout gctr gframe gF
    obtain hcw := fun hc₀ => Proof.Gcm.ctr_whole (h.ctr hc₀) hw (m' := s₃.mem) (dp := D + BitVec.ofNat 64 j)
      (nb := nb) (by rw [gout, ← hc]) gctr
    refine ⟨?_, gF.sub fun r hr => ?_⟩
    rotate_left
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.sub_prefix (by decide)⟩
      · exact ⟨_, List.mem_cons_self .., (Offset.sub_base D (by omega_arith))⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun _ h => h⟩
      · rw [hk]; exact ⟨_, by simp, fun _ h => h⟩
    refine ⟨he₂.of_saved g.saved g.rd g.wr, by omega_arith, ?_, ?_, hd₁.of_eq (g.rd.trans hrd₂) (g.wr.trans hwr₂),
      ?_, ?_, ?_, ?_, .inr (by omega_arith), ?_⟩
    · rw [g.saved _ (by decide), hg₂ _ (by decide) (by decide) (by decide) (by decide), h12]
    · rw [g.saved _ (by decide), hg₂ _ (by decide) (by decide) (by decide) (by decide), hbp]
    · refine rounds_frame gframe (fun r hr => ?_) h.rounds
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (L.st_w (by decide) (.inr ⟨by decide, by decide⟩)).symm
      · exact (hdj.ok.w.sub_right (Lay.wSub (by decide))).symm
      · exact L.w_w (.inl (by decide)) (by decide) (by decide)
      · rw [hk]; exact (L.stk_w (by decide)).symm
    · intro hc₀; rw [← Nat.add_assoc]; exact (hcw hc₀).2
    · -- The bytes done.
      intro hc₀
      obtain hj16 : bytesAt s₃.mem (D + BitVec.ofNat 64 j) (16 * nb) =
          xorKs (ciphOf m₀ Ctx R) icb (P + j) (bytesAt m₀ (D + BitVec.ofNat 64 j) (16 * nb)) := by
        rw [(hcw hc₀).1]
        congr 1
        obtain e := congrArg (List.take (16 * nb)) h.rest
        rwa [show n - j = 16 * nb + (n - j - 16 * nb) by omega_arith, bytesAt_add, bytesAt_add,
          List.take_left' (length_bytesAt _ _ _), List.take_left' (length_bytesAt _ _ _)] at e
      obtain hjd : bytesAt s₃.mem D j = bytesAt s.mem D j := bytesAt_frame gframe (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact (h.data.take h.le).ok.st.sub_right (Lay.stSub (by decide))
        · exact split_disj (D := D) (j := j) (n := n) h.le hn' |>.sub_right (Region.sub_prefix (by omega_arith))
        · exact (h.data.take h.le).ok.w.sub_right (Lay.wSub (by decide))
        · rw [hk]; exact (h.data.take h.le).ok.stk.symm) (by omega_arith)
      exact done_append (hjd.trans (h.done hc₀)) hj16
    · -- The bytes left.
      obtain hdis : ∀ r ∈ [⟨St + BitVec.ofNat 64 48, 16⟩, ⟨D + BitVec.ofNat 64 j, 16 * nb⟩,
          ⟨W + BitVec.ofNat 64 512, 2048⟩, below (s₂.gpr .rsp) 8],
          (⟨D + BitVec.ofNat 64 (j + 16 * nb), n - (j + 16 * nb)⟩ : Region).Disjoint r := by
        obtain hrest := (h.data.drop (k := j + 16 * nb) (by omega_arith))
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact hrest.ok.st.sub_right (Lay.stSub (by decide))
        · rw [← add_ofNat_assoc]
          have := split_disj (D := D + BitVec.ofNat 64 j) (j := 16 * nb) (n := n - j) h16 (by omega_arith)
          rw [show n - j - 16 * nb = n - (j + 16 * nb) by omega_arith] at this
          exact this.symm
        · exact hrest.ok.w.sub_right (Lay.wSub (by decide))
        · rw [hk]; exact hrest.ok.stk.symm
      rw [bytesAt_frame gframe hdis (by omega_arith)]
      obtain e := congrArg (List.drop (16 * nb)) h.rest
      obtain e₂ : ∀ m : Mem, (bytesAt m (D + BitVec.ofNat 64 j) (n - j)).drop (16 * nb) =
          bytesAt m (D + BitVec.ofNat 64 (j + 16 * nb)) (n - (j + 16 * nb)) := fun m => by
        rw [show n - j = 16 * nb + (n - (j + 16 * nb)) by omega_arith, bytesAt_add,
          List.drop_left' (length_bytesAt _ _ _), add_ofNat_assoc]
      simpa only [e₂] using e
    · refine h.frame.trans (gframe.sub fun r hr => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.sub_prefix (by decide)⟩
      · exact ⟨_, List.mem_cons_self .., (Offset.sub_base D (by omega_arith))⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun _ h => h⟩
      · rw [hk]; exact ⟨_, by simp, fun _ h => h⟩

/-- The last bytes, with a new keystream block, read at `Q` (`TailSrc`: in
place, `D + j`). -/
theorem cryptTailG_okP (to : Bool) {sc : Nat} (C : CrCallP v sc) {R : Nat} {icb : Block} {P : Nat} {D : Addr}
    {n : Nat} {m₀ : Mem} {j : Nat} {s : State} {Q : Addr}
    (h : CrMid Ctx St W SP R icb P D n m₀ j s) (hj : n - j < 16) (hc : ciphOf s.mem Ctx R = ciphOf m₀ Ctx R)
    (hq : TailSrc to St W SP s m₀ D j n Q) :
    WP isa (cryptTailG v.callees to) s fun s' => CrOutQ Ctx St W SP R icb P D n m₀ Q j s' ∧
      Frame (crFrameS St W SP D n sc) s.mem s'.mem := by
  have hn' := h.data.ok.lt
  have he := h.env
  obtain ⟨s₁, run₁, hzf, hg₁, hm₁, hrd₁, hwr₁⟩ := test_ok s .rbp h.rbp (by omega_arith)
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  obtain he₁ : Env Ctx St W SP s₁ := he.keep (fun r _ => by rw [hg₁]) hrd₁ hwr₁
  refine WP.ite (decide (n - j = 0)) (eval_e hzf) (fun ht => ?_) (fun hf => ?_)
  · have h0 : j = n := by have := h.le; simp at ht; omega_arith
    subst h0
    exact WP.block_nil ⟨⟨he₁, by rw [hm₁]; exact h.rounds, fun hc₀ => by rw [hm₁]; exact h.ctr hc₀,
      fun hc₀ => by rw [hm₁, Nat.sub_self, show bytesAt m₀ Q 0 = [] by simp [bytesAt], List.append_nil]; exact h.done hc₀,
      by rw [hm₁]; exact h.frame⟩, by rw [hm₁]; exact Frame.refl _ _⟩
  · have h0 : n - j ≠ 0 := by simpa using hf
    obtain hw : (P + j) % 16 = 0 := h.whole.resolve_left h0
    obtain hdj := h.data.drop h.le
    obtain h13 := he₁.r13; have h14 := he₁.r14; have h15 := he₁.r15
    obtain r₁ := he₁.perm.wR (show 176 + 8 ≤ 2560 by decide)
    obtain w₁ := he₁.perm.stW (show 64 + 8 ≤ 80 by decide)
    obtain w₂ := he₁.perm.stW (show 72 + 8 ≤ 80 by decide)
    obtain ⟨s₂, run₂, hm₂, hdi, hsi, hdx, hcx, h8, h9, hg₂, hrd₂, hwr₂⟩ : ∃ s₂, runBlock isa
        ([.alu32 .xor .rax (.reg .rax), .store (at_ .r14 64) .rax, .store (at_ .r14 72) .rax,
          .mov .rdi (.reg .r13), .mov .rsi (.mem (at_ .r15 roundsO))] ++ ptr .rdx .r14 48 ++
          ptr .rcx .r14 64 ++ [.mov32 .r8 (imm 1)] ++ ptr .r9 .r15 scrO) s₁ = some s₂ ∧
        s₂.mem = (s.mem.writeW (St + BitVec.ofNat 64 64) (0 : BitVec 64)).writeW
          (St + BitVec.ofNat 64 64 + BitVec.ofNat 64 8) (0 : BitVec 64) ∧
        s₂.gpr .rdi = Ctx ∧ s₂.gpr .rsi = BitVec.ofNat 64 R ∧ s₂.gpr .rdx = St + BitVec.ofNat 64 48 ∧
        s₂.gpr .rcx = St + BitVec.ofNat 64 64 ∧ s₂.gpr .r8 = BitVec.ofNat 64 1 ∧
        s₂.gpr .r9 = W + BitVec.ofNat 64 512 ∧
        (∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r ≠ .r8 → r ≠ .r9 → s₂.gpr r = s.gpr r) ∧
        s₂.rd = s.rd ∧ s₂.wr = s.wr := by
      have hR := h.rounds.1
      rw [← hm₁] at hR
      obtain hsep : ∀ (m : Mem) (x y : BitVec 64), ((m.writeW (St + BitVec.ofNat 64 64) x).writeW
          (St + BitVec.ofNat 64 72) y).readW (W + BitVec.ofNat 64 176) 64 = m.readW (W + BitVec.ofNat 64 176) 64 := by
        intro m x y
        rw [Mem.readW_writeW_sep (Region.Disjoint.sep (L.st_w (a := 72) (n := 8) (by decide)
            (.inr ⟨by decide, by decide⟩)).symm (Region.contains_self _ _) (Region.contains_self _ _)) (by decide),
          Mem.readW_writeW_sep (Region.Disjoint.sep (L.st_w (a := 64) (n := 8) (by decide)
            (.inr ⟨by decide, by decide⟩)).symm (Region.contains_self _ _) (Region.contains_self _ _)) (by decide)]
      refine ⟨_, by xrun [h13, h14, h15, w₁, w₂, r₁], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [mem_setReg, mem_arithFlags, add_ofNat_assoc, hm₁]; rfl
      · simp [gpr_setReg, gpr_arithFlags, h13]
      · simp [gpr_setReg, gpr_arithFlags, hsep, hR]
      · simp [gpr_setReg, gpr_arithFlags, h14]
      · simp [gpr_setReg, gpr_arithFlags, h14]
      · simp [gpr_setReg, gpr_arithFlags]
      · simp [gpr_setReg, gpr_arithFlags, h15]
      · intro r a b c d e f g; simp [gpr_setReg, gpr_arithFlags, a, b, c, d, e, f, g, hg₁]
      · simp [rd_setReg, rd_arithFlags, hrd₁]
      · simp [wr_setReg, wr_arithFlags, hwr₁]
    refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
    obtain he₂ : Env Ctx St W SP s₂ := he.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        exact hg₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hrd₂ hwr₂
    have hk := he₂.rsp
    obtain fz : Frame [⟨St + BitVec.ofNat 64 64, 16⟩] s.mem s₂.mem := by rw [hm₂]; exact Cmac.frame_store2 _ _ _
    obtain hKS0 : blockAt s₂.mem (St + BitVec.ofNat 64 64) = 0 := by
      rw [blockAt, hm₂, zeroT_bytes]; decide
    obtain hCB : blockAt s₂.mem (St + BitVec.ofNat 64 48) = blockAt s.mem (St + BitVec.ofNat 64 48) :=
      blockAt_frame fz fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.st_st (.inl (by decide)) (by decide) (by decide)
    obtain hc₂ : ciphOf s₂.mem Ctx R = ciphOf m₀ Ctx R := by
      rw [ciph_frame fz (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.cs.sub_right (Lay.stSub (by decide))) h.rounds.2, hc]
    obtain hcall : CtrCall s₂ Ctx (St + BitVec.ofNat 64 48) (St + BitVec.ofNat 64 64) (W + BitVec.ofNat 64 512) R 1 := by
      refine ⟨hdi, hsi, hdx, hcx, h8, h9, h.rounds.2, by have := L.sw; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_arith,
        (L.cs.sub_left (Region.sub_prefix (by decide))).sub_right (Lay.stSub (by decide)),
        (L.cs.sub_left (Region.sub_prefix (by decide))).sub_right (Lay.stSub (by decide)),
        L.cw'.sub_left (Region.sub_prefix (by decide)) |>.sub_right (Lay.wSub (by decide)),
        L.st_st (.inl (by decide)) (by decide) (by decide), L.st_w (by decide) (.inr ⟨by decide, by decide⟩),
        L.st_w (by decide) (.inr ⟨by decide, by decide⟩), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hk]; exact L.kc.sub_right (Region.sub_prefix (by decide))
      · rw [hk]; exact L.stk_st (by decide)
      · rw [hk]; exact L.stk_st (by decide)
      · rw [hk]; exact L.stk_w (by decide)
      · refine covers_cons ?_ (covers_cons (covers_left (he₂.perm.stC (by decide))) (covers_cons
          (covers_left (he₂.perm.stC (by decide))) (covers_left (he₂.perm.wC (by decide)))))
        exact fun a m' ⟨r, hr, hc'⟩ => by
          simp only [List.mem_singleton] at hr; subst hr
          exact he₂.perm.ctx a m' ⟨_, List.mem_singleton_self _, by simp only [Region.Contains] at hc' ⊢; omega_arith⟩
      · exact covers_cons (he₂.perm.stC (by decide)) (covers_cons (he₂.perm.stC (by decide))
          (he₂.perm.wC (by decide)))
    refine WP.seq (WP.mono (C hcall) fun s₃ ⟨g, gF⟩ => ?_)
    obtain gout := g.out; have gctr := g.ctr; have gframe := g.frame
    rw [blocksAt_one, blocksAt_one, hKS0, Cmac.ctr32_one, List.cons.injEq] at gout
    obtain hKS : blockAt s₃.mem (St + BitVec.ofNat 64 64) = ciphOf m₀ Ctx R (blockAt s.mem (St + BitVec.ofNat 64 48)) := by
      rw [gout.1, ← hc₂, hCB]
    obtain hCB₃ : blockAt s₃.mem (St + BitVec.ofNat 64 48) = Spec.Gcm.inc32 (blockAt s.mem (St + BitVec.ofNat 64 48)) := by
      rw [gctr, hCB]; rfl
    obtain he₃ : Env Ctx St W SP s₃ := he₂.of_saved g.saved g.rd g.wr
    obtain hbx₃ : s₃.gpr .rbx = s.gpr .rbx := by
      rw [g.saved _ (by decide), hg₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
    obtain ⟨s₄, run₄, hdi₄, hsi₄, hcx₄, hq₄, hg₄, hm₄, hrd₄, hwr₄⟩ : ∃ s₄, runBlock isa
        ([.mov .rdi (.reg .r12)] ++ ptr .rsi .r14 64 ++ [.mov .rcx (.reg .rbp)]) s₃ = some s₄ ∧
        s₄.gpr .rdi = D + BitVec.ofNat 64 j ∧ s₄.gpr .rsi = St + BitVec.ofNat 64 64 ∧
        s₄.gpr .rcx = BitVec.ofNat 64 (n - j) ∧ s₄.gpr (xorInReg to) = Q ∧
        (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rcx → s₄.gpr r = s₃.gpr r) ∧ s₄.mem = s₃.mem ∧
        s₄.rd = s₃.rd ∧ s₄.wr = s₃.wr := by
      obtain e12 : s₃.gpr .r12 = D + BitVec.ofNat 64 j := by
        rw [g.saved _ (by decide), hg₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), h.r12]
      obtain ebp : s₃.gpr .rbp = BitVec.ofNat 64 (n - j) := by
        rw [g.saved _ (by decide), hg₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), h.rbp]
      refine ⟨_, by xrun [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [gpr_setReg, gpr_arithFlags, e12]
      · simp [gpr_setReg, gpr_arithFlags, he₃.r14]
      · simp [gpr_setReg, gpr_arithFlags, ebp]
      · cases to
        · simp only [TailSrc, Bool.false_eq_true, ↓reduceIte] at hq
          simp [xorInReg, gpr_setReg, gpr_arithFlags, e12, hq]
        · simp only [TailSrc, ↓reduceIte] at hq
          simp [xorInReg, gpr_setReg, gpr_arithFlags, hbx₃, hq.1]
      · intro r a b c; simp [gpr_setReg, gpr_arithFlags, a, b, c]
      all_goals rfl
    refine WP.seq (WP.of_runBlock ⟨s₄, run₄, ?_⟩)
    -- The bytes read, as they were in `m₀`.
    obtain hQr : Covers [⟨Q, n - j⟩] (s₄.rd ++ s₄.wr) ∧ (Q = D + BitVec.ofNat 64 j ∨
          (⟨Q, n - j⟩ : Region).Disjoint ⟨D + BitVec.ofNat 64 j, n - j⟩) ∧
        bytesAt s₃.mem Q (n - j) = bytesAt m₀ Q (n - j) := by
      rw [hrd₄, hwr₄, g.rd, g.wr, hrd₂, hwr₂]
      cases to
      · simp only [TailSrc, Bool.false_eq_true, ↓reduceIte] at hq
        subst hq
        refine ⟨covers_left hdj.wr, .inl rfl, ?_⟩
        rw [← h.rest, bytesAt_frame gframe (fun r hr => ?_) (by omega_arith), bytesAt_frame fz (fun r hr => ?_) (by omega_arith)]
        · simp only [List.mem_singleton] at hr; subst hr; exact hdj.ok.st.sub_right (Lay.stSub (by decide))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact hdj.ok.st.sub_right (Lay.stSub (by decide))
          · exact hdj.ok.st.sub_right (Lay.stSub (by decide))
          · exact hdj.ok.w.sub_right (Lay.wSub (by decide))
          · rw [hk]; exact hdj.ok.stk.symm
      · simp only [TailSrc, ↓reduceIte] at hq
        obtain ⟨-, hQd, hQD, hQm⟩ := hq
        refine ⟨hQd.rd, hQD, ?_⟩
        rw [← hQm, bytesAt_frame gframe (fun r hr => ?_) (by omega_arith), bytesAt_frame fz (fun r hr => ?_) (by omega_arith)]
        · simp only [List.mem_singleton] at hr; subst hr; exact hQd.st.sub_right (Lay.stSub (by decide))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact hQd.st.sub_right (Lay.stSub (by decide))
          · exact hQd.st.sub_right (Lay.stSub (by decide))
          · exact hQd.w.sub_right (Lay.wSub (by decide))
          · rw [hk]; exact hQd.stk.symm
    obtain lp : LoopPre s₄ (St + BitVec.ofNat 64 64) (D + BitVec.ofNat 64 j) (n - j) := by
      refine ⟨hsi₄, hdi₄, hcx₄, by omega_arith, by omega_arith, ?_, ?_, ?_⟩
      · rw [hrd₄, hwr₄, g.rd, g.wr]; exact covers_left (he₂.perm.stC (by omega_arith))
      · rw [hwr₄, g.wr, hwr₂]; exact hdj.wr
      · exact (hdj.ok.st.sub_right (Lay.stSub (by omega_arith))).symm
    refine WP.mono (xorLoopG_ok to s₄ lp hq₄ hQr.1 hQr.2.1) fun s₅ ⟨hm₅, hg₅, hrd₅, hwr₅⟩ => ?_
    rw [hm₄] at hm₅
    obtain hxl := length_xorBytes s₃.mem Q (St + BitVec.ofNat 64 64) (n - j)
    obtain fw : Frame [⟨D + BitVec.ofNat 64 j, n - j⟩] s₃.mem s₅.mem := by rw [hm₅]; exact writeBytes_frame' _ hxl
    obtain ht := fun hc₀ => Proof.Gcm.ctr_tail (h.ctr hc₀) hw (m₁ := s₃.mem) hKS (by rw [hCB₃]) (d := bytesAt m₀ Q (n - j))
      (by rw [length_bytesAt]; omega_arith) (by rw [length_bytesAt]; omega_arith)
    rw [length_bytesAt] at ht
    obtain dW : ∀ r ∈ [(⟨D + BitVec.ofNat 64 j, n - j⟩ : Region)], (⟨W + BitVec.ofNat 64 176, 8⟩ : Region).Disjoint r := by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact (hdj.ok.w.sub_right (Lay.wSub (by decide))).symm
    obtain dS : ∀ r ∈ [(⟨D + BitVec.ofNat 64 j, n - j⟩ : Region)], ∀ k, k + 16 ≤ 80 →
        (⟨St + BitVec.ofNat 64 k, 16⟩ : Region).Disjoint r := by
      intro r hr k hk; simp only [List.mem_singleton] at hr; subst hr
      exact (hdj.ok.st.sub_right (Lay.stSub hk)).symm
    obtain hrd₅' : s₅.rd = s.rd := by rw [hrd₅, hrd₄, g.rd, hrd₂]
    obtain hwr₅' : s₅.wr = s.wr := by rw [hwr₅, hwr₄, g.wr, hwr₂]
    refine ⟨?_, Frame.trans (Frame.trans (fz.sub fun r hr => ?_) (gF.sub fun r hr => ?_)) (fw.sub fun r hr => ?_)⟩
    rotate_left
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Offset.sub _ (by decide) (by decide)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.sub_prefix (by decide)⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Offset.sub _ (by decide) (by decide)⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun _ h => h⟩
      · rw [hk]; exact ⟨_, by simp, fun _ h => h⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., Offset.sub_base D (by omega_arith)⟩
    refine ⟨he₃.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        rw [hg₅ _ (by decide) (by decide) (by decide), hg₄ _ (by decide) (by decide) (by decide)])
      (by rw [hrd₅, hrd₄]) (by rw [hwr₅, hwr₄]), ?_, ?_, ?_, ?_⟩
    · refine rounds_frame fw dW (rounds_frame gframe (fun r hr => ?_) (rounds_frame fz (fun r hr => ?_) h.rounds))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact (L.st_w (by decide) (.inr ⟨by decide, by decide⟩)).symm
        · exact (L.st_w (by decide) (.inr ⟨by decide, by decide⟩)).symm
        · exact L.w_w (.inl (by decide)) (by decide) (by decide)
        · rw [hk]; exact (L.stk_w (by decide)).symm
      · simp only [List.mem_singleton] at hr; subst hr
        exact (L.st_w (by decide) (.inr ⟨by decide, by decide⟩)).symm
    · intro hc₀
      rw [show P + n = P + j + (n - j) by omega_arith]
      exact (ht hc₀).2.congr (blockAt_frame fw fun r hr => dS r hr 48 (by decide))
        (blockAt_frame fw fun r hr => dS r hr 64 (by decide))
    · intro hc₀
      obtain hdone : bytesAt s₅.mem D j = bytesAt s.mem D j := by
        rw [bytesAt_frame fw (fun r hr => ?_) (by omega_arith), bytesAt_frame gframe (fun r hr => ?_) (by omega_arith),
          bytesAt_frame fz (fun r hr => ?_) (by omega_arith)]
        · simp only [List.mem_singleton] at hr; subst hr
          exact (h.data.take h.le).ok.st.sub_right (Lay.stSub (by decide))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact (h.data.take h.le).ok.st.sub_right (Lay.stSub (by decide))
          · exact (h.data.take h.le).ok.st.sub_right (Lay.stSub (by decide))
          · exact (h.data.take h.le).ok.w.sub_right (Lay.wSub (by decide))
          · rw [hk]; exact (h.data.take h.le).ok.stk.symm
        · simp only [List.mem_singleton] at hr; subst hr; exact split_disj (D := D) h.le hn'
      obtain hpiece : bytesAt s₅.mem (D + BitVec.ofNat 64 j) (n - j) =
          xorKs (ciphOf m₀ Ctx R) icb (P + j) (bytesAt m₀ Q (n - j)) := by
        obtain e := bytesAt_writeBytes_self s₃.mem (D + BitVec.ofNat 64 j)
          (xorBytes s₃.mem Q (St + BitVec.ofNat 64 64) (n - j)) (by rw [hxl]; omega_arith)
        rw [hxl] at e
        rw [hm₅, e, xorBytes, hQr.2.2, (ht hc₀).1]
      obtain e := done_appendQ (hdone.trans (h.done hc₀)) hpiece
      rwa [Nat.add_sub_cancel' h.le] at e
    · refine h.frame.trans (Frame.trans (Frame.trans (fz.sub fun r hr => ?_) (gframe.sub fun r hr => ?_))
        (fw.sub fun r hr => ?_))
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Offset.sub _ (by decide) (by decide)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.sub_prefix (by decide)⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Offset.sub _ (by decide) (by decide)⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun _ h => h⟩
        · rw [hk]; exact ⟨_, by simp, fun _ h => h⟩
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_self .., Offset.sub_base D (by omega_arith)⟩

/-- `cryptWhole_okP`, with what the call leaves from `W + 512` (`CrCallZ`). -/
theorem cryptWhole_okZ {sc : Nat} {z : Nat → Bool} (C : CrCallZ v sc z) {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat}
    {m₀ : Mem} {j : Nat} {s : State}
    (h : CrMid Ctx St W SP R icb P D n m₀ j s) (hc : ciphOf s.mem Ctx R = ciphOf m₀ Ctx R) :
    WP isa (cryptWhole v.callees) s fun s' => CrMid Ctx St W SP R icb P D n m₀ (j + 16 * ((n - j) / 16)) s' ∧
      Frame (crFrameS St W SP D n sc) s.mem s'.mem ∧
      KeepZ W (zIf (!decide ((n - j) / 16 = 0)) z) s.mem s'.mem := by
  have hn' := h.data.ok.lt
  have he := h.env
  obtain ⟨s₁, run₁, hcx, h8, h12, hbp, hzf, hg₁, hm₁, hrd₁, hwr₁⟩ :=
    wholeSplit_ok .rcx .r8 (.inr ⟨rfl, rfl⟩) hn' h.le h.r12 h.rbp
  generalize hnb : (n - j) / 16 = nb at *
  obtain h16 : 16 * nb ≤ n - j := by omega_arith
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  obtain he₁ : Env Ctx St W SP s₁ := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₁ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    hrd₁ hwr₁
  obtain hd₁ : DataW Ctx St W SP s₁ D n := h.data.of_eq hrd₁ hwr₁
  refine WP.ite (decide (nb = 0)) (eval_e hzf) (fun ht => ?_) (fun hf => ?_)
  · have h0 : nb = 0 := by simpa using ht
    subst h0
    simp only [Nat.mul_zero, Nat.add_zero]
    refine WP.block_nil ⟨⟨he₁, h.le, by rw [h12]; rfl, by rw [hbp]; rfl, hd₁, by rw [hm₁]; exact h.rounds,
      fun hc₀ => by rw [hm₁]; exact h.ctr hc₀, fun hc₀ => by rw [hm₁]; exact h.done hc₀, by rw [hm₁]; exact h.rest, h.whole,
      by rw [hm₁]; exact h.frame⟩, by rw [hm₁]; exact Frame.refl _ _, show KeepZ W (zIf false z) _ _ from KeepZ.of_eq hm₁⟩
  · have h0 : nb ≠ 0 := by simpa using hf
    obtain hw : (P + j) % 16 = 0 := h.whole.resolve_left (by omega_arith)
    obtain hdj := (h.data.drop h.le).take (k := 16 * nb) h16
    obtain ⟨s₂, run₂, hdi, hsi, hdx, h9, hg₂, hm₂, hrd₂, hwr₂⟩ := ctrArgs_ok he₁ (by rw [hm₁]; exact h.rounds)
    refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
    obtain he₂ : Env Ctx St W SP s₂ := he₁.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact hg₂ _ (by decide) (by decide) (by decide) (by decide))
      hrd₂ hwr₂
    have hk := he₂.rsp
    obtain hcall := cwCall_of L he₂ (hd₁.of_eq hrd₂ hwr₂) h.le h16 h.rounds.2 hdi hsi hdx
      (by rw [hg₂ _ (by decide) (by decide) (by decide) (by decide), hcx])
      (by rw [hg₂ _ (by decide) (by decide) (by decide) (by decide), h8]) h9
    refine WP.mono (C hcall) fun s₃ ⟨g, gF, gZ⟩ => ?_
    obtain gout := g.out; have gctr := g.ctr; have gframe := g.frame
    rw [hm₂, hm₁] at gout gctr gframe gF gZ
    obtain hcw := fun hc₀ => Proof.Gcm.ctr_whole (h.ctr hc₀) hw (m' := s₃.mem) (dp := D + BitVec.ofNat 64 j)
      (nb := nb) (by rw [gout, ← hc]) gctr
    refine ⟨?_, gF.sub fun r hr => ?_, gZ.congr fun d => by simp [zIf, h0]⟩
    rotate_left
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.sub_prefix (by decide)⟩
      · exact ⟨_, List.mem_cons_self .., (Offset.sub_base D (by omega_arith))⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun _ h => h⟩
      · rw [hk]; exact ⟨_, by simp, fun _ h => h⟩
    refine ⟨he₂.of_saved g.saved g.rd g.wr, by omega_arith, ?_, ?_, hd₁.of_eq (g.rd.trans hrd₂) (g.wr.trans hwr₂),
      ?_, ?_, ?_, ?_, .inr (by omega_arith), ?_⟩
    · rw [g.saved _ (by decide), hg₂ _ (by decide) (by decide) (by decide) (by decide), h12]
    · rw [g.saved _ (by decide), hg₂ _ (by decide) (by decide) (by decide) (by decide), hbp]
    · refine rounds_frame gframe (fun r hr => ?_) h.rounds
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (L.st_w (by decide) (.inr ⟨by decide, by decide⟩)).symm
      · exact (hdj.ok.w.sub_right (Lay.wSub (by decide))).symm
      · exact L.w_w (.inl (by decide)) (by decide) (by decide)
      · rw [hk]; exact (L.stk_w (by decide)).symm
    · intro hc₀; rw [← Nat.add_assoc]; exact (hcw hc₀).2
    · -- The bytes done.
      intro hc₀
      obtain hj16 : bytesAt s₃.mem (D + BitVec.ofNat 64 j) (16 * nb) =
          xorKs (ciphOf m₀ Ctx R) icb (P + j) (bytesAt m₀ (D + BitVec.ofNat 64 j) (16 * nb)) := by
        rw [(hcw hc₀).1]
        congr 1
        obtain e := congrArg (List.take (16 * nb)) h.rest
        rwa [show n - j = 16 * nb + (n - j - 16 * nb) by omega_arith, bytesAt_add, bytesAt_add,
          List.take_left' (length_bytesAt _ _ _), List.take_left' (length_bytesAt _ _ _)] at e
      obtain hjd : bytesAt s₃.mem D j = bytesAt s.mem D j := bytesAt_frame gframe (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact (h.data.take h.le).ok.st.sub_right (Lay.stSub (by decide))
        · exact split_disj (D := D) (j := j) (n := n) h.le hn' |>.sub_right (Region.sub_prefix (by omega_arith))
        · exact (h.data.take h.le).ok.w.sub_right (Lay.wSub (by decide))
        · rw [hk]; exact (h.data.take h.le).ok.stk.symm) (by omega_arith)
      exact done_append (hjd.trans (h.done hc₀)) hj16
    · -- The bytes left.
      obtain hdis : ∀ r ∈ [⟨St + BitVec.ofNat 64 48, 16⟩, ⟨D + BitVec.ofNat 64 j, 16 * nb⟩,
          ⟨W + BitVec.ofNat 64 512, 2048⟩, below (s₂.gpr .rsp) 8],
          (⟨D + BitVec.ofNat 64 (j + 16 * nb), n - (j + 16 * nb)⟩ : Region).Disjoint r := by
        obtain hrest := (h.data.drop (k := j + 16 * nb) (by omega_arith))
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact hrest.ok.st.sub_right (Lay.stSub (by decide))
        · rw [← add_ofNat_assoc]
          have := split_disj (D := D + BitVec.ofNat 64 j) (j := 16 * nb) (n := n - j) h16 (by omega_arith)
          rw [show n - j - 16 * nb = n - (j + 16 * nb) by omega_arith] at this
          exact this.symm
        · exact hrest.ok.w.sub_right (Lay.wSub (by decide))
        · rw [hk]; exact hrest.ok.stk.symm
      rw [bytesAt_frame gframe hdis (by omega_arith)]
      obtain e := congrArg (List.drop (16 * nb)) h.rest
      obtain e₂ : ∀ m : Mem, (bytesAt m (D + BitVec.ofNat 64 j) (n - j)).drop (16 * nb) =
          bytesAt m (D + BitVec.ofNat 64 (j + 16 * nb)) (n - (j + 16 * nb)) := fun m => by
        rw [show n - j = 16 * nb + (n - (j + 16 * nb)) by omega_arith, bytesAt_add,
          List.drop_left' (length_bytesAt _ _ _), add_ofNat_assoc]
      simpa only [e₂] using e
    · refine h.frame.trans (gframe.sub fun r hr => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.sub_prefix (by decide)⟩
      · exact ⟨_, List.mem_cons_self .., (Offset.sub_base D (by omega_arith))⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun _ h => h⟩
      · rw [hk]; exact ⟨_, by simp, fun _ h => h⟩

/-- `cryptTailG_okP`, with what the call leaves from `W + 512` (`CrCallZ`). -/
theorem cryptTailG_okZ (to : Bool) {sc : Nat} {z : Nat → Bool} (C : CrCallZ v sc z) {R : Nat} {icb : Block} {P : Nat} {D : Addr}
    {n : Nat} {m₀ : Mem} {j : Nat} {s : State} {Q : Addr}
    (h : CrMid Ctx St W SP R icb P D n m₀ j s) (hj : n - j < 16) (hc : ciphOf s.mem Ctx R = ciphOf m₀ Ctx R)
    (hq : TailSrc to St W SP s m₀ D j n Q) :
    WP isa (cryptTailG v.callees to) s fun s' => CrOutQ Ctx St W SP R icb P D n m₀ Q j s' ∧
      Frame (crFrameS St W SP D n sc) s.mem s'.mem ∧ KeepZ W (zIf (!decide (n - j = 0)) z) s.mem s'.mem := by
  have hn' := h.data.ok.lt
  have he := h.env
  obtain ⟨s₁, run₁, hzf, hg₁, hm₁, hrd₁, hwr₁⟩ := test_ok s .rbp h.rbp (by omega_arith)
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  obtain he₁ : Env Ctx St W SP s₁ := he.keep (fun r _ => by rw [hg₁]) hrd₁ hwr₁
  refine WP.ite (decide (n - j = 0)) (eval_e hzf) (fun ht => ?_) (fun hf => ?_)
  · have h0 : j = n := by have := h.le; simp at ht; omega_arith
    subst h0
    exact WP.block_nil ⟨⟨he₁, by rw [hm₁]; exact h.rounds, fun hc₀ => by rw [hm₁]; exact h.ctr hc₀,
      fun hc₀ => by rw [hm₁, Nat.sub_self, show bytesAt m₀ Q 0 = [] by simp [bytesAt], List.append_nil]; exact h.done hc₀,
      by rw [hm₁]; exact h.frame⟩, by rw [hm₁]; exact Frame.refl _ _,
      (KeepZ.of_eq hm₁).congr fun d => by simp [zNo, zIf]⟩
  · have h0 : n - j ≠ 0 := by simpa using hf
    obtain hw : (P + j) % 16 = 0 := h.whole.resolve_left h0
    obtain hdj := h.data.drop h.le
    obtain h13 := he₁.r13; have h14 := he₁.r14; have h15 := he₁.r15
    obtain r₁ := he₁.perm.wR (show 176 + 8 ≤ 2560 by decide)
    obtain w₁ := he₁.perm.stW (show 64 + 8 ≤ 80 by decide)
    obtain w₂ := he₁.perm.stW (show 72 + 8 ≤ 80 by decide)
    obtain ⟨s₂, run₂, hm₂, hdi, hsi, hdx, hcx, h8, h9, hg₂, hrd₂, hwr₂⟩ : ∃ s₂, runBlock isa
        ([.alu32 .xor .rax (.reg .rax), .store (at_ .r14 64) .rax, .store (at_ .r14 72) .rax,
          .mov .rdi (.reg .r13), .mov .rsi (.mem (at_ .r15 roundsO))] ++ ptr .rdx .r14 48 ++
          ptr .rcx .r14 64 ++ [.mov32 .r8 (imm 1)] ++ ptr .r9 .r15 scrO) s₁ = some s₂ ∧
        s₂.mem = (s.mem.writeW (St + BitVec.ofNat 64 64) (0 : BitVec 64)).writeW
          (St + BitVec.ofNat 64 64 + BitVec.ofNat 64 8) (0 : BitVec 64) ∧
        s₂.gpr .rdi = Ctx ∧ s₂.gpr .rsi = BitVec.ofNat 64 R ∧ s₂.gpr .rdx = St + BitVec.ofNat 64 48 ∧
        s₂.gpr .rcx = St + BitVec.ofNat 64 64 ∧ s₂.gpr .r8 = BitVec.ofNat 64 1 ∧
        s₂.gpr .r9 = W + BitVec.ofNat 64 512 ∧
        (∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r ≠ .r8 → r ≠ .r9 → s₂.gpr r = s.gpr r) ∧
        s₂.rd = s.rd ∧ s₂.wr = s.wr := by
      have hR := h.rounds.1
      rw [← hm₁] at hR
      obtain hsep : ∀ (m : Mem) (x y : BitVec 64), ((m.writeW (St + BitVec.ofNat 64 64) x).writeW
          (St + BitVec.ofNat 64 72) y).readW (W + BitVec.ofNat 64 176) 64 = m.readW (W + BitVec.ofNat 64 176) 64 := by
        intro m x y
        rw [Mem.readW_writeW_sep (Region.Disjoint.sep (L.st_w (a := 72) (n := 8) (by decide)
            (.inr ⟨by decide, by decide⟩)).symm (Region.contains_self _ _) (Region.contains_self _ _)) (by decide),
          Mem.readW_writeW_sep (Region.Disjoint.sep (L.st_w (a := 64) (n := 8) (by decide)
            (.inr ⟨by decide, by decide⟩)).symm (Region.contains_self _ _) (Region.contains_self _ _)) (by decide)]
      refine ⟨_, by xrun [h13, h14, h15, w₁, w₂, r₁], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [mem_setReg, mem_arithFlags, add_ofNat_assoc, hm₁]; rfl
      · simp [gpr_setReg, gpr_arithFlags, h13]
      · simp [gpr_setReg, gpr_arithFlags, hsep, hR]
      · simp [gpr_setReg, gpr_arithFlags, h14]
      · simp [gpr_setReg, gpr_arithFlags, h14]
      · simp [gpr_setReg, gpr_arithFlags]
      · simp [gpr_setReg, gpr_arithFlags, h15]
      · intro r a b c d e f g; simp [gpr_setReg, gpr_arithFlags, a, b, c, d, e, f, g, hg₁]
      · simp [rd_setReg, rd_arithFlags, hrd₁]
      · simp [wr_setReg, wr_arithFlags, hwr₁]
    refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
    obtain he₂ : Env Ctx St W SP s₂ := he.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        exact hg₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hrd₂ hwr₂
    have hk := he₂.rsp
    obtain fz : Frame [⟨St + BitVec.ofNat 64 64, 16⟩] s.mem s₂.mem := by rw [hm₂]; exact Cmac.frame_store2 _ _ _
    obtain hKS0 : blockAt s₂.mem (St + BitVec.ofNat 64 64) = 0 := by
      rw [blockAt, hm₂, zeroT_bytes]; decide
    obtain hCB : blockAt s₂.mem (St + BitVec.ofNat 64 48) = blockAt s.mem (St + BitVec.ofNat 64 48) :=
      blockAt_frame fz fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.st_st (.inl (by decide)) (by decide) (by decide)
    obtain hc₂ : ciphOf s₂.mem Ctx R = ciphOf m₀ Ctx R := by
      rw [ciph_frame fz (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact L.cs.sub_right (Lay.stSub (by decide))) h.rounds.2, hc]
    obtain hcall : CtrCall s₂ Ctx (St + BitVec.ofNat 64 48) (St + BitVec.ofNat 64 64) (W + BitVec.ofNat 64 512) R 1 := by
      refine ⟨hdi, hsi, hdx, hcx, h8, h9, h.rounds.2, by have := L.sw; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_arith,
        (L.cs.sub_left (Region.sub_prefix (by decide))).sub_right (Lay.stSub (by decide)),
        (L.cs.sub_left (Region.sub_prefix (by decide))).sub_right (Lay.stSub (by decide)),
        L.cw'.sub_left (Region.sub_prefix (by decide)) |>.sub_right (Lay.wSub (by decide)),
        L.st_st (.inl (by decide)) (by decide) (by decide), L.st_w (by decide) (.inr ⟨by decide, by decide⟩),
        L.st_w (by decide) (.inr ⟨by decide, by decide⟩), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hk]; exact L.kc.sub_right (Region.sub_prefix (by decide))
      · rw [hk]; exact L.stk_st (by decide)
      · rw [hk]; exact L.stk_st (by decide)
      · rw [hk]; exact L.stk_w (by decide)
      · refine covers_cons ?_ (covers_cons (covers_left (he₂.perm.stC (by decide))) (covers_cons
          (covers_left (he₂.perm.stC (by decide))) (covers_left (he₂.perm.wC (by decide)))))
        exact fun a m' ⟨r, hr, hc'⟩ => by
          simp only [List.mem_singleton] at hr; subst hr
          exact he₂.perm.ctx a m' ⟨_, List.mem_singleton_self _, by simp only [Region.Contains] at hc' ⊢; omega_arith⟩
      · exact covers_cons (he₂.perm.stC (by decide)) (covers_cons (he₂.perm.stC (by decide))
          (he₂.perm.wC (by decide)))
    refine WP.seq (WP.mono (C hcall) fun s₃ ⟨g, gF, gZ⟩ => ?_)
    obtain gout := g.out; have gctr := g.ctr; have gframe := g.frame
    rw [blocksAt_one, blocksAt_one, hKS0, Cmac.ctr32_one, List.cons.injEq] at gout
    obtain hKS : blockAt s₃.mem (St + BitVec.ofNat 64 64) = ciphOf m₀ Ctx R (blockAt s.mem (St + BitVec.ofNat 64 48)) := by
      rw [gout.1, ← hc₂, hCB]
    obtain hCB₃ : blockAt s₃.mem (St + BitVec.ofNat 64 48) = Spec.Gcm.inc32 (blockAt s.mem (St + BitVec.ofNat 64 48)) := by
      rw [gctr, hCB]; rfl
    obtain he₃ : Env Ctx St W SP s₃ := he₂.of_saved g.saved g.rd g.wr
    obtain hbx₃ : s₃.gpr .rbx = s.gpr .rbx := by
      rw [g.saved _ (by decide), hg₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
    obtain ⟨s₄, run₄, hdi₄, hsi₄, hcx₄, hq₄, hg₄, hm₄, hrd₄, hwr₄⟩ : ∃ s₄, runBlock isa
        ([.mov .rdi (.reg .r12)] ++ ptr .rsi .r14 64 ++ [.mov .rcx (.reg .rbp)]) s₃ = some s₄ ∧
        s₄.gpr .rdi = D + BitVec.ofNat 64 j ∧ s₄.gpr .rsi = St + BitVec.ofNat 64 64 ∧
        s₄.gpr .rcx = BitVec.ofNat 64 (n - j) ∧ s₄.gpr (xorInReg to) = Q ∧
        (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rcx → s₄.gpr r = s₃.gpr r) ∧ s₄.mem = s₃.mem ∧
        s₄.rd = s₃.rd ∧ s₄.wr = s₃.wr := by
      obtain e12 : s₃.gpr .r12 = D + BitVec.ofNat 64 j := by
        rw [g.saved _ (by decide), hg₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), h.r12]
      obtain ebp : s₃.gpr .rbp = BitVec.ofNat 64 (n - j) := by
        rw [g.saved _ (by decide), hg₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), h.rbp]
      refine ⟨_, by xrun [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [gpr_setReg, gpr_arithFlags, e12]
      · simp [gpr_setReg, gpr_arithFlags, he₃.r14]
      · simp [gpr_setReg, gpr_arithFlags, ebp]
      · cases to
        · simp only [TailSrc, Bool.false_eq_true, ↓reduceIte] at hq
          simp [xorInReg, gpr_setReg, gpr_arithFlags, e12, hq]
        · simp only [TailSrc, ↓reduceIte] at hq
          simp [xorInReg, gpr_setReg, gpr_arithFlags, hbx₃, hq.1]
      · intro r a b c; simp [gpr_setReg, gpr_arithFlags, a, b, c]
      all_goals rfl
    refine WP.seq (WP.of_runBlock ⟨s₄, run₄, ?_⟩)
    -- The bytes read, as they were in `m₀`.
    obtain hQr : Covers [⟨Q, n - j⟩] (s₄.rd ++ s₄.wr) ∧ (Q = D + BitVec.ofNat 64 j ∨
          (⟨Q, n - j⟩ : Region).Disjoint ⟨D + BitVec.ofNat 64 j, n - j⟩) ∧
        bytesAt s₃.mem Q (n - j) = bytesAt m₀ Q (n - j) := by
      rw [hrd₄, hwr₄, g.rd, g.wr, hrd₂, hwr₂]
      cases to
      · simp only [TailSrc, Bool.false_eq_true, ↓reduceIte] at hq
        subst hq
        refine ⟨covers_left hdj.wr, .inl rfl, ?_⟩
        rw [← h.rest, bytesAt_frame gframe (fun r hr => ?_) (by omega_arith), bytesAt_frame fz (fun r hr => ?_) (by omega_arith)]
        · simp only [List.mem_singleton] at hr; subst hr; exact hdj.ok.st.sub_right (Lay.stSub (by decide))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact hdj.ok.st.sub_right (Lay.stSub (by decide))
          · exact hdj.ok.st.sub_right (Lay.stSub (by decide))
          · exact hdj.ok.w.sub_right (Lay.wSub (by decide))
          · rw [hk]; exact hdj.ok.stk.symm
      · simp only [TailSrc, ↓reduceIte] at hq
        obtain ⟨-, hQd, hQD, hQm⟩ := hq
        refine ⟨hQd.rd, hQD, ?_⟩
        rw [← hQm, bytesAt_frame gframe (fun r hr => ?_) (by omega_arith), bytesAt_frame fz (fun r hr => ?_) (by omega_arith)]
        · simp only [List.mem_singleton] at hr; subst hr; exact hQd.st.sub_right (Lay.stSub (by decide))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact hQd.st.sub_right (Lay.stSub (by decide))
          · exact hQd.st.sub_right (Lay.stSub (by decide))
          · exact hQd.w.sub_right (Lay.wSub (by decide))
          · rw [hk]; exact hQd.stk.symm
    obtain lp : LoopPre s₄ (St + BitVec.ofNat 64 64) (D + BitVec.ofNat 64 j) (n - j) := by
      refine ⟨hsi₄, hdi₄, hcx₄, by omega_arith, by omega_arith, ?_, ?_, ?_⟩
      · rw [hrd₄, hwr₄, g.rd, g.wr]; exact covers_left (he₂.perm.stC (by omega_arith))
      · rw [hwr₄, g.wr, hwr₂]; exact hdj.wr
      · exact (hdj.ok.st.sub_right (Lay.stSub (by omega_arith))).symm
    refine WP.mono (xorLoopG_ok to s₄ lp hq₄ hQr.1 hQr.2.1) fun s₅ ⟨hm₅, hg₅, hrd₅, hwr₅⟩ => ?_
    rw [hm₄] at hm₅
    obtain hxl := length_xorBytes s₃.mem Q (St + BitVec.ofNat 64 64) (n - j)
    obtain fw : Frame [⟨D + BitVec.ofNat 64 j, n - j⟩] s₃.mem s₅.mem := by rw [hm₅]; exact writeBytes_frame' _ hxl
    obtain ht := fun hc₀ => Proof.Gcm.ctr_tail (h.ctr hc₀) hw (m₁ := s₃.mem) hKS (by rw [hCB₃]) (d := bytesAt m₀ Q (n - j))
      (by rw [length_bytesAt]; omega_arith) (by rw [length_bytesAt]; omega_arith)
    rw [length_bytesAt] at ht
    obtain dW : ∀ r ∈ [(⟨D + BitVec.ofNat 64 j, n - j⟩ : Region)], (⟨W + BitVec.ofNat 64 176, 8⟩ : Region).Disjoint r := by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact (hdj.ok.w.sub_right (Lay.wSub (by decide))).symm
    obtain dS : ∀ r ∈ [(⟨D + BitVec.ofNat 64 j, n - j⟩ : Region)], ∀ k, k + 16 ≤ 80 →
        (⟨St + BitVec.ofNat 64 k, 16⟩ : Region).Disjoint r := by
      intro r hr k hk; simp only [List.mem_singleton] at hr; subst hr
      exact (hdj.ok.st.sub_right (Lay.stSub hk)).symm
    obtain hrd₅' : s₅.rd = s.rd := by rw [hrd₅, hrd₄, g.rd, hrd₂]
    obtain hwr₅' : s₅.wr = s.wr := by rw [hwr₅, hwr₄, g.wr, hwr₂]
    obtain kZ : KeepZ W (zIf (!decide (n - j = 0)) z) s.mem s₅.mem :=
      (((KeepZ.of_frame fz fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact (L.st_w (by decide) (.inr ⟨by decide, by decide⟩)).symm).trans gZ).trans
        (KeepZ.of_frame fw fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact (hdj.ok.w.sub_right (Lay.wSub (by decide))).symm)).congr fun d => by simp [zNo, zIf, h0]
    refine ⟨?_, Frame.trans (Frame.trans (fz.sub fun r hr => ?_) (gF.sub fun r hr => ?_)) (fw.sub fun r hr => ?_), kZ⟩
    rotate_left
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Offset.sub _ (by decide) (by decide)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.sub_prefix (by decide)⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Offset.sub _ (by decide) (by decide)⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun _ h => h⟩
      · rw [hk]; exact ⟨_, by simp, fun _ h => h⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., Offset.sub_base D (by omega_arith)⟩
    refine ⟨he₃.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        rw [hg₅ _ (by decide) (by decide) (by decide), hg₄ _ (by decide) (by decide) (by decide)])
      (by rw [hrd₅, hrd₄]) (by rw [hwr₅, hwr₄]), ?_, ?_, ?_, ?_⟩
    · refine rounds_frame fw dW (rounds_frame gframe (fun r hr => ?_) (rounds_frame fz (fun r hr => ?_) h.rounds))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact (L.st_w (by decide) (.inr ⟨by decide, by decide⟩)).symm
        · exact (L.st_w (by decide) (.inr ⟨by decide, by decide⟩)).symm
        · exact L.w_w (.inl (by decide)) (by decide) (by decide)
        · rw [hk]; exact (L.stk_w (by decide)).symm
      · simp only [List.mem_singleton] at hr; subst hr
        exact (L.st_w (by decide) (.inr ⟨by decide, by decide⟩)).symm
    · intro hc₀
      rw [show P + n = P + j + (n - j) by omega_arith]
      exact (ht hc₀).2.congr (blockAt_frame fw fun r hr => dS r hr 48 (by decide))
        (blockAt_frame fw fun r hr => dS r hr 64 (by decide))
    · intro hc₀
      obtain hdone : bytesAt s₅.mem D j = bytesAt s.mem D j := by
        rw [bytesAt_frame fw (fun r hr => ?_) (by omega_arith), bytesAt_frame gframe (fun r hr => ?_) (by omega_arith),
          bytesAt_frame fz (fun r hr => ?_) (by omega_arith)]
        · simp only [List.mem_singleton] at hr; subst hr
          exact (h.data.take h.le).ok.st.sub_right (Lay.stSub (by decide))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact (h.data.take h.le).ok.st.sub_right (Lay.stSub (by decide))
          · exact (h.data.take h.le).ok.st.sub_right (Lay.stSub (by decide))
          · exact (h.data.take h.le).ok.w.sub_right (Lay.wSub (by decide))
          · rw [hk]; exact (h.data.take h.le).ok.stk.symm
        · simp only [List.mem_singleton] at hr; subst hr; exact split_disj (D := D) h.le hn'
      obtain hpiece : bytesAt s₅.mem (D + BitVec.ofNat 64 j) (n - j) =
          xorKs (ciphOf m₀ Ctx R) icb (P + j) (bytesAt m₀ Q (n - j)) := by
        obtain e := bytesAt_writeBytes_self s₃.mem (D + BitVec.ofNat 64 j)
          (xorBytes s₃.mem Q (St + BitVec.ofNat 64 64) (n - j)) (by rw [hxl]; omega_arith)
        rw [hxl] at e
        rw [hm₅, e, xorBytes, hQr.2.2, (ht hc₀).1]
      obtain e := done_appendQ (hdone.trans (h.done hc₀)) hpiece
      rwa [Nat.add_sub_cancel' h.le] at e
    · refine h.frame.trans (Frame.trans (Frame.trans (fz.sub fun r hr => ?_) (gframe.sub fun r hr => ?_))
        (fw.sub fun r hr => ?_))
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Offset.sub _ (by decide) (by decide)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Region.sub_prefix (by decide)⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Offset.sub _ (by decide) (by decide)⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun _ h => h⟩
        · rw [hk]; exact ⟨_, by simp, fun _ h => h⟩
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_self .., Offset.sub_base D (by omega_arith)⟩

omit L in
/-- `CrOutQ` in place is `CrOut`. -/
theorem CrOutQ.crOut {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {m₀ : Mem} {j : Nat} {s : State}
    (h : CrOutQ Ctx St W SP R icb P D n m₀ (D + BitVec.ofNat 64 j) j s) (hj : j ≤ n) :
    CrOut Ctx St W SP R icb P D n m₀ s :=
  ⟨h.env, h.rounds, h.ctr, fun hc => by rw [h.out hc, ← bytesAt_add, Nat.add_sub_cancel' hj], h.frame⟩

/-- Whole blocks. -/
theorem cryptWhole_ok {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {m₀ : Mem} {j : Nat} {s : State}
    (h : CrMid Ctx St W SP R icb P D n m₀ j s) (hc : ciphOf s.mem Ctx R = ciphOf m₀ Ctx R) :
    WP isa (cryptWhole v.callees) s (CrMid Ctx St W SP R icb P D n m₀ (j + 16 * ((n - j) / 16))) :=
  WP.mono (cryptWhole_okP v L (CrCallP.base v) h hc) fun _ h => h.1

theorem cryptTailG_ok (to : Bool) {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {m₀ : Mem} {j : Nat}
    {s : State} {Q : Addr}
    (h : CrMid Ctx St W SP R icb P D n m₀ j s) (hj : n - j < 16) (hc : ciphOf s.mem Ctx R = ciphOf m₀ Ctx R)
    (hq : TailSrc to St W SP s m₀ D j n Q) :
    WP isa (cryptTailG v.callees to) s (CrOutQ Ctx St W SP R icb P D n m₀ Q j) :=
  WP.mono (cryptTailG_okP v L to (CrCallP.base v) h hj hc hq) fun _ h => h.1

/-- The last bytes, with a new keystream block, with the call of
`vg_aes_ctr32` `C`, and what they write. -/
theorem cryptTail_okP {sc : Nat} (C : CrCallP v sc) {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat}
    {m₀ : Mem} {j : Nat} {s : State}
    (h : CrMid Ctx St W SP R icb P D n m₀ j s) (hj : n - j < 16) (hc : ciphOf s.mem Ctx R = ciphOf m₀ Ctx R) :
    WP isa (cryptTail v.callees) s fun s' => CrOut Ctx St W SP R icb P D n m₀ s' ∧
      Frame (crFrameS St W SP D n sc) s.mem s'.mem :=
  WP.mono (cryptTailG_okP v L false C h hj hc (by simp [TailSrc])) fun _ o => ⟨o.1.crOut h.le, o.2⟩

/-- The last bytes, with a new keystream block. -/
theorem cryptTail_ok {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {m₀ : Mem} {j : Nat} {s : State}
    (h : CrMid Ctx St W SP R icb P D n m₀ j s) (hj : n - j < 16) (hc : ciphOf s.mem Ctx R = ciphOf m₀ Ctx R) :
    WP isa (cryptTail v.callees) s (CrOut Ctx St W SP R icb P D n m₀) :=
  WP.mono (cryptTailG_ok v L false h hj hc (by simp [TailSrc])) fun _ o => o.crOut h.le

theorem CrMid.ciph {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {m₀ : Mem} {j : Nat} {s : State}
    (h : CrMid Ctx St W SP R icb P D n m₀ j s) : ciphOf s.mem Ctx R = ciphOf m₀ Ctx R :=
  ciph_frame h.frame (ctx_crFrame L h.data) h.rounds.2

/-- `crypt`. -/
theorem crypt_ok {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {s : State}
    (h : CrIn Ctx St W SP R icb P D n s) :
    WP isa (crypt v.callees) s (CrOut Ctx St W SP R icb P D n s.mem) := by
  have hn' := h.data.ok.lt
  have he := h.env
  obtain ⟨s₁, run₁, hzf, hg₁, hm₁, hrd₁, hwr₁⟩ := test_ok s .rbp h.rbp hn'
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  obtain he₁ : Env Ctx St W SP s₁ := he.keep (fun r _ => by rw [hg₁]) hrd₁ hwr₁
  refine WP.ite (decide (n = 0)) (eval_e hzf) (fun ht => ?_) (fun hf => ?_)
  · have h0 : n = 0 := by simpa using ht
    subst h0
    exact WP.block_nil ⟨he₁, by rw [hm₁]; exact h.rounds, fun hc₀ => by rw [hm₁]; exact hc₀,
      fun _ => by simp [bytesAt]; rfl, by rw [hm₁]; exact Frame.refl _ _⟩
  · have h0 : n ≠ 0 := by simpa using hf
    obtain h₁ : CrIn Ctx St W SP R icb P D n s₁ := ⟨he₁, by rw [hg₁]; exact h.r12, by rw [hg₁]; exact h.rbp,
      by rw [hg₁]; exact h.rbx, h.data.of_eq hrd₁ hwr₁, by rw [hm₁]; exact h.rounds⟩
    obtain ⟨s₂, run₂, hzf₂, hg₂, hm₂, hrd₂, hwr₂⟩ := test_ok s₁ .rbx h₁.rbx
      (by have := Nat.mod_lt P (show 16 > 0 by decide); omega_arith)
    obtain he₂ : Env Ctx St W SP s₂ := he₁.keep (fun r _ => by rw [hg₂]) hrd₂ hwr₂
    obtain h₂ : CrIn Ctx St W SP R icb P D n s₂ := ⟨he₂, by rw [hg₂]; exact h₁.r12, by rw [hg₂]; exact h₁.rbp,
      by rw [hg₂]; exact h₁.rbx, h₁.data.of_eq hrd₂ hwr₂, by rw [hm₂]; exact h₁.rounds⟩
    obtain hm₀ : s₂.mem = s.mem := hm₂.trans hm₁
    refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
    refine WP.seq (WP.mono (Q := fun s' => ∃ j, CrMid Ctx St W SP R icb P D n s.mem j s')
      (WP.ite (decide (P % 16 = 0)) (eval_e hzf₂) (fun ht => ?_) (fun hf => ?_)) fun s' hj => ?_)
    · have ho : P % 16 = 0 := by simpa using ht
      exact WP.block_nil ⟨0, he₂, by omega_arith, by rw [h₂.r12]; simp, by rw [h₂.rbp, Nat.sub_zero], h₂.data,
        h₂.rounds, fun hc₀ => by rw [hm₀]; simpa using hc₀, fun _ => by simp [bytesAt]; rfl, by rw [hm₀],
        .inr (by omega_arith), by rw [← hm₀]; exact Frame.refl _ _⟩
    · have := cryptHead_ok h₂ h0 (by simpa using hf)
      rw [hm₀] at this; exact WP.mono this fun _ h => ⟨_, h⟩
    · obtain ⟨j, hj⟩ := hj
      refine WP.seq (WP.mono (cryptWhole_ok v L hj (hj.ciph L)) fun s'' hj' => ?_)
      exact cryptTail_ok v L hj' (by have := hj.le; omega_arith) (hj'.ciph L)

/-- `crypt`, with the calls of `vg_aes_ctr32` `C`, and what it writes. -/
theorem crypt_okP {sc : Nat} (C : CrCallP v sc) {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat}
    {s : State} (h : CrIn Ctx St W SP R icb P D n s) :
    WP isa (crypt v.callees) s fun s' => CrOut Ctx St W SP R icb P D n s.mem s' ∧
      Frame (crFrameS St W SP D n sc) s.mem s'.mem := by
  have hn' := h.data.ok.lt
  have he := h.env
  obtain ⟨s₁, run₁, hzf, hg₁, hm₁, hrd₁, hwr₁⟩ := test_ok s .rbp h.rbp hn'
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  obtain he₁ : Env Ctx St W SP s₁ := he.keep (fun r _ => by rw [hg₁]) hrd₁ hwr₁
  refine WP.ite (decide (n = 0)) (eval_e hzf) (fun ht => ?_) (fun hf => ?_)
  · have h0 : n = 0 := by simpa using ht
    subst h0
    exact WP.block_nil ⟨⟨he₁, by rw [hm₁]; exact h.rounds, fun hc₀ => by rw [hm₁]; exact hc₀,
      fun _ => by simp [bytesAt]; rfl, by rw [hm₁]; exact Frame.refl _ _⟩, by rw [hm₁]; exact Frame.refl _ _⟩
  · have h0 : n ≠ 0 := by simpa using hf
    obtain h₁ : CrIn Ctx St W SP R icb P D n s₁ := ⟨he₁, by rw [hg₁]; exact h.r12, by rw [hg₁]; exact h.rbp,
      by rw [hg₁]; exact h.rbx, h.data.of_eq hrd₁ hwr₁, by rw [hm₁]; exact h.rounds⟩
    obtain ⟨s₂, run₂, hzf₂, hg₂, hm₂, hrd₂, hwr₂⟩ := test_ok s₁ .rbx h₁.rbx
      (by have := Nat.mod_lt P (show 16 > 0 by decide); omega_arith)
    obtain he₂ : Env Ctx St W SP s₂ := he₁.keep (fun r _ => by rw [hg₂]) hrd₂ hwr₂
    obtain h₂ : CrIn Ctx St W SP R icb P D n s₂ := ⟨he₂, by rw [hg₂]; exact h₁.r12, by rw [hg₂]; exact h₁.rbp,
      by rw [hg₂]; exact h₁.rbx, h₁.data.of_eq hrd₂ hwr₂, by rw [hm₂]; exact h₁.rounds⟩
    obtain hm₀ : s₂.mem = s.mem := hm₂.trans hm₁
    obtain dsub : Region.Sub ⟨D, n⟩ ⟨D, n⟩ := fun _ h => h
    refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
    refine WP.seq (WP.mono (Q := fun (s' : State) => ∃ j, CrMid Ctx St W SP R icb P D n s.mem j s' ∧
        Frame [⟨D, n⟩] s.mem s'.mem)
      (WP.ite (decide (P % 16 = 0)) (eval_e hzf₂) (fun ht => ?_) (fun hf => ?_)) fun s' hj => ?_)
    · have ho : P % 16 = 0 := by simpa using ht
      exact WP.block_nil ⟨0, ⟨he₂, by omega_arith, by rw [h₂.r12]; simp, by rw [h₂.rbp, Nat.sub_zero], h₂.data,
        h₂.rounds, fun hc₀ => by rw [hm₀]; simpa using hc₀, fun _ => by simp [bytesAt]; rfl, by rw [hm₀],
        .inr (by omega_arith), by rw [← hm₀]; exact Frame.refl _ _⟩, by rw [hm₀]; exact Frame.refl _ _⟩
    · have := cryptHead_okF h₂ h0 (by simpa using hf)
      rw [hm₀] at this; exact WP.mono this fun _ h => ⟨_, h⟩
    · obtain ⟨j, hj, f₁⟩ := hj
      refine WP.seq (WP.mono (cryptWhole_okP v L C hj (hj.ciph L)) fun s'' ⟨hj', f₂⟩ => ?_)
      refine WP.mono (cryptTail_okP v L C hj' (by have := hj.le; omega_arith) (hj'.ciph L))
        fun _ ⟨o, f₃⟩ => ⟨o, (f₁.sub fun r hr => ?_).trans (f₂.trans f₃)⟩
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_cons_self .., dsub⟩

/-- `cryptTail_okP`, with what the call leaves from `W + 512` (`CrCallZ`). -/
theorem cryptTail_okZ {sc : Nat} {z : Nat → Bool} (C : CrCallZ v sc z) {R : Nat} {icb : Block} {P : Nat} {D : Addr}
    {n : Nat} {m₀ : Mem} {j : Nat} {s : State}
    (h : CrMid Ctx St W SP R icb P D n m₀ j s) (hj : n - j < 16) (hc : ciphOf s.mem Ctx R = ciphOf m₀ Ctx R) :
    WP isa (cryptTail v.callees) s fun s' => CrOut Ctx St W SP R icb P D n m₀ s' ∧
      Frame (crFrameS St W SP D n sc) s.mem s'.mem ∧ KeepZ W (zIf (!decide (n - j = 0)) z) s.mem s'.mem :=
  WP.mono (cryptTailG_okZ v L false C h hj hc (by simp [TailSrc])) fun _ o => ⟨o.1.crOut h.le, o.2.1, o.2.2⟩

/-- `crypt_okP`, with what the calls leave from `W + 512` (`CrCallZ`): zero where `z` says, if
there were whole blocks or a last block. -/
theorem crypt_okZ {sc : Nat} {z : Nat → Bool} (C : CrCallZ v sc z) {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat}
    {s : State} (h : CrIn Ctx St W SP R icb P D n s) :
    WP isa (crypt v.callees) s fun s' => CrOut Ctx St W SP R icb P D n s.mem s' ∧
      Frame (crFrameS St W SP D n sc) s.mem s'.mem ∧ KeepZ W (zIf (decide (crHead P n < n)) z) s.mem s'.mem := by
  have hn' := h.data.ok.lt
  have he := h.env
  obtain ⟨s₁, run₁, hzf, hg₁, hm₁, hrd₁, hwr₁⟩ := test_ok s .rbp h.rbp hn'
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  obtain he₁ : Env Ctx St W SP s₁ := he.keep (fun r _ => by rw [hg₁]) hrd₁ hwr₁
  refine WP.ite (decide (n = 0)) (eval_e hzf) (fun ht => ?_) (fun hf => ?_)
  · have h0 : n = 0 := by simpa using ht
    subst h0
    exact WP.block_nil ⟨⟨he₁, by rw [hm₁]; exact h.rounds, fun hc₀ => by rw [hm₁]; exact hc₀,
      fun _ => by simp [bytesAt]; rfl, by rw [hm₁]; exact Frame.refl _ _⟩, by rw [hm₁]; exact Frame.refl _ _,
      (KeepZ.of_eq hm₁).congr fun d => by simp [zNo, zIf]⟩
  · have h0 : n ≠ 0 := by simpa using hf
    obtain h₁ : CrIn Ctx St W SP R icb P D n s₁ := ⟨he₁, by rw [hg₁]; exact h.r12, by rw [hg₁]; exact h.rbp,
      by rw [hg₁]; exact h.rbx, h.data.of_eq hrd₁ hwr₁, by rw [hm₁]; exact h.rounds⟩
    obtain ⟨s₂, run₂, hzf₂, hg₂, hm₂, hrd₂, hwr₂⟩ := test_ok s₁ .rbx h₁.rbx
      (by have := Nat.mod_lt P (show 16 > 0 by decide); omega_arith)
    obtain he₂ : Env Ctx St W SP s₂ := he₁.keep (fun r _ => by rw [hg₂]) hrd₂ hwr₂
    obtain h₂ : CrIn Ctx St W SP R icb P D n s₂ := ⟨he₂, by rw [hg₂]; exact h₁.r12, by rw [hg₂]; exact h₁.rbp,
      by rw [hg₂]; exact h₁.rbx, h₁.data.of_eq hrd₂ hwr₂, by rw [hm₂]; exact h₁.rounds⟩
    obtain hm₀ : s₂.mem = s.mem := hm₂.trans hm₁
    obtain dsub : Region.Sub ⟨D, n⟩ ⟨D, n⟩ := fun _ h => h
    refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
    refine WP.seq (WP.mono (Q := fun (s' : State) => ∃ j, j = crHead P n ∧ CrMid Ctx St W SP R icb P D n s.mem j s' ∧
        Frame [⟨D, n⟩] s.mem s'.mem)
      (WP.ite (decide (P % 16 = 0)) (eval_e hzf₂) (fun ht => ?_) (fun hf => ?_)) fun s' hj => ?_)
    · have ho : P % 16 = 0 := by simpa using ht
      exact WP.block_nil ⟨0, by simp [crHead, ho], ⟨he₂, by omega_arith, by rw [h₂.r12]; simp, by rw [h₂.rbp, Nat.sub_zero], h₂.data,
        h₂.rounds, fun hc₀ => by rw [hm₀]; simpa using hc₀, fun _ => by simp [bytesAt]; rfl, by rw [hm₀],
        .inr (by omega_arith), by rw [← hm₀]; exact Frame.refl _ _⟩, by rw [hm₀]; exact Frame.refl _ _⟩
    · have := cryptHead_okF h₂ h0 (by simpa using hf)
      rw [hm₀] at this
      exact WP.mono this fun _ h => ⟨_, by simp [crHead, show P % 16 ≠ 0 by simpa using hf], h⟩
    · obtain ⟨j, hjh, hj, f₁⟩ := hj
      refine WP.seq (WP.mono (cryptWhole_okZ v L C hj (hj.ciph L)) fun s'' ⟨hj', f₂, z₂⟩ => ?_)
      refine WP.mono (cryptTail_okZ v L C hj' (by have := hj.le; omega_arith) (hj'.ciph L))
        fun _ ⟨o, f₃, z₃⟩ => ⟨o, (f₁.sub fun r hr => ?_).trans (f₂.trans f₃),
          (((KeepZ.of_frame f₁ fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact (h.data.ok.w.sub_right (Lay.wSub (by decide))).symm).trans z₂).trans z₃).congr fun d => ?_⟩
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_cons_self .., dsub⟩
      · rw [← hjh]
        have := hj.le
        exact crypt_zcond this z d

omit L in
/-- `cryptHead` alone, for data within the rest of the keystream block. -/
theorem cryptHead_out {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {s : State}
    (h : CrIn Ctx St W SP R icb P D n s) (hn : n ≠ 0) (hP : P % 16 ≠ 0) (hle : n ≤ 16 - P % 16) :
    WP isa cryptHead s (CrOut Ctx St W SP R icb P D n s.mem) := by
  obtain e : min (16 - P % 16) n = n := Nat.min_eq_right hle
  refine WP.mono (cryptHead_ok h hn hP) fun s' hm => ?_
  rw [e] at hm
  exact ⟨hm.env, hm.rounds, hm.ctr, hm.done, hm.frame⟩

omit L in
/-- From the start of a keystream block, nothing done yet. -/
theorem CrIn.mid {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {s : State}
    (h : CrIn Ctx St W SP R icb P D n s) (hP : P % 16 = 0) : CrMid Ctx St W SP R icb P D n s.mem 0 s :=
  ⟨h.env, Nat.zero_le _, by rw [h.r12]; simp, by rw [h.rbp, Nat.sub_zero], h.data, h.rounds,
    fun hc₀ => by simpa using hc₀, fun _ => by simp [bytesAt]; rfl, rfl, .inr (by omega_arith), Frame.refl _ _⟩

/-- `cryptAl`: `crypt` from the start of a keystream block, with the calls of
`vg_aes_ctr32` `C`, and what it writes. -/
theorem cryptAl_okP {sc : Nat} (C : CrCallP v sc) {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {s : State}
    (h : CrIn Ctx St W SP R icb P D n s) (hP : P % 16 = 0) :
    WP isa (cryptAl v.callees) s fun s' => CrOut Ctx St W SP R icb P D n s.mem s' ∧
      Frame (crFrameS St W SP D n sc) s.mem s'.mem := by
  obtain h₀ := h.mid hP
  refine WP.seq (WP.mono (cryptWhole_okP v L C h₀ rfl) fun s' ⟨hj, f₁⟩ => ?_)
  exact WP.mono (cryptTail_okP v L C hj (by omega_arith) (hj.ciph L)) fun _ ⟨o, f₂⟩ => ⟨o, f₁.trans f₂⟩

/-- `cryptAl`: `crypt` from the start of a keystream block. -/
theorem cryptAl_ok {R : Nat} {icb : Block} {P : Nat} {D : Addr} {n : Nat} {s : State}
    (h : CrIn Ctx St W SP R icb P D n s) (hP : P % 16 = 0) :
    WP isa (cryptAl v.callees) s (CrOut Ctx St W SP R icb P D n s.mem) := by
  obtain h₀ := h.mid hP
  refine WP.seq (WP.mono (cryptWhole_ok v L h₀ rfl) fun s' hj => ?_)
  exact cryptTail_ok v L hj (by omega_arith) (hj.ciph L)

end

end VG.Proof.AesGcm.X86_64
