module

public import VerifiedGarbage.Impl.AesGcm.X86_64
public import VerifiedGarbage.Proof.AesGcm.X86_64.Env
public import VerifiedGarbage.Proof.Cmac.Mem
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.WriteBytes
public import VerifiedGarbage.Spec.Gcm
import VerifiedGarbage.Proof.AesGcm.X86_64.CopyTag
import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
import VerifiedGarbage.Proof.AesGcm.X86_64.Flush
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# AES-GCM on x86-64: checking a received tag (`tagLenOk`, `recv`, `cmp o`)

Untrusted: everything here is checked by Lean. `tagLenOk` clears ZF iff
`tagLenOk` allows a tag of `rbx` bytes (`tagLenOk_ok`); `recv` pads the `rbx`
bytes of the received tag at `rsi` with zeros at `W + 256` (`recv_ok`); `cmp o`
pads the first `rbx` bytes of the tag at `W + o` at `W + 240` and leaves 1 in
`rax` if they are the received ones, 0 if not (`cmp_ok`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (zeros)
open VG.Proof.Cmac (le8)

/-! ## The length -/

/-- `cmp r, k`. -/
theorem cmpImm_ok (s : State) (r : Reg) {n k : Nat} (h : s.gpr r = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hk : k < 2 ^ 31) :
    ∃ s', runBlock isa [.alu .cmp r (imm k)] s = some s' ∧ s'.zf = some (decide (n = k)) ∧
      s'.cf = some (decide (n < k)) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, imm]; rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zf_arithFlags, h, imm_eq hk]; exact congrArg some (sub_beq hn (by omega_using [hk]))
  · rw [cf_arithFlags, h, imm_eq hk, toNat_ofNat_of_lt hn, toNat_ofNat_of_lt (by omega_using [hk])]
  all_goals rfl

theorem setRcx_ok (s : State) (k : Nat) (hk : k < 2 ^ 32) :
    ∃ s', runBlock isa [.mov32 .rcx (imm k)] s = some s' ∧ s'.gpr .rcx = BitVec.ofNat 64 k ∧
      (∀ r, r ≠ .rcx → s'.gpr r = s.gpr r) ∧ s'.zf = s.zf ∧ s'.cf = s.cf ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
      s'.wr = s.wr := by
  refine ⟨_, by xrun [], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gpr_setReg, ite_true]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_using [hk]
  · intro r hr; simp [gpr_setReg, hr]
  all_goals rfl

theorem clrRcx_ok (s : State) :
    ∃ s', runBlock isa [.alu32 .xor .rcx (.reg .rcx)] s = some s' ∧ s'.gpr .rcx = BitVec.ofNat 64 0 ∧
      (∀ r, r ≠ .rcx → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by xrun [], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gpr_setReg, gpr_arithFlags, ite_true]; rfl
  · intro r hr; simp [gpr_setReg, gpr_arithFlags, hr]
  all_goals rfl

/-- What `tagLenOk` keeps. -/
structure Keeps (s s' : State) : Prop where
  gpr : ∀ r, r ≠ .rcx → s'.gpr r = s.gpr r
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr

theorem Keeps.trans {s₁ s₂ s₃ : State} (h₁ : Keeps s₁ s₂) (h₂ : Keeps s₂ s₃) : Keeps s₁ s₃ :=
  ⟨fun r hr => (h₂.gpr r hr).trans (h₁.gpr r hr), h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr⟩

/-- `rcx := 1` if the condition holds. -/
theorem setIf_ok {s : State} {c : Cond} {b : Bool} (hc : isa.eval c s = some b) {k : Nat}
    (hrcx : s.gpr .rcx = BitVec.ofNat 64 k) (_hk : k ≤ 1) :
    WP isa (.ite c (.block [.mov32 .rcx (imm 1)]) (.block [])) s fun s' => Keeps s s' ∧
      s'.gpr .rcx = BitVec.ofNat 64 (if b then 1 else k) := by
  refine WP.ite b hc (fun ht => ?_) (fun hf => ?_)
  · obtain ⟨s', run, h1, hg, _, _, hm, hrd, hwr⟩ := setRcx_ok s 1 (by decide)
    exact WP.of_runBlock ⟨s', run, ⟨hg, hm, hrd, hwr⟩, by rw [h1, ht]; rfl⟩
  · exact WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, by rw [hrcx, hf]; rfl⟩

/-- `tagLenOk`: ZF is clear iff the tag length is allowed. -/
theorem tagLenOk_ok (s : State) {t : Nat} (h : s.gpr .rbx = BitVec.ofNat 64 t) (ht : t < 2 ^ 64) :
    WP isa tagLenOk s fun s' => s'.zf = some (!Spec.Gcm.tagLenOk t) ∧ Keeps s s' := by
  obtain ⟨s₁, run₁, hcx₁, hg₁, hm₁, hrd₁, hwr₁⟩ := clrRcx_ok s
  have hbx₁ : s₁.gpr .rbx = BitVec.ofNat 64 t := by rw [hg₁ _ (by decide), h]
  obtain ⟨s₂, run₂, -, hc₂, hg₂, hm₂, hrd₂, hwr₂⟩ := cmpImm_ok s₁ .rbx hbx₁ ht (show 4 < 2 ^ 31 by decide)
  have k₂ : Keeps s s₂ := ⟨fun r hr => by rw [hg₂, hg₁ r hr], hm₂.trans hm₁, hrd₂.trans hrd₁, hwr₂.trans hwr₁⟩
  refine WP.seq (WP.block_append (WP.of_runBlock ⟨s₁, run₁, WP.of_runBlock ⟨s₂, run₂, ?_⟩⟩))
  have hcx₂ : s₂.gpr .rcx = BitVec.ofNat 64 0 := by rw [hg₂, hcx₁]
  have hite : WP isa (.ite .b (.block [])
      (.seq (.block [.alu .cmp .rbx (imm 17)]) (.ite .b (.block [.mov32 .rcx (imm 1)]) (.block [])))) s₂
      (fun s₃ => Keeps s s₃ ∧ s₃.gpr .rcx = BitVec.ofNat 64 (if Spec.Gcm.tagLenOk t then 1 else 0)) := by
    refine WP.ite (decide (t < 4)) (eval_b hc₂) (fun hlt => ?_) (fun hge => ?_)
    · refine WP.block_nil ⟨k₂, ?_⟩
      have : t < 4 := by simpa using hlt
      simp [hcx₂, Spec.Gcm.tagLenOk, show ¬ 4 ≤ t by omega_using [this]]
    · have hbx₂ : s₂.gpr .rbx = BitVec.ofNat 64 t := by rw [hg₂, hbx₁]
      obtain ⟨s₃, run₃, -, hc₃, hg₃, hm₃, hrd₃, hwr₃⟩ := cmpImm_ok s₂ .rbx hbx₂ ht (show 17 < 2 ^ 31 by decide)
      refine WP.seq (WP.of_runBlock ⟨s₃, run₃, ?_⟩)
      refine WP.mono (setIf_ok (eval_b hc₃) (k := 0) (by rw [hg₃, hcx₂]) (by decide)) fun s₄ ⟨k₄, hcx₄⟩ =>
        ⟨k₂.trans ⟨fun r _ => by rw [hg₃], hm₃, hrd₃, hwr₃⟩ |>.trans k₄, ?_⟩
      have : 4 ≤ t := by simpa using hge
      rw [hcx₄]
      by_cases h17 : t < 17
      · simp [h17, Spec.Gcm.tagLenOk, this, show t ≤ 16 by omega_using [h17]]
      · simp [h17, Spec.Gcm.tagLenOk, show ¬ t ≤ 16 by omega_using [h17]]
  refine WP.seq (WP.mono hite fun s₃ ⟨k₃, hcx₃⟩ => ?_)
  obtain ⟨s₄, run₄, hz₄, hg₄, hm₄, hrd₄, hwr₄⟩ := test_ok s₃ .rcx hcx₃ (by split <;> decide)
  refine WP.of_runBlock ⟨s₄, run₄, ?_, k₃.trans ⟨fun r _ => by rw [hg₄], hm₄, hrd₄, hwr₄⟩⟩
  rw [hz₄]; cases Spec.Gcm.tagLenOk t <;> rfl

/-! ## Padded tags -/

/-- `xs` written over 16 zero bytes at `P`. -/
theorem pad_bytes (m : Mem) (P : Addr) (xs : List Byte) (hx : xs.length ≤ 16) :
    bytesAt (writeBytes ((m.writeW P (0 : BitVec 64)).writeW (P + BitVec.ofNat 64 8) (0 : BitVec 64)) P xs) P 16 =
      xs ++ zeros (16 - xs.length) := by
  rw [bytesAt_writeBytes_prefix _ _ _ hx (by decide)]
  congr 1
  have := zeroT_bytes m P
  rw [show (16 : Nat) = xs.length + (16 - xs.length) by omega_using [hx], bytesAt_add] at this
  have e := congrArg (List.drop xs.length) this
  rw [List.drop_left' (length_bytesAt _ _ _)] at e
  rw [e, show xs.length + (16 - xs.length) = 16 by omega_using [hx], zeros, List.drop_replicate]
  rfl

theorem le8_inj {a b : BitVec 64} (h : le8 a = le8 b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e := congrArg (fun l => (l.getD (i / 8) 0).getLsbD (i % 8)) h
  simp only [Cmac.getD_le8 _ (show i / 8 < 8 by omega_using [hi]), BitVec.getLsbD_extractLsb',
    show i % 8 < 8 by omega_using [], decide_true, Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega_using []] at e
  exact e

/-- Two blocks are equal iff the OR of the XORs of their words is 0. -/
theorem words_eq (m : Mem) (p q : Addr) :
    ((m.readW p 64 ^^^ m.readW q 64) ||| (m.readW (p + BitVec.ofNat 64 8) 64 ^^^ m.readW (q + BitVec.ofNat 64 8) 64)
      = 0) ↔ bytesAt m p 16 = bytesAt m q 16 := by
  rw [Cmac.bytesAt_split m p, Cmac.bytesAt_split m q, ← Cmac.le8_readW, ← Cmac.le8_readW, ← Cmac.le8_readW,
    ← Cmac.le8_readW]
  constructor
  · intro h
    have h₁ : m.readW p 64 ^^^ m.readW q 64 = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (·.getLsbD i) h; simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this ⊢
      simp_all
    have h₂ : m.readW (p + BitVec.ofNat 64 8) 64 ^^^ m.readW (q + BitVec.ofNat 64 8) 64 = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (·.getLsbD i) h; simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this ⊢
      simp_all
    rw [BitVec.xor_eq_zero_iff.mp h₁, BitVec.xor_eq_zero_iff.mp h₂]
  · intro h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [Cmac.length_le8, Cmac.length_le8])
    rw [le8_inj h₁, le8_inj h₂, BitVec.xor_self, BitVec.xor_self, BitVec.or_self]; rfl

section
variable {Ctx St W SP : Addr} {N : Nat} (L : Lay Ctx St W SP N)
include L

omit L in
/-- `recv`: the `t` bytes of the received tag at `T` (in `rsi`), padded at `W + 256`. -/
theorem recv_ok {s : State} (he : Env Ctx St W SP s N) {t : Nat} (hbx : s.gpr .rbx = BitVec.ofNat 64 t)
    (h1 : 1 ≤ t) (h16 : t ≤ 16) {T : Addr} (hsi : s.gpr .rsi = T) (hT : Covers [⟨T, t⟩] (s.rd ++ s.wr))
    (dW : (⟨T, t⟩ : Region).Disjoint ⟨W + BitVec.ofNat 64 256, 16⟩) (hN : 272 ≤ N := by decide)
    (hN' : N < 2 ^ 64 := by decide) :
    WP isa recv s fun s' => Env Ctx St W SP s' N ∧
      bytesAt s'.mem (W + BitVec.ofNat 64 256) 16 = bytesAt s.mem T t ++ zeros (16 - t) ∧
      Frame [⟨W + BitVec.ofNat 64 256, 16⟩] s.mem s'.mem ∧ s'.gpr .rbx = s.gpr .rbx := by
  have h15 := he.r15
  have w₁ := he.perm.wW (show 256 + 8 ≤ N by omega_using [hN]) hN'
  have w₂ := he.perm.wW (show 264 + 8 ≤ N by omega_using [hN]) hN'
  obtain ⟨s₁, run₁, hm₁, hdi, hsi₁, hcx, hg₁, hrd₁, hwr₁⟩ : ∃ s₁, runBlock isa
      ([.alu32 .xor .rax (.reg .rax), .store (at_ .r15 rO) .rax, .store (at_ .r15 (rO + 8)) .rax] ++
        ptr .rdi .r15 rO ++ [.mov .rcx (.reg .rbx)]) s = some s₁ ∧
      s₁.mem = (s.mem.writeW (W + BitVec.ofNat 64 256) (0 : BitVec 64)).writeW
        (W + BitVec.ofNat 64 256 + BitVec.ofNat 64 8) (0 : BitVec 64) ∧
      s₁.gpr .rdi = W + BitVec.ofNat 64 256 ∧ s₁.gpr .rsi = T ∧ s₁.gpr .rcx = BitVec.ofNat 64 t ∧
      (∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rcx → s₁.gpr r = s.gpr r) ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
    refine ⟨_, by xrun [h15, w₁, w₂], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [mem_setReg, mem_arithFlags, add_ofNat_assoc]; rfl
    · simp [gpr_setReg, gpr_arithFlags, h15]
    · simp [gpr_setReg, gpr_arithFlags, hsi]
    · simp [gpr_setReg, gpr_arithFlags, hbx]
    · intro r a b c; simp [gpr_setReg, gpr_arithFlags, a, b, c]
    all_goals rfl
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  have he₁ : Env Ctx St W SP s₁ N := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₁ _ (by decide) (by decide) (by decide)) hrd₁ hwr₁
  have lp : LoopPre s₁ T (W + BitVec.ofNat 64 256) t :=
    ⟨hsi₁, hdi, hcx, h1, by omega_using [h16], by rw [hrd₁, hwr₁]; exact hT, he₁.perm.wC (by omega_using [h16, hN]) hN',
      dW.sub_right (Region.sub_prefix h16)⟩
  refine WP.mono (copyTag_ok s₁ lp) fun s₂ ⟨hm₂, hg₂, hrd₂, hwr₂⟩ => ?_
  have fz : Frame [⟨W + BitVec.ofNat 64 256, 16⟩] s.mem s₁.mem := by rw [hm₁]; exact zeroT_frame _ _
  have hR : bytesAt s₁.mem T t = bytesAt s.mem T t :=
    bytesAt_frame fz (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dW) (by omega_using [h16])
  have hlen := length_bytesAt s₁.mem T t
  refine ⟨he₁.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact hg₂ _ (by decide) (by decide)) hrd₂ hwr₂, ?_, ?_, ?_⟩
  · rw [hm₂, hm₁, pad_bytes _ _ _ (by rw [length_bytesAt]; exact h16), length_bytesAt, ← hm₁, hR]
  · refine fz.trans ?_
    rw [hm₂]
    exact (writeBytes_frame' _ hlen).sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix h16⟩
  · rw [hg₂ _ (by decide) (by decide), hg₁ _ (by decide) (by decide) (by decide)]

/-- `cmp o`: 1 in `rax` iff the first `t` bytes of the tag at `W + o` are
the received tag `R`, padded at `W + 256`. -/
theorem cmp_ok (hN : 272 ≤ N) {o : Nat} (ho : o = 0 ∨ o = 112) {s : State} (he : Env Ctx St W SP s N) {t : Nat}
    (hbx : s.gpr .rbx = BitVec.ofNat 64 t) (h1 : 1 ≤ t) (h16 : t ≤ 16) {R : List Byte} (hRl : R.length = t)
    (hR : bytesAt s.mem (W + BitVec.ofNat 64 256) 16 = R ++ zeros (16 - t)) :
    WP isa (cmp o) s fun s' => Env Ctx St W SP s' N ∧
      s'.gpr .rax = (if bytesAt s.mem (W + BitVec.ofNat 64 o) t = R then 1 else 0) ∧
      Frame [⟨W + BitVec.ofNat 64 240, 16⟩] s.mem s'.mem := by
  have h15 := he.r15
  have w₁ := he.perm.wW (show 240 + 8 ≤ N by omega) L.nlt
  have w₂ := he.perm.wW (show 248 + 8 ≤ N by omega) L.nlt
  obtain ⟨s₁, run₁, hm₁, hdi, hsi, hcx, hg₁, hrd₁, hwr₁⟩ : ∃ s₁, runBlock isa
      ([.alu32 .xor .rax (.reg .rax), .store (at_ .r15 vO) .rax, .store (at_ .r15 (vO + 8)) .rax] ++
        ptr .rdi .r15 vO ++ ptr .rsi .r15 o ++ [.mov .rcx (.reg .rbx)]) s = some s₁ ∧
      s₁.mem = (s.mem.writeW (W + BitVec.ofNat 64 240) (0 : BitVec 64)).writeW
        (W + BitVec.ofNat 64 240 + BitVec.ofNat 64 8) (0 : BitVec 64) ∧
      s₁.gpr .rdi = W + BitVec.ofNat 64 240 ∧ s₁.gpr .rsi = W + BitVec.ofNat 64 o ∧
      s₁.gpr .rcx = BitVec.ofNat 64 t ∧
      (∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rcx → s₁.gpr r = s.gpr r) ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr := by
    have hoi : o < 2 ^ 31 := by omega
    refine ⟨_, by xrun [h15, w₁, w₂], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [mem_setReg, mem_arithFlags, add_ofNat_assoc]; rfl
    · simp [gpr_setReg, gpr_arithFlags, h15]
    · simp [gpr_setReg, gpr_arithFlags, h15, imm_eq hoi]
    · simp [gpr_setReg, gpr_arithFlags, hbx]
    · intro r a b c d; simp [gpr_setReg, gpr_arithFlags, a, b, c, d]
    all_goals rfl
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  have he₁ : Env Ctx St W SP s₁ N := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact hg₁ _ (by decide) (by decide) (by decide) (by decide)) hrd₁ hwr₁
  have dW : (⟨W + BitVec.ofNat 64 o, t⟩ : Region).Disjoint ⟨W + BitVec.ofNat 64 240, 16⟩ :=
    L.w_w (.inl (by omega)) (by omega) (Lay.leN hN)
  have lp : LoopPre s₁ (W + BitVec.ofNat 64 o) (W + BitVec.ofNat 64 240) t :=
    ⟨hsi, hdi, hcx, h1, by omega, covers_left (he₁.perm.wC (by omega) L.nlt), he₁.perm.wC (by omega) L.nlt,
      dW.sub_right (Region.sub_prefix h16)⟩
  refine WP.seq (WP.mono (copyTag_ok s₁ lp) fun s₂ ⟨hm₂, hg₂, hrd₂, hwr₂⟩ => ?_)
  have fz : Frame [⟨W + BitVec.ofNat 64 240, 16⟩] s.mem s₁.mem := by rw [hm₁]; exact zeroT_frame _ _
  have hT : bytesAt s₁.mem (W + BitVec.ofNat 64 o) t = bytesAt s.mem (W + BitVec.ofNat 64 o) t :=
    bytesAt_frame fz (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact dW) (by omega)
  have hlen := length_bytesAt s₁.mem (W + BitVec.ofNat 64 o) t
  have f₂ : Frame [⟨W + BitVec.ofNat 64 240, 16⟩] s.mem s₂.mem := by
    refine fz.trans ?_
    rw [hm₂]
    exact (writeBytes_frame' _ hlen).sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, Region.sub_prefix h16⟩
  have hV : bytesAt s₂.mem (W + BitVec.ofNat 64 240) 16 = bytesAt s.mem (W + BitVec.ofNat 64 o) t ++ zeros (16 - t) := by
    rw [hm₂, hm₁, pad_bytes _ _ _ (by rw [length_bytesAt]; exact h16), length_bytesAt, ← hm₁, hT]
  have hR₂ : bytesAt s₂.mem (W + BitVec.ofNat 64 256) 16 = R ++ zeros (16 - t) := by
    rw [bytesAt_frame f₂ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact L.w_w (.inr (by decide)) (Lay.leN hN) (Lay.leN hN))
      (by decide), hR]
  have he₂ : Env Ctx St W SP s₂ N := he₁.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact hg₂ _ (by decide) (by decide)) hrd₂ hwr₂
  have r₁ := he₂.perm.wR (show 240 + 8 ≤ N by omega) L.nlt
  have r₂ := he₂.perm.wR (show 256 + 8 ≤ N by omega) L.nlt
  have r₃ := he₂.perm.wR (show 248 + 8 ≤ N by omega) L.nlt
  have r₄ := he₂.perm.wR (show 264 + 8 ≤ N by omega) L.nlt
  have h15₂ := he₂.r15
  generalize hX : (s₂.mem.readW (W + BitVec.ofNat 64 240) 64 ^^^ s₂.mem.readW (W + BitVec.ofNat 64 256) 64) |||
    (s₂.mem.readW (W + BitVec.ofNat 64 240 + BitVec.ofNat 64 8) 64 ^^^
      s₂.mem.readW (W + BitVec.ofNat 64 256 + BitVec.ofNat 64 8) 64) = X
  have hXe : X = 0 ↔ bytesAt s.mem (W + BitVec.ofNat 64 o) t = R := by
    rw [← hX, words_eq, hV, hR₂]
    constructor
    · intro e; exact List.append_cancel_right e
    · intro e; rw [e]
  have e248 : W + BitVec.ofNat 64 240 + BitVec.ofNat 64 8 = W + BitVec.ofNat 64 248 := add_ofNat_assoc ..
  have e264 : W + BitVec.ofNat 64 256 + BitVec.ofNat 64 8 = W + BitVec.ofNat 64 264 := add_ofNat_assoc ..
  rw [e248, e264] at hX
  refine WP.run (Q := fun s₃ => s₃.gpr .rax = (if X = 0 then 1 else 0) ∧ s₃.gpr .r13 = s₂.gpr .r13 ∧
      s₃.gpr .r14 = s₂.gpr .r14 ∧ s₃.gpr .r15 = s₂.gpr .r15 ∧ s₃.gpr .rsp = s₂.gpr .rsp ∧ s₃.mem = s₂.mem ∧
      s₃.rd = s₂.rd ∧ s₃.wr = s₂.wr)
    ⟨_, by xrun [h15₂, r₁, r₂, r₃, r₄], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ fun s₃ ⟨hax, h13, h14, h15', hsp, hm, hrd, hwr⟩ =>
      ⟨he₂.keep (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> with_reducible assumption) hrd hwr,
       by rw [hax]; simp only [hXe], hm ▸ f₂⟩
  · simp only [gpr_setReg, gpr_arithFlags, cf_setReg, cf_arithFlags, ite_true, ite_false, reduceCtorEq, hX]
    by_cases e : X = 0
    · subst e; rfl
    · have : ¬ X.toNat < 1 := fun h => e (BitVec.eq_of_toNat_eq (by simp; omega))
      simp only [e, ite_false, show (1#64 : BitVec 64).toNat = 1 from rfl, this, decide_false]
      rfl
  all_goals rfl

end

end VG.Proof.AesGcm.X86_64
