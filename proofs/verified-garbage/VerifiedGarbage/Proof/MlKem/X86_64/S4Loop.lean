module

public import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Wide
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Zmm
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Vec
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Parse
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
import VerifiedGarbage.Impl.MlKem.X86_64.Frag
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.MlKem.X86_64.VPack
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.ZFrame

/-!
# ML-KEM on x86-64: `vg_mlkem_sample_ntt4_avx2`, sampling

The setup of the loop on seed `k`'s buffer loads the constants of the vector
code from the table (`setup_ok` for the first 168 iterations, from no
coefficients, `contSetup_ok` for the 112 more, from those kept), and the
loop runs groups of eight iterations of `SampleNTT`'s loop on the buffer, to
polynomial `k` (`vgrp_ok`): for 16-bit coefficients with the vector code
while there are fewer than 241 coefficients (`vec_ok`: `vec1_ok` for
`vcand`, `vec2a_ok` and `vec2b_ok` for the two halves of `vput`), and
otherwise eight iterations of `vg_mlkem_sample_ntt`'s loop (`sca_ok`);
`loop_ok` runs `8 N` of them.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.S4

variable {w16 : Bool}

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Sample4
open VG.Spec.MlKem
open VG.Proof.MlKem (xofByte sampleAfter)

/-! ## The constants -/

theorem cst_vals : (consts.getD 1 0 ++ consts.getD 0 0 = shufW 0 ∧ consts.getD 3 0 ++ consts.getD 2 0 = shufW 1) ∧
    (consts.getD 5 0 ++ consts.getD 4 0 = fffW ∧ consts.getD 7 0 ++ consts.getD 6 0 = fffW) ∧
    (consts.getD 9 0 ++ consts.getD 8 0 = qW ∧ consts.getD 11 0 ++ consts.getD 10 0 = qW) := by
  decide

/-- Lane `l` of constant `c`, from the static. -/
theorem cst_lane {c l : Nat} (hc : c < 3) (hl : l < 2) :
    (if l = 0 then tblWords.getD (512 + 4 * c + 1) 0 ++ tblWords.getD (512 + 4 * c) 0
      else tblWords.getD (512 + 4 * c + 3) 0 ++ tblWords.getD (512 + 4 * c + 2) 0) =
      consts.getD (4 * c + 2 * l + 1) 0 ++ consts.getD (4 * c + 2 * l) 0 := by
  rcases (by omega_arith : l = 0 ∨ l = 1) with rfl | rfl
  · rw [ite_eq_left rfl, show 512 + 4 * c + 1 = 512 + (4 * c + 1) by omega_arith, tblWords_cst (by omega_arith),
      tblWords_cst (by omega_arith)]
    simp only [Nat.mul_zero, Nat.add_zero]
  · rw [ite_eq_right (by decide), show 512 + 4 * c + 3 = 512 + (4 * c + 3) by omega_arith,
      show 512 + 4 * c + 2 = 512 + (4 * c + 2) by omega_arith, tblWords_cst (by omega_arith), tblWords_cst (by omega_arith)]

/-- Where the constants are in the static. -/
theorem cst_at {s : State} (ht : TabOK s) {c : Nat} (hc : c < 3) :
    (s.ea (at_ .r11 (oCst + 32 * c)) - s.syms tblName).toNat = 8 * (512 + 4 * c) := by
  rw [ea_at, show s.gpr .r11 = s.syms tblName from ht, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  simp only [oCst]; omega_arith

/-! ## The loop -/

/-- The coefficients only grow. -/
theorem Lt_mono (σ : State) (K t : Nat) : ∀ u, (Lt σ K t).length ≤ (Lt σ K (t + u)).length
  | 0 => Nat.le_refl _
  | u + 1 => Nat.le_trans (Lt_mono σ K t u) (by
      simp only [Lt]
      rw [← Nat.add_assoc, sampleAfter_succ]
      exact (Proof.MlKem.sampleStepCap_prefix _ _ _ _).length_le)

/-- At iteration `b + t` of the loop on seed `K`: the constants are in place
for 16-bit coefficients while there are fewer than 241 coefficients. -/
structure LVW (w16 : Bool) (σ s₀ : State) (K b t : Nat) (s : State) : Prop where
  lat : LAtW w16 σ s₀ K b t s
  vc : w16 = true → (Lt σ K (b + t)).length < 241 → VC s

theorem setup_eq (K : Nat) (w16 : Bool) (n : Nat) : setup K w16 n = [.mov .rsi (.reg .rbx),
    .alu .add .rsi (.imm (BitVec.ofNat 32 (oBuf + 504 * K))), .alu32 .xor .rdi (.reg .rdi), .mov .rbp (.reg .r13),
    .alu .add .rbp (.imm (BitVec.ofNat 32 (pBytes w16 * K))), .mov32 .r10 (.imm (BitVec.ofNat 32 n))] := rfl

theorem contSetup_eq (K : Nat) (w16 : Bool) (n : Nat) : contSetup K w16 n = [.mov .rsi (.reg .rbx),
    .alu .add .rsi (.imm (BitVec.ofNat 32 (oBuf + 504 * K))), .mov .rdi (.mem (at_ .rbx (oCnt + 8 * K))),
    .mov .rbp (.reg .r13), .alu .add .rbp (.imm (BitVec.ofNat 32 (pBytes w16 * K))),
    .mov32 .r10 (.imm (BitVec.ofNat 32 n))] := rfl

theorem zext_ofNat {n : Nat} (hn : n < 2 ^ 32) : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega_arith

theorem cstLoad_eq : cstLoad = [.vmovdquTbl .xmm8 (at_ .r11 (oCst + 32 * 0)) tblName tblWords,
    .vmovdquTbl .xmm9 (at_ .r11 (oCst + 32 * 1)) tblName tblWords,
    .vmovdquTbl .xmm10 (at_ .r11 (oCst + 32 * 2)) tblName tblWords] := rfl

section
variable {σ : State} (hp : PreW w16 σ)
include hp

omit hp in
/-- The constants of the vector code, from the static. -/
theorem cstV_ok {s₀ : State} {K b t : Nat} {s : State} (l₁ : LAtW w16 σ s₀ K b t s) :
    WP isa (.block cstLoad) s fun s' => LAtW w16 σ s₀ K b t s' ∧ VC s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have tab := l₁.lb.tab
  have hl : ∀ c < 3, (512 + 4 * c) + 4 ≤ tblWords.length := fun c hc => by rw [tblWords_length]; omega_arith
  rw [cstLoad_eq]
  refine wp_vtbl tab (cst_at tab (by decide)) (hl 0 (by decide)) fun s₂ u₂ =>
    have t₂ := tab.of (by rw [u₂.gpr]) u₂.syms
    wp_vtbl t₂ (cst_at t₂ (by decide)) (hl 1 (by decide)) fun s₃ u₃ =>
    have t₃ := t₂.of (by rw [u₃.gpr]) u₃.syms
    wp_vtbl t₃ (cst_at t₃ (by decide)) (hl 2 (by decide)) fun s₄ u₄ => WP.block_nil ?_
  have g : s₄.gpr = s.gpr := by rw [u₄.gpr, u₃.gpr, u₂.gpr]
  have m : s₄.mem = s.mem := by rw [u₄.mem, u₃.mem, u₂.mem]
  obtain ⟨⟨c0, c1⟩, ⟨c2, c3⟩, ⟨c4, c5⟩⟩ := cst_vals
  have cl : ∀ c < 3, ∀ l < 2, _ := fun c (hc : c < 3) l (hl : l < 2) => cst_lane hc hl
  refine ⟨l₁.same g m (by rw [u₄.rd, u₃.rd, u₂.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr]) (by rw [u₄.syms, u₃.syms, u₂.syms]),
    ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, by rw [g]⟩
  · rw [u₄.other _ (by decide) l hl, u₃.other _ (by decide) l hl, u₂.val l hl, cl 0 (by decide) l hl]
    rcases (by bdd_omega : l = 0 ∨ l = 1) with rfl | rfl; exacts [c0, c1]
  · rw [u₄.other _ (by decide) l hl, u₃.val l hl, cl 1 (by decide) l hl]
    rcases (by bdd_omega : l = 0 ∨ l = 1) with rfl | rfl; exacts [c2, c3]
  · rw [u₄.val l hl, cl 2 (by decide) l hl]
    rcases (by bdd_omega : l = 0 ∨ l = 1) with rfl | rfl; exacts [c4, c5]

omit hp in
/-- The constants of the vector code, from the static. -/
theorem cst_ok {s₀ : State} {K b t : Nat} {s : State} (l₁ : LAtW w16 σ s₀ K b t s) :
    WP isa (.block cstLoad) s fun s' => LVW w16 σ s₀ K b t s' ∧ s'.gpr .r10 = s.gpr .r10 :=
  WP.mono (cstV_ok l₁) fun _ ⟨l, v, h10⟩ => ⟨⟨l, fun _ _ => v⟩, h10⟩

/-- The setup of the first 168 iterations on seed `K`, from `LBW w16 σ s K 0`, with `r10 := n`. -/
theorem setupN_ok {K : Nat} (hK : K < 4) {n : Nat} (hn : n < 2 ^ 32) {s : State} (h : LBW w16 σ s K 0 s) :
    WP isa (.block (setup K w16 n)) s fun s' => LAtW w16 σ s K 0 0 s' ∧ s'.gpr .r10 = BitVec.ofNat 64 n := by
  rw [setup_eq]
  refine WP.mono_syms (WP.keep [.rsi, .rdi, .rbp, .r10] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rsi = at' σ (oBuf + 504 * K) ∧ s'.gpr .rdi = 0 ∧ s'.gpr .rbp = poly4W w16 (aP σ) K ∧
      s'.gpr .r10 = BitVec.ofNat 64 n)
    (by xrun [h.env.rbx, h.env.r13, sx_ofNat (show oBuf + 504 * K < 2 ^ 31 by simp only [oBuf]; omega_arith),
      sx_ofNat (show pBytes w16 * K < 2 ^ 31 by wd_omega), zext_ofNat hn]) rfl)
    fun s₁ ⟨⟨hm, hsi, hdi, hbp, h10⟩, k₁⟩ sy => ⟨⟨h.keep hm k₁ sy, by rw [hsi, Nat.mul_zero, add_ofNat_zero],
      by rw [hdi]; rfl, hbp, fun k hk => absurd hk (by simp [sampleAfter])⟩, h10⟩

/-- The setup of the first 168 iterations on seed `K`, from `LBW w16 σ s K 0`. -/
theorem setup_ok {K : Nat} (hK : K < 4) {s : State} (h : LBW w16 σ s K 0 s) :
    WP isa (.block (setup K w16 ++ cstLoad)) s fun s' => LVW w16 σ s K 0 0 s' ∧ s'.gpr .r10 = BitVec.ofNat 64 21 := by
  rw [WP.block_append_iff]
  exact WP.mono (setupN_ok hp hK (by decide) h) fun s₁ ⟨l₁, h10⟩ =>
    WP.mono (cst_ok l₁) fun s' ⟨h', h10'⟩ => ⟨h', by rw [h10', h10]⟩

/-- The setup of the 112 more iterations on seed `K`, from `LBW w16 σ s K 168`, with
the coefficients of the first 168 stored and their number kept. -/
theorem contSetupN_ok {K : Nat} (hK : K < 4) {n : Nat} (hn : n < 2 ^ 32) {s : State} (h : LBW w16 σ s K 168 s)
    (hj : s.mem.readW (at' σ (oCnt + 8 * K)) 64 = BitVec.ofNat 64 (Lt σ K 168).length)
    (hst : Stored w16 s.mem (poly4W w16 (aP σ) K) (Lt σ K 168)) :
    WP isa (.block (contSetup K w16 n)) s fun s' => LAtW w16 σ s K 168 0 s' ∧ s'.gpr .r10 = BitVec.ofNat 64 n := by
  obtain hin : InRegions (s.rd ++ s.wr) (scr σ + BitVec.ofNat 64 (oCnt + 8 * K)) 8 :=
    in_scr' hp h.env.rd h.env.wr (by simp only [oCnt]; omega_arith)
  rw [contSetup_eq]
  exact WP.mono_syms (WP.keep [.rsi, .rdi, .rbp, .r10] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rsi = at' σ (oBuf + 504 * K) ∧ s'.gpr .rdi = BitVec.ofNat 64 (Lt σ K 168).length ∧
      s'.gpr .rbp = poly4W w16 (aP σ) K ∧ s'.gpr .r10 = BitVec.ofNat 64 n)
    (by
      xrun [h.env.rbx, h.env.r13, sx_ofNat (show oBuf + 504 * K < 2 ^ 31 by simp only [oBuf]; omega_arith),
        sx_ofNat (show pBytes w16 * K < 2 ^ 31 by wd_omega), hin, hj, zext_ofNat hn]) rfl)
    fun s₁ ⟨⟨hm, hsi, hdi, hbp, h10⟩, k₁⟩ sy => ⟨⟨h.keep hm k₁ sy, by rw [hsi, Nat.mul_zero, add_ofNat_zero], hdi,
      hbp, by rw [hm]; exact hst⟩, h10⟩

theorem contSetup_ok {K : Nat} (hK : K < 4) {s : State} (h : LBW w16 σ s K 168 s)
    (hj : s.mem.readW (at' σ (oCnt + 8 * K)) 64 = BitVec.ofNat 64 (Lt σ K 168).length)
    (hst : Stored w16 s.mem (poly4W w16 (aP σ) K) (Lt σ K 168)) :
    WP isa (.block (contSetup K w16 ++ cstLoad)) s fun s' => LVW w16 σ s K 168 0 s' ∧ s'.gpr .r10 = BitVec.ofNat 64 14 := by
  rw [WP.block_append_iff]
  exact WP.mono (contSetupN_ok hp hK (by decide) h hj hst) fun s₁ ⟨l₁, h10⟩ =>
    WP.mono (cst_ok l₁) fun s' ⟨h', h10'⟩ => ⟨h', by rw [h10', h10]⟩

/-- Eight iterations of `vg_mlkem_sample_ntt`'s loop. -/
theorem sca_ok {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 8 ≤ 168) (hbt : b + t + 8 ≤ 280) {s : State}
    (h : LAtW w16 σ s₀ K b t s) :
    WP isa (sca8 w16) s fun s' =>
      LAtW w16 σ s₀ K b (t + 8) s' ∧ s'.gpr .r10 = s.gpr .r10 :=
  WP.seq (WP.mono_syms (WP.keep [.rcx] (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .rcx = BitVec.ofNat 64 8)
      (by xrun) rfl) fun s₁ ⟨⟨hm, hc⟩, k⟩ sy =>
    wp_countdown (cnt := .rcx) (N := 8) (by decide) (by decide)
      (fun u s' => LAtW w16 σ s₀ K b (t + u) s' ∧ s'.gpr .r10 = s.gpr .r10 ∧ s'.syms = s.syms)
      (fun u hu s' ⟨hl, h10, hs⟩ _ => WP.mono_syms (WP.gpr (lat_step hp hK (by bdd_omega) (by bdd_omega) hl) (r := .r10)
        (by cases w16 <;> decide))
        fun s'' ⟨⟨hl', hc, hz⟩, h10'⟩ sy' => ⟨⟨by rw [← Nat.add_assoc]; exact hl', h10'.trans h10, sy'.trans hs⟩, hc, hz⟩)
      (fun _ h => ⟨h.1, h.2.1⟩) ⟨h.same' hm k sy, by rw [k.gpr (by decide)], sy⟩ hc)

omit hp in
/-- The 24 bytes of the iterations `b + t` to `b + t + 7`. -/
theorem vbytes {s₀ : State} {K b t : Nat} (ht : t + 8 ≤ 168) (hbt : b + t + 8 ≤ 280) {s : State}
    (h : LAtW w16 σ s₀ K b t s) {i : Nat} (hi : i < 24) :
    (byteY (s.mem.readW (s.gpr .rsi) 256) i).toNat = (xofByte (B σ K) (3 * (b + t) + i)).toNat := by
  rw [byteY, byte_readW _ _ (by bdd_omega), out_byte h (by bdd_omega) (by bdd_omega)]

omit hp in
/-- Candidate `k` of the 24 bytes, candidate `k % 8` of the four chunks of its half. -/
theorem vcand_eq {s₀ : State} {K b t : Nat} (ht : t + 8 ≤ 168) (hbt : b + t + 8 ≤ 280) {s : State}
    (h : LAtW w16 σ s₀ K b t s) {k : Nat} (hk : k < 16) :
    candN (fun i => (byteY (s.mem.readW (s.gpr .rsi) 256) i).toNat) k =
      cand4 (xofByte (B σ K)) (3 * (b + t) + 12 * (k / 8)) (k % 8) := by
  unfold candN cand4 cb
  dsimp only
  rw [vbytes ht hbt h (i := 3 * (k / 2) + k % 2) (by bdd_omega),
    vbytes ht hbt h (i := 3 * (k / 2) + k % 2 + 1) (by bdd_omega), show k % 8 % 2 = k % 2 by omega_arith]
  obtain e : 3 * (b + t) + 12 * (k / 8) + 3 * (k % 8 / 2) = 3 * (b + t) + 3 * (k / 2) := by omega_arith
  split
  · rw [show 3 * (b + t) + (3 * (k / 2) + k % 2) = 3 * (b + t) + 3 * (k / 2) by bdd_omega,
      show 3 * (b + t) + (3 * (k / 2) + k % 2 + 1) = 3 * (b + t) + 3 * (k / 2) + 1 by bdd_omega, e]
  · rw [show 3 * (b + t) + (3 * (k / 2) + k % 2) = 3 * (b + t) + 3 * (k / 2) + 1 by bdd_omega,
      show 3 * (b + t) + (3 * (k / 2) + k % 2 + 1) = 3 * (b + t) + 3 * (k / 2) + 2 by bdd_omega, e]

omit hp in
/-- The coefficients of the four chunks from byte `p` are those of the mask's bits. -/
theorem acc_mask {X : BitVec 256} {out : Nat → Byte} {p l : Nat}
    (hc : ∀ k < 8, candN (fun i => (byteY X i).toNat) (8 * l + k) = cand4 out p k) :
    acc4 out p = (setBits (maskL X l)).map fun k => ofNat (cand4 out p k) := by
  rw [acc4, maskL, setBits_bsum, q_eq]
  congr 1
  apply List.filter_congr
  intro k hk
  rw [hc k (List.mem_range.mp hk)]

omit hp in
/-- The words of a lane after the compaction are its coefficients. -/
theorem comp_words {X : BitVec 256} {out : Nat → Byte} {p l : Nat} (hl : l < 2)
    (hc : ∀ k < 8, candN (fun i => (byteY X i).toNat) (8 * l + k) = cand4 out p k) :
    ∀ i < (acc4 out p).length, ((compW X l).extractLsb' (cw true * i) (cw true)).toNat = ((acc4 out p).getD i 0).val := by
  intro i hi
  rw [acc_mask hc, List.length_map] at hi
  rw [acc_mask hc]
  obtain hs := setBits_lt hi
  obtain hq : cand4 out p ((setBits (maskL X l)).getD i 0) < q := by
    obtain hmem : (setBits (maskL X l)).getD i 0 ∈ setBits (maskL X l) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    generalize (setBits (maskL X l)).getD i 0 = x at hmem ⊢
    rw [maskL, setBits_bsum, List.mem_filter, decide_eq_true_eq] at hmem
    rw [← hc _ (List.mem_range.mp hmem.1), q_eq]; exact hmem.2
  show (word (compW X l) i).toNat = _
  rw [compW, pshufb_idxV _ hi, cand_word X hl hs, hc _ hs]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some, ofNat, Fin.val_ofNat] at hq ⊢
  exact (Nat.mod_eq_of_lt hq).symm

omit hp in
/-- The mask of the candidates less than `q` of half `l` of the 24 bytes. -/
theorem maskL_eq {s₀ : State} {K b t : Nat} (ht : t + 8 ≤ 168) (hbt : b + t + 8 ≤ 280) {s : State}
    (h : LAtW w16 σ s₀ K b t s) {l : Nat} (hl : l < 2) :
    maskL (s.mem.readW (s.gpr .rsi) 256) l =
      bsum (fun i => decide (cand4 (xofByte (B σ K)) (3 * (b + t) + 12 * l) i < 3329)) 8 :=
  bsum_congr fun i hi => by
    rw [vcand_eq ht hbt h (by omega_arith), show (8 * l + i) / 8 = l by omega_arith, show (8 * l + i) % 8 = i by omega_arith]

/-- `s₁` after `vcand` from `s`. -/
abbrev VIF (s s₁ : State) : Prop :=
    (s₁.gpr .rax).toNat = maskL (s.mem.readW (s.gpr .rsi) 256) 0 + 256 * maskL (s.mem.readW (s.gpr .rsi) 256) 0 +
      65536 * maskL (s.mem.readW (s.gpr .rsi) 256) 1 + 16777216 * maskL (s.mem.readW (s.gpr .rsi) 256) 1 ∧
    (∀ l < 2, s₁.lane .xmm0 l = candW (s.mem.readW (s.gpr .rsi) 256) l) ∧ VC s₁ ∧ s₁.mem = s.mem ∧
    s₁.rd = s.rd ∧ s₁.wr = s.wr ∧ s₁.syms = s.syms ∧ ∀ r, r ≠ .rax → s₁.gpr r = s.gpr r

/-- After `vcand`, at iteration `b + t` with fewer than 241 coefficients. -/
def VIW (w16 : Bool) (σ s₀ : State) (K b t : Nat) (s₁ : State) : Prop :=
  ∃ s, LAtW w16 σ s₀ K b t s ∧ (Lt σ K (b + t)).length < 241 ∧ VIF s s₁

/-- After `vcand` and `vputA`, at iteration `b + t` with fewer than 241 coefficients. -/
def VPW (w16 : Bool) (σ s₀ : State) (K b t : Nat) (s₂ : State) : Prop :=
  ∃ s s₁, LAtW w16 σ s₀ K b t s ∧ (Lt σ K (b + t)).length < 241 ∧ VIF s s₁ ∧
    VPA (s.mem.readW (s.gpr .rsi) 256) s₁ s₂

/-- The candidates of eight iterations and their mask. -/
theorem vec1_ok {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 8 ≤ 168) {s : State} (h : LAtW w16 σ s₀ K b t s)
    (hv : VC s) (hl : (Lt σ K (b + t)).length < 241) :
    WP isa (.block vcand) s fun s₁ => VIW w16 σ s₀ K b t s₁ ∧ s₁.gpr .r10 = s.gpr .r10 := by
  obtain hrsi : s.gpr .rsi = at' σ (oBuf + 504 * K + 3 * t) := by rw [h.rsi, at', at', Offset.add_add]
  obtain hin : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 32 := by
    rw [hrsi]; exact in_scr' hp h.lb.env.rd h.lb.env.wr (by simp only [oBuf]; omega_arith)
  exact WP.mono (vcand_ok hv hin) fun s₁ h₁ => ⟨⟨s, h, hl, h₁⟩, h₁.2.2.2.2.2.2.2 _ (by decide)⟩

/-- The output region holds 8 coefficients from `n`. -/
theorem out_reg (hw : w16 = true) {s₀ : State} {K b t : Nat} (hK : K < 4) {s : State} (h : LAtW w16 σ s₀ K b t s)
    {s₁ : State} (wr₁ : s₁.wr = s.wr) {n : Nat} (hn : n + 8 ≤ 256) :
    InRegions s₁.wr (poly4W true (aP σ) K + BitVec.ofNat 64 (2 * n)) 16 := by
  subst hw
  rw [wr₁, h.lb.env.wr, hp.wr]
  exact ⟨aRW true σ, by simp, by
    rw [poly4W, Offset.add_add]; exact Offset.contains_base _ (by simp only [pBytes, ↓reduceIte]; omega_arith)
      (by simp only [pBytes, ↓reduceIte]; omega_arith)⟩

/-- The low half's coefficients, after `vcand`. -/
theorem vec2a_ok (hw : w16 = true) {s₀ : State} {K b t : Nat} (hK : K < 4) {s₁ : State}
    (hi : VIW w16 σ s₀ K b t s₁) :
    WP isa (.block vputA) s₁ fun s₂ => VPW w16 σ s₀ K b t s₂ ∧ s₂.gpr .r10 = s₁.gpr .r10 := by
  subst hw
  obtain ⟨s, h, hl, hf⟩ := hi
  obtain ⟨hax, h0, -, -, -, wr₁, sy₁, g₁⟩ := id hf
  obtain hdi : (s₁.gpr .rdi).toNat = (Lt σ K (b + t)).length := by
    rw [g₁ _ (by decide), h.rdi, ofNat64_toNat (by omega_arith)]
  obtain hbp : s₁.gpr .rbp = poly4W true (aP σ) K := by rw [g₁ _ (by decide), h.rbp]
  exact WP.mono (vputA_ok h0 hax (by rw [g₁ _ (by decide), sy₁]; exact h.lb.tab) (by rw [hdi]; omega_arith)
    (by rw [hbp, hdi]; exact out_reg hp rfl hK h wr₁ (by omega_arith)))
    fun s₂ hv => ⟨⟨s, s₁, h, hl, hf, hv⟩, hv.gpr _ (by decide) (by decide) (by decide)⟩

/-- The high half's coefficients, after `vputA`. -/
theorem vec2b_ok (hw : w16 = true) {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 8 ≤ 168)
    (hbt : b + t + 8 ≤ 280) {s₂ : State} (hi : VPW w16 σ s₀ K b t s₂) :
    WP isa (.block vputB) s₂ fun s' =>
      LAtW w16 σ s₀ K b (t + 8) s' ∧ VC s' ∧ s'.gpr .r10 = s₂.gpr .r10 := by
  subst hw
  obtain ⟨s, s₁, h, hl, ⟨-, -, c₁, m₁, rd₁, wr₁, sy₁, g₁⟩, hv⟩ := hi
  obtain hc0 : ∀ k < 8, candN (fun i => (byteY (s.mem.readW (s.gpr .rsi) 256) i).toNat) (8 * 0 + k) =
      cand4 (xofByte (B σ K)) (3 * (b + t)) k := fun k hk => by
    rw [vcand_eq ht hbt h (by omega_arith), show (8 * 0 + k) / 8 = 0 by omega_arith, show (8 * 0 + k) % 8 = k by omega_arith,
      Nat.mul_zero, Nat.add_zero]
  obtain hc1 : ∀ k < 8, candN (fun i => (byteY (s.mem.readW (s.gpr .rsi) 256) i).toNat) (8 * 1 + k) =
      cand4 (xofByte (B σ K)) (3 * (b + t) + 12) k := fun k hk => by
    rw [vcand_eq ht hbt h (by omega_arith), show (8 * 1 + k) / 8 = 1 by omega_arith, show (8 * 1 + k) % 8 = k by omega_arith, Nat.mul_one]
  obtain hA0 := acc4_length (xofByte (B σ K)) (3 * (b + t))
  obtain hA1 := acc4_length (xofByte (B σ K)) (3 * (b + t) + 12)
  obtain e0 : (VG.Impl.MlKem.X86_64.Sample4.setBits (maskL (s.mem.readW (s.gpr .rsi) 256) 0)).length = (acc4 (xofByte (B σ K)) (3 * (b + t))).length := by
    rw [acc_mask hc0, List.length_map]
  obtain e1 : (VG.Impl.MlKem.X86_64.Sample4.setBits (maskL (s.mem.readW (s.gpr .rsi) 256) 1)).length = (acc4 (xofByte (B σ K)) (3 * (b + t) + 12)).length := by
    rw [acc_mask hc1, List.length_map]
  obtain hdi : (s₁.gpr .rdi).toNat = (Lt σ K (b + t)).length := by
    rw [g₁ _ (by decide), h.rdi, ofNat64_toNat (by omega_arith)]
  obtain hbp : s₁.gpr .rbp = poly4W true (aP σ) K := by rw [g₁ _ (by decide), h.rbp]
  refine WP.mono (vputB_gen (n := 24) (by decide) (by decide) (by decide) (bsum_lt _ 8) hv
    (by rw [g₁ _ (by decide), sy₁]; exact h.lb.tab) (by rw [hdi]; omega_arith)
    (by rw [hbp, hdi, e0]; exact out_reg hp rfl hK h wr₁ (by omega_arith)))
    fun s₂ ⟨hm₂, hdi₂, hsi₂, l₂, rd₂, wr₂, sy₂, g₂⟩ => ?_
  rw [hbp, hdi, e0, m₁] at hm₂
  rw [hdi, e0, e1] at hdi₂
  obtain hL8 : Lt σ K (b + (t + 8)) = Lt σ K (b + t) ++ acc4 (xofByte (B σ K)) (3 * (b + t)) ++
      acc4 (xofByte (B σ K)) (3 * (b + t) + 12) := by
    have hl' : (sampleAfter [] (xofByte (B σ K)) (b + t)).length < 241 := hl
    rw [← Nat.add_assoc]; exact sampleAfter_eight (by rw [n_eq]; omega_arith)
  obtain ca : ∀ n, cAddr true (poly4W true (aP σ) K) n = poly4W true (aP σ) K + BitVec.ofNat 64 (2 * n) := fun _ => rfl
  obtain st0 := stored_write8 h.stored (by omega_arith) hA0 (compW (s.mem.readW (s.gpr .rsi) 256) 0)
    (comp_words (by decide) hc0)
  obtain st1 := stored_write8 st0 (by rw [List.length_append]; omega_arith) hA1 (compW (s.mem.readW (s.gpr .rsi) 256) 1)
    (comp_words (by decide) hc1)
  rw [ca, ca, List.length_append] at st1
  obtain hf : Frame [cRegion true (poly4W true (aP σ) K)] s.mem s₂.mem := by
    rw [hm₂]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by simp only [cw, ↓reduceIte]; omega_arith) (by omega_arith))).writeW
      (List.mem_singleton_self _) _ (Offset.contains_base _ (by simp only [cw, ↓reduceIte]; omega_arith) (by omega_arith))
  obtain gk : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rdi → r ≠ .rsi → s₂.gpr r = s.gpr r := fun r h1 h2 h3 h4 => by
    rw [g₂ r h1 h2 h3 h4, g₁ r h1]
  refine ⟨⟨h.lb.poly hp hK hf (rd₂.trans rd₁) (wr₂.trans wr₁) (fun r hr => gk r ?_ ?_ ?_ ?_) (sy₂.trans sy₁), ?_, ?_,
    by rw [gk _ (by decide) (by decide) (by decide) (by decide), h.rbp], by rw [hL8, hm₂]; exact st1⟩, c₁.of l₂,
    by rw [gk _ (by decide) (by decide) (by decide) (by decide), hv.gpr _ (by decide) (by decide) (by decide),
      g₁ _ (by decide)]⟩
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                 rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  · rw [hsi₂, g₁ _ (by decide), h.rsi, show (24 : BitVec 32).signExtend 64 = BitVec.ofNat 64 24 from rfl, Offset.add_add]
    exact congrArg (fun x => at' σ (oBuf + 504 * K) + BitVec.ofNat 64 x) (by omega_arith)
  · rw [hL8]
    apply BitVec.eq_of_toNat_eq
    simp only [List.length_append, BitVec.toNat_ofNat]
    omega_arith

/-- The stores of eight iterations' coefficients, after `vcand`. -/
theorem vec2_ok (hw : w16 = true) {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 8 ≤ 168)
    (hbt : b + t + 8 ≤ 280) {s₁ : State} (hi : VIW w16 σ s₀ K b t s₁) :
    WP isa (.block vput) s₁ fun s' =>
      LAtW w16 σ s₀ K b (t + 8) s' ∧ VC s' ∧ s'.gpr .r10 = s₁.gpr .r10 := by
  rw [show vput = vputA ++ vputB from rfl, WP.block_append_iff]
  exact WP.mono (vec2a_ok hp hw hK hi) fun s₂ ⟨hv, g₂⟩ =>
    WP.mono (vec2b_ok hp hw hK ht hbt hv) fun s' ⟨l', c', h10⟩ => ⟨l', c', by rw [h10, g₂]⟩

/-- Eight iterations with the vector code, from fewer than 241 coefficients. -/
theorem vec_ok (hw : w16 = true) {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 8 ≤ 168)
    (hbt : b + t + 8 ≤ 280) {s : State} (h : LAtW w16 σ s₀ K b t s) (hv : VC s) (hl : (Lt σ K (b + t)).length < 241) :
    WP isa (.seq (.block vcand) (.block vput)) s fun s' =>
      LAtW w16 σ s₀ K b (t + 8) s' ∧ VC s' ∧ s'.gpr .r10 = s.gpr .r10 :=
  WP.seq (WP.mono (vec1_ok hp hK ht h hv hl) fun s₁ ⟨hi, g₁⟩ =>
    WP.mono (vec2_ok hp hw hK ht hbt hi) fun s' ⟨l', c', h10⟩ => ⟨l', c', by rw [h10, g₁]⟩)

omit hp in
theorem cmp241_ok (s : State) :
    WP isa (.block [.alu .cmp .rdi (.imm 241)]) s fun s' =>
      s'.cf = some (decide ((s.gpr .rdi).toNat < 241)) ∧ s'.mem = s.mem ∧ s'.gpr = s.gpr ∧
        s'.rd = s.rd ∧ s'.wr = s.wr ∧ ∀ x l, s'.lane x l = s.lane x l := by
  xrun [show BitVec.signExtend 64 (241 : BitVec 32) = 241 by decide, show (241 : BitVec 64).toNat = 241 from rfl]
  exact fun _ _ => rfl

omit hp in
theorem cmp256_ok (s : State) :
    WP isa (.block [.alu .cmp .rdi (.imm 256)]) s fun s' =>
      s'.cf = some (decide ((s.gpr .rdi).toNat < 256)) ∧ s'.mem = s.mem ∧ s'.gpr = s.gpr ∧
        s'.rd = s.rd ∧ s'.wr = s.wr ∧ ∀ x l, s'.lane x l = s.lane x l := by
  xrun [show BitVec.signExtend 64 (256 : BitVec 32) = 256 by decide, show (256 : BitVec 64).toNat = 256 from rfl]
  exact fun _ _ => rfl

omit hp in
/-- With 256 coefficients, eight more iterations store nothing: moving past
their 24 bytes is all of them. -/
theorem skip_ok {s₀ : State} {K b t : Nat} {s : State} (h : LAtW w16 σ s₀ K b t s)
    (hf : (Lt σ K (b + t)).length = 256) :
    WP isa (.block [.alu .add .rsi (.imm 24)]) s fun s' =>
      LAtW w16 σ s₀ K b (t + 8) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  obtain e : Lt σ K (b + (t + 8)) = Lt σ K (b + t) :=
    Proof.MlKem.sampleAfter_full (by rw [n_eq]; exact hf) _ (by omega_arith)
  refine WP.mono_syms (WP.keep [.rsi] (Q := fun s' => s'.mem = s.mem ∧
      s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 24)
    (by xrun [show BitVec.signExtend 64 (24 : BitVec 32) = BitVec.ofNat 64 24 by decide]) (by decide))
    fun s' ⟨⟨hm, hsi⟩, k⟩ sy => ?_
  exact ⟨⟨h.lb.keep hm k sy, by rw [hsi, h.rsi, Offset.add_add, show 3 * (t + 8) = 3 * t + 24 by omega_arith],
    by rw [k.gpr (by decide), e]; exact h.rdi, by rw [k.gpr (by decide)]; exact h.rbp,
    by rw [hm, e]; exact h.stored⟩, k.gpr (by decide)⟩

/-- Eight iterations with `snBody` while there are fewer than 256 coefficients. -/
theorem scaG_ok {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 8 ≤ 168) (hbt : b + t + 8 ≤ 280) {s : State}
    (h : LAtW w16 σ s₀ K b t s) :
    WP isa (scaG w16) s fun s' => LAtW w16 σ s₀ K b (t + 8) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  refine WP.seq (WP.mono_syms (cmp256_ok s) fun s₁ ⟨hcf, hm, hg, hrd, hwr, _⟩ sy => ?_)
  obtain l₁ : LAtW w16 σ s₀ K b t s₁ := h.same hg hm hrd hwr sy
  obtain hlen : (Lt σ K (b + t)).length ≤ 256 := sampleAfter_length_le (a := []) (by simp) _ (b + t)
  rw [h.rdi, ofNat64_toNat (by bdd_omega)] at hcf
  refine WP.ite _ hcf (fun _ => WP.mono (sca_ok hp hK ht hbt l₁) fun s' ⟨l', h10⟩ => ⟨l', by rw [h10, hg]⟩)
    fun hb => WP.mono (skip_ok l₁ (by have := of_decide_eq_false hb; omega_arith)) fun s' ⟨l', h10⟩ =>
      ⟨l', by rw [h10, hg]⟩

/-- Eight iterations of the loop. -/
theorem vgrp_ok {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 8 ≤ 168) (hbt : b + t + 8 ≤ 280) {s : State}
    (h : LVW w16 σ s₀ K b t s) :
    WP isa (vgrp w16) s fun s' => LVW w16 σ s₀ K b (t + 8) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  cases w16 with
  | false =>
    exact WP.mono (scaG_ok hp hK ht hbt h.lat) fun s' ⟨l', h10⟩ => ⟨⟨l', fun hw => absurd hw (by decide)⟩, h10⟩
  | true =>
    show WP isa (.seq (.block [.alu .cmp .rdi (.imm 241)]) (.ite .b (.seq (.block vcand) (.block vput)) (scaG true)))
      s _
    refine WP.seq (WP.mono_syms (cmp241_ok s) fun s₁ ⟨hcf, hm, hg, hrd, hwr, hl⟩ sy => ?_)
    obtain l₁ : LAtW true σ s₀ K b t s₁ := h.lat.same hg hm hrd hwr sy
    obtain hlen : (Lt σ K (b + t)).length ≤ 256 := sampleAfter_length_le (a := []) (by simp) _ (b + t)
    rw [h.lat.rdi, ofNat64_toNat (by bdd_omega)] at hcf
    refine WP.ite _ hcf (fun hb => ?_) fun hb => ?_
    · have hb' : (Lt σ K (b + t)).length < 241 := of_decide_eq_true hb
      exact WP.mono (vec_ok hp rfl hK ht hbt l₁ ((h.vc rfl hb').same hl) hb') fun s' ⟨l', c', h10⟩ =>
        ⟨⟨l', fun _ _ => c'⟩, by rw [h10, hg]⟩
    · have hb' : ¬ (Lt σ K (b + t)).length < 241 := of_decide_eq_false hb
      exact WP.mono (scaG_ok hp hK ht hbt l₁) fun s' ⟨l', h10⟩ =>
        ⟨⟨l', fun _ h' => absurd (Nat.lt_of_le_of_lt (Lt_mono σ K (b + t) 8) (by rwa [Nat.add_assoc])) hb'⟩,
          by rw [h10, hg]⟩

omit hp in
theorem sub10_ok (s : State) :
    WP isa (.block [.alu .sub .r10 (.imm 1)]) s fun s' => (s'.mem = s.mem ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧
      s'.zf = some (s.gpr .r10 - 1 == 0) ∧ ∀ x l, s'.lane x l = s.lane x l) ∧ Keep [.r10] s s' := by
  refine WP.keep _ ?_ (by decide)
  xrun
  exact fun _ _ => rfl

/-- `N` iterations of the loop's body: `8 N` iterations of `SampleNTT`'s. -/
theorem loop_ok {s₀ : State} {K b N : Nat} (hK : K < 4) (hN : 0 < N) (hN' : 8 * N ≤ 168) (hbN : b + 8 * N ≤ 280)
    {s : State} (h : LVW w16 σ s₀ K b 0 s) (h10 : s.gpr .r10 = BitVec.ofNat 64 N) :
    WP isa (.loop (Sample4.vbody w16) .ne) s (LAtW w16 σ s₀ K b (8 * N)) := by
  refine wp_countdown (cnt := .r10) (N := N) (by bdd_omega) hN (fun i s => LVW w16 σ s₀ K b (8 * i) s)
    (fun i hi s hs _ => ?_) (fun _ h => h.lat) h h10
  unfold Sample4.vbody
  refine WP.seq (WP.mono (vgrp_ok hp hK (by bdd_omega) (by bdd_omega) hs) fun s₂ ⟨h₂, g₂⟩ =>
      WP.mono_syms (sub10_ok s₂) fun s₃ ⟨⟨hm, h10', hz, hl⟩, k⟩ sy => ?_)
  obtain e : 8 * i + 8 = 8 * (i + 1) := by bdd_omega
  rw [e] at h₂
  exact ⟨⟨h₂.lat.same' hm k sy, fun hw h' => (h₂.vc hw h').same hl⟩, by rw [h10', g₂], by rw [hz, g₂]⟩

/-! ## Sixteen iterations with AVX-512 -/

omit hp in
/-- The 48 bytes of the iterations `b + t` to `b + t + 15`. -/
theorem zbytes {s₀ : State} {K b t : Nat} (ht : t + 16 ≤ 168) (hbt : b + t + 16 ≤ 280) {s : State} (h : LBW w16 σ s₀ K b s)
    (hr : s.gpr .rsi = at' σ (oBuf + 504 * K) + BitVec.ofNat 64 (3 * t)) {i : Nat} (hi : i < 48) :
    (byteZ (s.mem.readW (s.gpr .rsi) 512) i).toNat = (xofByte (B σ K) (3 * (b + t) + i)).toNat := by
  rw [byteZ, byte_readW _ _ (by bdd_omega), h.out_byte hr (by bdd_omega) (by bdd_omega)]

omit hp in
/-- Candidate `k` of the 48 bytes, candidate `k % 8` of the four chunks of its lane. -/
theorem zcand_eq {s₀ : State} {K b t : Nat} (ht : t + 16 ≤ 168) (hbt : b + t + 16 ≤ 280) {s : State}
    (h : LBW w16 σ s₀ K b s) (hr : s.gpr .rsi = at' σ (oBuf + 504 * K) + BitVec.ofNat 64 (3 * t)) {k : Nat} (hk : k < 32) :
    candN (fun i => (byteZ (s.mem.readW (s.gpr .rsi) 512) i).toNat) k =
      cand4 (xofByte (B σ K)) (3 * (b + t) + 12 * (k / 8)) (k % 8) := by
  unfold candN cand4 cb
  dsimp only
  rw [zbytes ht hbt h hr (i := 3 * (k / 2) + k % 2) (by bdd_omega),
    zbytes ht hbt h hr (i := 3 * (k / 2) + k % 2 + 1) (by bdd_omega), show k % 8 % 2 = k % 2 by omega_arith]
  obtain e : 3 * (b + t) + 12 * (k / 8) + 3 * (k % 8 / 2) = 3 * (b + t) + 3 * (k / 2) := by omega_arith
  split
  · rw [show 3 * (b + t) + (3 * (k / 2) + k % 2) = 3 * (b + t) + 3 * (k / 2) by bdd_omega,
      show 3 * (b + t) + (3 * (k / 2) + k % 2 + 1) = 3 * (b + t) + 3 * (k / 2) + 1 by bdd_omega, e]
  · rw [show 3 * (b + t) + (3 * (k / 2) + k % 2) = 3 * (b + t) + 3 * (k / 2) + 1 by bdd_omega,
      show 3 * (b + t) + (3 * (k / 2) + k % 2 + 1) = 3 * (b + t) + 3 * (k / 2) + 2 by bdd_omega, e]

omit hp in
/-- The coefficients of the four chunks from byte `p` are those of the lane's mask's bits. -/
theorem zacc_mask {X : BitVec 512} {out : Nat → Byte} {p l : Nat}
    (hc : ∀ k < 8, candN (fun i => (byteZ X i).toNat) (8 * l + k) = cand4 out p k) :
    acc4 out p = (setBits (zmaskL X l)).map fun k => ofNat (cand4 out p k) := by
  rw [acc4, zmaskL, setBits_bsum, q_eq]
  congr 1
  apply List.filter_congr
  intro k hk
  rw [hc k (List.mem_range.mp hk)]

omit hp in
/-- The words of a lane after the compaction are its coefficients. -/
theorem zcomp_words {X : BitVec 512} {out : Nat → Byte} {p l : Nat}
    (hc : ∀ k < 8, candN (fun i => (byteZ X i).toNat) (8 * l + k) = cand4 out p k) :
    ∀ i < (acc4 out p).length, ((zcompW X l).extractLsb' (cw true * i) (cw true)).toNat = ((acc4 out p).getD i 0).val := by
  intro i hi
  rw [zacc_mask hc, List.length_map] at hi
  rw [zacc_mask hc]
  obtain hs := setBits_lt hi
  obtain hq : cand4 out p ((setBits (zmaskL X l)).getD i 0) < q := by
    obtain hmem : (setBits (zmaskL X l)).getD i 0 ∈ setBits (zmaskL X l) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    generalize (setBits (zmaskL X l)).getD i 0 = x at hmem ⊢
    rw [zmaskL, setBits_bsum, List.mem_filter, decide_eq_true_eq] at hmem
    rw [← hc _ (List.mem_range.mp hmem.1), q_eq]; exact hmem.2
  show (word (zcompW X l) i).toNat = _
  rw [zcompW, pshufb_idxV _ hi, zcandW_word X hs, hc _ hs]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some, ofNat, Fin.val_ofNat] at hq ⊢
  exact (Nat.mod_eq_of_lt hq).symm

/-- The coefficients after the iterations `b + t` to `b + t + 4 l - 1`, while
they are sampled 32 at a time. -/
def Lz (σ : State) (K b t : Nat) : Nat → List Zq
  | 0 => Lt σ K (b + t)
  | l + 1 => Lz σ K b t l ++ acc4 (xofByte (B σ K)) (3 * (b + t) + 12 * l)

omit hp in
theorem Lz_len (σ : State) (K b t : Nat) : ∀ l, (Lz σ K b t l).length ≤ (Lt σ K (b + t)).length + 8 * l
  | 0 => by simp [Lz]
  | l + 1 => by
    have := Lz_len σ K b t l
    have := acc4_length (xofByte (B σ K)) (3 * (b + t) + 12 * l)
    simp only [Lz, List.length_append]; omega_arith

omit hp in
/-- Sixteen iterations from at most 224 coefficients add those of the four lanes. -/
theorem Lz_four {K b t : Nat} (hl : (Lt σ K (b + t)).length < 225) : Lt σ K (b + (t + 16)) = Lz σ K b t 4 := by
  obtain hA := acc4_length (xofByte (B σ K)) (3 * (b + t))
  obtain hA' := acc4_length (xofByte (B σ K)) (3 * (b + t) + 12)
  obtain e8 : Lt σ K (b + t + 8) = Lt σ K (b + t) ++ acc4 (xofByte (B σ K)) (3 * (b + t)) ++
      acc4 (xofByte (B σ K)) (3 * (b + t) + 12) :=
    sampleAfter_eight (by rw [n_eq]; exact (show (Lt σ K (b + t)).length + 16 ≤ 256 by omega_arith))
  obtain l8 := congrArg List.length e8
  simp only [List.length_append] at l8
  obtain e16 : Lt σ K (b + t + 8 + 8) = Lt σ K (b + t + 8) ++ acc4 (xofByte (B σ K)) (3 * (b + t + 8)) ++
      acc4 (xofByte (B σ K)) (3 * (b + t + 8) + 12) :=
    sampleAfter_eight (by rw [n_eq]; exact (show (Lt σ K (b + t + 8)).length + 16 ≤ 256 by omega_arith))
  rw [show b + (t + 16) = b + t + 8 + 8 by omega_arith, e16, e8, show 3 * (b + t + 8) = 3 * (b + t) + 12 * 2 by omega_arith]
  simp only [Lz, Nat.mul_zero, Nat.add_zero, Nat.mul_one,
    show 3 * (b + t) + 12 * 2 + 12 = 3 * (b + t) + 12 * 3 by omega_arith]

/-- Before lane `l` of the AVX-512 code's stores, from `s` at iteration `b + t`. -/
structure ZLI (σ s₀ : State) (K b t : Nat) (X : BitVec 512) (E : Nat) (s : State) (l : Nat) (s' : State) : Prop where
  z0 : ∀ i < 4, s'.zlane .xmm0 i = zcandW X i
  rax : (s'.gpr .rax).toNat = E
  zc : ZC s'
  rdi : s'.gpr .rdi = BitVec.ofNat 64 (Lz σ K b t l).length
  stored : Stored true s'.mem (poly4W true (aP σ) K) (Lz σ K b t l)
  fr : Frame [cRegion true (poly4W true (aP σ) K)] s.mem s'.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms
  gpr : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rdi → s'.gpr r = s.gpr r

/-- The stores of lane `l`'s coefficients. -/
theorem zlane_ok (hw : w16 = true) {s₀ : State} {K b t : Nat} (hK : K < 4) {s : State} (h : LAtW w16 σ s₀ K b t s)
    (hlen : (Lt σ K (b + t)).length < 225) {X : BitVec 512}
    (hc : ∀ l < 4, ∀ k < 8, candN (fun i => (byteZ X i).toNat) (8 * l + k) =
      cand4 (xofByte (B σ K)) (3 * (b + t) + 12 * l) k)
    {l : Nat} (hl : l < 4) {s' : State}
    (hz : ZLI σ s₀ K b t X (zmaskL X 0 + 256 * zmaskL X 1 + 65536 * zmaskL X 2 + 16777216 * zmaskL X 3) s l s') :
    WP isa (.block (zputL l)) s'
      (ZLI σ s₀ K b t X (zmaskL X 0 + 256 * zmaskL X 1 + 65536 * zmaskL X 2 + 16777216 * zmaskL X 3) s (l + 1)) := by
  subst hw
  obtain hL := Lz_len σ K b t l
  obtain hA := acc4_length (xofByte (B σ K)) (3 * (b + t) + 12 * l)
  obtain hdi : (s'.gpr .rdi).toNat = (Lz σ K b t l).length := by rw [hz.rdi, ofNat64_toNat (by omega_arith)]
  obtain hbp : s'.gpr .rbp = poly4W true (aP σ) K := by rw [hz.gpr _ (by decide) (by decide) (by decide), h.rbp]
  refine WP.mono (zputL_ok hz.zc hl hz.z0 hz.rax
    (by rw [hz.gpr _ (by decide) (by decide) (by decide), hz.syms]; exact h.lb.tab) (by rw [hdi]; omega_arith)
    (by rw [hbp, hdi]; exact out_reg hp rfl hK h hz.wr (by omega_arith))) fun s'' hv => ?_
  obtain e0 : zcntL X l = (acc4 (xofByte (B σ K)) (3 * (b + t) + 12 * l)).length := by
    rw [zcntL, zacc_mask (hc l hl), List.length_map]
  obtain ca : ∀ n, cAddr true (poly4W true (aP σ) K) n = poly4W true (aP σ) K + BitVec.ofNat 64 (2 * n) := fun _ => rfl
  obtain st := stored_write8 hz.stored (by omega_arith) hA (zcompW X l) (zcomp_words (hc l hl))
  rw [ca] at st
  refine ⟨fun i hi => by rw [hv.z0 i hi, hz.z0 i hi], by rw [hv.gpr _ (by decide) (by decide)]; exact hz.rax, hv.zc,
    ?_, by rw [hv.mem, hbp, hdi]; exact st, ?_, hv.rd.trans hz.rd, hv.wr.trans hz.wr, hv.syms.trans hz.syms,
    fun r h1 h2 h3 => by rw [hv.gpr r h2 h3, hz.gpr r h1 h2 h3]⟩
  · apply BitVec.eq_of_toNat_eq
    rw [hv.rdi, hdi, e0, BitVec.toNat_ofNat, Lz, List.length_append]
    omega_arith
  · rw [hv.mem, hbp, hdi]
    exact hz.fr.trans ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by simp only [cw, ↓reduceIte]; omega_arith) (by omega_arith)))

omit hp in
theorem add48_ok (s : State) :
    WP isa (.block [.alu .add .rsi (.imm 48)]) s fun s' => (s'.mem = s.mem ∧
      s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 48 ∧ (∀ x i, s'.zlane x i = s.zlane x i) ∧ s'.syms = s.syms) ∧
        Keep [.rsi] s s' := by
  refine WP.keep _ ?_ (by decide)
  xrun [show BitVec.signExtend 64 (48 : BitVec 32) = BitVec.ofNat 64 48 by decide]
  exact ⟨fun _ _ => rfl, rfl⟩

/-- `s₁` after `zcand` from `s`. -/
abbrev ZCF (s s₁ : State) : Prop :=
  (s₁.gpr .rax).toNat = zmaskL (s.mem.readW (s.gpr .rsi) 512) 0 + 256 * zmaskL (s.mem.readW (s.gpr .rsi) 512) 1 +
      65536 * zmaskL (s.mem.readW (s.gpr .rsi) 512) 2 + 16777216 * zmaskL (s.mem.readW (s.gpr .rsi) 512) 3 ∧
    (∀ l < 4, s₁.zlane .xmm0 l = zcandW (s.mem.readW (s.gpr .rsi) 512) l) ∧ ZC s₁ ∧ s₁.mem = s.mem ∧
    s₁.rd = s.rd ∧ s₁.wr = s.wr ∧ s₁.syms = s.syms ∧ ∀ r, r ≠ .rax → s₁.gpr r = s.gpr r

/-- After `zcand`, at iteration `b + t` with at most 224 coefficients. -/
def ZIW (w16 : Bool) (σ s₀ : State) (K b t : Nat) (s₁ : State) : Prop :=
  ∃ s, LAtW w16 σ s₀ K b t s ∧ (Lt σ K (b + t)).length < 225 ∧ ZCF s s₁

omit hp in
/-- The mask of the candidates less than `q` of lane `l` of the 48 bytes. -/
theorem zmaskL_eq {s₀ : State} {K b t : Nat} (ht : t + 16 ≤ 168) (hbt : b + t + 16 ≤ 280) {s : State}
    (h : LAtW w16 σ s₀ K b t s) {l : Nat} (hl : l < 4) :
    zmaskL (s.mem.readW (s.gpr .rsi) 512) l =
      bsum (fun i => decide (cand4 (xofByte (B σ K)) (3 * (b + t) + 12 * l) i < 3329)) 8 :=
  bsum_congr fun i hi => by
    rw [zcand_eq ht hbt h.lb h.rsi (by omega_arith), show (8 * l + i) / 8 = l by omega_arith, show (8 * l + i) % 8 = i by omega_arith]

/-- The candidates of sixteen iterations and their mask. -/
theorem zvec1_ok {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 16 ≤ 168) {s : State} (h : LAtW w16 σ s₀ K b t s)
    (hc : ZC s) (hl : (Lt σ K (b + t)).length < 225) :
    WP isa (.block zcand) s fun s₁ => ZIW w16 σ s₀ K b t s₁ ∧ s₁.gpr .r10 = s.gpr .r10 := by
  obtain hrsi : s.gpr .rsi = at' σ (oBuf + 504 * K + 3 * t) := by rw [h.rsi, at', at', Offset.add_add]
  obtain hin : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 64 := by
    rw [hrsi]; exact in_scr' hp h.lb.env.rd h.lb.env.wr (by simp only [oBuf]; omega_arith)
  exact WP.mono (zcand_ok hc hin) fun s₁ h₁ => ⟨⟨s, h, hl, h₁⟩, h₁.2.2.2.2.2.2.2 _ (by decide)⟩

/-- The mask in `eax` after `zcand` from `s`. -/
abbrev zE (s : State) : Nat :=
  zmaskL (s.mem.readW (s.gpr .rsi) 512) 0 + 256 * zmaskL (s.mem.readW (s.gpr .rsi) 512) 1 +
    65536 * zmaskL (s.mem.readW (s.gpr .rsi) 512) 2 + 16777216 * zmaskL (s.mem.readW (s.gpr .rsi) 512) 3

/-- Before lane `l` of `zput`, at iteration `b + t` with at most 224 coefficients. -/
def ZLW (w16 : Bool) (σ s₀ : State) (K b t l : Nat) (s' : State) : Prop :=
  ∃ s, LAtW w16 σ s₀ K b t s ∧ (Lt σ K (b + t)).length < 225 ∧
    ZLI σ s₀ K b t (s.mem.readW (s.gpr .rsi) 512) (zE s) s l s'

omit hp in
theorem zlw_start (hw : w16 = true) {s₀ : State} {K b t : Nat} {s1 : State} (hi : ZIW w16 σ s₀ K b t s1) :
    ZLW w16 σ s₀ K b t 0 s1 := by
  subst hw
  obtain ⟨s, h, hl, hax, h0, c1, m1, rd1, wr1, sy1, g1⟩ := hi
  exact ⟨s, h, hl, h0, hax, c1, by rw [g1 _ (by decide), h.rdi]; rfl, by rw [m1]; exact h.stored,
    by rw [m1]; exact Frame.refl _ _, rd1, wr1, sy1, fun r hr _ _ => g1 r hr⟩

/-- Lane `l` of `zput`. -/
theorem zlaneW_ok (hw : w16 = true) {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 16 ≤ 168)
    (hbt : b + t + 16 ≤ 280) {l : Nat} (hl : l < 4) {s' : State} (hz : ZLW w16 σ s₀ K b t l s') :
    WP isa (.block (zputL l)) s' fun s'' => ZLW w16 σ s₀ K b t (l + 1) s'' ∧ s''.gpr .r10 = s'.gpr .r10 := by
  subst hw
  obtain ⟨s, h, hlen, z⟩ := hz
  obtain hc' : ∀ l < 4, ∀ k < 8, candN (fun i => (byteZ (s.mem.readW (s.gpr .rsi) 512) i).toNat) (8 * l + k) =
      cand4 (xofByte (B σ K)) (3 * (b + t) + 12 * l) k := fun l hl k hk => by
    rw [zcand_eq ht hbt h.lb h.rsi (by omega_arith), show (8 * l + k) / 8 = l by omega_arith,
      show (8 * l + k) % 8 = k by omega_arith]
  exact WP.mono (zlane_ok hp rfl hK h hlen hc' hl z) fun s'' z' =>
    ⟨⟨s, h, hlen, z'⟩, by rw [z'.gpr _ (by decide) (by decide) (by decide), z.gpr _ (by decide) (by decide) (by decide)]⟩

/-- After the four lanes, `rsi` moves past the 48 bytes. -/
theorem zfinish_ok (hw : w16 = true) {s₀ : State} {K b t : Nat} (hK : K < 4) {s5 : State}
    (hz : ZLW w16 σ s₀ K b t 4 s5) :
    WP isa (.block [.alu .add .rsi (.imm 48)]) s5 fun s' =>
      LAtW w16 σ s₀ K b (t + 16) s' ∧ ZC s' ∧ s'.gpr .r10 = s5.gpr .r10 := by
  subst hw
  obtain ⟨s, h, hl, z5⟩ := hz
  refine WP.mono (add48_ok s5) fun s6 ⟨⟨m6, hsi6, zl6, sy6⟩, k6⟩ => ?_
  obtain g6 : ∀ r, r ≠ .rsi → s6.gpr r = s5.gpr r := fun r hr => k6.gpr (by simp [hr])
  have rd6 : s6.rd = s5.rd := k6.2.1
  have wr6 : s6.wr = s5.wr := k6.2.2
  obtain gk : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rdi → r ≠ .rsi → s6.gpr r = s.gpr r := fun r h1 h2 h3 h4 => by
    rw [g6 r h4, z5.gpr r h1 h2 h3]
  obtain e4 := Lz_four (σ := σ) hl
  refine ⟨⟨h.lb.poly hp hK (by rw [m6]; exact z5.fr) (rd6.trans z5.rd) (wr6.trans z5.wr) (fun r hr => gk r ?_ ?_ ?_ ?_)
      (sy6.trans z5.syms), ?_, ?_, by rw [gk _ (by decide) (by decide) (by decide) (by decide), h.rbp],
      by rw [e4, m6]; exact z5.stored⟩, z5.zc.same fun r _ i _ => zl6 r i, g6 _ (by decide)⟩
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                 rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  · rw [hsi6, z5.gpr _ (by decide) (by decide) (by decide), h.rsi, Offset.add_add]
    exact congrArg (fun x => at' σ (oBuf + 504 * K) + BitVec.ofNat 64 x) (by omega_arith)
  · rw [g6 _ (by decide), z5.rdi, e4]

/-- The stores of sixteen iterations' coefficients, after `zcand`. -/
theorem zvec2_ok (hw : w16 = true) {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 16 ≤ 168)
    (hbt : b + t + 16 ≤ 280) {s1 : State} (hi : ZIW w16 σ s₀ K b t s1) :
    WP isa (.block zput) s1 fun s' => LAtW w16 σ s₀ K b (t + 16) s' ∧ ZC s' ∧ s'.gpr .r10 = s1.gpr .r10 := by
  rw [show zput = zputL 0 ++ (zputL 1 ++ (zputL 2 ++ (zputL 3 ++ [.alu .add .rsi (.imm 48)]))) from rfl]
  exact WP.block_append_iff.mpr (WP.mono (zlaneW_ok hp hw hK ht hbt (by decide) (zlw_start hw hi)) fun s2 ⟨z2, g2⟩ =>
    WP.block_append_iff.mpr (WP.mono (zlaneW_ok hp hw hK ht hbt (by decide) z2) fun s3 ⟨z3, g3⟩ =>
    WP.block_append_iff.mpr (WP.mono (zlaneW_ok hp hw hK ht hbt (by decide) z3) fun s4 ⟨z4, g4⟩ =>
    WP.block_append_iff.mpr (WP.mono (zlaneW_ok hp hw hK ht hbt (by decide) z4) fun s5 ⟨z5, g5⟩ =>
    WP.mono (zfinish_ok hp hw hK z5) fun s' ⟨l', c', h10⟩ => ⟨l', c', by rw [h10, g5, g4, g3, g2]⟩))))

/-- Sixteen iterations with the AVX-512 code, from at most 224 coefficients. -/
theorem zvec_ok (hw : w16 = true) {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 16 ≤ 168) (hbt : b + t + 16 ≤ 280)
    {s : State} (h : LAtW w16 σ s₀ K b t s) (hc : ZC s) (hl : (Lt σ K (b + t)).length < 225) :
    WP isa (.block (zcand ++ zput)) s fun s' =>
      LAtW w16 σ s₀ K b (t + 16) s' ∧ ZC s' ∧ s'.gpr .r10 = s.gpr .r10 :=
  WP.block_append_iff.mpr (WP.mono (zvec1_ok hp hK ht h hc hl) fun s₁ ⟨hi, g₁⟩ =>
    WP.mono (zvec2_ok hp hw hK ht hbt hi) fun s' ⟨l', c', h10⟩ => ⟨l', c', by rw [h10, g₁]⟩)

omit hp in
theorem cmp225_ok (s : State) :
    WP isa (.block [.alu .cmp .rdi (.imm 225)]) s fun s' =>
      s'.cf = some (decide ((s.gpr .rdi).toNat < 225)) ∧ s'.mem = s.mem ∧ s'.gpr = s.gpr ∧
        s'.rd = s.rd ∧ s'.wr = s.wr ∧ (∀ x l, s'.lane x l = s.lane x l) ∧ ∀ x l, s'.zlane x l = s.zlane x l := by
  xrun [show BitVec.signExtend 64 (225 : BitVec 32) = 225 by decide, show (225 : BitVec 64).toNat = 225 from rfl]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

omit hp in
theorem sub10Z_ok (s : State) :
    WP isa (.block [.alu .sub .r10 (.imm 1)]) s fun s' => (s'.mem = s.mem ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧
      s'.zf = some (s.gpr .r10 - 1 == 0) ∧ (∀ x l, s'.lane x l = s.lane x l) ∧ ∀ x l, s'.zlane x l = s.zlane x l) ∧
        Keep [.r10] s s' := by
  refine WP.keep _ ?_ (by decide)
  xrun
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- At iteration `b + t` of the loop with AVX-512: the constants of the
AVX2 code while there are fewer than 241 coefficients, and those of the
AVX-512 code while there are fewer than 225. -/
structure LZW (w16 : Bool) (σ s₀ : State) (K b t : Nat) (s : State) : Prop where
  lv : LVW w16 σ s₀ K b t s
  zc : (Lt σ K (b + t)).length < 225 → ZC s

/-- Sixteen iterations of the loop. -/
theorem zgrp_ok (hw : w16 = true) {s₀ : State} {K b t : Nat} (hK : K < 4) (ht : t + 16 ≤ 168) (hbt : b + t + 16 ≤ 280)
    {s : State} (h : LZW w16 σ s₀ K b t s) :
    WP isa zgrp s fun s' => LZW w16 σ s₀ K b (t + 16) s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  subst hw
  refine WP.seq (WP.mono_syms (cmp225_ok s) fun s₁ ⟨hcf, hm, hg, hrd, hwr, hln, hl⟩ sy => ?_)
  obtain l₁ : LAtW true σ s₀ K b t s₁ := h.lv.lat.same hg hm hrd hwr sy
  obtain hlen : (Lt σ K (b + t)).length ≤ 256 := sampleAfter_length_le (a := []) (by simp) _ (b + t)
  rw [h.lv.lat.rdi, ofNat64_toNat (by bdd_omega)] at hcf
  refine WP.ite _ hcf (fun hb => ?_) fun hb => ?_
  · have hb' : (Lt σ K (b + t)).length < 225 := of_decide_eq_true hb
    exact WP.mono (zvec_ok hp rfl hK ht hbt l₁ ((h.zc hb').same fun r _ i _ => hl r i) hb') fun s' ⟨l', c', h10⟩ =>
      ⟨⟨⟨l', fun _ _ => c'.vc⟩, fun _ => c'⟩, by rw [h10, hg]⟩
  · have hb' : ¬ (Lt σ K (b + t)).length < 225 := of_decide_eq_false hb
    obtain v₁ : LVW true σ s₀ K b t s₁ := ⟨l₁, fun hw h' => (h.lv.vc hw h').same hln⟩
    refine WP.seq (WP.mono (vgrp_ok hp hK (by omega_arith) (by omega_arith) v₁) fun s₂ ⟨v₂, g₂⟩ =>
      WP.mono (vgrp_ok hp hK (by omega_arith) (by omega_arith) v₂) fun s₃ ⟨v₃, g₃⟩ => ?_)
    rw [show t + 8 + 8 = t + 16 by omega_arith] at v₃
    exact ⟨⟨v₃, fun h' => absurd (Nat.lt_of_le_of_lt (Lt_mono σ K (b + t) 16) (by rwa [Nat.add_assoc])) hb'⟩,
      by rw [g₃, g₂, hg]⟩

/-- `N` iterations of `zbody`: `16 N` iterations of `SampleNTT`'s loop. -/
theorem zloop_ok (hw : w16 = true) {s₀ : State} {K b N : Nat} (hK : K < 4) (hN : 0 < N) (hN' : 16 * N ≤ 168)
    (hbN : b + 16 * N ≤ 280) {s : State} (h : LZW w16 σ s₀ K b 0 s) (h10 : s.gpr .r10 = BitVec.ofNat 64 N) :
    WP isa (.loop zbody .ne) s (LZW w16 σ s₀ K b (16 * N)) := by
  refine wp_countdown (cnt := .r10) (N := N) (by bdd_omega) hN (fun i s => LZW w16 σ s₀ K b (16 * i) s)
    (fun i hi s hs _ => ?_) (fun _ h => h) h h10
  unfold zbody
  refine WP.seq (WP.mono (zgrp_ok hp hw hK (by bdd_omega) (by bdd_omega) hs) fun s₂ ⟨h₂, g₂⟩ =>
      WP.mono_syms (sub10Z_ok s₂) fun s₃ ⟨⟨hm, h10', hz, hl, zl⟩, k⟩ sy => ?_)
  obtain e : 16 * i + 16 = 16 * (i + 1) := by bdd_omega
  rw [e] at h₂
  exact ⟨⟨⟨h₂.lv.lat.same' hm k sy, fun hw h' => (h₂.lv.vc hw h').same hl⟩, fun h' => (h₂.zc h').same fun r _ j _ => zl r j⟩,
    by rw [h10', g₂], by rw [hz, g₂]⟩

/-! ## The constants of the AVX-512 code -/

omit hp in
open VG.Impl.MlKem.X86_64.Sample4 (zconsts) in
theorem tblWords_z (i : Nat) : tblWords.getD (780 + i) 0 = zconsts.getD i 0 := by
  rw [tblWords, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [consts])]
  simp [List.getD_eq_getElem?_getD, consts]

omit hp in
open VG.Impl.MlKem.X86_64.Sample4 (oZ) in
theorem zcst_at {s : State} (ht : TabOK s) {d o : Nat} (hd : d < 96) (ho : 8 * o = 8 * 780 + d) :
    (s.ea (at_ .r11 (oZ + d)) - s.syms tblName).toNat = 8 * o := by
  rw [ea_at, show s.gpr .r11 = s.syms tblName from ht, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  simp only [oZ]; omega_arith

omit hp in
open VG.Impl.MlKem.X86_64.Sample4 (zconsts) in
theorem zconsts_vals : (∀ l < 4, zconsts.getD (2 * l + 1) 0 ++ zconsts.getD (2 * l) 0 = permL l) ∧
    zconsts.getD 9 0 ++ zconsts.getD 8 0 = cntW := by
  refine ⟨fun l hl => ?_, by decide⟩
  rcases (by omega_arith : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide

open VG.Impl.MlKem.X86_64.Sample4 (zcstLoad oZ) in
omit hp in
/-- The constants of the AVX-512 code, from the static. -/
theorem zcst_ok {s₀ : State} {K b t : Nat} {s : State} (l₁ : LAtW w16 σ s₀ K b t s) :
    WP isa (.block zcstLoad) s fun s' => LAtW w16 σ s₀ K b t s' ∧ ZC s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  rw [zcstLoad, WP.block_append_iff]
  refine WP.mono (cstV_ok l₁) fun s1 ⟨l1, v1, h10⟩ => ?_
  have tab := l1.lb.tab
  refine wp_vtblZ (o := 780) tab (zcst_at tab (d := 0) (by decide) rfl) (by simp [tblWords_length])
    fun s2 u2 => ?_
  obtain t2 := tab.of (by rw [u2.gpr]) u2.syms
  refine wp_vtblZ (o := 784) t2 (zcst_at t2 (d := 32) (by decide) rfl) (by simp [tblWords_length]) fun s3 u3 =>
    wp_zshuf fun s4 u4 => ?_
  obtain t4 := (t2.of (by rw [u3.gpr]) u3.syms).of (by rw [u4.gpr]) u4.syms
  refine wp_vtblZ (o := 788) t4 (zcst_at t4 (d := 64) (by decide) rfl) (by simp [tblWords_length]) fun s5 u5 =>
    wp_zshuf fun s6 u6 => wp_zshuf fun s7 u7 => wp_zshuf fun s8 u8 => wp_zshuf fun s9 u9 => WP.block_nil ?_
  obtain ⟨zp, zc⟩ := zconsts_vals
  obtain tz : ∀ i < 12, tblWords.getD (780 + i) 0 = Impl.MlKem.X86_64.Sample4.zconsts.getD i 0 := fun i _ => tblWords_z i
  obtain k12 : ∀ l < 4, s4.zlane .xmm12 l = permL l := fun l hl => by
    rw [u4.val l hl, shuf4Lanes_eq]
    rcases (by omega_arith : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
    · rw [itT (by decide), show ((0x44 : BitVec 8).extractLsb' (2 * 0) 2).toNat = 0 by decide,
        u3.other _ (by decide) 0 (by decide), u2.val 0 (by decide), ite_eq_left rfl,
        show 780 + 1 = 780 + (2 * 0 + 1) from rfl, tz _ (by decide), show tblWords.getD 780 0 = _ from tblWords_z (2 * 0)]
      exact zp 0 (by decide)
    · rw [itT (by decide), show ((0x44 : BitVec 8).extractLsb' (2 * 1) 2).toNat = 1 by decide,
        u3.other _ (by decide) 1 (by decide), u2.val 1 (by decide), ite_eq_right (by decide), ite_eq_left rfl,
        show 780 + 3 = 780 + (2 * 1 + 1) from rfl, show 780 + 2 = 780 + 2 * 1 from rfl, tz _ (by decide),
        tz _ (by decide)]
      exact zp 1 (by decide)
    · rw [itF (by decide), show ((0x44 : BitVec 8).extractLsb' (2 * 2) 2).toNat = 0 by decide,
        u3.val 0 (by decide), ite_eq_left rfl, show 784 + 1 = 780 + (2 * 2 + 1) from rfl, tz _ (by decide),
        show tblWords.getD 784 0 = _ from tblWords_z (2 * 2)]
      exact zp 2 (by decide)
    · rw [itF (by decide), show ((0x44 : BitVec 8).extractLsb' (2 * 3) 2).toNat = 1 by decide,
        u3.val 1 (by decide), ite_eq_right (by decide), ite_eq_left rfl, show 784 + 3 = 780 + (2 * 3 + 1) from rfl,
        show 784 + 2 = 780 + 2 * 3 from rfl, tz _ (by decide), tz _ (by decide)]
      exact zp 3 (by decide)
  obtain k13 : ∀ l < 4, s6.zlane .xmm13 l = cntW := fun l hl => by
    rw [u6.val l hl, shuf4Lanes_eq, show ((0 : BitVec 8).extractLsb' (2 * l) 2).toNat = 0 by
      rcases (by omega_arith : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide]
    obtain e : s5.zlane .xmm13 0 = cntW := by
      rw [u5.val 0 (by decide), ite_eq_left rfl, show 788 + 1 = 780 + 9 from rfl, tz _ (by decide),
        show tblWords.getD 788 0 = _ from tblWords_z 8, zc]
    split <;> exact e
  obtain sel0 : ∀ l < 4, ((0 : BitVec 8).extractLsb' (2 * l) 2).toNat = 0 := fun l hl => by
    rcases (by omega_arith : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> decide
  obtain a8 : s6.zlane .xmm8 0 = shufW 0 := by
    rw [u6.other _ (by decide) 0 (by decide), u5.other _ (by decide) 0 (by decide), u4.other _ (by decide) 0 (by decide),
      u3.other _ (by decide) 0 (by decide), u2.other _ (by decide) 0 (by decide), s1.zlane_lt2 _ (by decide), v1.c8 0 (by decide)]
  obtain a9 : s7.zlane .xmm9 0 = fffW := by
    rw [u7.other _ (by decide) 0 (by decide), u6.other _ (by decide) 0 (by decide), u5.other _ (by decide) 0 (by decide),
      u4.other _ (by decide) 0 (by decide), u3.other _ (by decide) 0 (by decide), u2.other _ (by decide) 0 (by decide),
      s1.zlane_lt2 _ (by decide), v1.c9 0 (by decide)]
  obtain a10 : s8.zlane .xmm10 0 = qW := by
    rw [u8.other _ (by decide) 0 (by decide), u7.other _ (by decide) 0 (by decide), u6.other _ (by decide) 0 (by decide),
      u5.other _ (by decide) 0 (by decide), u4.other _ (by decide) 0 (by decide), u3.other _ (by decide) 0 (by decide),
      u2.other _ (by decide) 0 (by decide), s1.zlane_lt2 _ (by decide), v1.c10 0 (by decide)]
  obtain z11 : ∀ l < 4, s9.zlane .xmm11 l = shufW 0 := fun l hl => by
    rw [u9.other _ (by decide) l hl, u8.other _ (by decide) l hl, u7.val l hl, shuf4Lanes_eq, sel0 l hl]
    split <;> exact a8
  obtain z9 : ∀ l < 4, s9.zlane .xmm9 l = fffW := fun l hl => by
    rw [u9.other _ (by decide) l hl, u8.val l hl, shuf4Lanes_eq, sel0 l hl]
    split <;> exact a9
  obtain z10 : ∀ l < 4, s9.zlane .xmm10 l = qW := fun l hl => by
    rw [u9.val l hl, shuf4Lanes_eq, sel0 l hl]
    split <;> exact a10
  obtain z12 : ∀ l < 4, s9.zlane .xmm12 l = permL l := fun l hl => by
    rw [u9.other _ (by decide) l hl, u8.other _ (by decide) l hl, u7.other _ (by decide) l hl,
      u6.other _ (by decide) l hl, u5.other _ (by decide) l hl, k12 l hl]
  obtain z13 : ∀ l < 4, s9.zlane .xmm13 l = cntW := fun l hl => by
    rw [u9.other _ (by decide) l hl, u8.other _ (by decide) l hl, u7.other _ (by decide) l hl, k13 l hl]
  obtain z8 : ∀ l < 2, s9.lane .xmm8 l = shufW l := fun l hl => by
    rw [← s9.zlane_lt2 _ hl, u9.other _ (by decide) l (by omega_arith), u8.other _ (by decide) l (by omega_arith),
      u7.other _ (by decide) l (by omega_arith), u6.other _ (by decide) l (by omega_arith),
      u5.other _ (by decide) l (by omega_arith), u4.other _ (by decide) l (by omega_arith),
      u3.other _ (by decide) l (by omega_arith), u2.other _ (by decide) l (by omega_arith), s1.zlane_lt2 _ hl, v1.c8 l hl]
  obtain g : s9.gpr = s1.gpr := by rw [u9.gpr, u8.gpr, u7.gpr, u6.gpr, u5.gpr, u4.gpr, u3.gpr, u2.gpr]
  refine ⟨l1.same g (by rw [u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem])
      (by rw [u9.rd, u8.rd, u7.rd, u6.rd, u5.rd, u4.rd, u3.rd, u2.rd])
      (by rw [u9.wr, u8.wr, u7.wr, u6.wr, u5.wr, u4.wr, u3.wr, u2.wr])
      (by rw [u9.syms, u8.syms, u7.syms, u6.syms, u5.syms, u4.syms, u3.syms, u2.syms]),
    ⟨⟨z8, fun l hl => by rw [← s9.zlane_lt2 _ hl]; exact z9 l (by omega_arith),
      fun l hl => by rw [← s9.zlane_lt2 _ hl]; exact z10 l (by omega_arith)⟩, z9, z10, z11, z12, z13⟩,
    by rw [g, h10]⟩

/-- The setup of the first 168 iterations on seed `K` with AVX-512. -/
theorem setupZ_ok {K : Nat} (hK : K < 4) {s : State} (h : LBW w16 σ s K 0 s) :
    WP isa (.block (setup K w16 10 ++ Impl.MlKem.X86_64.Sample4.zcstLoad)) s fun s' =>
      LZW w16 σ s K 0 0 s' ∧ s'.gpr .r10 = BitVec.ofNat 64 10 := by
  rw [WP.block_append_iff]
  exact WP.mono (setupN_ok hp hK (by decide) h) fun s₁ ⟨l₁, h10⟩ =>
    WP.mono (zcst_ok l₁) fun s' ⟨h', c', h10'⟩ => ⟨⟨⟨h', fun _ _ => c'.vc⟩, fun _ => c'⟩, by rw [h10', h10]⟩

/-- The setup of the 112 more iterations on seed `K` with AVX-512. -/
theorem contSetupZ_ok {K : Nat} (hK : K < 4) {s : State} (h : LBW w16 σ s K 168 s)
    (hj : s.mem.readW (at' σ (oCnt + 8 * K)) 64 = BitVec.ofNat 64 (Lt σ K 168).length)
    (hst : Stored w16 s.mem (poly4W w16 (aP σ) K) (Lt σ K 168)) :
    WP isa (.block (contSetup K w16 7 ++ Impl.MlKem.X86_64.Sample4.zcstLoad)) s fun s' =>
      LZW w16 σ s K 168 0 s' ∧ s'.gpr .r10 = BitVec.ofNat 64 7 := by
  rw [WP.block_append_iff]
  exact WP.mono (contSetupN_ok hp hK (by decide) h hj hst) fun s₁ ⟨l₁, h10⟩ =>
    WP.mono (zcst_ok l₁) fun s' ⟨h', c', h10'⟩ => ⟨⟨⟨h', fun _ _ => c'.vc⟩, fun _ => c'⟩, by rw [h10', h10]⟩

omit hp in
/-- `vzeroupper` changes no register or memory the invariants see. -/
theorem vz_ok (s : State) :
    WP isa (.block [.vop .vzeroupper]) s fun s' => s'.mem = s.mem ∧ Keep [] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.some.injEq, exists_eq_left', Keep]
  exact ⟨rfl, fun _ _ => rfl, rfl, rfl⟩

end

end VG.Proof.MlKem.X86_64.S4
