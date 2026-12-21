module

import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.Exp
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
import VerifiedGarbage.Proof.Bignum.X86_64.MontMul
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.Pre
public import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.Terms
public import Aesop.BuiltinRules
import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtFrame
public import VerifiedGarbage.Proof.Bignum.X86_64.PubSetup
import VerifiedGarbage.Proof.Bignum.X86_64.R2
import VerifiedGarbage.Proof.Bignum.X86_64.Ifma.Conv
import VerifiedGarbage.Proof.Bignum.X86_64.CrtChecks
import VerifiedGarbage.Proof.Bignum.X86_64.CrtExp

/-! ### `Bignum.X86_64.Ifma.Recode`, which only this module used -/

section

/-!
# RSA with AVX512_IFMA on x86-64, any size: the exponent's digits

`recode l p` reads the padded exponent of region `p` (`P` bytes at `oE`, most
significant first) in groups of `w` bytes, and writes each group's 8 digits
of `w` bits, a byte each, at `oD`: digit `i` of the region is `digit l V i`,
`V` the padded exponent's value (`bv`), as the windows read them
(`recode_ok`). One group (`recodeBody`): its bytes into `rax` one at a time
(`accum_ok`), then its digits from `rax` (`digits_ok`); `digit_group` is
the arithmetic.
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.Ifma

open VG VG.X86_64 VG.Proof.Bignum.Amm52
open VG.Proof.Bignum (off word ofs Outside off_off ofs_off)
open VG.Impl.Rsa.X86_64.CrtIfma
open VG.Proof.Bignum.X86_64.AmmSym (writeB_outside ofs_self writeB_self ofs_off0 se_ofNat off_add)

variable {l : VG.Impl.Rsa.X86_64.CrtIfma.Lay}

/-! ## Big-endian values -/

/-- The big-endian value of the `n` bytes at offset `o` of `F`. -/
def bv (m : Mem) (F : Addr) (o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bv m F o n * 256 + (m (off F (o + n))).toNat

theorem bv_lt (m : Mem) (F : Addr) (o : Nat) : ∀ n, bv m F o n < 256 ^ n
  | 0 => by simp [bv]
  | n + 1 => by
    have := bv_lt m F o n
    have := (m (off F (o + n))).isLt
    rw [bv, Nat.pow_succ]; omega_arith

theorem bv_add (m : Mem) (F : Addr) (o n : Nat) :
    ∀ k, bv m F o (n + k) = bv m F o n * 256 ^ k + bv m F (o + n) k
  | 0 => by simp [bv]
  | k + 1 => by
    rw [← Nat.add_assoc, bv, bv_add m F o n k, bv, Nat.pow_succ, Nat.add_assoc o n k]
    grind

theorem bv_congr {m m' : Mem} {F : Addr} {o : Nat} :
    ∀ n, (∀ i < n, m' (off F (o + i)) = m (off F (o + i))) → bv m' F o n = bv m F o n
  | 0, _ => rfl
  | n + 1, h => by
    rw [bv, bv, bv_congr n fun i hi => h i (by omega_arith), h n (by omega_arith)]

/-- The layouts' groups: `P = w G`, `ND = 8 G`. -/
theorem lay_groups (hl : AmmOk l) : l.P = l.w * (l.P / l.w) ∧ l.ND = 8 * (l.P / l.w) := by
  rcases hl with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Digit `8 g + t` of the padded exponent is digit `t` of group `g`'s value. -/
theorem digit_group (hl : AmmOk l) {m : Mem} {F : Addr} {o g t : Nat} (hg : g < l.P / l.w) (ht : t < 8) :
    digit l (bv m F o l.P) (8 * g + t) = bv m F (o + l.w * g) l.w / l.T ^ (7 - t) % l.T := by
  obtain ⟨hP, hN⟩ := lay_groups hl
  generalize hG : l.P / l.w = G at hP hN hg
  obtain hT : l.T ^ 8 = 256 ^ l.w := by rw [Lay.T, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  obtain hTp : 0 < l.T := T_pos hl
  obtain ⟨r, hr⟩ : ∃ r, G = g + 1 + r := ⟨G - 1 - g, by omega_arith⟩
  -- the value: the groups before `g`, group `g`, the rest
  obtain e1 : l.P = l.w * g + (l.w + l.w * r) := by
    rw [hP, hr, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  generalize hH : bv m F o (l.w * g) = H
  generalize hv : bv m F (o + l.w * g) l.w = v
  generalize hLo : bv m F (o + l.w * g + l.w) (l.w * r) = Lo
  obtain hLlt : Lo < 256 ^ (l.w * r) := hLo ▸ bv_lt m F _ _
  obtain hV : bv m F o l.P = (H * 256 ^ l.w + v) * 256 ^ (l.w * r) + Lo := by
    rw [e1, bv_add, bv_add m F (o + l.w * g) l.w (l.w * r), hH, hv, hLo, Nat.add_mul, Nat.mul_assoc,
      ← Nat.pow_add]
    grind
  obtain hd : l.ND - 1 - (8 * g + t) = 8 * r + (7 - t) := by rw [hN, hr]; omega_arith
  obtain hD : l.T ^ (8 * r) = 256 ^ (l.w * r) := by rw [Nat.pow_mul, hT, ← Nat.pow_mul]
  obtain q1 : bv m F o l.P / l.T ^ (8 * r) = H * 256 ^ l.w + v := by
    rw [hV, hD, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hLlt,
      Nat.zero_add]
  obtain e2 : H * 256 ^ l.w + v = v + l.T ^ (7 - t) * (H * l.T ^ t * l.T) := by
    rw [← hT, show 8 = (7 - t) + t + 1 by omega_arith, Nat.pow_succ, Nat.pow_add]; grind
  rw [digit, hd, Nat.pow_add, ← Nat.div_div_eq_div_mul, q1, e2, Nat.add_mul_div_left _ _ (Nat.pow_pos hTp),
    Nat.add_mul_mod_self_right]

/-! ## A group -/

/-- Byte `j` of the big-endian value of `n` bytes. -/
theorem bv_byte (m : Mem) (F : Addr) (o : Nat) {n j : Nat} (hj : j < n) :
    bv m F o n / 256 ^ (n - 1 - j) % 256 = (m (off F (o + j))).toNat := by
  obtain ⟨k, rfl⟩ : ∃ k, n = j + 1 + k := ⟨n - 1 - j, by omega_arith⟩
  obtain hr := bv_lt m F (o + (j + 1)) k
  obtain hb := (m (off F (o + j))).isLt
  rw [bv_add, show j + 1 + k - 1 - j = k by omega_arith, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt hr, Nat.zero_add, bv]
  omega_arith

/-- With windows of 4 bits, digit `i` of the padded exponent's value is a
nibble of byte `i / 2` (`nibOf`), as the windows read it without `recode`. -/
theorem digit_nib (hl : AmmOk l) (hw : l.w = 4) {m : Mem} {F : Addr} {o i : Nat} (hi : i < l.ND) :
    digit l (bv m F o l.P) i = nibOf l i (m (off F (o + i / 2))).toNat := by
  obtain ⟨hP, hN⟩ := lay_groups hl
  obtain hg : i / 8 < l.P / l.w := by omega_arith
  obtain e := digit_group hl (m := m) (F := F) (o := o) hg (show i % 8 < 8 by omega_arith)
  rw [show 8 * (i / 8) + i % 8 = i by omega_arith] at e
  obtain hT : l.T = 16 := by simp only [Lay.T, hw]
  obtain hb := bv_byte m F (o + l.w * (i / 8)) (n := l.w) (j := i % 8 / 2) (by omega_arith)
  rw [show o + l.w * (i / 8) + i % 8 / 2 = o + i / 2 by rw [hw]; omega_arith] at hb
  obtain hpow : ∀ t < 8, 16 ^ (7 - t) = 256 ^ (4 - 1 - t / 2) * 16 ^ (1 - t % 2) := by decide
  rw [e, hT]
  simp only [nibOf, hw, ite_true] at hb ⊢
  rw [show i % 2 = i % 8 % 2 by omega_arith, hpow _ (by omega_arith), ← Nat.div_div_eq_div_mul, ← hb]
  generalize bv m F (o + 4 * (i / 8)) 4 / 256 ^ (4 - 1 - i % 8 / 2) = X
  rcases Nat.mod_two_eq_zero_or_one (i % 8) with h | h
  · simp only [h, ↓reduceIte, Nat.sub_zero, Nat.pow_one]
    rw [show 256 = 16 * 16 from rfl, Nat.mod_mul_right_div_self]
  · simp only [h, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.div_one]
    rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 256)]


theorem shl8_or {a : Nat} (ha : a < 2 ^ 48) (b : BitVec 8) :
    BitVec.ofNat 64 a <<< 8 ||| b.setWidth 64 = BitVec.ofNat 64 (a * 256 + b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega_arith), Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega_arith),
    Nat.mod_eq_of_lt (show a <<< 8 < 2 ^ 64 by rw [Nat.shiftLeft_eq]; omega_arith),
    ← Nat.shiftLeft_add_eq_or_of_lt (show b.toNat < 2 ^ 8 by omega_arith), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega_arith)]

/-- One byte of a group into `rax`. -/
theorem accStep_ok {s : State} {X : Addr} {a j : Nat} (ha : a < 2 ^ 48) (h8 : s.gpr .r8 = X)
    (hra : s.gpr .rax = BitVec.ofNat 64 a) (hrd : InRegions (s.rd ++ s.wr) (X + BitVec.ofNat 64 j) 1) :
    WP isa (.block [.shift .shl .rax 8, .movzx8 .rdx (at_ .r8 j), .alu .or .rax (.reg .rdx)]) s fun s' =>
      s'.gpr .rax = BitVec.ofNat 64 (a * 256 + (s.mem (X + BitVec.ofNat 64 j)).toNat) ∧
      VG.Proof.MlKem.X86_64.Keep [.rax, .rdx] s s' ∧ s'.mem = s.mem ∧ s'.mxcsr = s.mxcsr := by
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax, .rdx] (Q := fun s' =>
    s'.gpr .rax = BitVec.ofNat 64 (a * 256 + (s.mem (X + BitVec.ofNat 64 j)).toNat) ∧ s'.mem = s.mem ∧
      s'.mxcsr = s.mxcsr) (by
    xrun [eaG', h8, hra, hrd]
    and_intros
    · exact shl8_or ha _
    all_goals rfl) rfl) fun s' ⟨⟨a, b, c⟩, k⟩ => ⟨a, k, b, c⟩

/-- The accumulation of a group's first `n` bytes. -/
def accCode (n : Nat) : List Instr :=
  (List.range n).flatMap fun j => [.shift .shl .rax 8, .movzx8 .rdx (at_ .r8 j), .alu .or .rax (.reg .rdx)]

theorem pow256_le {n : Nat} (hn : n ≤ 6) : 256 ^ n ≤ 2 ^ 48 :=
  Nat.le_trans (Nat.pow_le_pow_right (show 256 > 0 by decide) hn) (by decide)

/-- The first `n ≤ 6` bytes at `off F o` (`r8`) into `rax`, from 0. -/
theorem accum_ok {F : Addr} {o : Nat} :
    ∀ {n : Nat} {s : State}, n ≤ 6 → s.gpr .r8 = off F o → s.gpr .rax = BitVec.ofNat 64 0 →
      (∀ j < n, InRegions (s.rd ++ s.wr) (off F (o + j)) 1) →
      WP isa (.block (accCode n)) s fun s' =>
        s'.gpr .rax = BitVec.ofNat 64 (bv s.mem F o n) ∧
        VG.Proof.MlKem.X86_64.Keep [.rax, .rdx] s s' ∧ s'.mem = s.mem ∧ s'.mxcsr = s.mxcsr
  | 0, s, _, _, hra, _ => WP.block_nil ⟨hra, VG.Proof.MlKem.X86_64.Keep.refl _ _, rfl, rfl⟩
  | n + 1, s, hn, h8, hra, hrd => by
    rw [accCode, List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (accum_ok (by omega_arith) h8 hra fun j hj => hrd j (by omega_arith)) fun t ⟨ra, k, me, mx⟩ => ?_
    obtain h8t : t.gpr .r8 = off F o := by rw [k.gpr (by decide)]; exact h8
    obtain hb := bv_lt s.mem F o n
    refine WP.mono (accStep_ok (j := n) (Nat.lt_of_lt_of_le hb (pow256_le (by omega_arith))) h8t ra
      (by rw [k.2.1, k.2.2, off_add]; exact hrd n (by omega_arith))) fun t' ⟨ra', k', me', mx'⟩ =>
      ⟨?_, (k.trans k').mono (by decide), me'.trans me, mx'.trans mx⟩
    rw [ra', bv, me, off_add]

/-- Digit `t` of the group's value `v` (in `rax`) to `r9 + t`. -/
def dgtCode (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) (t : Nat) : List Instr :=
  [.mov .rdx (.reg .rax)] ++ (if t = 7 then [] else [.shift .shr .rdx (l.w * (7 - t))]) ++
    [.alu .and .rdx (.imm (BitVec.ofNat 32 (l.T - 1))), .store8 (at_ .r9 t) .rdx]

theorem digit_byte (hl : AmmOk l) {v k : Nat} (hv : v < 2 ^ 64) :
    ((BitVec.ofNat 64 v >>> k &&& (BitVec.ofNat 32 (l.T - 1)).signExtend 64).setWidth 8) =
      BitVec.ofNat 8 (v / 2 ^ k % l.T) := by
  have hT := hl.T_bounds
  have hw := hl.w_bounds
  rw [se_ofNat (show l.T - 1 < 2 ^ 31 by omega_arith)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (show l.T - 1 < 2 ^ 64 by omega_arith),
    Nat.shiftRight_eq_div_pow, show l.T - 1 = 2 ^ l.w - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem digStep_ok (hl : AmmOk l) {s : State} {Y : Addr} {v t : Nat} (hv : v < 2 ^ 64) (ht : t < 8)
    (h9 : s.gpr .r9 = Y) (hra : s.gpr .rax = BitVec.ofNat 64 v) (hwr : InRegions s.wr (Y + BitVec.ofNat 64 t) 1) :
    WP isa (.block (dgtCode l t)) s fun s' =>
      s'.mem = s.mem.writeW (Y + BitVec.ofNat 64 t) (BitVec.ofNat 8 (v / l.T ^ (7 - t) % l.T)) ∧
      VG.Proof.MlKem.X86_64.Keep [.rdx] s s' ∧ s'.mxcsr = s.mxcsr := by
  obtain hk : l.T ^ (7 - t) = 2 ^ (l.w * (7 - t)) := by rw [Lay.T, ← Nat.pow_mul]
  by_cases h7 : t = 7
  · subst h7
    simp only [dgtCode, ite_true, List.append_nil, List.cons_append, List.nil_append]
    refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rdx] (Q := fun s' =>
      s'.mem = s.mem.writeW (Y + BitVec.ofNat 64 7) (BitVec.ofNat 8 (v / l.T ^ (7 - 7) % l.T)) ∧
        s'.mxcsr = s.mxcsr) (by
      xrun [eaG', h9, hra, hwr]
      and_intros
      · have e := digit_byte hl (k := 0) hv
        rw [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one] at e
        rw [e, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      all_goals rfl) rfl) fun s' ⟨⟨a, b⟩, k⟩ => ⟨a, k, b⟩
  · simp only [dgtCode, h7, ite_false, List.cons_append, List.nil_append]
    obtain hsh : 1 ≤ l.w * (7 - t) ∧ l.w * (7 - t) ≤ 63 := by
      have := hl.w_bounds
      constructor
      · exact Nat.mul_pos (by omega_arith) (by omega_arith)
      · exact Nat.le_trans (Nat.mul_le_mul this.2 (Nat.sub_le 7 t)) (by decide)
    refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rdx] (Q := fun s' =>
      s'.mem = s.mem.writeW (Y + BitVec.ofNat 64 t) (BitVec.ofNat 8 (v / l.T ^ (7 - t) % l.T)) ∧
        s'.mxcsr = s.mxcsr) (by
      xrun [eaG', h9, hra, hwr, hsh]
      and_intros
      · rw [hk, ← digit_byte hl hv]
      all_goals rfl) rfl) fun s' ⟨⟨a, b⟩, k⟩ => ⟨a, k, b⟩

/-- The first `n ≤ 8` digits of the group's value `v` (in `rax`) to `off F o` (`r9`). -/
theorem digits_ok (hl : AmmOk l) {F : Addr} {o v : Nat} (hv : v < 2 ^ 64) (hF : o + 8 < 2 ^ 64) :
    ∀ {n : Nat} {s : State}, n ≤ 8 → s.gpr .r9 = off F o → s.gpr .rax = BitVec.ofNat 64 v →
      (∀ t < n, InRegions s.wr (off F (o + t)) 1) →
      WP isa (.block ((List.range n).flatMap (dgtCode l))) s fun s' =>
        (∀ t < n, s'.mem (off F (o + t)) = BitVec.ofNat 8 (v / l.T ^ (7 - t) % l.T)) ∧
        Outside F o n s.mem s'.mem ∧ VG.Proof.MlKem.X86_64.Keep [.rdx] s s' ∧ s'.mxcsr = s.mxcsr
  | 0, s, _, _, _, _ =>
    WP.block_nil ⟨fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _,
      VG.Proof.MlKem.X86_64.Keep.refl _ _, rfl⟩
  | n + 1, s, hn, h9, hra, hwr => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (digits_ok hl hv hF (by omega_arith) h9 hra fun t ht => hwr t (by omega_arith))
      fun u ⟨bu, ou, ku, xu⟩ => ?_
    obtain h9u : u.gpr .r9 = off F o := by rw [ku.gpr (by decide)]; exact h9
    obtain hrau : u.gpr .rax = BitVec.ofNat 64 v := by rw [ku.gpr (by decide)]; exact hra
    refine WP.mono (digStep_ok hl (t := n) hv (by omega_arith) h9u hrau (by rw [ku.2.2, off_add]; exact hwr n (by omega_arith)))
      fun u' ⟨mu, ku', xu'⟩ => ⟨fun t ht => ?_, ?_, (ku.trans ku').mono (by decide), xu'.trans xu⟩
    · rw [mu, off_add]
      by_cases e : t = n
      · subst e; exact writeB_self _ _ _
      · rw [writeB_outside u.mem F (d := o + n) _ (by omega_arith) _ (by rw [ofs_off0 F (by omega_arith)]; omega_arith)]
        exact bu t (by omega_arith)
    · rw [mu, off_add]
      exact (ou.mono (Nat.le_refl _) (by omega_arith)).trans
        ((writeB_outside u.mem F (d := o + n) _ (by omega_arith)).mono (by omega_arith) (by omega_arith))

/-! ## The groups -/

/-- After `g` groups of the padded exponent at offset `e` of `F`, whose
digits go to offset `d`, from `s₀`. -/
structure RecInv (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) (s₀ : State) (F : Addr) (e d g : Nat) (t : State) : Prop where
  r8 : t.gpr .r8 = off F (e + l.w * g)
  r9 : t.gpr .r9 = off F (d + 8 * g)
  rcx : t.gpr .rcx = BitVec.ofNat 64 (l.P / l.w - g)
  dg : ∀ i < 8 * g, (t.mem (off F (d + i))).toNat = digit l (bv s₀.mem F e l.P) i
  out : Outside F d (8 * g) s₀.mem t.mem
  keep : VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rdx, .r8, .r9] s₀ t
  mx : t.mxcsr = s₀.mxcsr

theorem recodeBody_eq : recodeBody l = ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ (accCode l.w ++
    ((List.range 8).flatMap (dgtCode l) ++
      ([.alu .add .r8 (.imm (BitVec.ofNat 32 l.w)), .alu .add .r9 (.imm 8), .alu .sub .rcx (.imm 1)] :
        List Instr))) := by
  rw [recodeBody, List.append_assoc, List.append_assoc]; rfl

/-- Group `g`. -/
theorem recIter_ok (hl : AmmOk l) {s₀ t : State} {F : Addr} {e d g : Nat} (hg : g < l.P / l.w)
    (hed : e + l.P ≤ d) (hd : d + l.ND < 2 ^ 63)
    (hrd : ∀ i < l.P, InRegions (s₀.rd ++ s₀.wr) (off F (e + i)) 1)
    (hwr : ∀ i < l.ND, InRegions s₀.wr (off F (d + i)) 1) (h : RecInv l s₀ F e d g t) :
    WP isa (.block (recodeBody l)) t fun t' =>
      t'.zf = some (decide (g + 1 = l.P / l.w)) ∧ RecInv l s₀ F e d (g + 1) t' := by
  obtain ⟨hP, hN⟩ := lay_groups hl
  have hw := hl.w_bounds
  obtain hwg : l.w * g + l.w ≤ l.P := by rw [hP, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hg
  obtain h8g : 8 * g + 8 ≤ l.ND := by rw [hN, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hg
  rw [recodeBody_eq, WP.block_append_iff]
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax] (Q := fun u =>
    u.gpr .rax = BitVec.ofNat 64 0 ∧ u.mem = t.mem ∧ u.mxcsr = t.mxcsr) (by xrun; and_intros <;> rfl) rfl)
    fun u ⟨⟨ra, me, mx⟩, k⟩ => ?_
  obtain h8u : u.gpr .r8 = off F (e + l.w * g) := by rw [k.gpr (by decide)]; exact h.r8
  rw [WP.block_append_iff]
  refine WP.mono (accum_ok (by omega_arith) h8u ra fun j hj => by
      rw [k.2.1, k.2.2, h.keep.2.1, h.keep.2.2, Nat.add_assoc]; exact hrd _ (by omega_arith))
    fun u₁ ⟨ra₁, k₁, me₁, mx₁⟩ => ?_
  -- the group's value, from `s₀`'s bytes
  obtain hv : bv u.mem F (e + l.w * g) l.w = bv s₀.mem F (e + l.w * g) l.w := by
    rw [me]
    exact bv_congr _ fun i hi => h.out _ (.inl (by rw [ofs_off0 F (by omega_arith)]; omega_arith))
  obtain hvl : bv u.mem F (e + l.w * g) l.w < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (bv_lt _ _ _ _) (Nat.le_trans (pow256_le (by omega_arith)) (by decide))
  obtain h9 : u₁.gpr .r9 = off F (d + 8 * g) := by rw [k₁.gpr (by decide), k.gpr (by decide)]; exact h.r9
  rw [WP.block_append_iff]
  refine WP.mono (digits_ok hl hvl (o := d + 8 * g) (by omega_arith) (Nat.le_refl 8) h9 ra₁ fun i hi => by
      rw [k₁.2.2, k.2.2, h.keep.2.2, Nat.add_assoc]; exact hwr _ (by omega_arith))
    fun u₂ ⟨b₂, o₂, k₂, x₂⟩ => ?_
  obtain h8₂ : u₂.gpr .r8 = off F (e + l.w * g) := by rw [k₂.gpr (by decide), k₁.gpr (by decide)]; exact h8u
  obtain h9₂ : u₂.gpr .r9 = off F (d + 8 * g) := by rw [k₂.gpr (by decide)]; exact h9
  obtain hc₂ : u₂.gpr .rcx = BitVec.ofNat 64 (l.P / l.w - g) := by
    rw [k₂.gpr (by decide), k₁.gpr (by decide), k.gpr (by decide)]; exact h.rcx
  obtain hG : l.P / l.w < 2 ^ 31 := by rcases hl with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl <;> decide
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rcx, .r8, .r9] (Q := fun u' =>
    u'.gpr .r8 = off F (e + l.w * (g + 1)) ∧ u'.gpr .r9 = off F (d + 8 * (g + 1)) ∧
      u'.gpr .rcx = BitVec.ofNat 64 (l.P / l.w - (g + 1)) ∧ u'.zf = some (decide (g + 1 = l.P / l.w)) ∧
      u'.mem = u₂.mem ∧ u'.mxcsr = u₂.mxcsr) (by
    xrun [h8₂, h9₂, hc₂, se_ofNat (show l.w < 2 ^ 31 by omega_arith)]
    obtain e1 : BitVec.ofNat 64 (l.P / l.w - g) - 1 = BitVec.ofNat 64 (l.P / l.w - (g + 1)) := by
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, VG.Offset.ofNat_sub_ofNat (by omega_arith)]
      congr 1
    and_intros
    · rw [off_add, Nat.mul_succ, Nat.add_assoc]
    · rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_add, Nat.mul_succ, Nat.add_assoc]
    · exact e1
    · rw [e1]
      by_cases hz : g + 1 = l.P / l.w
      · simp only [hz, Nat.sub_self, decide_true]; rfl
      · simp only [hz, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro h'
        have := congrArg BitVec.toNat h'
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)] at this
        change _ = 0 at this
        omega_arith
    all_goals rfl) rfl) fun u' ⟨⟨r8', r9', rc', z', me', mx'⟩, k'⟩ => ⟨z', r8', r9', rc', fun i hi => ?_, ?_,
      (((h.keep.trans k).trans k₁).trans k₂).trans k' |>.mono (by decide), by rw [mx', x₂, mx₁, mx, h.mx]⟩
  · rw [me']
    by_cases hi' : i < 8 * g
    · rw [o₂ _ (.inl (by rw [ofs_off0 F (by omega_arith)]; omega_arith)), me₁, me]
      exact h.dg i hi'
    · obtain ⟨t', ht', rfl⟩ : ∃ t', t' < 8 ∧ i = 8 * g + t' := ⟨i - 8 * g, by omega_arith, by omega_arith⟩
      rw [← Nat.add_assoc, b₂ t' ht', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have := digit_lt hl (bv u.mem F (e + l.w * g) l.w / 2 ^ 0) 0; have := hl.T_bounds
          exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (T_pos hl)) (by omega_arith)),
        hv, digit_group hl hg ht']
  · rw [me']
    have o₂' := o₂
    rw [me₁, me] at o₂'
    exact (h.out.mono (Nat.le_refl _) (by omega_arith)).trans (o₂'.mono (by omega_arith) (by omega_arith))

/-- The loop over the groups. -/
theorem recLoop_ok (hl : AmmOk l) {s₀ : State} {F : Addr} {e d : Nat}
    (hed : e + l.P ≤ d) (hd : d + l.ND < 2 ^ 63)
    (hrd : ∀ i < l.P, InRegions (s₀.rd ++ s₀.wr) (off F (e + i)) 1)
    (hwr : ∀ i < l.ND, InRegions s₀.wr (off F (d + i)) 1) (h : RecInv l s₀ F e d 0 s₀) :
    WP isa (.loop (.block (recodeBody l)) .ne) s₀ (RecInv l s₀ F e d (l.P / l.w)) :=
  wp_upto (a := 0) (N := l.P / l.w) (by rcases hl with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl <;> decide) (fun g t => RecInv l s₀ F e d g t)
    (fun _ _ hg t hI => recIter_ok hl hg hed hd hrd hwr hI) (fun _ hI => hI) h

/-! ## A region's digits -/

/-- `recode l p`: the digits of the padded exponent of region `p` of the
area `F` (in the header's slot `sIfma`, `rdi = W`). -/
theorem recode_ok (hl : AmmOk l) (hw : l.w ≠ 4) {s : State} {W F : Addr} {p : Nat} (hp : p < l.nl) (hdi : s.gpr .rdi = W)
    (hia : InRegions (s.rd ++ s.wr) (off W (8 * sIfma)) 8) (hiv : word s.mem W (8 * sIfma) = F)
    (hn : l.D * p + l.oK1 < 2 ^ 63)
    (hrd : ∀ i < l.P, InRegions (s.rd ++ s.wr) (off F (l.D * p + l.oE + i)) 1)
    (hwr : ∀ i < l.ND, InRegions s.wr (off F (l.D * p + l.oD + i)) 1) :
    WP isa (VG.Impl.Bignum.X86_64.seqs (recode l p)) s fun s' =>
      (∀ i < l.ND, (s'.mem (off F (l.D * p + l.oD + i))).toNat = digit l (bv s.mem F (l.D * p + l.oE) l.P) i) ∧
      Outside F (l.D * p + l.oD) l.ND s.mem s'.mem ∧
      VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rdx, .r8, .r9] s s' ∧ s'.mxcsr = s.mxcsr := by
  obtain ⟨hP, hN⟩ := lay_groups hl
  obtain ⟨d1, d2⟩ := lay_oD l hw
  have hD := hl.D_bounds
  obtain hG : l.P / l.w < 2 ^ 31 := by rcases hl with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain he : l.D * p + l.oE < 2 ^ 31 := by
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
    rcases D_mulN hl hp with h | h <;> omega_using [h, hD, o6, o10]
  obtain hd : l.D * p + l.oD < 2 ^ 31 := by
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
    rcases D_mulN hl hp with h | h <;> omega_using [h, hD, d2, o7, o10]
  refine WP.seq (WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rcx, .r8, .r9] (Q := fun t =>
    t.gpr .r8 = off F (l.D * p + l.oE) ∧ t.gpr .r9 = off F (l.D * p + l.oD) ∧
      t.gpr .rcx = BitVec.ofNat 64 (l.P / l.w) ∧ t.mem = s.mem ∧ t.mxcsr = s.mxcsr) (by
    have hiv' : s.mem.readW (off W (8 * sIfma)) 64 = F := hiv
    xrun [State.ea, VG.Impl.Bignum.X86_64.hdr, hdi, VG.Proof.Bignum.X86_64.hdrOff, hia, hiv', se_ofNat he, se_ofNat hd]
    and_intros
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := l.P / l.w) (b := 2 ^ 32) (by omega_arith),
        Nat.mod_eq_of_lt (a := l.P / l.w) (b := 2 ^ 64) (by omega_arith)]
    all_goals rfl) rfl) fun t ⟨⟨r8, r9, rc, me, mx⟩, k⟩ => ?_)
  obtain i₀ : RecInv l t F (l.D * p + l.oE) (l.D * p + l.oD) 0 t :=
    ⟨by rw [Nat.mul_zero, Nat.add_zero]; exact r8, by rw [Nat.mul_zero, Nat.add_zero]; exact r9,
      by rw [Nat.sub_zero]; exact rc, fun _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _,
      VG.Proof.MlKem.X86_64.Keep.refl _ _, rfl⟩
  refine WP.mono (recLoop_ok hl (by omega_using [d1]) (by omega_using [hn, d2])
      (fun i hi => by rw [k.2.1, k.2.2]; exact hrd i hi) (fun i hi => by rw [k.2.2]; exact hwr i hi) i₀)
    fun t' hI => ⟨fun i hi => ?_, ?_, (k.trans hI.keep).mono (by decide), hI.mx.trans mx⟩
  · rw [hI.dg i (by omega_arith), me]
  · rw [← me]; exact hI.out.mono (Nat.le_refl _) (by omega_arith)

/-- The value of bytes at `o` that hold `bs`. -/
theorem bv_os2ip (m : Mem) (F : Addr) (o : Nat) (bs : List Byte)
    (h : ∀ i (hi : i < bs.length), m (off F (o + i)) = bs[i]) :
    ∀ n ≤ bs.length, bv m F o n = Spec.Rsa.os2ip (bs.take n)
  | 0, _ => rfl
  | n + 1, hn => by
    rw [bv, bv_os2ip m F o bs h n (by omega_arith), List.take_add_one, List.getElem?_eq_getElem (by omega_arith),
      Option.toList_some, os2ip_snoc, h n (by omega_arith), Nat.mul_comm]

end VG.Proof.Bignum.X86_64.Ifma

end

end

/-! ### `Bignum.X86_64.Ifma.ArrSel`, which only this module used -/

section

/-!
# RSA with AVX512_IFMA on x86-64: choosing an array of the region's loop

`arrLoop` runs one `to52` for each entry of `arrs`, which `arrSel` picks by
the count `r8` (`arrSel_ok`), and counts down (`subR8_ok`). The entries'
arrays and offsets fit their region and are apart (`arrs_ok`, `arrs_sep`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.Ifma

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma
open VG.Proof.Bignum.X86_64.AmmSym (se_ofNat)

variable {l : VG.Impl.Rsa.X86_64.CrtIfma.Lay}

/-- Entry `i` of `arrs`: the array. -/
abbrev arrJ (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) (i : Nat) : Nat := ((arrs l).getD i (0, 0)).1

/-- Entry `i` of `arrs`: the offset in the region. -/
abbrev arrC (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) (i : Nat) : Nat := ((arrs l).getD i (0, 0)).2

theorem arrs_ok (hl : AmmOk l) : ∀ i < 5, arrJ l i < 8 ∧ arrC l i + l.NB ≤ l.D := by
  rcases hl with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl <;> decide

theorem arrs_sep (hl : AmmOk l) :
    ∀ k < 5, ∀ i < 5, k ≠ i → arrC l k + l.NB ≤ arrC l i ∨ arrC l i + l.NB ≤ arrC l k := by
  rcases hl with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `cmp r8, k`. -/
theorem cmpR8_ok (s : State) {n k : Nat} (h8 : s.gpr .r8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 31) (hk : k < 2 ^ 31) :
    WP isa (.block [.alu .cmp .r8 (.imm (BitVec.ofNat 32 k))]) s fun t =>
      t.zf = some (decide (n = k)) ∧ t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
        t.mxcsr = s.mxcsr := by
  xrun [h8, se_ofNat hk]
  exact ⟨ofNat_sub_beq (j := n) (N := k) (by omega_using [hn]) (by omega_using [hk]), rfl⟩

/-- `sub r8, 1`. -/
theorem subR8_ok (s : State) :
    WP isa (.block [.alu .sub .r8 (.imm 1)]) s fun t =>
      t.gpr .r8 = s.gpr .r8 - 1 ∧ t.zf = some (s.gpr .r8 - 1 == 0) ∧
        VG.Proof.MlKem.X86_64.Keep [.r8] s t ∧ t.mem = s.mem ∧ t.mxcsr = s.mxcsr := by
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.r8] (Q := fun t => t.gpr .r8 = s.gpr .r8 - 1 ∧
    t.zf = some (s.gpr .r8 - 1 == 0) ∧ t.mem = s.mem ∧ t.mxcsr = s.mxcsr) (by xrun; rfl) rfl)
    fun t ⟨⟨h8, hz, hm, hx⟩, k⟩ => ⟨h8, hz, k, hm, hx⟩

/-- `arrSel` from the count `r8 = ps.length - i`: `arrPtrs` of entry `i`,
from a state that differs only in the flags. -/
theorem arrSel_ok {p : Nat} {Q : State → Prop} :
    ∀ (ps : List (Nat × Nat)) (i : Nat) (s : State), i < ps.length → ps.length < 2 ^ 31 →
      s.gpr .r8 = BitVec.ofNat 64 (ps.length - i) →
      (∀ s', s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → s'.mxcsr = s.mxcsr →
        WP isa (.block (arrPtrs l p (ps.getD i (0, 0)).1 (ps.getD i (0, 0)).2)) s' Q) →
      WP isa (arrSel l p ps) s Q
  | [], _, _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | [(j, o)], i, s, hi, _, _, h => by
    obtain rfl : i = 0 := by simp only [List.length_singleton] at hi; omega_using [hi]
    exact h s rfl rfl rfl rfl rfl
  | (j, o) :: q :: ps, i, s, hi, hl, h8, h => by
    simp only [List.length_cons] at hi hl h8
    simp only [arrSel, List.length_cons]
    refine WP.seq (WP.mono (cmpR8_ok s h8 (by omega_using [hl]) (by omega_using [hl])) fun t ⟨hz, hg, hm, hrd, hwr, hx⟩ => ?_)
    refine WP.ite (decide (ps.length + 1 + 1 - i = ps.length + 1 + 1)) (by simp only [eval, hz])
      (fun ht => ?_) (fun hf => ?_)
    · obtain rfl : i = 0 := by simp only [decide_eq_true_eq] at ht; omega_using [ht]
      exact h t hg hm hrd hwr hx
    · have hi0 : i ≠ 0 := by simp only [decide_eq_false_iff_not] at hf; omega_using [hf]
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega_using [hi0]⟩
      exact arrSel_ok (q :: ps) i t (by simp only [List.length_cons]; omega_using [hi]) (by simp only [List.length_cons]; omega_using [hl])
        (by rw [hg, h8]; simp only [List.length_cons]; congr 1; omega_using [])
        fun s' hg' hm' hrd' hwr' hx' => h s' (hg'.trans hg) (hm'.trans hm) (hrd'.trans hrd) (hwr'.trans hwr)
          (hx'.trans hx)

end VG.Proof.Bignum.X86_64.Ifma

end

end


/-!
# RSA with AVX512_IFMA on x86-64, any size: a prime's region

`region` fills prime `p`'s region of the IFMA
area from its workspace: the modulus, `2^dbls R_X mod X`, the base, and
`R_X` as `Y` and as the last multiplier, in the stride layout (`arrLoop_ok`),
`k₀` (`k0St_ok`), for `q` the last multiplier 1 instead (`finOne_ok`), and
the exponent's bytes after zeros (`eCopy_ok`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.Ifma

open VG VG.X86_64 VG.Proof.Bignum.Amm52
open VG.Proof.Bignum (off word ofs Outside off_off ofs_off writeW_outside wv)
open VG.Impl.Rsa.X86_64.CrtIfma
open VG.Proof.Bignum.X86_64.AmmSym (stMem stMem_outside word_stMem_other word_stMem limbN limbN_lt writeB_outside
  ofs_self writeB_self setWidth_byte' se_ofNat off_add)

variable {l : VG.Impl.Rsa.X86_64.CrtIfma.Lay}

/-! ## Stores of `rax` -/

theorem stRax_ok {C : Addr} {v : BitVec 64} :
    ∀ (ds : List Nat) (s : State), s.gpr .r11 = C → s.gpr .rax = v →
      (∀ d ∈ ds, InRegions s.wr (C + BitVec.ofNat 64 d) 8) →
      WP isa (.block (ds.map fun d => .store (at_ .r11 d) .rax)) s
        fun s' => s' = { s with mem := stMem s.mem C v ds }
  | [], s, _, _, _ => WP.block_nil rfl
  | d :: rest, s, hC, hv, hw => by
    rw [List.map_cons, WP.block_cons_iff]
    refine ⟨{ s with mem := s.mem.writeW (off C d) v }, ?_, ?_⟩
    · simp only [exec, eaG', hC, hv, State.store64, hw d (List.mem_cons_self ..), ite_true, off]
    · exact WP.mono (stRax_ok rest _ hC hv fun x hx => hw x (List.mem_cons_of_mem _ hx)) fun s' h => h

theorem map_store (f : Nat → Nat) (xs : List Nat) :
    xs.map (fun x => Instr.store (at_ .r11 (f x)) .rax) = (xs.map f).map (fun d => .store (at_ .r11 d) .rax) := by
  simp only [List.map_map, Function.comp_def]

/-! ## Arrays into the stride layout -/

/-- Array `j` of the prime's workspace `W` (`Aj`) into the limbs at `o` of
region `p` of the area `A`. -/
theorem arr52_ok (hl : AmmOk l) {s : State} {W A Aj : Addr} {p j o : Nat} (hdi : s.gpr .rdi = W)
    (hH : ∀ i < 32, InRegions (s.rd ++ s.wr) (off W (8 * i)) 8) (hjs : VG.Impl.Bignum.X86_64.sArr j < 32)
    (hj : word s.mem W (8 * VG.Impl.Bignum.X86_64.sArr j) = Aj)
    (hA : word s.mem W (8 * sIfma) = A) (hc : l.D * p + o < 2 ^ 31)
    (hrd : ∀ i < l.W, InRegions (s.rd ++ s.wr) (Aj + BitVec.ofNat 64 (8 * i)) 8)
    (hwr : ∀ k < l.L, InRegions s.wr (off A (l.D * p + o) + BitVec.ofNat 64 (l.off k)) 8)
    (hsep : ∀ m m' : Mem, Outside (off A (l.D * p + o)) 0 l.NB m m' → ∀ i < l.W,
      word m' Aj (8 * i) = word m Aj (8 * i)) :
    WP isa (.block (arr52 l p j o)) s fun s' =>
      (∀ k < l.L, word s'.mem (off A (l.D * p + o)) (l.off k) = BitVec.ofNat 64 (limbN (wv s.mem Aj 0 l.W) k)) ∧
      Outside (off A (l.D * p + o)) 0 l.NB s.mem s'.mem ∧
      VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rbp, .rsi, .r11, .r12] s s' ∧ s'.gpr .r12 = mask52 ∧
      s'.mxcsr = s.mxcsr := by
  unfold arr52 arrPtrs
  rw [WP.block_append_iff]
  obtain l1 := hH _ hjs
  obtain l2 := hH sIfma (by decide)
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rsi, .r11, .r12] (Q := fun t => t.gpr .rsi = Aj ∧
    t.gpr .r11 = off A (l.D * p + o) ∧ t.gpr .r12 = mask52 ∧ t.mem = s.mem ∧ t.mxcsr = s.mxcsr) (by
      xrun [State.ea, VG.Impl.Bignum.X86_64.hdr, hdi, hdrOff, l1, l2, se_ofNat hc]
      and_intros
      · exact hj
      · exact congrArg (· + BitVec.ofNat 64 (l.D * p + o)) hA
      all_goals rfl) rfl) fun t ⟨⟨si, r11, r12, me, mx⟩, k⟩ => ?_
  refine WP.mono (to52_ok hl si r11 r12 (fun i hi => by rw [k.2.1, k.2.2]; exact hrd i hi)
    (fun i hi => by rw [k.2.2]; exact hwr i hi) hsep) fun s' ⟨v, o', k', x'⟩ => ?_
  rw [me] at v o'
  exact ⟨v, o', (k.trans k').mono (by decide), by rw [k'.gpr (by decide)]; exact r12, x'.trans mx⟩

/-! ## `k₀`, zeros and the last multiplier -/

/-- `k₀ = minv mod 2⁵²` in the four quadwords at `oK0` of region `p` (`r11 := C`, its base). -/
theorem k0St_ok {s : State} {W A : Addr} {p : Nat} {minv : BitVec 64} (hdi : s.gpr .rdi = W)
    (hH : ∀ i < 32, InRegions (s.rd ++ s.wr) (off W (8 * i)) 8)
    (hA : word s.mem W (8 * sIfma) = A)
    (hm : word s.mem W (8 * VG.Impl.Bignum.X86_64.sMinv) = minv) (h12 : s.gpr .r12 = mask52)
    (hc : l.D * p < 2 ^ 31) (hk : l.oK0 + 32 < 2 ^ 31)
    (hwr : ∀ t < 4, InRegions s.wr (off A (l.D * p) + BitVec.ofNat 64 (l.oK0 + 8 * t)) 8) :
    WP isa (.block (k0St l p)) s fun s' =>
      (∀ t < 4, word s'.mem (off A (l.D * p)) (l.oK0 + 8 * t) = minv &&& mask52) ∧
      Outside (off A (l.D * p)) l.oK0 32 s.mem s'.mem ∧ s'.gpr .r11 = off A (l.D * p) ∧
      VG.Proof.MlKem.X86_64.Keep [.rax, .r11] s s' ∧ s'.mxcsr = s.mxcsr := by
  unfold k0St
  rw [WP.block_append_iff]
  obtain l1 := hH sIfma (by decide)
  obtain l2 := hH VG.Impl.Bignum.X86_64.sMinv (by decide)
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax, .r11] (Q := fun t =>
    t.gpr .r11 = off A (l.D * p) ∧ t.gpr .rax = minv &&& mask52 ∧ t.mem = s.mem ∧ t.mxcsr = s.mxcsr) (by
      xrun [State.ea, VG.Impl.Bignum.X86_64.hdr, hdi, hdrOff, l1, l2, se_ofNat hc, h12]
      and_intros
      · exact congrArg (· + BitVec.ofNat 64 (l.D * p)) hA
      · exact congrArg (· &&& mask52) hm
      all_goals rfl) rfl) fun t ⟨⟨r11, ra, me, mx⟩, k⟩ => ?_
  obtain hlr : ∀ d ∈ (List.range 4).map (fun i => l.oK0 + 8 * i), l.oK0 ≤ d ∧ d + 8 ≤ l.oK0 + 32 := by
    simp only [List.mem_map, List.mem_range]; rintro _ ⟨i, hi, rfl⟩; omega_using [hi]
  rw [map_store (fun i => l.oK0 + 8 * i)]
  refine WP.mono (stRax_ok _ t r11 ra fun d hd => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    rw [k.2.2]; exact hwr i (List.mem_range.mp hi)) fun s' hs' => ?_
  subst hs'
  refine ⟨fun i hi' => ?_, ?_, r11, k, mx⟩
  · exact word_stMem _ _ _ _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩) (fun d hd => by
      obtain ⟨i', hi'', rfl⟩ := List.mem_map.mp hd
      rw [List.mem_range] at hi''
      by_cases e : i' = i
      · exact .inl (by rw [e])
      · exact .inr (by omega_using [e])) (fun d hd => by have := hlr d hd; omega_using [hk, this])
  · rw [← me]; exact stMem_outside _ _ _ (by omega_using [hk]) _ hlr

/-- Zeros in the `(P + 7) / 8` quadwords at `oE` (`r11 = C`). -/
theorem eZero_ok {s : State} {C : Addr} (hC : s.gpr .r11 = C) (hE : l.oE + 8 * ((l.P + 7) / 8) < 2 ^ 31)
    (hwr : ∀ i < (l.P + 7) / 8, InRegions s.wr (C + BitVec.ofNat 64 (l.oE + 8 * i)) 8) :
    WP isa (.block (eZero l)) s fun s' =>
      (∀ i < (l.P + 7) / 8, word s'.mem C (l.oE + 8 * i) = 0) ∧
      Outside C l.oE (8 * ((l.P + 7) / 8)) s.mem s'.mem ∧ s'.gpr .rax = 0 ∧
      VG.Proof.MlKem.X86_64.Keep [.rax] s s' ∧ s'.mxcsr = s.mxcsr := by
  rw [show eZero l = [.alu32 .xor .rax (.reg .rax)] ++
    (List.range ((l.P + 7) / 8)).map (fun i => .store (at_ .r11 (l.oE + 8 * i)) .rax) from rfl,
    WP.block_append_iff]
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax] (Q := fun t =>
    t.gpr .rax = 0 ∧ t.mem = s.mem ∧ t.mxcsr = s.mxcsr) (by xrun; and_intros; all_goals rfl) rfl)
    fun t ⟨⟨ra, me, mx⟩, k⟩ => ?_
  obtain r11 : t.gpr .r11 = C := by rw [k.gpr (by decide)]; exact hC
  obtain hlr : ∀ d ∈ (List.range ((l.P + 7) / 8)).map (fun i => l.oE + 8 * i),
      l.oE ≤ d ∧ d + 8 ≤ l.oE + 8 * ((l.P + 7) / 8) := by
    simp only [List.mem_map, List.mem_range]; rintro _ ⟨i, hi, rfl⟩; omega_using [hi]
  rw [map_store (fun i => l.oE + 8 * i)]
  refine WP.mono (stRax_ok _ _ r11 ra fun d hd => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    rw [k.2.2]; exact hwr i (List.mem_range.mp hi)) fun s' hs' => ?_
  subst hs'
  refine ⟨fun i hi' => ?_, by rw [← me]; exact stMem_outside _ _ _ (by omega_using [hE]) _ hlr, ra, k, mx⟩
  exact word_stMem _ _ _ _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩) (fun d hd => by
    obtain ⟨i', hi'', rfl⟩ := List.mem_map.mp hd
    rw [List.mem_range] at hi''
    by_cases e : i' = i
    · exact .inl (by rw [e])
    · exact .inr (by omega_using [e])) (fun d hd => by have := hlr d hd; omega_using [hE, this])

/-- `q`'s last multiplier: 1, in the limbs at `oFin` (`r11 = C`, `rax = 0`). -/
theorem finOne_ok (hl : AmmOk l) {s : State} {C : Addr} (hC : s.gpr .r11 = C) (ha : s.gpr .rax = 0)
    (hF : l.oFin + l.NB < 2 ^ 31)
    (hwr : ∀ j < l.L, InRegions s.wr (C + BitVec.ofNat 64 (l.oFin + l.off j)) 8) :
    WP isa (.block (finOne l)) s fun s' =>
      (∀ j < l.L, word s'.mem C (l.oFin + l.off j) = BitVec.ofNat 64 (limbN 1 j)) ∧
      Outside C l.oFin l.NB s.mem s'.mem ∧ VG.Proof.MlKem.X86_64.Keep [.rax] s s' ∧ s'.mxcsr = s.mxcsr := by
  obtain hL0 : 0 < l.L := by have := hl.bounds; simp only [Lay.L]; omega_using [this]
  unfold finOne
  rw [WP.block_append_iff, map_store (fun j => l.oFin + l.off j)]
  refine WP.mono (stRax_ok _ _ hC ha fun d hd => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    exact hwr j (List.mem_range.mp hj)) fun t ht => ?_
  subst ht
  obtain h0 : InRegions s.wr (C + BitVec.ofNat 64 l.oFin) 8 := by
    have := hwr 0 hL0; rwa [show l.off 0 = 0 by simp [Lay.off], Nat.add_zero] at this
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax] (Q := fun t' =>
    t'.mem = (stMem s.mem C 0 ((List.range l.L).map fun j => l.oFin + l.off j)).writeW
      (off C l.oFin) (1 : BitVec 64) ∧ t'.mxcsr = s.mxcsr) (by
      xrun [eaG', hC, h0]
      and_intros
      all_goals rfl) rfl) fun s' ⟨⟨me, mx⟩, k⟩ => ?_
  obtain hF' : ∀ j < l.L, l.oFin + l.off j + 8 ≤ l.oFin + l.NB := fun j hj => by
    have := off_ltN hl hj; omega_using [this]
  refine ⟨fun j hj => ?_, ?_, ⟨fun r hr => k.gpr hr, k.2.1, k.2.2⟩, mx⟩
  · rw [me]
    by_cases e : j = 0
    · subst e
      rw [show l.off 0 = 0 by simp [Lay.off], Nat.add_zero]
      exact VG.Proof.Bignum.word_writeW_self _ _ _ _
    · have hs := off_sepN hl (j := 0) (q := j) hL0 hj e
      obtain h00 : l.off 0 = 0 := by simp [Lay.off]
      rw [h00] at hs
      rw [(writeW_outside _ C _ (by omega_using [hF])).word (.inr (by omega_using [hs]))
        (by have := hF' j hj; omega_using [hF, this])]
      rw [word_stMem _ _ _ _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) (fun d hd => by
          obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hd
          rw [List.mem_range] at hj'
          by_cases e' : j' = j
          · exact .inl (by rw [e'])
          · exact .inr (by have := off_sepN hl hj hj' e'; omega_using [this]))
        (fun d hd => by
          obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hd
          have := hF' j' (List.mem_range.mp hj'); omega_using [hF, this])]
      unfold limbN
      rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (by
        intro h; apply e; have : j = 0 := by omega_using [h]
        exact this))]
      rfl
  · rw [me]
    exact (stMem_outside _ _ _ (by omega_using [hF]) _ fun d hd => by
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hd
      exact ⟨by omega_using [], hF' j' (List.mem_range.mp hj')⟩).trans
      ((writeW_outside _ C _ (by omega_using [hF])).mono (by omega_using []) (by have := NB_le hl; omega_using [this]))

/-! ## The exponent's bytes -/

/-- The copy after `j` bytes. -/
structure CpInv (s₀ t : State) (C ep : Addr) (L : Nat) (eb : List Byte) (hL : eb.length = L) (j : Nat) :
    Prop where
  si : t.gpr .rsi = ep + BitVec.ofNat 64 j
  di : t.gpr .r11 = C + BitVec.ofNat 64 j
  cx : t.gpr .rcx = BitVec.ofNat 64 (L - j)
  bytes : ∀ i (h : i < L), i < j → t.mem (C + BitVec.ofNat 64 i) = eb[i]'(by omega_using [hL, h])
  out : Outside C 0 j s₀.mem t.mem
  keep : VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rsi, .r11] s₀ t
  mx : t.mxcsr = s₀.mxcsr

theorem cpStep_ok {s₀ t : State} {C ep : Addr} {L : Nat} {eb : List Byte} {hL : eb.length = L} {j : Nat}
    (hj : j < L) (hL2 : L < 2 ^ 31) (hI : CpInv s₀ t C ep L eb hL j)
    (hrd : ∀ i < L, InRegions (s₀.rd ++ s₀.wr) (ep + BitVec.ofNat 64 i) 1)
    (hval : ∀ i (h : i < L), s₀.mem (ep + BitVec.ofNat 64 i) = eb[i]'(by omega_using [hL, h]))
    (hwr : ∀ i < L, InRegions s₀.wr (C + BitVec.ofNat 64 i) 1)
    (hsep : ∀ m m' : Mem, Outside C 0 L m m' → ∀ i < L,
      m' (ep + BitVec.ofNat 64 i) = m (ep + BitVec.ofNat 64 i)) :
    WP isa (.block [.movzx8 .rax (VG.Impl.Bignum.X86_64.at0 .rsi), .store8 (VG.Impl.Bignum.X86_64.at0 .r11) .rax,
      .alu .add .rsi (.imm 1), .alu .add .r11 (.imm 1), .alu .sub .rcx (.imm 1)]) t fun t' =>
      t'.zf = some (decide (j + 1 = L)) ∧ CpInv s₀ t' C ep L eb hL (j + 1) := by
  obtain hr : InRegions (t.rd ++ t.wr) (ep + BitVec.ofNat 64 j) 1 := by
    rw [hI.keep.2.1, hI.keep.2.2]; exact hrd j hj
  obtain hw : InRegions t.wr (C + BitVec.ofNat 64 j) 1 := by rw [hI.keep.2.2]; exact hwr j hj
  obtain hb : t.mem (ep + BitVec.ofNat 64 j) = eb[j]'(by omega_using [hL, hj]) := by
    rw [hsep _ _ (hI.out.mono (Nat.le_refl _) (by omega_using [hj])) j hj]; exact hval j hj
  obtain e0 : ∀ x : Addr, x + BitVec.ofInt 64 0 = x := fun x => BitVec.add_zero x
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax, .rcx, .rsi, .r11] (Q := fun t' =>
    t'.gpr .rsi = ep + BitVec.ofNat 64 (j + 1) ∧ t'.gpr .r11 = C + BitVec.ofNat 64 (j + 1) ∧
      t'.gpr .rcx = BitVec.ofNat 64 (L - (j + 1)) ∧ t'.zf = some (decide (j + 1 = L)) ∧
      t'.mem = t.mem.writeW (C + BitVec.ofNat 64 j) (eb[j]'(by omega_using [hL, hj])) ∧ t'.mxcsr = t.mxcsr) (by
      xrun [State.ea, VG.Impl.Bignum.X86_64.at0, hI.si, hI.di, hI.cx, e0, hr, hw, hb]
      obtain e1 : BitVec.ofNat 64 (L - j) - 1 = BitVec.ofNat 64 (L - (j + 1)) := by
        rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, VG.Offset.ofNat_sub_ofNat (by omega_using [hj])]
        congr 1
      and_intros
      · rw [BitVec.add_assoc, ofNat_add_one]
      · rw [BitVec.add_assoc, ofNat_add_one]
      · exact e1
      · rw [e1]
        by_cases h : j + 1 = L
        · simp only [h, Nat.sub_self, decide_true]; rfl
        · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
          intro h'
          have := congrArg BitVec.toNat h'
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hL2])] at this
          change _ = 0 at this
          omega_using [hj, h, this]
      · rw [setWidth_byte']
      · rfl) rfl) fun t' ⟨⟨si, di, cx, zf, me, mx⟩, k⟩ => ⟨zf, si, di, cx, fun i hiL hi => ?_, ?_,
        (hI.keep.trans k).mono (by decide), mx.trans hI.mx⟩
  · have ow := writeB_outside t.mem C (d := j) (eb[j]'(by omega_using [hL, hj])) (by omega_using [hj, hL2])
    rw [me]
    by_cases e : i = j
    · subst e; exact (writeB_self _ _ _).trans rfl
    · rw [ow _ (by rw [ofs_self C (by omega_using [hL2, hiL])]; omega_using [e])]
      exact hI.bytes i hiL (by omega_using [hi, e])
  · rw [me]
    exact (hI.out.mono (Nat.le_refl _) (by omega_using [])).trans
      ((writeB_outside t.mem C (d := j) (eb[j]'(by omega_using [hL, hj])) (by omega_using [hj, hL2])).mono (by omega_using [])
        (by omega_using []))

/-- The exponent's `L` bytes (`eb`, at `ep`, the pointer and length in the
slots `sp` and `sl` of `n`'s workspace `B`) at the end of the `E` at `oE`
of the region at `C` (`r11`). -/
theorem eCopy_ok {s : State} {W B C ep : Addr} {L sp sl : Nat} {eb : List Byte} (hL : eb.length = L)
    (hL1 : 1 ≤ L) (hL2 : L ≤ l.P) (hE : l.oE + l.P < 2 ^ 31) (hdi : s.gpr .rdi = W) (hC : s.gpr .r11 = C)
    (hlk : InRegions (s.rd ++ s.wr) (off W (8 * VG.Impl.Rsa.X86_64.Crt.sLink)) 8)
    (hlv : word s.mem W (8 * VG.Impl.Rsa.X86_64.Crt.sLink) = B)
    (hp : InRegions (s.rd ++ s.wr) (off B (8 * sp)) 8) (hl' : InRegions (s.rd ++ s.wr) (off B (8 * sl)) 8)
    (hpv : word s.mem B (8 * sp) = ep) (hlv' : word s.mem B (8 * sl) = BitVec.ofNat 64 L)
    (hrd : ∀ i < L, InRegions (s.rd ++ s.wr) (ep + BitVec.ofNat 64 i) 1)
    (hval : ∀ i (h : i < L), s.mem (ep + BitVec.ofNat 64 i) = eb[i]'(by omega_using [hL, h]))
    (hwr : ∀ i < L, InRegions s.wr (off C (l.oE + l.P - L) + BitVec.ofNat 64 i) 1)
    (hsep : ∀ m m' : Mem, Outside (off C (l.oE + l.P - L)) 0 L m m' → ∀ i < L,
      m' (ep + BitVec.ofNat 64 i) = m (ep + BitVec.ofNat 64 i)) :
    WP isa (VG.Impl.Bignum.X86_64.seqs (eCopy l sp sl)) s fun s' =>
      (∀ i (h : i < L), s'.mem (off C (l.oE + l.P - L) + BitVec.ofNat 64 i) = eb[i]'(by omega_using [hL, h])) ∧
      Outside (off C (l.oE + l.P - L)) 0 L s.mem s'.mem ∧
      VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rsi, .r11] s s' ∧ s'.mxcsr = s.mxcsr := by
  unfold eCopy
  simp only [VG.Impl.Bignum.X86_64.seqs]
  refine WP.seq (WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.rax, .rcx, .rsi, .r11] (Q := fun t =>
    t.gpr .rsi = ep ∧ t.gpr .r11 = off C (l.oE + l.P - L) ∧ t.gpr .rcx = BitVec.ofNat 64 L ∧ t.mem = s.mem ∧
      t.mxcsr = s.mxcsr) (by
      have hlv₁ : s.mem.readW (off W (8 * VG.Impl.Rsa.X86_64.Crt.sLink)) 64 = B := hlv
      xrun [State.ea, VG.Impl.Bignum.X86_64.hdr, VG.Impl.Rsa.X86_64.Crt.ws, hdi, hdrOff, hlk, hlv₁, hp, hl',
        se_ofNat hE]
      and_intros
      · exact hpv
      · rw [show s.mem.readW (off B (8 * sl)) 64 = BitVec.ofNat 64 L from hlv', hC,
          VG.Offset.add_ofNat_sub _ (by omega_using [hL2])]
      · exact hlv'
      all_goals rfl) rfl) fun s₁ ⟨⟨si, di, cx, me, mx⟩, k⟩ => ?_)
  obtain e0 : ∀ x : Addr, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
  refine wp_upto (a := 0) (N := L) (by omega_using [hL1])
    (fun j t => CpInv s₁ t (off C (l.oE + l.P - L)) ep L eb hL j)
    (fun j _ hj t hI => cpStep_ok hj (by omega_using [hL2, hE]) hI (fun i hi => by rw [k.2.1, k.2.2]; exact hrd i hi)
      (fun i hi => by rw [me]; exact hval i hi) (fun i hi => by rw [k.2.2]; exact hwr i hi) hsep)
    (fun t hI => ⟨fun i hi => hI.bytes i hi hi, by rw [← me]; exact hI.out, (k.trans hI.keep).mono (by decide),
      hI.mx.trans mx⟩) ⟨by rw [e0]; exact si, by rw [e0]; exact di, by rw [Nat.sub_zero]; exact cx,
      fun _ _ h => absurd h (Nat.not_lt_zero _), Outside.refl _ _ _ _, VG.Proof.MlKem.X86_64.Keep.refl _ _, rfl⟩

section
open VG.Impl.Bignum.X86_64 VG.Impl.Rsa.X86_64.Crt
open VG.Proof.MlKem.X86_64

/-! ## `2^dbls R_X mod X` -/

/-- The ranges `k1` writes in the prime's workspace. -/
def k1Ranges (wx : Nat) : List (Nat × Nat) :=
  [(slot wx Public.aAcc, 8 * (wx + 2)), (slot wx Public.aTmp, 8 * (wx + 2)),
    (slot wx VG.Impl.Rsa.X86_64.Crt.aT, 8 * (wx + 2)), (8 * sCtr, 8)]

theorem W_boundsN (hl : AmmOk l) : 16 ≤ l.W ∧ l.W ≤ 64 := by rcases hl with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl <;> decide

theorem W_bounds (hl : LayOk l) : 16 ≤ l.W ∧ l.W ≤ 32 := by rcases hl with rfl | rfl | rfl | rfl <;> decide

/-- `aT := 2³² [aY] mod X` in the prime's workspace `W`. -/
theorem k1_ok (hl : AmmOk l) {s : State} {W : Addr} {wx : Nat} {minv : BitVec 64} {X : Nat}
    (hg : VG.Proof.Bignum.X86_64.Good s W (slot wx 8) wx minv) (hw2 : 2 ≤ wx) (hw' : wx < 2 ^ 31)
    (hN : wv s.mem W (slot wx Public.aN) wx = X) (hY : wv s.mem W (slot wx Public.aY) wx < X) :
    WP isa (VG.Impl.Bignum.X86_64.seqs (k1 l)) s fun t =>
      wv t.mem W (slot wx VG.Impl.Rsa.X86_64.Crt.aT) wx = 2 ^ l.dbls * wv s.mem W (slot wx Public.aY) wx % X ∧
      Frm W (k1Ranges wx) s.mem t.mem ∧ Hdr t.mem W wx minv ∧ Keep mmRegs s t := by
  unfold k1
  refine wp_seqs_append (by simp [copyArr]) (by simp) (WP.mono (copyArr_ok hg (Nat.le_refl _) (by omega_using [hw2]) hw'
    (o := VG.Impl.Rsa.X86_64.Crt.aT) (a := Public.aY) (by decide) (by decide) (by decide))
    fun s₁ ⟨hv₁, ho₁, k₁⟩ => ?_)
  have hn := hg.scr.nowrap
  obtain lT := slot_le (w := wx) (show VG.Impl.Rsa.X86_64.Crt.aT < 8 by decide)
  obtain lN := slot_le (w := wx) (show Public.aN < 8 by decide)
  obtain sTN := slot_sep (w := wx) (show VG.Impl.Rsa.X86_64.Crt.aT ≠ Public.aN by decide)
  obtain hg₁ := hg.of_outsideArr ho₁ k₁
  obtain hN₁ : wv s₁.mem W (slot wx Public.aN) wx = X := by rw [ho₁.wv (by omega_using [sTN]) (by omega_using [hn, lN])]; exact hN
  simp only [VG.Impl.Bignum.X86_64.seqs]
  obtain hdb : 1 ≤ l.dbls ∧ l.dbls < 2 ^ 31 := by rcases hl with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl <;> decide
  refine WP.seq (WP.mono (WP.keep [.rcx] (Q := fun t => t.gpr .rcx = BitVec.ofNat 64 l.dbls ∧ t.mem = s₁.mem) (by
    xrun; and_intros
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega_using []), Nat.mod_eq_of_lt (by omega_using [hdb]), Nat.mod_eq_of_lt (by omega_using [hdb])]) rfl)
    fun s₂ ⟨⟨cx₂, me₂⟩, k₂⟩ => ?_)
  obtain hg₂ : VG.Proof.Bignum.X86_64.Good s₂ W (slot wx 8) wx minv := by
    refine ⟨hg₁.scr.congr k₂.2.2, (k₂.gpr (by decide)).trans hg₁.rdi, ?_⟩
    rw [me₂]; exact hg₁.hdr
  refine WP.mono (doubles_ok hg₂.scr hg₂.rdi hg₂.hdr (Nat.le_refl _) hw2 hw' (mo := Public.aN)
    (acc := Public.aAcc) (tmp := Public.aTmp) (o := VG.Impl.Rsa.X86_64.Crt.aT)
    (sl := sCtr) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (c := l.dbls) hdb.1
    hdb.2 cx₂ (by rw [me₂, hv₁, hN₁]; exact hY)) fun t ⟨hv, hf, hH, k⟩ => ⟨?_, ?_, hH, ?_⟩
  · rw [hv, me₂, hN₁, hv₁]
  · exact (Frm.of_outside (ho₁.mono (o' := slot wx VG.Impl.Rsa.X86_64.Crt.aT) (n' := 8 * (wx + 2))
      (Nat.le_refl _) (by omega_using [])) (by simp [k1Ranges])).trans (by rw [← me₂]; exact hf)
  · exact ((k₁.trans k₂).trans k).mono (by decide)

/-! ## Facts about the area that the region's steps carry -/

/-- The twenty limbs of `v` at offset `e` of the area `F`. -/
def Limbs (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) (m : Mem) (F : Addr) (e v : Nat) : Prop :=
  ∀ k < l.L, word m F (e + l.off k) = BitVec.ofNat 64 (limbN v k)

theorem Limbs.of_frm (hl : AmmOk l) {m m' : Mem} {B : Addr} {a e v : Nat} {rs : List (Nat × Nat)} (h : Limbs l m (off B a) e v)
    (hf : Frm B rs m m') (hd : ∀ r ∈ rs, a + e + l.NB ≤ r.1 ∨ r.1 + r.2 ≤ a + e) (hz : a + e + l.NB ≤ 2 ^ 64) :
    Limbs l m' (off B a) e v := fun k hk => by
  have := off_ltN hl hk
  rw [word_off, hf.word_eq (fun r hr => by rcases hd r hr with h | h <;> omega_using [this, h]) (by omega_using [hz, this]), ← word_off]
  exact h k hk

/-- `arr52` in a prime's workspace (`rdi = off B o`, 16 words), the area at `off B a`. -/
theorem arr52r_ok (hl : AmmOk l) {t : State} {B : Addr} {Z o a p j c : Nat} {mx : BitVec 64} (hs : Scr t B Z)
    (hdi : t.gpr .rdi = off B o) (hH : Hdr t.mem (off B o) l.W mx)
    (hia : word t.mem (off B o) (8 * sIfma) = off B a) (hoa : o + slot l.W 8 ≤ a)
    (haZ : a + l.nl * l.D + 8 ≤ Z) (hp : p < l.nl) (hc : c + l.NB ≤ l.D) (hj : j < 8) :
    WP isa (.block (arr52 l p j c)) t fun t' =>
      Limbs l t'.mem (off B a) (l.D * p + c) (wv t.mem (off B o) (slot l.W j) l.W) ∧
      Frm B [(a + (l.D * p + c), l.NB)] t.mem t'.mem ∧
      Keep [.rax, .rcx, .rbp, .rsi, .r11, .r12] t t' ∧ t'.gpr .r12 = mask52 ∧ t'.mxcsr = t.mxcsr := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hn := hs.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  obtain h8 := hdr_lt_slot l.W 8 (show 31 < 32 by decide)
  obtain lj := slot_le (w := l.W) hj
  obtain hT : wsTab l.W = 256 * (l.W + 2) := by unfold wsTab tabBytes; omega_using []
  obtain hH' : ∀ i < 32, InRegions (t.rd ++ t.wr) (off (off B o) (8 * i)) 8 := fun i hi => by
    rw [off_off]; exact hs.ld (by have := hdr_lt_slot l.W 8 hi; omega_using [hoa, hS8, haZ, this])
  refine WP.mono (arr52_ok hl (A := off B a) (Aj := off (off B o) (slot l.W j)) hdi hH'
    (by unfold sArr; omega_arith) (hH.harr j hj) hia (by omega_using [hc, hDb2, hDp])
    (fun i hi => by rw [off_off, AmmSym.off_add]; exact hs.ld (by omega_using [hoa, hS8, haZ, lj, hi]))
    (fun k hk => by
      have := off_ltN hl hk
      rw [off_off, AmmSym.off_add]; exact hs.st (by omega_using [haZ, (nlD_le hl).1, hc, hDp, this]))
    (fun m m' ho i hi => by
      rw [off_off] at ho
      rw [off_off, word_off, word_off]
      exact (Frm.of_outside_off ho (by omega_using [haZ, (nlD_le hl).1, hc, hn, hDp]) (by omega_using [haZ, (nlD_le hl).1, hc, hn, hDp])).word_eq
        (fun r hr => by rw [List.mem_singleton.mp hr]; exact .inl (by simp only; omega_using [hoa, hS8, lj, hi]))
            (by omega_using [hoa, hS8, haZ, hn, lj, hi])))
    fun t' ⟨hv, ho, k, h12, hx⟩ => ⟨fun k hk => ?_, ?_, k, h12, hx⟩
  · rw [← word_off, hv k hk, wv_off, Nat.add_zero]
  · rw [off_off] at ho
    have := Frm.of_outside_off ho (by omega_using [haZ, (nlD_le hl).1, hc, hn, hDp]) (by omega_using [haZ, (nlD_le hl).1, hc, hn, hDp])
    simpa only [Nat.add_zero] using this

/-- `arr52` after earlier changes within region `p`, from `s₁`. -/
theorem arrA_ok (hl : AmmOk l) {s₁ t : State} {B : Addr} {Z o a p j c : Nat} {mx : BitVec 64} (hs : Scr s₁ B Z)
    (hdi : s₁.gpr .rdi = off B o) (hH : Hdr s₁.mem (off B o) l.W mx)
    (hia : word s₁.mem (off B o) (8 * sIfma) = off B a) (hoa : o + slot l.W 8 ≤ a)
    (haZ : a + l.nl * l.D + 8 ≤ Z) (hp : p < l.nl) (hc : c + l.NB ≤ l.D) (hj : j < 8)
    (hf : Frm B [(a + l.D * p, l.D)] s₁.mem t.mem) (hwr : t.wr = s₁.wr) (hdt : t.gpr .rdi = s₁.gpr .rdi) :
    WP isa (.block (arr52 l p j c)) t fun t' =>
      Limbs l t'.mem (off B a) (l.D * p + c) (wv s₁.mem (off B o) (slot l.W j) l.W) ∧
      Frm B [(a + l.D * p, l.D)] s₁.mem t'.mem ∧ Frm B [(a + (l.D * p + c), l.NB)] t.mem t'.mem ∧
      t'.wr = s₁.wr ∧ t'.gpr .rdi = s₁.gpr .rdi ∧
      Keep [.rax, .rcx, .rbp, .rsi, .r11, .r12] t t' ∧ t'.gpr .r12 = mask52 := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hn := hs.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  obtain h8 := hdr_lt_slot l.W 8 (show 31 < 32 by decide)
  obtain lj := slot_le (w := l.W) hj
  obtain hT : wsTab l.W = 256 * (l.W + 2) := by unfold wsTab tabBytes; omega_using []
  obtain hr : ∀ r ∈ [(a + l.D * p, l.D)], a ≤ r.1 := fun r h => by rw [List.mem_singleton.mp h]; simp only; omega_using []
  obtain hia' : word t.mem (off B o) (8 * sIfma) = off B a := by
    rw [word_off, word_below_frm hf hr (by unfold sIfma sFn; omega_using [hoa, hS8, hT]) (by omega_using [haZ, (nlD_le hl).1, hn]), ← word_off]; exact hia
  obtain hwv : wv t.mem (off B o) (slot l.W j) l.W = wv s₁.mem (off B o) (slot l.W j) l.W := by
    rw [wv_off, wv_off, wv_below_frm hf hr (by omega_using [hoa, hS8, lj]) (by omega_using [haZ, (nlD_le hl).1, hn])]
  refine WP.mono (arr52r_ok hl (hs.congr hwr) (hdt.trans hdi)
    (hH.of_below hf (fun r h => by have := hr r h; unfold hdrBytes; unfold slot hdrBytes at h8; omega_using [hoa, hS8, hT, this])
      (by unfold hdrBytes; omega_using [hoa, hS8, haZ, hn, hT])) hia' hoa haZ hp hc hj)
    fun t' ⟨hv, f', k, h12, _⟩ => ⟨by rw [hwv] at hv; exact hv, ?_, f', ?_, ?_, k, h12⟩
  · exact hf.trans (f'.widen fun r h => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp h]; simp only; omega_using [hc]⟩)
  · rw [k.2.2, hwr]
  · rw [k.gpr (by decide), hdt]

/-- `arrLoop`: each array of `arrs` into region `p`, from `s₁`. -/
theorem arrLoop_ok (hl : AmmOk l) {s₁ : State} {B : Addr} {Z o a p : Nat} {mx : BitVec 64} (hs : Scr s₁ B Z)
    (hdi : s₁.gpr .rdi = off B o) (hH : Hdr s₁.mem (off B o) l.W mx)
    (hia : word s₁.mem (off B o) (8 * sIfma) = off B a) (hoa : o + slot l.W 8 ≤ a)
    (haZ : a + l.nl * l.D + 8 ≤ Z) (hp : p < l.nl) :
    WP isa (arrLoop l p) s₁ fun t =>
      Frm B [(a + l.D * p, l.D)] s₁.mem t.mem ∧ t.wr = s₁.wr ∧ t.gpr .rdi = s₁.gpr .rdi ∧
      Keep [.r8, .rax, .rcx, .rbp, .rsi, .r11, .r12] s₁ t ∧ t.gpr .r12 = mask52 ∧
      ∀ k < 5, Limbs l t.mem (off B a) (l.D * p + arrC l k) (wv s₁.mem (off B o) (slot l.W (arrJ l k)) l.W) := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hn := hs.nowrap
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  unfold arrLoop
  refine WP.seq (WP.mono (VG.Proof.MlKem.X86_64.WP.keep [.r8] (Q := fun t => t.gpr .r8 = BitVec.ofNat 64 5 ∧
    t.mem = s₁.mem) (by xrun) rfl) fun u ⟨⟨h8, hm⟩, ku⟩ => ?_)
  refine VG.Proof.MlKem.X86_64.wp_countdown (cnt := .r8) (N := 5) (by decide) (by decide)
    (fun i t => Frm B [(a + l.D * p, l.D)] s₁.mem t.mem ∧ t.wr = s₁.wr ∧ t.gpr .rdi = s₁.gpr .rdi ∧
      Keep [.r8, .rax, .rcx, .rbp, .rsi, .r11, .r12] s₁ t ∧ (0 < i → t.gpr .r12 = mask52) ∧
      ∀ k < i, Limbs l t.mem (off B a) (l.D * p + arrC l k) (wv s₁.mem (off B o) (slot l.W (arrJ l k)) l.W))
    ?_ (fun t ⟨f, w, d, k, h12, hL⟩ => ⟨f, w, d, k, h12 (by decide), hL⟩)
    ⟨by rw [hm]; exact Frm.refl _ _ _, ku.2.2, ku.gpr (by decide), ku.mono (by decide), fun h => absurd h (by decide),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩ h8
  intro i hi t ⟨f, w, d, k, _, hL⟩ hr8
  obtain hj := arrs_ok hl i hi
  refine WP.seq (arrSel_ok (l := l) (p := p) (arrs l) i t hi (show 5 < 2 ^ 31 by decide) (by rw [hr8]; rfl)
    fun s' hg hm' hrd hwr _ => ?_)
  obtain A := arrA_ok hl hs hdi hH hia hoa haZ hp (t := s') (j := arrJ l i) (c := arrC l i) hj.2 hj.1
    (by rw [hm']; exact f) (by rw [hwr]; exact w) (by rw [hg]; exact d)
  rw [arr52, WP.block_append_iff] at A
  refine WP.mono A fun u hu => ?_
  rw [WP.block_append_iff]
  refine WP.mono hu fun v ⟨lv, fv, ev, wv', dv, kv, h12v⟩ => ?_
  refine WP.mono (subR8_ok v) fun x ⟨x8, xz, kx, xm, _⟩ => ?_
  obtain v8 : v.gpr .r8 = t.gpr .r8 := by rw [kv.gpr (by decide), hg]
  obtain kt : Keep [] t s' := ⟨fun r _ => by rw [hg], hrd, hwr⟩
  rw [hm'] at ev
  refine ⟨⟨by rw [xm]; exact fv, by rw [kx.2.2]; exact wv', by rw [kx.gpr (by decide)]; exact dv,
    (((k.trans kt).trans kv).trans kx).mono (by decide), fun _ => by rw [kx.gpr (by decide)]; exact h12v,
    fun k' hk' => ?_⟩, by rw [x8, v8], by rw [xz, v8]⟩
  rw [xm]
  by_cases e : k' = i
  · subst e; exact lv
  · have hk := arrs_ok hl k' (by omega_using [hk', hi])
    obtain hs' := arrs_sep hl k' (by omega_using [hk', hi]) i hi e
    exact (hL k' (by omega_using [hk', e])).of_frm hl ev (fun r hr => by
      rw [List.mem_singleton.mp hr]; simp only; omega_using [hs']) (by omega_using [haZ, (nlD_le hl).1, hn, hDp, hk])

/-- `k1`'s ranges miss an array of the prime but `aAcc`, `aTmp`, `aT`. -/
theorem k1Ranges_arr {j : Nat} (h1 : j ≠ Public.aAcc) (h2 : j ≠ Public.aTmp) (h3 : j ≠ aT) :
    ∀ r ∈ k1Ranges l.W, slot l.W j + 8 * l.W ≤ r.1 ∨ r.1 + r.2 ≤ slot l.W j := by
  have := slot_sep (w := l.W) h1
  have := slot_sep (w := l.W) h2
  have := slot_sep (w := l.W) h3
  have := hdr_lt_slot l.W j (show sCtr < 32 by decide)
  simp only [k1Ranges, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl) <;> simp only [sCtr, sFn] at * <;> omega_arith

/-- `region`'s start: `2¹⁰⁵⁶ mod X` into `aT`, then the modulus, it, `x R`
and `R` into region `p`. -/
theorem regionA_ok (hl : AmmOk l) {s : State} {B : Addr} {Z o w a p X : Nat} {mx : BitVec 64} (hc : SubCtx s B Z o w l.W mx)
    (hia : word s.mem (off B o) (8 * sIfma) = off B a) (hoa : o + slot l.W 8 ≤ a)
    (haZ : a + l.nl * l.D + 8 ≤ Z) (hp : p < l.nl) (hN : wv s.mem (off B o) (slot l.W Public.aN) l.W = X)
    (hY : wv s.mem (off B o) (slot l.W Public.aY) l.W < X) :
    WP isa (VG.Impl.Bignum.X86_64.seqs (k1 l ++ ([arrLoop l p] : List (Prog isa)))) s fun t =>
      Limbs l t.mem (off B a) (l.D * p + oM) X ∧
      Limbs l t.mem (off B a) (l.D * p + l.oK1) (2 ^ l.dbls * wv s.mem (off B o) (slot l.W Public.aY) l.W % X) ∧
      Limbs l t.mem (off B a) (l.D * p + l.oX) (wv s.mem (off B o) (slot l.W aXc) l.W) ∧
      Limbs l t.mem (off B a) (l.D * p + l.oY) (wv s.mem (off B o) (slot l.W Public.aY) l.W) ∧
      Limbs l t.mem (off B a) (l.D * p + l.oFin) (wv s.mem (off B o) (slot l.W Public.aY) l.W) ∧
      Frm B (shiftRanges o (k1Ranges l.W) ++ [(a + l.D * p, l.D)]) s.mem t.mem ∧
      t.wr = s.wr ∧ t.gpr .rdi = off B o ∧ Keep mmRegs s t ∧ t.gpr .r12 = mask52 ∧
      Hdr t.mem (off B o) l.W mx ∧ word t.mem (off B o) (8 * sIfma) = off B a := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hs := hc.scr
  have hn := hs.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  obtain h8 := hdr_lt_slot l.W 8 (show 31 < 32 by decide)
  obtain hT : wsTab l.W = 256 * (l.W + 2) := by unfold wsTab tabBytes; omega_using []
  obtain hk1 : ∀ r ∈ k1Ranges l.W, r.1 + r.2 ≤ slot l.W 8 := by
    have := slot_le (w := l.W) (show Public.aAcc < 8 by decide)
    have := slot_le (w := l.W) (show Public.aTmp < 8 by decide)
    have := slot_le (w := l.W) (show aT < 8 by decide)
    simp only [k1Ranges, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) <;> simp only [sCtr, sFn] <;> omega_arith
  refine wp_seqs_append (by simp [k1, copyArr]) (by simp) (WP.mono (k1_ok hl hc.good (by have := W_boundsN hl; omega_using [this])
    (by have := W_boundsN hl; omega_using [this]) hN hY) fun s₁ ⟨hT₁, f₁, hH₁, k₁⟩ => ?_)
  obtain hs₁ : Scr s₁ B Z := hs.congr k₁.2.2
  obtain hdi₁ : s₁.gpr .rdi = off B o := by rw [k₁.gpr (by decide)]; exact hc.rdi
  obtain hwv : ∀ j < 8, j ≠ Public.aAcc → j ≠ Public.aTmp → j ≠ aT →
      wv s₁.mem (off B o) (slot l.W j) l.W = wv s.mem (off B o) (slot l.W j) l.W := fun j hj h1 h2 h3 => by
    have := slot_le (w := l.W) hj
    exact f₁.wv_eq (k1Ranges_arr h1 h2 h3) (by omega_using [hoa, hS8, haZ, hn, this])
  obtain hia₁ : word s₁.mem (off B o) (8 * sIfma) = off B a := by
    rw [f₁.word_eq (fun r hr => by
      have := slot_le (w := l.W) (show Public.aAcc < 8 by decide)
      have := hdr_lt_slot l.W Public.aAcc (show sIfma < 32 by decide)
      have := hdr_lt_slot l.W Public.aTmp (show sIfma < 32 by decide)
      have := hdr_lt_slot l.W aT (show sIfma < 32 by decide)
      simp only [k1Ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp only [sCtr, sIfma, sFn] at * <;> omega_arith)
      (by unfold sIfma sFn; omega_using [])]
    exact hia
  obtain f₁' : Frm B (shiftRanges o (k1Ranges l.W)) s.mem s₁.mem :=
    f₁.rebase (by omega_using [hoa, hS8, haZ, hn]) fun r hr => by have := hk1 r hr; omega_using [hoa, hS8, haZ, hn, this]
  simp only [VG.Impl.Bignum.X86_64.seqs]
  refine WP.mono (arrLoop_ok hl hs₁ hdi₁ hH₁ hia₁ hoa haZ hp) fun t ⟨g₄, w₄, d₄, kL, h12, hL⟩ => ?_
  obtain lM : Limbs l t.mem (off B a) (l.D * p + oM) (wv s₁.mem (off B o) (slot l.W Public.aN) l.W) := hL 0 (by decide)
  obtain lK : Limbs l t.mem (off B a) (l.D * p + l.oK1) (wv s₁.mem (off B o) (slot l.W aT) l.W) := hL 1 (by decide)
  obtain lX : Limbs l t.mem (off B a) (l.D * p + l.oX) (wv s₁.mem (off B o) (slot l.W aXc) l.W) := hL 2 (by decide)
  obtain lY : Limbs l t.mem (off B a) (l.D * p + l.oY) (wv s₁.mem (off B o) (slot l.W Public.aY) l.W) := hL 3 (by decide)
  obtain lF : Limbs l t.mem (off B a) (l.D * p + l.oFin) (wv s₁.mem (off B o) (slot l.W Public.aY) l.W) := hL 4 (by decide)
  rw [(hwv _ (by decide) (by decide) (by decide) (by decide)).trans hN] at lM
  rw [hT₁] at lK
  rw [hwv _ (by decide) (by decide) (by decide) (by decide)] at lX lY lF
  refine ⟨lM, lK, lX, lY, lF, f₁'.append g₄, w₄.trans k₁.2.2, d₄.trans hdi₁, ?_, h12, ?_, ?_⟩
  · exact (k₁.trans kL).mono (by decide)
  · exact hH₁.of_below g₄ (fun r hr => by
      rw [List.mem_singleton.mp hr]; unfold hdrBytes; unfold slot hdrBytes at h8; simp only; omega_using [hoa, hS8, hT])
      (by unfold hdrBytes; unfold slot hdrBytes at h8; omega_using [hoa, hS8, haZ, hn, hT])
  · rw [word_off, word_below_frm g₄ (L := a) (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [])
      (by unfold sIfma sFn; omega_using [hoa, hS8, hT]) (by omega_using [haZ, (nlD_le hl).1, hn]), ← word_off]
    exact hia₁

/-! ## The region's tail -/

/-- `k0St` in a prime's workspace, the area at `off B a`. -/
theorem k0r_ok (hl : AmmOk l) {u : State} {B : Addr} {Z o a p : Nat} {mx : BitVec 64} (hs : Scr u B Z)
    (hdi : u.gpr .rdi = off B o) (hH : Hdr u.mem (off B o) l.W mx)
    (hia : word u.mem (off B o) (8 * sIfma) = off B a) (hoa : o + slot l.W 8 ≤ a)
    (haZ : a + l.nl * l.D + 8 ≤ Z) (hp : p < l.nl) (h12 : u.gpr .r12 = mask52) :
    WP isa (.block (k0St l p)) u fun u' =>
      (∀ t < 4, word u'.mem (off B a) (l.D * p + l.oK0 + 8 * t) = mx &&& mask52) ∧
      Frm B [(a + l.D * p + l.oK0, 32)] u.mem u'.mem ∧ u'.gpr .r11 = off (off B a) (l.D * p) ∧
      Keep [.rax, .r11] u u' := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hn := hs.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  obtain h8 := hdr_lt_slot l.W 8 (show 31 < 32 by decide)
  obtain hT : wsTab l.W = 256 * (l.W + 2) := by unfold wsTab tabBytes; omega_using []
  obtain hH' : ∀ i < 32, InRegions (u.rd ++ u.wr) (off (off B o) (8 * i)) 8 := fun i hi => by
    rw [off_off]; exact hs.ld (by have := hdr_lt_slot l.W 8 hi; omega_using [hoa, hS8, haZ, this])
  refine WP.mono (k0St_ok (A := off B a) hdi hH' hia hH.hminv h12 (by omega_using [hDb2, hDp]) (by omega_using [o1, hDb2]) fun t ht => by
    rw [off_off, AmmSym.off_add]; exact hs.st (by omega_using [haZ, (nlD_le hl).1, o1, o10, hDp, ht])) fun u' ⟨hw, ho, r11,
        k, _⟩ => ⟨fun t ht => ?_, ?_, r11, k⟩
  · rw [Nat.add_assoc, ← word_off]; exact hw t ht
  · rw [off_off] at ho
    exact Frm.of_outside_off ho (by omega_using [haZ, (nlD_le hl).1, hn, hDp]) (by omega_using [haZ, (nlD_le hl).1, hn, o1, o10, hDp])

/-- `eZero` with `r11` at region `p` of the area `off B a`. -/
theorem eZr_ok (hl : AmmOk l) {u : State} {B : Addr} {Z a p : Nat} (hs : Scr u B Z) (haZ : a + l.nl * l.D + 8 ≤ Z) (hp : p < l.nl)
    (h11 : u.gpr .r11 = off (off B a) (l.D * p)) :
    WP isa (.block (eZero l)) u fun u' =>
      (∀ i < l.P, u'.mem (off (off B a) (l.D * p + l.oE + i)) = 0) ∧
      Frm B [(a + l.D * p + l.oE, 8 * ((l.P + 7) / 8))] u.mem u'.mem ∧ u'.gpr .rax = 0 ∧ Keep [.rax] u u' := by
  have hn := hs.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  obtain ⟨pE, pP, pX, -, -, -⟩ := lay_P hl
  refine WP.mono (eZero_ok h11 (by omega_using [o6, o7, o10, hDb2, pX]) fun i hi => by
    rw [off_off, AmmSym.off_add]; exact hs.st (by omega_using [haZ, (nlD_le hl).1, o6, o7, o10, hDp, pX, hi])) fun u' ⟨hw, ho, ra,
        k, _⟩ => ⟨fun i hi => ?_, ?_, ra, k⟩
  · have e := byte_of_word0 (hw (i / 8) (by omega_using [hi])) (show i % 8 < 8 from Nat.mod_lt _ (by decide))
    rw [show l.D * p + l.oE + i = l.D * p + (l.oE + 8 * (i / 8) + i % 8) by omega_using [], ← off_off]
    exact e
  · rw [off_off] at ho
    exact Frm.of_outside_off ho (by omega_using [haZ, (nlD_le hl).1, hn, hDp]) (by omega_using [haZ, (nlD_le hl).1, hn, o6, o7, o10, pX, hDp])

/-- `finOne` with `r11` at `q`'s region (`rax = 0`). -/
theorem finr_ok (hl : AmmOk l) (h2 : 2 ≤ l.nl) {u : State} {B : Addr} {Z a : Nat} (hs : Scr u B Z) (haZ : a + l.nl * l.D + 8 ≤ Z)
    (h11 : u.gpr .r11 = off (off B a) (l.D * 1)) (ha : u.gpr .rax = 0) :
    WP isa (.block (finOne l)) u fun u' =>
      Limbs l u'.mem (off B a) (l.D * 1 + l.oFin) 1 ∧ Frm B [(a + l.D * 1 + l.oFin, l.NB)] u.mem u'.mem ∧
      Keep [.rax] u u' := by
  have hn := hs.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain h2D : 2 * l.D ≤ l.nl * l.D := Nat.mul_le_mul_right _ h2
  refine WP.mono (finOne_ok hl h11 ha (by omega_using [o9, o10, hDb2]) fun j hj => by
    have := off_ltN hl hj
    rw [off_off, AmmSym.off_add]; exact hs.st (by omega_using [haZ, h2D, o9, o10, this])) fun u' ⟨hw, ho, k, _⟩ => ⟨fun j hj => ?_, ?_, k⟩
  · rw [Nat.add_assoc, ← word_off]; exact hw j hj
  · rw [off_off] at ho
    exact Frm.of_outside_off ho (by omega_using [haZ, h2D, hn]) (by omega_using [haZ, h2D, hn, o9, o10])

/-- `eCopy` with `r11` at region `p` of the area `off B a`: the exponent's
bytes (`eb`, its pointer and length in `n`'s slots `sp` and `sl`) at the end
of the `P` at `l.oE`. -/
theorem eCr_ok (hl : AmmOk l) {u : State} {B : Addr} {Z o a p sp sl L : Nat} {ep : Addr} {eb : List Byte} (hs : Scr u B Z)
    (hdi : u.gpr .rdi = off B o) (hlk : word u.mem (off B o) (8 * sLink) = B)
    (hoa : o + slot l.W 8 ≤ a) (haZ : a + l.nl * l.D + 8 ≤ Z) (hp : p < l.nl)
    (hsp : sp < 32) (hsl : sl < 32) (hpv : word u.mem B (8 * sp) = ep)
    (hlv : word u.mem B (8 * sl) = BitVec.ofNat 64 L) (he : Src u B Z ep eb) (hL : eb.length = L)
    (hL1 : 1 ≤ L) (hL2 : L ≤ l.E) (h11 : u.gpr .r11 = off (off B a) (l.D * p)) :
    WP isa (VG.Impl.Bignum.X86_64.seqs (eCopy l sp sl)) u fun u' =>
      (∀ i (h : i < L), u'.mem (off (off B a) (l.D * p + l.oE + (l.P - L + i))) = eb[i]'(by omega_using [hL, h])) ∧
      Frm B [(a + l.D * p + l.oE + (l.P - L), L)] u.mem u'.mem ∧ Keep [.rax, .rcx, .rsi, .r11] u u' := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hn := hs.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  obtain h8 := hdr_lt_slot l.W 8 (show 31 < 32 by decide)
  obtain hT : wsTab l.W = 256 * (l.W + 2) := by unfold wsTab tabBytes; omega_using []
  obtain ⟨pE, pP, pX, -, pK, -⟩ := lay_P hl
  obtain hLP : L ≤ l.P := Nat.le_trans hL2 pE
  obtain hPD : l.oE + l.P ≤ l.oK1 := by omega_using [pP, pX, pK]
  obtain hC : ∀ i, off (off (off B a) (l.D * p)) (l.oE + l.P - L) + BitVec.ofNat 64 i =
      off B (a + l.D * p + l.oE + (l.P - L) + i) := fun i => by
    rw [AmmSym.off_add, off_off, off_off]; congr 1; omega_using [hLP]
  refine WP.mono (eCopy_ok (B := B) (W := off B o) hL hL1 hLP (by omega_using [o6, o7, o10, hPD, hDb2]) hdi h11
    (by rw [off_off]; exact hs.ld (by unfold sLink sFn; omega_using [hoa, hS8, haZ, hT])) hlk
    (hs.ld (by unfold slot hdrBytes at h8; omega_using [hoa, hS8, haZ, hsp, hT])) (hs.ld
        (by unfold slot hdrBytes at h8; omega_using [hoa, hS8, haZ, hsl, hT])) hpv hlv
    (fun i hi => he.rd i (by omega_using [hL, hi])) (fun i hi => he.val i (by omega_using [hL, hi]))
    (fun i hi => by rw [hC]; exact hs.st8 (by omega_using [haZ, (nlD_le hl).1, hLP, o6, o7, o10, hPD, hDp, hi]))
    (fun m m' ho i hi => by
      rw [off_off, off_off] at ho
      exact Frm.of_outside_off ho (by omega_using [haZ, (nlD_le hl).1, hn, o6, o7, o10, hPD, hDp]) (by omega_using [haZ, (nlD_le hl).1, hLP, hn, o6, o7, o10, hPD, hDp]) _ fun r hr => by
        rw [List.mem_singleton.mp hr]; have := he.out i (by omega_using [hL, hi]); simp only; omega_using [haZ, (nlD_le hl).1, hLP, o6, o7, o10, hPD, hDp, this]))
    fun u' ⟨hb, ho, k, _⟩ => ⟨fun i hi => ?_, ?_, k⟩
  · have e := hb i hi
    rw [hC] at e
    rw [off_off]
    rw [show a + (l.D * p + l.oE + (l.P - L + i)) = a + l.D * p + l.oE + (l.P - L) + i by omega_using []]
    exact e
  · rw [off_off, off_off] at ho
    have := Frm.of_outside_off ho (by omega_using [haZ, (nlD_le hl).1, hn, o6, o7, o10, hPD, hDp]) (by omega_using [haZ, (nlD_le hl).1, hLP, hn, o6, o7, o10, hPD, hDp])
    rwa [show a + (l.D * p + (l.oE + l.P - L)) + 0 = a + l.D * p + l.oE + (l.P - L) by omega_using [hLP]] at this

/-! ## The exponent's value -/

/-- The exponent padded with zero bytes at the top to l.P. -/
def padE (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) (eb : List Byte) : List Byte := List.replicate (l.P - eb.length) 0 ++ eb

/-- The padded exponent's value, read big-endian, is the exponent's. -/
theorem bv_padE {m : Mem} {F : Addr} {o : Nat} {eb : List Byte} (hL : eb.length ≤ l.P)
    (h : ∀ i, i < l.P → m (off F (o + i)) = (padE l eb).getD i 0) :
    bv m F o l.P = Spec.Rsa.os2ip eb := by
  obtain hl : (padE l eb).length = l.P := by simp only [padE, List.length_append, List.length_replicate]; omega_using [hL]
  have := bv_os2ip m F o (padE l eb) (fun i hi => by
    rw [h i (by omega_arith), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hi]), Option.getD_some]) l.P
    (by omega_using [hl])
  rw [this, show (padE l eb).take l.P = padE l eb by rw [List.take_of_length_le (by omega_using [hl])], padE, os2ip_zeros]

/-- `recode` in region `p` of the area `off B a`, from its workspace `off B o`. -/
theorem recr_ok (hl : AmmOk l) (hw : l.w ≠ 4) {u : State} {B : Addr} {Z o a p : Nat} (hs : Scr u B Z)
    (hdi : u.gpr .rdi = off B o) (hia : word u.mem (off B o) (8 * sIfma) = off B a)
    (hoa : o + slot l.W 8 ≤ a) (haZ : a + l.nl * l.D + 8 ≤ Z) (hp : p < l.nl) :
    WP isa (VG.Impl.Bignum.X86_64.seqs (recode l p)) u fun u' =>
      (∀ i < l.ND, (u'.mem (off (off B a) (l.D * p + l.oD + i))).toNat =
        digit l (bv u.mem (off B a) (l.D * p + l.oE) l.P) i) ∧
      Frm B [(a + (l.D * p + l.oD), l.ND)] u.mem u'.mem ∧ Keep [.rax, .rcx, .rdx, .r8, .r9] u u' := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hn := hs.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨d1, d2⟩ := lay_oD l hw
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  obtain hT : wsTab l.W = 256 * (l.W + 2) := by unfold wsTab tabBytes; omega_using []
  have hPD : l.oE + l.P ≤ l.oD := d1
  refine WP.mono (recode_ok hl hw hp hdi (by rw [off_off]; exact hs.ld (by unfold sIfma sFn; omega_using [hoa, hS8, haZ, hT]))
      hia (by omega_using [hDp, o7, o10, hDb2])
      (fun i hi => by rw [off_off]; exact
        let ⟨_, h, c⟩ := hs.region (d := a + (l.D * p + l.oE + i)) (n := 1)
          (by omega_using [haZ, (nlD_le hl).1, hDp, hPD, d2, o7, o10, hi]) (by decide); ⟨_, List.mem_append_right _ h, c⟩)
      (fun i hi => by rw [off_off]; exact hs.st8 (by omega_using [haZ, (nlD_le hl).1, hDp, d2, o7, o10, hi])))
    fun u' ⟨hd, ho, k, _⟩ => ⟨hd, ?_, k⟩
  exact Frm.of_outside_off ho (by omega_using [haZ, (nlD_le hl).1, hn]) (by omega_using [haZ, (nlD_le hl).1, hn, hDp, d2, o7, o10])

/-! ## The tail of a region -/

/-- What the tail's steps read: the prime's workspace `off B o` (16 words),
the area's base in it, `n`'s slots `sp` and `sl` (the exponent's pointer and
length), and the exponent. -/
structure TCtx (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) (u : State) (B : Addr) (Z o a : Nat) (mx : BitVec 64) (sp sl : Nat) (ep : Addr)
    (eb : List Byte) : Prop where
  scr : Scr u B Z
  rdi : u.gpr .rdi = off B o
  hdr : Hdr u.mem (off B o) l.W mx
  ia : word u.mem (off B o) (8 * sIfma) = off B a
  lk : word u.mem (off B o) (8 * sLink) = B
  pv : word u.mem B (8 * sp) = ep
  lv : word u.mem B (8 * sl) = BitVec.ofNat 64 eb.length
  src : Src u B Z ep eb

theorem TCtx.of_frm {u u' : State} {B : Addr} {Z o a : Nat} {mx : BitVec 64} {sp sl : Nat} {ep : Addr}
    {eb : List Byte} (h : TCtx l u B Z o a mx sp sl ep eb) {rs : List (Nat × Nat)} (hf : Frm B rs u.mem u'.mem)
    (hr : ∀ r ∈ rs, a ≤ r.1 ∧ r.1 + r.2 ≤ Z) (hoa : o + slot l.W 8 ≤ a) (haZ : a ≤ Z) (hsp : sp < 32)
    (hsl : sl < 32) {ks : List Reg} (k : Keep ks u u') (hk : Reg.rdi ∉ ks := by decide) :
    TCtx l u' B Z o a mx sp sl ep eb := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hn := h.scr.nowrap
  obtain h8 := hdr_lt_slot l.W 8 (show 31 < 32 by decide)
  obtain hT : wsTab l.W = 256 * (l.W + 2) := by unfold wsTab tabBytes; omega_using []
  obtain hr' : ∀ r ∈ rs, a ≤ r.1 := fun r hr' => (hr r hr').1
  obtain hw : ∀ d, d + 8 ≤ a → word u'.mem B d = word u.mem B d := fun d hd =>
    word_below_frm hf hr' hd (by unfold slot hdrBytes at h8; omega_using [haZ, hn])
  refine ⟨h.scr.congr k.2.2, (k.gpr hk).trans h.rdi,
    h.hdr.of_below hf (fun r hr'' => by have := hr' r hr''; unfold hdrBytes; unfold slot hdrBytes at h8; omega_using [hoa, hS8, hT, this])
      (by unfold hdrBytes; unfold slot hdrBytes at h8; omega_using [hoa, hS8, haZ, hn, hT]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [word_off, hw _ (by unfold sIfma sFn; omega_using [hoa, hS8, hT]), ← word_off]; exact h.ia
  · rw [word_off, hw _ (by unfold sLink sFn; omega_using [hoa, hS8, hT]), ← word_off]; exact h.lk
  · rw [hw _ (by unfold slot hdrBytes at h8; omega_using [hoa, hS8, hsp, hT])]; exact h.pv
  · rw [hw _ (by unfold slot hdrBytes at h8; omega_using [hoa, hS8, hsl, hT])]; exact h.lv
  · exact h.src.congr (InScr.of_frm hf fun r hr'' => (hr r hr'').2) k.2.1 k.2.2

theorem padE_lo {eb : List Byte} {i : Nat} (hi : i < l.P - eb.length) : (padE l eb).getD i 0 = 0 := by
  rw [padE, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [List.length_replicate]; omega_using [hi]),
    List.getElem?_replicate]
  simp only [hi, ↓reduceIte, Option.getD_some]

theorem padE_hi {eb : List Byte} {i : Nat} (h1 : l.P - eb.length ≤ i) (h2 : i < l.P) (_hL : eb.length ≤ l.P) :
    (padE l eb).getD i 0 = eb[i - (l.P - eb.length)]'(by omega_using [h1, h2]) := by
  rw [padE, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [List.length_replicate]; omega_using [h1]),
    List.length_replicate, List.getElem?_eq_getElem (by omega_using [h1, h2]), Option.getD_some]

/-- The ranges a region's tail writes. -/
def tailR (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) (a p : Nat) : List (Nat × Nat) :=
  [(a + l.D * p + l.oFin, l.NB), (a + l.D * p + l.oK0, 32), (a + l.D * p + l.oE, l.XE)]

theorem tailR_bound (hl : AmmOk l) {a p Z : Nat} (hp : p < l.nl) (haZ : a + l.nl * l.D + 8 ≤ Z) :
    ∀ r ∈ tailR l a p, a ≤ r.1 ∧ r.1 + r.2 ≤ Z := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  simp only [tailR, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) <;> constructor <;> simp only <;> omega_using [haZ, (nlD_le hl).1, o9, o10, hDp, o1, o6]

/-- `p`'s tail: `k₀` and the exponent, after `R mod p` as the last multiplier. -/
theorem regionB0_ok (hl : AmmOk l) {u : State} {B : Addr} {Z o a sp sl V : Nat} {mx : BitVec 64} {ep : Addr} {eb : List Byte}
    (hc : TCtx l u B Z o a mx sp sl ep eb) (hoa : o + slot l.W 8 ≤ a) (haZ : a + l.nl * l.D + 8 ≤ Z)
    (hsp : sp < 32) (hsl : sl < 32) (hL1 : 1 ≤ eb.length) (hL2 : eb.length ≤ l.E) (h12 : u.gpr .r12 = mask52)
    (lF : Limbs l u.mem (off B a) (l.D * 0 + l.oFin) V) :
    WP isa (VG.Impl.Bignum.X86_64.seqs (([.block (k0St l 0), .block (eZero l)] : List (Prog isa)) ++
      eCopy l sp sl)) u fun u' =>
      Limbs l u'.mem (off B a) (l.D * 0 + l.oFin) V ∧
      (∀ t < 4, word u'.mem (off B a) (l.D * 0 + l.oK0 + 8 * t) = mx &&& mask52) ∧
      (∀ i, i < l.P → u'.mem (off (off B a) (l.D * 0 + l.oE + i)) = (padE l eb).getD i 0) ∧
      Frm B (tailR l a 0) u.mem u'.mem ∧ Keep mmRegs u u' := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hn := hc.scr.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain ⟨pE, pP, pX, -, pK, -⟩ := lay_P hl
  obtain hB := tailR_bound hl (a := a) (p := 0) (by have := hl.nl_le; omega_arith) haZ
  refine wp_seqs_append (by simp) (by simp [eCopy]) ?_
  simp only [VG.Impl.Bignum.X86_64.seqs]
  refine WP.seq (WP.mono (k0r_ok hl hc.scr hc.rdi hc.hdr hc.ia hoa haZ (p := 0) (by have := hl.nl_le; omega_arith) h12)
    fun u₂ ⟨hk, f₂, r11₂, k₂⟩ => ?_)
  obtain c₂ := hc.of_frm f₂ (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [haZ, (nlD_le hl).1, o1, o10]) hoa (by omega_using [haZ, (nlD_le hl).1])
    hsp hsl k₂
  refine WP.mono (eZr_ok hl c₂.scr haZ (p := 0) (by have := hl.nl_le; omega_arith) r11₂) fun u₃ ⟨hz, f₃, _, k₃⟩ => ?_
  obtain c₃ := c₂.of_frm f₃ (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [haZ, (nlD_le hl).1, o6, o7, o10, pX, pP, pE]) hoa (by omega_using [haZ, (nlD_le hl).1])
    hsp hsl k₃
  obtain r11₃ : u₃.gpr .r11 = off (off B a) (l.D * 0) := by rw [k₃.gpr (by decide)]; exact r11₂
  refine WP.mono (eCr_ok hl c₃.scr c₃.rdi c₃.lk hoa haZ (p := 0) (by have := hl.nl_le; omega_arith) hsp hsl c₃.pv c₃.lv c₃.src rfl hL1 hL2
    r11₃) fun u' ⟨hb, f₄, k₄⟩ => ?_
  refine ⟨((lF.of_frm hl f₂ (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [o1, o9])
      (by omega_using [haZ, (nlD_le hl).1, hn, o9, o10])).of_frm hl f₃
      (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [o6, o7, o9, pX, pP, pE]) (by omega_using [haZ, (nlD_le hl).1, hn, o9, o10])).of_frm hl f₄
      (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [hL2, o6, o7, o9, pX, pP, pE])
          (by omega_using [haZ, (nlD_le hl).1, hn, o9, o10]), fun t ht => ?_,
    fun i hi => ?_, ?_, ?_⟩
  · rw [word_off, f₄.word_eq (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [o1, o6, ht])
      (by omega_using [haZ, (nlD_le hl).1, hn, o1, o10, ht]),
      f₃.word_eq (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [o1, o6, ht])
          (by omega_using [haZ, (nlD_le hl).1, hn, o1, o10, ht]), ← word_off]
    exact hk t ht
  · by_cases hlo : i < l.P - eb.length
    · rw [padE_lo hlo, off_off, byte_frm f₄ (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [hlo])
        (by omega_using [haZ, (nlD_le hl).1, hn, o6, o7, o10, pX, pP, pE, hlo]), ← off_off]
      exact hz i hi
    · rw [padE_hi (by omega_using [hlo]) hi (Nat.le_trans hL2 pE), show l.D * 0 + l.oE + i = l.D * 0 + l.oE + (l.P - eb.length + (i - (l.P - eb.length)))
        by omega_using [hlo]]
      exact hb _ (by omega_using [hi, hlo])
  · refine ((f₂.append f₃).append f₄).widen fun r hr => ?_
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp only; omega_using []⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by simp only; omega_using [pX]⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by simp only; omega_using [hL2, pX, pP, pE]⟩
  · exact ((k₂.trans k₃).trans k₄).mono (by decide)

/-- `q`'s tail: `k₀`, 1 as the last multiplier, and the exponent. -/
theorem regionB1_ok (hl : AmmOk l) (h2 : 2 ≤ l.nl) {u : State} {B : Addr} {Z o a sp sl : Nat} {mx : BitVec 64} {ep : Addr} {eb : List Byte}
    (hc : TCtx l u B Z o a mx sp sl ep eb) (hoa : o + slot l.W 8 ≤ a) (haZ : a + l.nl * l.D + 8 ≤ Z)
    (hsp : sp < 32) (hsl : sl < 32) (hL1 : 1 ≤ eb.length) (hL2 : eb.length ≤ l.E) (h12 : u.gpr .r12 = mask52) :
    WP isa (VG.Impl.Bignum.X86_64.seqs (([.block (k0St l 1), .block (eZero l), .block (finOne l)] :
      List (Prog isa)) ++ eCopy l sp sl)) u fun u' =>
      Limbs l u'.mem (off B a) (l.D * 1 + l.oFin) 1 ∧
      (∀ t < 4, word u'.mem (off B a) (l.D * 1 + l.oK0 + 8 * t) = mx &&& mask52) ∧
      (∀ i, i < l.P → u'.mem (off (off B a) (l.D * 1 + l.oE + i)) = (padE l eb).getD i 0) ∧
      Frm B (tailR l a 1) u.mem u'.mem ∧ Keep mmRegs u u' := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hn := hc.scr.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain h2D : 2 * l.D ≤ l.nl * l.D := Nat.mul_le_mul_right _ h2
  obtain ⟨pE, pP, pX, -, pK, -⟩ := lay_P hl
  refine wp_seqs_append (by simp) (by simp [eCopy]) ?_
  simp only [VG.Impl.Bignum.X86_64.seqs]
  refine WP.seq (WP.mono (k0r_ok hl hc.scr hc.rdi hc.hdr hc.ia hoa haZ (p := 1) (by omega_arith) h12)
    fun u₁ ⟨hk, f₁, r11₁, k₁⟩ => ?_)
  obtain c₁ := hc.of_frm f₁ (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [haZ, h2D, o1, o10]) hoa (by omega_using [haZ, h2D])
    hsp hsl k₁
  refine WP.seq (WP.mono (eZr_ok hl c₁.scr haZ (p := 1) (by omega_arith) r11₁) fun u₂ ⟨hz, f₂, ra₂, k₂⟩ => ?_)
  obtain c₂ := c₁.of_frm f₂ (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [haZ, h2D, o6, o7, o10, pX, pP, pE]) hoa (by omega_using [haZ, h2D])
    hsp hsl k₂
  obtain r11₂ : u₂.gpr .r11 = off (off B a) (l.D * 1) := by rw [k₂.gpr (by decide)]; exact r11₁
  refine WP.mono (finr_ok hl h2 c₂.scr haZ r11₂ ra₂) fun u₃ ⟨lF, f₃, k₃⟩ => ?_
  obtain c₃ := c₂.of_frm f₃ (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [haZ, h2D, o9, o10]) hoa (by omega_using [haZ, h2D])
    hsp hsl k₃
  obtain r11₃ : u₃.gpr .r11 = off (off B a) (l.D * 1) := by rw [k₃.gpr (by decide)]; exact r11₂
  refine WP.mono (eCr_ok hl c₃.scr c₃.rdi c₃.lk hoa haZ (p := 1) (by omega_arith) hsp hsl c₃.pv c₃.lv c₃.src rfl hL1 hL2
    r11₃) fun u' ⟨hb, f₄, k₄⟩ => ?_
  refine ⟨lF.of_frm hl f₄ (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [hL2, o6, o7, o9, pX, pP, pE])
      (by omega_using [haZ, h2D, hn, o9, o10]), fun t ht => ?_,
    fun i hi => ?_, ?_, ?_⟩
  · rw [word_off, f₄.word_eq (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [o1, o6, ht])
      (by omega_using [haZ, h2D, hn, o1, o10, ht]),
      f₃.word_eq (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [o1, o9, ht])
          (by omega_using [haZ, h2D, hn, o1, o10, ht]),
      f₂.word_eq (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [o1, o6, ht])
          (by omega_using [haZ, h2D, hn, o1, o10, ht]), ← word_off]
    exact hk t ht
  · by_cases hlo : i < l.P - eb.length
    · rw [padE_lo hlo, off_off, byte_frm f₄ (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [hlo])
        (by omega_using [haZ, h2D, hn, o6, o7, o10, pX, pP, pE, hlo]),
            byte_frm f₃ (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [o6, o7, o9, pX, pP, pE, hlo])
        (by omega_using [haZ, h2D, hn, o6, o7, o10, pX, pP, pE, hlo]), ← off_off]
      exact hz i hi
    · rw [padE_hi (by omega_using [hlo]) hi (Nat.le_trans hL2 pE), show l.D * 1 + l.oE + i = l.D * 1 + l.oE + (l.P - eb.length + (i - (l.P - eb.length)))
        by omega_using [hlo]]
      exact hb _ (by omega_using [hi, hlo])
  · refine (((f₁.append f₂).append f₃).append f₄).widen fun r hr => ?_
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with ((rfl | rfl) | rfl) | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp only; omega_using []⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by simp only; omega_using [pX]⟩
    · exact ⟨_, List.mem_cons_self .., by simp only; omega_using []⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by simp only; omega_using [hL2, pX, pP, pE]⟩
  · exact (((k₁.trans k₂).trans k₃).trans k₄).mono (by decide)

/-! ## A region -/

/-- Region `p` of the area `F`: the modulus, `2¹⁰⁵⁶ mod X`, the base, `R`,
the last multiplier, `k₀`, and the padded exponent. -/
structure RegOut (l : VG.Impl.Rsa.X86_64.CrtIfma.Lay) (m : Mem) (F : Addr) (p X K1 Xc Y Fin : Nat) (k0 : BitVec 64) (eb : List Byte) : Prop where
  n : Limbs l m F (l.D * p + oM) X
  k1 : Limbs l m F (l.D * p + l.oK1) K1
  x : Limbs l m F (l.D * p + l.oX) Xc
  y : Limbs l m F (l.D * p + l.oY) Y
  fin : Limbs l m F (l.D * p + l.oFin) Fin
  k0 : ∀ t < 4, word m F (l.D * p + l.oK0 + 8 * t) = k0
  e : ∀ i, i < l.P → m (off F (l.D * p + l.oE + i)) = (padE l eb).getD i 0
  d : ∀ i < l.ND, nibOf l i (m (off F (l.D * p + dAt l i))).toNat = digit l (Spec.Rsa.os2ip eb) i

/-- A region after changes outside it. -/
theorem RegOut.of_frm (hl : AmmOk l) {m m' : Mem} {B : Addr} {a p X K1 Xc Y Fin : Nat} {k0 : BitVec 64} {eb : List Byte}
    (h : RegOut l m (off B a) p X K1 Xc Y Fin k0 eb) {rs : List (Nat × Nat)} (hf : Frm B rs m m')
    (hd : ∀ r ∈ rs, a + l.D * p + l.D ≤ r.1 ∨ r.1 + r.2 ≤ a + l.D * p) (hz : a + l.D * p + l.D ≤ 2 ^ 64) :
    RegOut l m' (off B a) p X K1 Xc Y Fin k0 eb := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨-, pP, pX, -, -, -⟩ := lay_P hl
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain hlr : ∀ {c}, c + l.NB ≤ l.D → ∀ r ∈ rs, a + (l.D * p + c) + l.NB ≤ r.1 ∨ r.1 + r.2 ≤ a + (l.D * p + c) :=
    fun hc r hr => by rcases hd r hr with h | h <;> omega_using [hc, h]
  exact ⟨h.n.of_frm hl hf (hlr (by omega_using [hDb1, hoM])) (by omega_using [hz, hDb1, hoM]),
    h.k1.of_frm hl hf (hlr (by omega_using [o7, o10])) (by omega_using [hz, o7, o10]),
    h.x.of_frm hl hf (hlr (by omega_using [o3, o10])) (by omega_using [hz, o3, o10]),
        h.y.of_frm hl hf (hlr (by omega_using [o2, o10])) (by omega_using [hz, o2, o10]),
    h.fin.of_frm hl hf (hlr (by omega_using [o9, o10])) (by omega_using [hz, o9, o10]),
    fun t ht => by
      rw [word_off, hf.word_eq (fun r hr => by rcases hd r hr with h | h <;> omega_using [o1, o10, ht, h])
          (by omega_using [hz, o1, o10, ht]), ← word_off]
      exact h.k0 t ht,
    fun i hi => by
      rw [off_off, byte_frm hf (fun r hr => by rcases hd r hr with h | h <;> omega_using [o6, o7, o10, pP, pX, hi, h])
          (by omega_using [hz, o6, o7, o10, pP, pX, hi]), ← off_off]
      exact h.e i hi,
    fun i hi => by
      obtain ⟨d1, d2⟩ := lay_dAt hl hi
      rw [off_off, byte_frm hf (fun r hr => by rcases hd r hr with h | h <;> omega_using [d2, o7, o10, h])
          (by omega_using [hz, d2, o7, o10]), ← off_off]
      exact h.d i hi⟩

/-- The prime's workspace and `n`'s slots after `regionA`, for the tail. -/
theorem TCtx.of_regionA (hl : AmmOk l) {s t : State} {B : Addr} {Z o w a p sp sl : Nat} {mx : BitVec 64} {ep : Addr}
    {eb : List Byte} (hc : SubCtx s B Z o w l.W mx) (hoa : o + slot l.W 8 ≤ a)
    (haZ : a + l.nl * l.D + 8 ≤ Z) (hp : p < l.nl) (hsp : sp < 32) (hsl : sl < 32)
    (hpv : word s.mem B (8 * sp) = ep) (hlv : word s.mem B (8 * sl) = BitVec.ofNat 64 eb.length)
    (he : Src s B Z ep eb) (hf : Frm B (shiftRanges o (k1Ranges l.W) ++ [(a + l.D * p, l.D)]) s.mem t.mem)
    (hwr : t.wr = s.wr) (hrd : t.rd = s.rd) (hdi : t.gpr .rdi = off B o) (hH : Hdr t.mem (off B o) l.W mx)
    (hia : word t.mem (off B o) (8 * sIfma) = off B a) : TCtx l t B Z o a mx sp sl ep eb := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hn := hc.scr.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  obtain h8 := hdr_lt_slot w 8 (show 31 < 32 by decide)
  obtain h16 := hdr_lt_slot l.W 8 (show 31 < 32 by decide)
  have hlo := hc.lo
  obtain hk1 : ∀ r ∈ k1Ranges l.W, 8 * 30 ≤ r.1 ∧ r.1 + r.2 ≤ slot l.W 8 := by
    have := slot_le (w := l.W) (show Public.aAcc < 8 by decide)
    have := slot_le (w := l.W) (show Public.aTmp < 8 by decide)
    have := slot_le (w := l.W) (show aT < 8 by decide)
    have := hdr_lt_slot l.W Public.aAcc (show 31 < 32 by decide)
    have := hdr_lt_slot l.W Public.aTmp (show 31 < 32 by decide)
    have := hdr_lt_slot l.W aT (show 31 < 32 by decide)
    simp only [k1Ranges, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) <;> simp only [sCtr, sFn] <;> omega_arith
  obtain hr : ∀ r ∈ shiftRanges o (k1Ranges l.W) ++ [(a + l.D * p, l.D)], o + 8 * 30 ≤ r.1 ∧ r.1 + r.2 ≤ Z := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      have := hk1 r' hr'; simp only; omega_using [hoa, hS8, haZ, this]
    · rw [List.mem_singleton.mp hr]; simp only; omega_using [hoa, hS8, haZ, hDp, h16]
  obtain hw : ∀ d, d + 8 ≤ o + 8 * 30 → word t.mem B d = word s.mem B d := fun d hd =>
    word_below_frm hf (fun r h => (hr r h).1) hd (by omega_using [hoa, hS8, haZ, hn, h16])
  exact ⟨hc.scr.congr hwr, hdi, hH, hia,
    by rw [word_off, hw _ (by unfold sLink sFn; omega_using []), ← word_off]; exact hc.link,
    by rw [hw _ (by omega_using [hsp, h8, hlo])]; exact hpv,
    by rw [hw _ (by omega_using [hsl, h8, hlo])]; exact hlv,
    he.congr (InScr.of_frm hf fun r h => (hr r h).2) hrd hwr⟩

theorem tailR_disj (hl : AmmOk l) {a p : Nat} {c : Nat} (hc : c + l.NB ≤ l.oK0 ∨ (l.oFin + l.NB ≤ c ∧ c + l.NB ≤ l.D) ∨
    (l.oK0 + 32 ≤ c ∧ c + l.NB ≤ l.oE) ∨ (l.oE + l.XE ≤ c ∧ c + l.NB ≤ l.oFin)) :
    ∀ r ∈ tailR l a p, a + (l.D * p + c) + l.NB ≤ r.1 ∨ r.1 + r.2 ≤ a + (l.D * p + c) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  simp only [tailR, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) <;> simp only <;> omega_using [hc, o1, o6, o9]

/-- A region's numbers and exponent before `recode`, and its digits after. -/
theorem regOut_of (hl : AmmOk l) (hw : l.w ≠ 4) {m m' : Mem} {B : Addr} {a p X K1 Xc Y Fin : Nat} {k0 : BitVec 64}
    {eb : List Byte} (hp : p < l.nl) (hz : a + l.nl * l.D ≤ 2 ^ 64) (hL : eb.length ≤ l.E)
    (n : Limbs l m (off B a) (l.D * p + oM) X) (k1 : Limbs l m (off B a) (l.D * p + l.oK1) K1)
    (x : Limbs l m (off B a) (l.D * p + l.oX) Xc) (y : Limbs l m (off B a) (l.D * p + l.oY) Y)
    (fin : Limbs l m (off B a) (l.D * p + l.oFin) Fin) (hk : ∀ t < 4, word m (off B a) (l.D * p + l.oK0 + 8 * t) = k0)
    (he : ∀ i, i < l.P → m (off (off B a) (l.D * p + l.oE + i)) = (padE l eb).getD i 0)
    (hf : Frm B [(a + (l.D * p + l.oD), l.ND)] m m')
    (hd : ∀ i < l.ND, (m' (off (off B a) (l.D * p + l.oD + i))).toNat =
      digit l (bv m (off B a) (l.D * p + l.oE) l.P) i) :
    RegOut l m' (off B a) p X K1 Xc Y Fin k0 eb := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain ⟨d1, d2⟩ := lay_oD l hw
  obtain ⟨pE, pP, pX, -, -, -⟩ := lay_P hl
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  obtain hr : ∀ {c}, c + l.NB ≤ l.oD ∨ l.oK1 ≤ c → c + l.NB ≤ l.D → ∀ r ∈ [(a + (l.D * p + l.oD), l.ND)],
      a + (l.D * p + c) + l.NB ≤ r.1 ∨ r.1 + r.2 ≤ a + (l.D * p + c) := fun hc hcD r hr => by
    rw [List.mem_singleton.mp hr]; simp only; omega_using [hc, d2]
  refine ⟨n.of_frm hl hf (hr (.inl (by omega_using [hoM, o1, o5, o6, d1])) (by omega_using [hoM, hDb1]))
      (by omega_using [hz, hDp, hoM, hDb1]),
    k1.of_frm hl hf (hr (.inr (Nat.le_refl _)) (by omega_using [o7, o10])) (by omega_using [hz, hDp, o7, o10]),
    x.of_frm hl hf (hr (.inl (by omega_using [o3, o5, o6, d1])) (by omega_using [o3, o10])) (by omega_using [hz, hDp, o3, o10]),
    y.of_frm hl hf (hr (.inl (by omega_using [o2, o3, o5, o6, d1])) (by omega_using [o2, o10]))
      (by omega_using [hz, hDp, o2, o10]),
    fin.of_frm hl hf (hr (.inr (by omega_using [o7, o9])) (by omega_using [o9, o10])) (by omega_using [hz, hDp, o9, o10]),
    fun t ht => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [word_off, hf.word_eq (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [o1, o5, o6, d1, ht])
      (by omega_using [hz, hDp, o1, o10, ht]), ← word_off]
    exact hk t ht
  · rw [off_off, byte_frm hf (fun r hr => by rw [List.mem_singleton.mp hr]; simp only; omega_using [d1, hi])
      (by omega_using [hz, hDp, o6, o7, o10, d1, d2, hi]), ← off_off]
    exact he i hi
  · simp only [nibOf, dAt, hw, ite_false]
    rw [← Nat.add_assoc, hd i hi, bv_padE (Nat.le_trans hL pE) he]

/-- With windows of 4 bits, a region's numbers and exponent: its digits are
the exponent's nibbles (`digit_nib`), so it needs no `recode`. -/
theorem regOut4 (hl : AmmOk l) (hw : l.w = 4) {m : Mem} {B : Addr} {a p X K1 Xc Y Fin : Nat} {k0 : BitVec 64}
    {eb : List Byte} (hL : eb.length ≤ l.E)
    (n : Limbs l m (off B a) (l.D * p + oM) X) (k1 : Limbs l m (off B a) (l.D * p + l.oK1) K1)
    (x : Limbs l m (off B a) (l.D * p + l.oX) Xc) (y : Limbs l m (off B a) (l.D * p + l.oY) Y)
    (fin : Limbs l m (off B a) (l.D * p + l.oFin) Fin) (hk : ∀ t < 4, word m (off B a) (l.D * p + l.oK0 + 8 * t) = k0)
    (he : ∀ i, i < l.P → m (off (off B a) (l.D * p + l.oE + i)) = (padE l eb).getD i 0) :
    RegOut l m (off B a) p X K1 Xc Y Fin k0 eb := by
  obtain ⟨pE, -, -, -, -, -⟩ := lay_P hl
  refine ⟨n, k1, x, y, fin, hk, he, fun i hi => ?_⟩
  rw [← bv_padE (Nat.le_trans hL pE) he, digit_nib hl hw hi]
  simp only [dAt, hw, ite_true, Nat.add_assoc]

/-- The digits (where `recode` writes them) end within a region. -/
theorem lay_oDD (hl : AmmOk l) : l.oD + l.ND ≤ l.D := by
  rcases hl with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `region p`: prime `p`'s region of the area at `off B a`, from its
workspace at `off B o` (16 words). -/
theorem region_ok (hl : AmmOk l) {s : State} {B : Addr} {Z o w a p X sp sl : Nat} {mx : BitVec 64} {ep : Addr}
    {eb : List Byte} (hc : SubCtx s B Z o w l.W mx) (hia : word s.mem (off B o) (8 * sIfma) = off B a)
    (hoa : o + slot l.W 8 ≤ a) (haZ : a + l.nl * l.D + 8 ≤ Z) (hp : p < l.nl)
    (hN : wv s.mem (off B o) (slot l.W Public.aN) l.W = X) (hY : wv s.mem (off B o) (slot l.W Public.aY) l.W < X)
    (hsp : sp < 32) (hsl : sl < 32) (hpv : word s.mem B (8 * sp) = ep)
    (hlv : word s.mem B (8 * sl) = BitVec.ofNat 64 eb.length) (he : Src s B Z ep eb) (hL1 : 1 ≤ eb.length)
    (hL2 : eb.length ≤ l.E) :
    WP isa (VG.Impl.Bignum.X86_64.seqs (region l p sp sl)) s fun t =>
      RegOut l t.mem (off B a) p X (2 ^ l.dbls * wv s.mem (off B o) (slot l.W Public.aY) l.W % X)
        (wv s.mem (off B o) (slot l.W aXc) l.W) (wv s.mem (off B o) (slot l.W Public.aY) l.W)
        (if p = 0 then wv s.mem (off B o) (slot l.W Public.aY) l.W else 1) (mx &&& mask52) eb ∧
      Frm B (shiftRanges o (k1Ranges l.W) ++ [(a + l.D * p, l.D)]) s.mem t.mem ∧ t.wr = s.wr ∧
      t.gpr .rdi = off B o ∧ Keep mmRegs s t := by
  obtain hS8 : slot l.W 8 = 256 + 64 * (l.W + 2) := by unfold slot hdrBytes; omega_using []
  have hn := hc.scr.nowrap
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := lay_offs l
  obtain d2 : l.oD + l.ND ≤ l.D := lay_oDD hl
  obtain ⟨hDb1, hDb2⟩ := hl.D_bounds
  have hoM : oM = 0 := rfl
  obtain h16 := hdr_lt_slot l.W 8 (show 31 < 32 by decide)
  obtain hT : wsTab l.W = 256 * (l.W + 2) := by unfold wsTab tabBytes; omega_using []
  obtain hwide : ∀ q, q < l.nl → ∀ r ∈ tailR l a q ++ [(a + (l.D * q + l.oD), l.ND)],
      ∃ r' ∈ shiftRanges o (k1Ranges l.W) ++ [(a + l.D * q, l.D)],
      r'.1 ≤ r.1 ∧ r.1 + r.2 ≤ r'.1 + r'.2 := fun q hq r hr => ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
    by
      obtain hDq : l.D * q ≤ l.D := D_le hl hq
      simp only [tailR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl) | rfl <;> simp only <;> omega_using [o9, o10, o1, o6, o7, d2]⟩
  obtain hDp : l.D * p ≤ l.D ∧ l.D * p + l.D ≤ l.nl * l.D ∧ l.nl * l.D ≤ 2 * l.D := ⟨D_le hl hp, lane_end hl hp, (nlD_le hl).2⟩
  obtain htr : ∀ q < l.nl, ∀ r ∈ tailR l a q, a ≤ r.1 ∧ r.1 + r.2 ≤ Z := fun q hq => tailR_bound hl hq haZ
  rcases (lane01 hl hp) with rfl | rfl
  · by_cases hw : l.w = 4
    · rw [show region l 0 sp sl = (k1 l ++ [arrLoop l 0]) ++ ([.block (k0St l 0), .block (eZero l)] ++ eCopy l sp sl) by
        unfold region; simp only [hw, ↓reduceIte]; rfl]
      refine wp_seqs_append (by simp [k1, copyArr]) (by simp) (WP.mono (regionA_ok hl hc hia hoa haZ hp hN hY)
        fun t ⟨lM, lK, lX, lY, lF₀, fA, wA, dA, kA, r12, hHA, iaA⟩ => ?_)
      obtain cA := TCtx.of_regionA hl hc hoa haZ hp hsp hsl hpv hlv he fA wA kA.2.1 dA hHA iaA
      refine WP.mono (regionB0_ok hl cA hoa haZ hsp hsl hL1 hL2 r12 lF₀) fun t' ⟨lF, hk, hE, fB, kB⟩ =>
        ⟨?_, fA.trans (fB.widen fun r hr => hwide _ hp r (List.mem_append_left _ hr)), ?_, ?_,
          (kA.trans kB).mono (by decide)⟩
      · refine regOut4 hl hw hL2 ?_ ?_ ?_ ?_ ?_ hk hE
        · exact lM.of_frm hl fB (tailR_disj hl (by omega_using [o1, hoM])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, hDb1, hoM])
        · exact lK.of_frm hl fB (tailR_disj hl (by omega_using [o6, o7, o9])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o7, o10])
        · exact lX.of_frm hl fB (tailR_disj hl (by omega_using [o1, o3, o6])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o3, o10])
        · exact lY.of_frm hl fB (tailR_disj hl (by omega_using [o1, o2, o6])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o2, o10])
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (rfl : (0 : Nat) = 0))]
          exact lF
      · rw [kB.2.2, wA]
      · rw [kB.gpr (by decide), dA]
    rw [show region l 0 sp sl = (k1 l ++ [arrLoop l 0]) ++
      (([.block (k0St l 0), .block (eZero l)] ++ eCopy l sp sl) ++ recode l 0) by
        unfold region; simp only [hw, ↓reduceIte]; rfl]
    refine wp_seqs_append (by simp [k1, copyArr]) (by simp) (WP.mono (regionA_ok hl hc hia hoa haZ hp hN hY)
      fun t ⟨lM, lK, lX, lY, lF₀, fA, wA, dA, kA, r12, hHA, iaA⟩ => ?_)
    obtain cA := TCtx.of_regionA hl hc hoa haZ hp hsp hsl hpv hlv he fA wA kA.2.1 dA hHA iaA
    refine wp_seqs_append (by simp [eCopy]) (by simp [recode]) (WP.mono (regionB0_ok hl cA hoa haZ
      hsp hsl hL1 hL2 r12 lF₀) fun t' ⟨lF, hk, hE, fB, kB⟩ => ?_)
    obtain cB := cA.of_frm fB (htr 0 hp) hoa (by omega_using [haZ, (nlD_le hl).1, hDp]) hsp hsl kB
    refine WP.mono (recr_ok hl hw cB.scr cB.rdi cB.ia hoa haZ (p := 0) (by have := hl.nl_le; omega_arith))
      fun t'' ⟨hd, fR, kR⟩ => ⟨?_, fA.trans ((fB.append fR).widen (hwide _ hp)), ?_, ?_, (kA.trans kB).trans kR |>.mono (by decide)⟩
    · refine regOut_of hl hw hp (by omega_using [haZ, (nlD_le hl).1, hDp, hn]) hL2 ?_ ?_ ?_ ?_ ?_ hk hE fR hd
      · exact lM.of_frm hl fB (tailR_disj hl (by omega_using [o1, hoM])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, hDb1, hoM])
      · exact lK.of_frm hl fB (tailR_disj hl (by omega_using [o6, o7, o9])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o7, o10])
      · exact lX.of_frm hl fB (tailR_disj hl (by omega_using [o1, o3, o6])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o3, o10])
      · exact lY.of_frm hl fB (tailR_disj hl (by omega_using [o1, o2, o6])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o2, o10])
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (rfl : (0 : Nat) = 0))]
        exact lF
    · rw [kR.2.2, kB.2.2, wA]
    · rw [kR.gpr (by decide), kB.gpr (by decide), dA]
  · by_cases hw : l.w = 4
    · rw [show region l 1 sp sl = (k1 l ++ [arrLoop l 1]) ++
          ([.block (k0St l 1), .block (eZero l), .block (finOne l)] ++ eCopy l sp sl) by
        unfold region; simp only [hw, ↓reduceIte]; rfl]
      refine wp_seqs_append (by simp [k1, copyArr]) (by simp) (WP.mono (regionA_ok hl hc hia hoa haZ hp hN hY)
        fun t ⟨lM, lK, lX, lY, _, fA, wA, dA, kA, r12, hHA, iaA⟩ => ?_)
      obtain cA := TCtx.of_regionA hl hc hoa haZ hp hsp hsl hpv hlv he fA wA kA.2.1 dA hHA iaA
      refine WP.mono (regionB1_ok hl (by omega_arith) cA hoa haZ hsp hsl hL1 hL2 r12) fun t' ⟨lF, hk, hE, fB, kB⟩ =>
        ⟨?_, fA.trans (fB.widen fun r hr => hwide _ hp r (List.mem_append_left _ hr)), ?_, ?_,
          (kA.trans kB).mono (by decide)⟩
      · refine regOut4 hl hw hL2 ?_ ?_ ?_ ?_ lF hk hE
        · exact lM.of_frm hl fB (tailR_disj hl (by omega_using [o1, hoM])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, hDb1, hoM])
        · exact lK.of_frm hl fB (tailR_disj hl (by omega_using [o6, o7, o9])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o7, o10])
        · exact lX.of_frm hl fB (tailR_disj hl (by omega_using [o1, o3, o6])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o3, o10])
        · exact lY.of_frm hl fB (tailR_disj hl (by omega_using [o1, o2, o6])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o2, o10])
      · rw [kB.2.2, wA]
      · rw [kB.gpr (by decide), dA]
    rw [show region l 1 sp sl = (k1 l ++ [arrLoop l 1]) ++
      (([.block (k0St l 1), .block (eZero l), .block (finOne l)] ++ eCopy l sp sl) ++ recode l 1) by
        unfold region; simp only [hw, ↓reduceIte]; rfl]
    refine wp_seqs_append (by simp [k1, copyArr]) (by simp) (WP.mono (regionA_ok hl hc hia hoa haZ hp hN hY)
      fun t ⟨lM, lK, lX, lY, _, fA, wA, dA, kA, r12, hHA, iaA⟩ => ?_)
    obtain cA := TCtx.of_regionA hl hc hoa haZ hp hsp hsl hpv hlv he fA wA kA.2.1 dA hHA iaA
    refine wp_seqs_append (by simp [eCopy]) (by simp [recode]) (WP.mono (regionB1_ok hl (by omega_arith) cA hoa haZ
      hsp hsl hL1 hL2 r12) fun t' ⟨lF, hk, hE, fB, kB⟩ => ?_)
    obtain cB := cA.of_frm fB (htr 1 hp) hoa (by omega_using [haZ, (nlD_le hl).1, hDp]) hsp hsl kB
    refine WP.mono (recr_ok hl hw cB.scr cB.rdi cB.ia hoa haZ (p := 1) (by omega_arith))
      fun t'' ⟨hd, fR, kR⟩ => ⟨?_, fA.trans ((fB.append fR).widen (hwide _ hp)), ?_, ?_, (kA.trans kB).trans kR |>.mono (by decide)⟩
    · refine regOut_of hl hw hp (by omega_using [haZ, (nlD_le hl).1, hDp, hn]) hL2 ?_ ?_ ?_ ?_ lF hk hE fR hd
      · exact lM.of_frm hl fB (tailR_disj hl (by omega_using [o1, hoM])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, hDb1, hoM])
      · exact lK.of_frm hl fB (tailR_disj hl (by omega_using [o6, o7, o9])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o7, o10])
      · exact lX.of_frm hl fB (tailR_disj hl (by omega_using [o1, o3, o6])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o3, o10])
      · exact lY.of_frm hl fB (tailR_disj hl (by omega_using [o1, o2, o6])) (by omega_using [haZ, (nlD_le hl).1, hDp, hn, o2, o10])
    · rw [kR.2.2, kB.2.2, wA]
    · rw [kR.gpr (by decide), kB.gpr (by decide), dA]

end

end VG.Proof.Bignum.X86_64.Ifma
