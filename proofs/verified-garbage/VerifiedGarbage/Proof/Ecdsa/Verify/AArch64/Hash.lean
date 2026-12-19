module

public import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
meta import VerifiedGarbage.Proof.Ecdsa.Verify.Contract
public import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
public import VerifiedGarbage.Proof.Ecdsa.Verify.Hash
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Spec.Ecdsa.Generic
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.Proof.Framework.AArch64.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Proof.Framework.AArch64.RelCT
public import VerifiedGarbage.Proof.Framework.AArch64.Taint
public import VerifiedGarbage.Proof.Framework.Sig
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.MdStream.AArch64.Common
import VerifiedGarbage.Proof.Rc2.AArch64.Stream.Copy
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Impl.Ecdsa.AArch64.VerifyHash
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# ECDSA verification of the hash function's output on AArch64: the conversion

Untrusted: everything here is checked by Lean. As on RISC-V
(`Proof/Ecdsa/Verify/RISCV64/Hash.lean`), whose structure this follows.
`convert_ok`: `convert len wide` writes `fixedDigest len wide` of the hash
at `x1` (`x2` bytes) to the first `len` bytes of the buffer at `x5`,
changing only the buffer's 80 bytes and the registers `x9`–`x13`, `x1` and
`x2`. Then `hashed` runs the verification of the `len` bytes on the buffer
(`hashed_correct`, `hashed_ct`), and `withStackScratch` allocates the buffer
(`verifyHash_verified_nil`, `verifyHash_verified_cons`).

The instruction steps are `Proof/MdStream/AArch64/Common.lean`'s
(`wp_ldrb`, `wp_strb`, …), and the copy of a short hash is RC2's
(`Proof.Rc2.AArch64.Stream.copy_ok`). The lemmas about bytes that do not
depend on the target are `Proof/Ecdsa/Verify/Hash.lean`'s.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.AArch64.Hash

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64.VerifyHash
open VG.Proof.MdStream.AArch64 (Upd Mupd wp_addImm wp_mov wp_movz wp_add wp_and wp_lsr wp_lsl wp_ldrb
  wp_strb eval_nonzero)

variable {len : Nat} {s : State}

/-- The registers `convert` writes. -/
abbrev clob : List Reg := [.x9, .x10, .x11, .x12, .x13, .x1, .x2]

/-- Every other general-purpose register, which `convert` keeps. -/
abbrev kept : List Reg := [.x0, .x3, .x4, .x5, .x6, .x7, .x8, .x14, .x15, .x16, .x17, .x19, .x20, .x21,
  .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x30]

theorem kept_of_not_clob {r : Reg} (h : r ∉ clob) : r ∈ kept := by
  cases r <;> simp_all

/-- `s` and `t` agree but on the registers `rs`, and have the same permissions. -/
structure Keep (rs : List Reg) (s t : State) : Prop where
  gpr : ∀ r, r ∉ rs → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr

/-- What `convert` needs of its state: the hash's bytes readable, the
buffer's 80 bytes writable and apart from them, neither wrapping around. -/
structure CPre (len : Nat) (s : State) : Prop where
  len1 : 0 < len
  len66 : len ≤ 66
  rd : ∀ i < (s.gpr .x2).toNat, InRegions (s.rd ++ s.wr) (s.gpr .x1 + BitVec.ofNat 64 i) 1
  wr : ∀ i < 80, InRegions s.wr (s.gpr .x5 + BitVec.ofNat 64 i) 1
  wr8 : ∀ i < 10, InRegions s.wr (s.gpr .x5 + BitVec.ofNat 64 (8 * i)) 8
  sep : (⟨s.gpr .x5, 80⟩ : Region).Disjoint ⟨s.gpr .x1, (s.gpr .x2).toNat⟩
  fitB : (s.gpr .x5).toNat + 80 ≤ 2 ^ 64
  fitD : (s.gpr .x1).toNat + (s.gpr .x2).toNat ≤ 2 ^ 64

/-- The hash. -/
abbrev hashOf (s : State) : List Byte := Spec.Ecdsa.bytesAt s.mem (s.gpr .x1) (s.gpr .x2).toNat

/-- The buffer's contents and what `convert` changes in memory. -/
structure MPost (len : Nat) (wide : Bool) (s t : State) : Prop where
  buf : ∀ i < len, t.mem (s.gpr .x5 + BitVec.ofNat 64 i) = (fixedDigest len wide (hashOf s)).getD i 0
  frame : Frame [⟨s.gpr .x5, 80⟩] s.mem t.mem

/-- What `convert` leaves. -/
structure CPost (len : Nat) (wide : Bool) (s t : State) : Prop where
  buf : ∀ i < len, t.mem (s.gpr .x5 + BitVec.ofNat 64 i) = (fixedDigest len wide (hashOf s)).getD i 0
  frame : Frame [⟨s.gpr .x5, 80⟩] s.mem t.mem
  keep : Keep clob s t
  sp : t.sp = s.sp
  vpres : ∀ r ∈ preservedV, (t.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64

/-! ## Bytes -/

theorem hash_byte {i : Nat} (hi : i < (s.gpr .x2).toNat) :
    (hashOf s).getD i 0 = s.mem (s.gpr .x1 + BitVec.ofNat 64 i) :=
  bytesAt_getD _ _ _ _ hi

/-- A byte of the buffer is not one of the hash's. -/
theorem buf_not_hash (hp : CPre len s) {x : Addr} (hx : (⟨s.gpr .x5, 80⟩ : Region).Contains x 1) {i : Nat}
    (hi : i < (s.gpr .x2).toNat) : x ≠ s.gpr .x1 + BitVec.ofNat 64 i := by
  rintro rfl
  exact hp.sep _ hx (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))

theorem setWidth_byte64 (b : Byte) : ((b.setWidth 64).setWidth 8 : Byte) = b := by
  ext i hi; simp

theorem contains_left {b x : Addr} {n m : Nat} (h : (⟨b, n⟩ : Region).Contains x 1) (hnm : n ≤ m) :
    (⟨b, m⟩ : Region).Contains x 1 := by
  simp only [Region.Contains] at h ⊢
  omega_using [h, hnm]

/-! ## Steps the common lemmas leave out -/

section
variable {is : List Instr} {Q : State → Prop}

theorem wp_orr {d n m : Reg}
    (k : ∀ s', Upd s s' d (s.gpr n ||| s.gpr m) → WP isa (.block is) s' Q) :
    WP isa (.block (.logic .orr .x d n m :: is)) s Q :=
  Proof.MdStream.AArch64.WP.cons (s' := s.write .x d (s.gpr n ||| s.gpr m)) (by simp [reduceExec, State.read])
    (k _ (Upd.write64 _ _ _))

end

/-! ## The test -/

/-- `test`'s value is nonzero exactly when the hash has at least `len` bytes. -/
theorem test_value (x : BitVec 64) (h1 : 0 < len) (h66 : len ≤ 66) :
    ((x >>> 7 ||| ((x &&& (127 : BitVec 16).setWidth 64) + BitVec.ofNat 64 (128 - len)) >>> 7) != 0) =
      decide (len ≤ x.toNat) := by
  have hx := x.isLt
  obtain hm : (x &&& (127 : BitVec 16).setWidth 64).toNat = x.toNat % 128 := by
    rw [BitVec.toNat_and, show ((127 : BitVec 16).setWidth 64).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  obtain ha : ((x &&& (127 : BitVec 16).setWidth 64) + BitVec.ofNat 64 (128 - len)).toNat =
      x.toNat % 128 + (128 - len) := by
    rw [BitVec.toNat_add, hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 128 - len) (by omega),
      Nat.mod_eq_of_lt (by omega_using [])]
  obtain hz : ∀ y : BitVec 64, (y != 0) = decide (y.toNat ≠ 0) := fun y => by
    by_cases h : y.toNat = 0
    · have : y = 0 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
      subst this; rfl
    · rw [decide_eq_true h]
      exact bne_iff_ne.mpr fun e => h (by rw [e]; rfl)
  rw [hz, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, ha,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  by_cases hb : x.toNat < 128
  · have e : x.toNat / 2 ^ 7 = 0 := Nat.div_eq_of_lt hb
    rw [e, Nat.zero_or, Nat.mod_eq_of_lt hb]
    simp only [Nat.reducePow]
    by_cases hl : len ≤ x.toNat
    · have : (x.toNat + (128 - len)) / 128 = 1 := by omega_using [hb, hl]
      simp [this, hl]
    · have : (x.toNat + (128 - len)) / 128 = 0 := by omega_using [h66, hl]
      simp [this, hl]
  · have hne : x.toNat / 2 ^ 7 ≠ 0 := by simp only [Nat.reducePow]; omega_using [hb]
    have : x.toNat / 2 ^ 7 ||| (x.toNat % 128 + (128 - len)) / 2 ^ 7 ≠ 0 := by
      intro h; exact hne (Nat.or_eq_zero_iff.mp h).1
    simp [this, show len ≤ x.toNat by omega_using [h66, hb]]

/-- What `test` leaves: `x11` decides the branch, and only `x10`–`x12` change. -/
theorem test_ok {Q : State → Prop} (hp : CPre len s)
    (k : ∀ s₁, Keep [.x10, .x11, .x12] s s₁ → s₁.mem = s.mem → s₁.sp = s.sp →
      eval (.nonzero .x .x11) s₁ = some (decide (len ≤ (s.gpr .x2).toNat)) → Q s₁) :
    WP isa (.block (test len)) s Q := by
  have h1 := hp.len1
  have h66 := hp.len66
  unfold test
  refine wp_lsr (by decide) fun s₁ u₁ => wp_movz fun s₂ u₂ => wp_and fun s₃ u₃ =>
    wp_addImm (by omega_using []) fun s₄ u₄ => wp_lsr (by decide) fun s₅ u₅ => wp_orr fun s₆ u₆ =>
      WP.block_nil (k s₆ ⟨fun r hr => ?_, ?_, ?_⟩ ?_ ?_ ?_)
  · have h10 : r ≠ .x10 := fun e => hr (by simp [e])
    obtain h11 : r ≠ .x11 := fun e => hr (by simp [e])
    obtain h12 : r ≠ .x12 := fun e => hr (by simp [e])
    rw [u₆.other _ h11, u₅.other _ h12, u₄.other _ h12, u₃.other _ h12, u₂.other _ h11, u₁.other _ h10]
  · rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]
  · rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]
  · rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  · rw [u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp]
  · rw [eval_nonzero, u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.gpr, u₅.gpr, u₄.gpr, u₃.gpr, u₂.gpr, u₂.other _ (by decide),
      u₁.other _ (by decide)]
    rw [test_value _ h1 h66]

/-! ## The cases -/

/-- The bytes of the hash that are taken: its leftmost `n`. -/
abbrev leftOf (s : State) (n : Nat) : List Byte := Spec.Ecdsa.bytesAt s.mem (s.gpr .x1) n

/-- The buffer holds the zeros and the hash's leftmost `n` bytes (`tz`), in a state with the
entry's buffer pointer and permissions. -/
structure ZInv (len n : Nat) (s u : State) : Prop where
  mem : ∀ j < 72, u.mem (s.gpr .x5 + BitVec.ofNat 64 j) = tz len (leftOf s n) j
  frame : Frame [⟨s.gpr .x5, 80⟩] s.mem u.mem
  x5 : u.gpr .x5 = s.gpr .x5
  rd : u.rd = s.rd
  wr : u.wr = s.wr

/-- After `k` bytes of the shift. -/
structure SInv (len : Nat) (s : State) (k : Nat) (u : State) : Prop where
  mem : ∀ j < 72, u.mem (s.gpr .x5 + BitVec.ofNat 64 j) =
    if j < k then sh (tz len (hashOf s) j) (tz len (hashOf s) (j + 1)) else tz len (hashOf s) j
  frame : Frame [⟨s.gpr .x5, 80⟩] s.mem u.mem
  x13 : u.gpr .x13 = s.gpr .x5 + BitVec.ofNat 64 k
  x2 : u.gpr .x2 = BitVec.ofNat 64 (len - k)
  wr : u.wr = s.wr

theorem shift_ok (hp : CPre len s) (hl : (s.gpr .x2).toNat < len) {u : State}
    (hz : ZInv len (s.gpr .x2).toNat s u) :
    WP isa (shift len) u (MPost len true s) := by
  have h66 := hp.len66
  have h1 := hp.len1
  have hB := hp.fitB
  unfold shift
  refine WP.seq (wp_mov fun v₁ g₁ => wp_movz fun v₂ g₂ => WP.block_nil ?_)
  have h₀ : SInv len s 0 v₂ := by
    refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Nat.not_lt_zero, ite_false]; rw [g₂.mem, g₁.mem]; exact hz.mem j hj
    · rw [g₂.mem, g₁.mem]; exact hz.frame
    · rw [g₂.other _ (by decide), g₁.gpr, hz.x5, BitVec.add_zero]
    · rw [g₂.gpr, Nat.sub_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega_using [h66]
    · rw [g₂.wr, g₁.wr, hz.wr]
  refine WP.loop (M := isa) (fun n (t : State) => ∃ k, n = len - k ∧ k < len ∧ SInv len s k t) ?_ len v₂
    ⟨0, by omega_using [], by omega_using [h1], h₀⟩
  rintro n u₁ ⟨k, rfl, hk, h⟩
  have hw : ∀ j < 80, InRegions u₁.wr (s.gpr .x5 + BitVec.ofNat 64 j) 1 := fun j hj => by
    rw [h.wr]; exact hp.wr j hj
  unfold shiftBody
  refine wp_ldrb (a := s.gpr .x5 + BitVec.ofNat 64 k) (by decide) (by rw [h.x13, BitVec.add_zero])
    (inRegions_wr (hw k (by omega_using [h66, hk]))) fun u₂ g₂ => ?_
  refine wp_ldrb (a := s.gpr .x5 + BitVec.ofNat 64 (k + 1)) (by decide)
    (by rw [g₂.other _ (by decide), h.x13, BitVec.add_assoc, BitVec.ofNat_add_ofNat])
    (by rw [g₂.rd, g₂.wr]; exact inRegions_wr (hw (k + 1) (by omega_using [h66, hk]))) fun u₃ g₃ => ?_
  refine wp_lsl (by decide) fun u₄ g₄ => wp_lsr (by decide) fun u₅ g₅ => wp_add fun u₆ g₆ => ?_
  have e13 : u₆.gpr .x13 = s.gpr .x5 + BitVec.ofNat 64 k := by
    rw [g₆.other _ (by decide), g₅.other _ (by decide), g₄.other _ (by decide), g₃.other _ (by decide),
      g₂.other _ (by decide), h.x13]
  have e2 : u₆.gpr .x2 = BitVec.ofNat 64 (len - k) := by
    rw [g₆.other _ (by decide), g₅.other _ (by decide), g₄.other _ (by decide), g₃.other _ (by decide),
      g₂.other _ (by decide), h.x2]
  have e6 : u₆.wr = s.wr := by rw [g₆.wr, g₅.wr, g₄.wr, g₃.wr, g₂.wr, h.wr]
  refine wp_strb (a := s.gpr .x5 + BitVec.ofNat 64 k) (by decide) (by rw [e13, BitVec.add_zero])
    (by rw [e6]; exact hp.wr k (by omega_using [h66, hk])) fun u₇ g₇ => ?_
  refine wp_addImm (by decide) fun u₈ g₈ => Proof.MdStream.AArch64.wp_subImm (by decide) fun u₉ g₉ => WP.block_nil ?_
  obtain hv : (u₆.gpr .x9).setWidth 8 = sh (tz len (hashOf s) k) (tz len (hashOf s) (k + 1)) := by
    rw [g₆.gpr, g₅.other _ (by decide), g₅.gpr, g₄.gpr, g₄.other _ (by decide), g₃.gpr, g₃.other _ (by decide),
      g₂.gpr, g₂.mem, h.mem k (by omega_using [h66, hk]), h.mem (k + 1) (by omega_using [h66, hk]), ite_eq_right (by omega_using []),
      ite_eq_right (by omega_using [])]
    exact shift_byte _ _
  obtain hm : u₉.mem = u₁.mem.writeW (s.gpr .x5 + BitVec.ofNat 64 k)
      (sh (tz len (hashOf s) k) (tz len (hashOf s) (k + 1))) := by
    rw [g₉.mem, g₈.mem, g₇.mem, hv, g₆.mem, g₅.mem, g₄.mem, g₃.mem, g₂.mem]
  have hcnt : u₉.gpr .x2 = BitVec.ofNat 64 (len - (k + 1)) := by
    rw [g₉.gpr, g₈.other _ (by decide), g₇.gpr, e2, Proof.MdStream.AArch64.sub_ofNat (by omega_using [hk]), Nat.sub_sub]
  have hI : SInv len s (k + 1) u₉ := by
    refine ⟨fun j hj => ?_, ?_, ?_, hcnt, ?_⟩
    · rw [hm]
      by_cases e : j = k
      · subst e; rw [byte_writeW_eq, ite_eq_left (by omega_using [])]
      · rw [byte_writeW_ne' _ _ _ (by omega_using [h66, hk]) (by omega_using [hj]) e, h.mem j hj]
        by_cases hjk : j < k
        · rw [ite_eq_left hjk, ite_eq_left (by omega_using [hjk])]
        · rw [ite_eq_right hjk, ite_eq_right (by omega_using [e, hjk])]
    · rw [hm]
      exact h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [h66, hk]) (by omega_using [h66, hk]))
    · rw [g₉.other _ (by decide), g₈.gpr, g₇.gpr, e13, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    · rw [g₉.wr, g₈.wr, g₇.wr, e6]
  have hne : isa.eval (.nonzero .x .x2) u₉ = some (decide (len - (k + 1) ≠ 0)) := by
    show VG.AArch64.eval (.nonzero .x .x2) u₉ = _
    rw [eval_nonzero, hcnt, bne, Proof.MdStream.AArch64.ofNat_beq_zero (by omega_using [h66])]
    simp
  by_cases hjk : k + 1 = len
  · refine .inl ⟨by rw [hne]; simp; omega_using [hjk], fun i hi => ?_, hI.frame⟩
    rw [hI.mem i (by omega_using [h66, hi]), ite_eq_left (by omega_using [hi, hjk]),
      fixed_short (by rw [length_bytesAt]; exact hl) true hi]
    rfl
  · exact .inr ⟨by rw [hne]; simp; omega_using [hk, hjk], len - (k + 1), by omega_using [hk], k + 1, rfl, by omega_using [hk, hjk], hI⟩

/-- After `k` of the words of zeros. -/
structure ZsInv (s₁ s : State) (k : Nat) (u : State) : Prop where
  mem : ∀ j < 8 * k, u.mem (s.gpr .x5 + BitVec.ofNat 64 j) = 0
  frame : Frame [⟨s.gpr .x5, 80⟩] s.mem u.mem
  x12 : u.gpr .x12 = 0
  keep : Keep [.x12] s₁ u

theorem zeros_ok (hp : CPre len s) {s₁ : State} (h5 : s₁.gpr .x5 = s.gpr .x5) (hwr : s₁.wr = s.wr)
    (hm : s₁.mem = s.mem) :
    WP isa (.block (.movz .x .x12 0 0 :: zeroBytes)) s₁ (ZsInv s₁ s 9) := by
  have hB := hp.fitB
  refine wp_movz fun s₂ u₂ => ?_
  obtain h₀ : ZsInv s₁ s 0 s₂ :=
    ⟨fun j hj => absurd hj (by omega_using []), by rw [u₂.mem, hm]; exact Frame.refl _ _, by rw [u₂.gpr]; rfl,
      ⟨fun r hr => u₂.other r (fun e => hr (by simp [e])), u₂.rd, u₂.wr⟩⟩
  refine wp_range_flatMap (M := isa) (ZsInv s₁ s) (fun k u hk' h => ?_) 9 (Nat.le_refl _) s₂ h₀
  obtain hx5 : u.gpr .x5 = s.gpr .x5 := (h.keep.gpr _ (by decide)).trans h5
  refine Proof.MdStream.AArch64.wp_str (a := s.gpr .x5 + BitVec.ofNat 64 (8 * k)) (by omega_using [hk']) (by rw [hx5])
    (by rw [h.keep.wr, hwr]; exact hp.wr8 k (by omega_using [hk'])) fun u₁ g₁ => WP.block_nil ?_
  obtain hm₁ : u₁.mem = u.mem.writeW (s.gpr .x5 + BitVec.ofNat 64 (8 * k)) (0 : BitVec 64) := by
    rw [g₁.mem, h.x12]
  refine ⟨fun j hj => ?_, ?_, by rw [g₁.gpr, h.x12], ⟨fun r hr => by rw [g₁.gpr, h.keep.gpr r hr],
    by rw [g₁.rd, h.keep.rd], by rw [g₁.wr, h.keep.wr]⟩⟩
  · rw [hm₁]
    simp only [Mem.writeW, Mem.write]
    split
    · simp
    · next hn =>
      refine h.mem j ?_
      rw [Offset.sub_toNat' _ (by omega_using [hk']) (by omega_using [hk', hj])] at hn
      split at hn <;> omega_arith
  · rw [hm₁]
    exact h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hk']) (by omega_using [hk']))

/-- The zeros and the hash's leftmost `n` bytes. -/
theorem fill_ok (hp : CPre len s) {n : Nat} (hn : n ≤ len) (hn2 : n ≤ (s.gpr .x2).toNat) {s₁ : State}
    (hk : Keep [.x2, .x10, .x11, .x12] s s₁) (hm : s₁.mem = s.mem) (h2 : s₁.gpr .x2 = BitVec.ofNat 64 n) :
    WP isa (fill len) s₁ fun u => ZInv len n s u ∧ u.gpr .x11 = s₁.gpr .x11 := by
  have h66 := hp.len66
  have hB := hp.fitB
  unfold fill
  refine WP.seq (WP.block_append (WP.mono (zeros_ok hp (hk.gpr _ (by decide)) hk.wr hm) fun s₂ h₂ => ?_))
  refine wp_addImm (by omega_using [h66]) fun s₃ u₃ => Proof.MdStream.AArch64.wp_sub fun s₄ u₄ => WP.block_nil ?_
  obtain e1 : s₄.gpr .x1 = s.gpr .x1 := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), h₂.keep.gpr _ (by decide), hk.gpr _ (by decide)]
  obtain e2 : s₄.gpr .x2 = BitVec.ofNat 64 n := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), h₂.keep.gpr _ (by decide), h2]
  obtain e11 : s₄.gpr .x11 = s₁.gpr .x11 := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), h₂.keep.gpr _ (by decide)]
  obtain e5 : s₄.gpr .x5 = s.gpr .x5 := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), h₂.keep.gpr _ (by decide), hk.gpr _ (by decide)]
  obtain et : s₄.gpr .x13 = s.gpr .x5 + BitVec.ofNat 64 (len - n) := by
    rw [u₄.gpr, u₃.gpr, u₃.other .x2 (by decide), h₂.keep.gpr .x5 (by decide), h₂.keep.gpr .x2 (by decide), h2,
      hk.gpr .x5 (by decide)]
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, Offset.ofNat_sub_ofNat (by omega_using [hn])]
  obtain em : s₄.mem = s₂.mem := by rw [u₄.mem, u₃.mem]
  obtain ewr : s₄.wr = s.wr := by rw [u₄.wr, u₃.wr, h₂.keep.wr, hk.wr]
  obtain erd : s₄.rd = s.rd := by rw [u₄.rd, u₃.rd, h₂.keep.rd, hk.rd]
  obtain hz : ∀ j < 72, s₄.mem (s.gpr .x5 + BitVec.ofNat 64 j) = 0 := fun j hj => by
    rw [em]; exact h₂.mem j hj
  obtain hzf : Frame [⟨s.gpr .x5, 80⟩] s.mem s₄.mem := by rw [em]; exact h₂.frame
  obtain hdig : ∀ i < n, s₄.mem (s.gpr .x1 + BitVec.ofNat 64 i) =
      s.mem (s.gpr .x1 + BitVec.ofNat 64 i) := by
    intro i hi
    exact hzf _ fun r hr hc => by
      simp only [List.mem_singleton] at hr; subst hr
      exact buf_not_hash hp hc (by omega_using [hi, hn2]) rfl
  -- The copy (`copy_ok`): the hash to `x13`, nothing if it is empty.
  refine Proof.Rc2.AArch64.Stream.copy_ok (src := .x1) (dst := .x13) (cnt := .x2) (so := 0) (dd := 0)
    (by decide) (by decide) ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    (A := s.gpr .x1) (B := s.gpr .x5 + BitVec.ofNat 64 (len - n)) (k := n)
    (by rw [e1, BitVec.add_zero]) (by rw [et, BitVec.add_zero]) e2 (by omega_using [hn, h66])
    (fun i hi => by rw [erd, ewr]; exact hp.rd i (by omega_using [hi, hn2]))
    (fun i hi => by rw [ewr, Offset.add_add]; exact hp.wr _ (by omega_using [hn, h66, hi]))
    (fun x h2 h1 => hp.sep x (in_buf (off := len - n) (n := n) h1 (by omega_using [hn, h66]))
      (contains_left h2 hn2))
    fun t ht => ?_
  obtain hlen : (Spec.Rc2.bytesAt s₄.mem (s.gpr .x1) n).length = n := by
    simp [Spec.Rc2.bytesAt]
  refine ⟨⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- The copied bytes are the hash's, at `len - n`; the rest are the zeros.
    rw [ht.mem, WriteBytes.writeBytes, hlen, Offset.sub_toNat' _ (by omega_using [h66]) (by omega_using [hj])]
    by_cases hin : len - n ≤ j ∧ j < len
    · simp only [hin.1, ite_true, show j - (len - n) < n by omega_using [hin]]
      rw [tz, ite_eq_left (by rw [length_bytesAt]; exact hin), length_bytesAt,
        show Spec.Rc2.bytesAt s₄.mem (s.gpr .x1) n = Spec.Ecdsa.bytesAt s₄.mem (s.gpr .x1) n from rfl,
        bytesAt_getD _ _ _ _ (by omega_using [hin]), hdig _ (by omega_using [hin]),
        bytesAt_getD _ _ _ _ (by omega_using [hin])]
    · have hnn : ¬ ((if len - n ≤ j then j - (len - n) else 2 ^ 64 + j - (len - n)) < n) := by
        split <;> omega_arith
      rw [ite_eq_right hnn, hz j hj, tz, ite_eq_right (by rw [length_bytesAt]; exact hin)]
  · rw [ht.mem]
    refine hzf.trans (WriteBytes.writeBytes_frame _ _ _ ?_)
    rw [hlen]
    exact Offset.contains_base _ (by omega_using [hn, h66]) (by omega_using [h66])
  · rw [ht.other _ (by decide) (by decide) (by decide) (by decide), e5]
  · rw [ht.rd, erd]
  · rw [ht.wr, ewr]
  · rw [ht.other _ (by decide) (by decide) (by decide) (by decide), e11]

/-- A hash of at least `len` bytes: its leftmost `len`. -/
theorem long_post (wide : Bool) (hl : len ≤ (s.gpr .x2).toNat) (h66 : len ≤ 66) {u : State}
    (hz : ZInv len len s u) : MPost len wide s u := by
  refine ⟨fun i hi => ?_, hz.frame⟩
  rw [hz.mem i (by omega_using [h66, hi]), tz, ite_eq_left (by rw [length_bytesAt]; omega_using [hi]), length_bytesAt,
    bytesAt_getD _ _ _ _ (by omega_using [hi]), Nat.sub_self, Nat.sub_zero, ← hash_byte (by omega_using [hl, hi]), fixedDigest,
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [length_bytesAt]; exact hl)),
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

theorem convert_mem (wide : Bool) (hp : CPre len s) : WP isa (convert len wide) s (MPost len wide s) := by
  have h66 := hp.len66
  unfold convert
  refine WP.seq (test_ok hp fun s₁ hk hm hsp hev => ?_)
  by_cases hl : len ≤ (s.gpr .x2).toNat
  · rw [decide_eq_true hl] at hev
    refine WP.seq (WP.ite true hev (fun _ => wp_movz fun s₂ u₂ => WP.block_nil ?_) (fun h => absurd h (by decide)))
    have hk₂ : Keep [.x2, .x10, .x11, .x12] s s₂ := ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u₂.other _ hr.1, hk.gpr r (by simp [hr])], by rw [u₂.rd, hk.rd], by rw [u₂.wr, hk.wr]⟩
    refine WP.seq (WP.mono (fill_ok hp (Nat.le_refl len) hl hk₂ (by rw [u₂.mem, hm]) ?_) fun t ⟨hz, h11⟩ => ?_)
    · rw [u₂.gpr]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega_using [h66]
    · have hP := long_post wide hl h66 hz
      cases wide with
      | false => exact WP.block_nil hP
      | true =>
        refine WP.ite true ?_ (fun _ => WP.block_nil hP) (fun h => absurd h (by decide))
        show VG.AArch64.eval (.nonzero .x .x11) t = _
        rw [eval_nonzero] at hev ⊢
        rw [h11, u₂.other _ (by decide)]; exact hev
  · rw [decide_eq_false hl] at hev
    have hl' := Nat.lt_of_not_le hl
    refine WP.seq (WP.ite false hev (fun h => absurd h (by decide)) (fun _ => WP.block_nil ?_))
    have hk₂ : Keep [.x2, .x10, .x11, .x12] s s₁ := ⟨fun r hr => hk.gpr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [hr]), hk.rd, hk.wr⟩
    refine WP.seq (WP.mono (fill_ok hp (n := (s.gpr .x2).toNat) (Nat.le_of_lt hl') (Nat.le_refl _) hk₂ hm
      (by rw [hk.gpr _ (by decide), ofNat_toNat64])) fun t ⟨hz, h11⟩ => ?_)
    cases wide with
    | false =>
      refine WP.block_nil ⟨fun i hi => ?_, hz.frame⟩
      rw [hz.mem i (by omega_using [hi, h66]), fixed_short (by rw [length_bytesAt]; exact hl') false hi]
      rfl
    | true =>
      refine WP.ite false ?_ (fun h => absurd h (by decide)) (fun _ => shift_ok hp hl' hz)
      show VG.AArch64.eval (.nonzero .x .x11) t = _
      rw [eval_nonzero] at hev ⊢
      rw [h11]; exact hev

/-- Code keeps the permissions and the stack pointer. -/
theorem WP.rdwr {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun s' => Q s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq, Exec.rdwr he⟩

/-! A property of every instruction of `convert`, from its pieces: those that do not depend on `len`
but in an immediate are evaluated, by the kernel alone, and the bytes' copies once for any index. -/

private theorem ai_block {p : Instr → Bool} {l : List Instr} (h : l.all p = true) :
    (Code.block l : Prog isa).allInstrs p = true := by rw [Code.allInstrs_eq]; exact h

private theorem ai_seq {p : Instr → Bool} {a b : Prog isa} (ha : a.allInstrs p = true)
    (hb : b.allInstrs p = true) : (Code.seq a b).allInstrs p = true := by
  show (a.allInstrs p && b.allInstrs p) = true; rw [ha, hb]; rfl

private theorem ai_ite {p : Instr → Bool} {c : Cond} {a b : Prog isa} (ha : a.allInstrs p = true)
    (hb : b.allInstrs p = true) : (Code.ite c a b).allInstrs p = true := by
  show (a.allInstrs p && b.allInstrs p) = true; rw [ha, hb]; rfl

private theorem convert_all {p : Instr → Bool} (wide : Bool)
    (ht : (test len).all p = true) (hm : p (.movz .x .x2 (BitVec.ofNat 16 len) 0) = true)
    (hz : (Instr.movz .x .x12 0 0 :: zeroBytes ++
      ([.addImm .x .x13 .x5 len, .sub .x .x13 .x13 .x2] : List Instr)).all p = true)
    (hc : (Impl.Rc2.AArch64.Stream.copy .x1 0 .x13 0 .x2).allInstrs p = true)
    (hs : (mov .x13 .x5 :: shiftBody).all p = true) :
    (convert len wide).allInstrs p = true := by
  rw [List.all_cons, Bool.and_eq_true] at hs
  refine ai_seq (ai_block ht) (ai_seq (ai_ite (ai_block (by simp [hm])) rfl) (ai_seq (ai_seq (ai_block hz) hc) ?_))
  cases wide
  · rfl
  · refine ai_ite rfl (ai_seq (ai_block ?_) (ai_block hs.2))
    simp [hs.1, hm]

/-- No instruction of `convert` writes a register of `kept`. -/
theorem convert_kept (wide : Bool) :
    (convert len wide).allInstrs (fun i => kept.all fun r => !clobbers i r) = true :=
  convert_all wide (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- Nor a preserved vector register. -/
theorem convert_keepsV (wide : Bool) : (convert len wide).allInstrs keepsV = true :=
  convert_all wide (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

/-- Nor PSTATE.DIT. -/
theorem convert_noDit (wide : Bool) : (convert len wide).all (fun i => !i.writesDit) = true := by
  cases wide <;>
  simp [Code.all, convert, test, fill, shift, shiftBody, zeroBytes, mov, Impl.Rc2.AArch64.Stream.copy,
    Impl.Rc2.AArch64.Stream.copyBody, List.all_flatMap, Instr.writesDit]

/-- `convert`: the buffer's first `len` bytes are `fixedDigest` of the hash,
and only the buffer and `x9`–`x13`, `x1`, `x2` change. -/
theorem convert_ok (wide : Bool) (hp : CPre len s) : WP isa (convert len wide) s (CPost len wide s) :=
  WP.mono (WP.preservedV (WP.rdwr (WP.gprs (rs := kept) (convert_mem wide hp)
    (convert_kept wide) (by cases wide <;> rfl))) (convert_keepsV wide))
    fun _ ⟨⟨⟨hm, hk⟩, hrd, hwr, hsp⟩, hv⟩ =>
    ⟨hm.buf, hm.frame, ⟨fun r hr => hk r (kept_of_not_clob hr), hrd, hwr⟩, hsp, hv⟩

/-! ## The contracts, by register -/

variable (I : Spec.Ecdsa.Instance)

/-- The regions of `hashed`'s arguments. -/
structure IPre (st : Nat) (s : State) : Prop where
  stk : st = 0 ∨ st ≤ s.sp.toNat
  rd : s.rd = [⟨s.gpr .x0, 2 * I.curve.len + 1⟩, ⟨s.gpr .x1, (s.gpr .x2).toNat⟩, ⟨s.gpr .x3, 2 * I.curve.len⟩]
  wr : s.wr = [⟨s.gpr .x4, Spec.Ecdsa.scratchWords * 8⟩, ⟨s.gpr .x5, 80⟩]
  d04 : (⟨s.gpr .x0, 2 * I.curve.len + 1⟩ : Region).Disjoint ⟨s.gpr .x4, Spec.Ecdsa.scratchWords * 8⟩
  d05 : (⟨s.gpr .x0, 2 * I.curve.len + 1⟩ : Region).Disjoint ⟨s.gpr .x5, 80⟩
  d14 : (⟨s.gpr .x1, (s.gpr .x2).toNat⟩ : Region).Disjoint ⟨s.gpr .x4, Spec.Ecdsa.scratchWords * 8⟩
  d15 : (⟨s.gpr .x1, (s.gpr .x2).toNat⟩ : Region).Disjoint ⟨s.gpr .x5, 80⟩
  d34 : (⟨s.gpr .x3, 2 * I.curve.len⟩ : Region).Disjoint ⟨s.gpr .x4, Spec.Ecdsa.scratchWords * 8⟩
  d35 : (⟨s.gpr .x3, 2 * I.curve.len⟩ : Region).Disjoint ⟨s.gpr .x5, 80⟩
  d45 : (⟨s.gpr .x4, Spec.Ecdsa.scratchWords * 8⟩ : Region).Disjoint ⟨s.gpr .x5, 80⟩
  below : ∀ r ∈ stackBelow s.sp st,
    r.Disjoint ⟨s.gpr .x0, 2 * I.curve.len + 1⟩ ∧ r.Disjoint ⟨s.gpr .x1, (s.gpr .x2).toNat⟩ ∧
      r.Disjoint ⟨s.gpr .x3, 2 * I.curve.len⟩ ∧ r.Disjoint ⟨s.gpr .x4, Spec.Ecdsa.scratchWords * 8⟩ ∧
      r.Disjoint ⟨s.gpr .x5, 80⟩
  f0 : (s.gpr .x0).toNat + (2 * I.curve.len + 1) ≤ 2 ^ 64
  f1 : (s.gpr .x1).toNat + (s.gpr .x2).toNat ≤ 2 ^ 64
  f3 : (s.gpr .x3).toNat + 2 * I.curve.len ≤ 2 ^ 64
  f4 : (s.gpr .x4).toNat + Spec.Ecdsa.scratchWords * 8 ≤ 2 ^ 64
  f5 : (s.gpr .x5).toNat + 80 ≤ 2 ^ 64

/-- `verifyHashContract`'s postcondition. -/
abbrev hPost : I.verifyHashSig.Post abi.ptrBits := fun pk digest digestLen sig _scratch m _m' r =>
  r = if Spec.Ecdsa.verify I.curve (Spec.Ecdsa.bytesAt m pk (2 * I.curve.len + 1))
      (Spec.Ecdsa.hashToInt I.curve (Spec.Ecdsa.bytesAt m digest digestLen.toNat))
      (Spec.Ecdsa.bytesAt m sig (2 * I.curve.len))
    then 1 else 0

/-- `verifyHashContract`'s leak. -/
abbrev hLeak : Curry (I.verifyHashSig.words abi.ptrBits) (Mem → List Nat) :=
  fun pk digest digestLen sig _scratch m =>
    (Spec.Ecdsa.bytesAt m pk (2 * I.curve.len + 1) ++ Spec.Ecdsa.bytesAt m digest digestLen.toNat ++
      Spec.Ecdsa.bytesAt m sig (2 * I.curve.len)).map (·.toNat)

/-- What the verification that takes the `len` bytes needs, by register:
`public` in `x0`, the bytes in `x1`, `sig` in `x2`, `scratch` in `x3`. -/
structure KPre (st : Nat) (s : State) : Prop where
  stk : st = 0 ∨ st ≤ s.sp.toNat
  rd : s.rd = [⟨s.gpr .x0, 2 * I.curve.len + 1⟩, ⟨s.gpr .x1, I.curve.len⟩, ⟨s.gpr .x2, 2 * I.curve.len⟩]
  wr : s.wr = [⟨s.gpr .x3, Spec.Ecdsa.scratchWords * 8⟩]
  d03 : (⟨s.gpr .x0, 2 * I.curve.len + 1⟩ : Region).Disjoint ⟨s.gpr .x3, Spec.Ecdsa.scratchWords * 8⟩
  d13 : (⟨s.gpr .x1, I.curve.len⟩ : Region).Disjoint ⟨s.gpr .x3, Spec.Ecdsa.scratchWords * 8⟩
  d23 : (⟨s.gpr .x2, 2 * I.curve.len⟩ : Region).Disjoint ⟨s.gpr .x3, Spec.Ecdsa.scratchWords * 8⟩
  below : ∀ r ∈ stackBelow s.sp st,
    r.Disjoint ⟨s.gpr .x0, 2 * I.curve.len + 1⟩ ∧ r.Disjoint ⟨s.gpr .x1, I.curve.len⟩ ∧
      r.Disjoint ⟨s.gpr .x2, 2 * I.curve.len⟩ ∧ r.Disjoint ⟨s.gpr .x3, Spec.Ecdsa.scratchWords * 8⟩
  f0 : (s.gpr .x0).toNat + (2 * I.curve.len + 1) ≤ 2 ^ 64
  f1 : (s.gpr .x1).toNat + I.curve.len ≤ 2 ^ 64
  f2 : (s.gpr .x2).toNat + 2 * I.curve.len ≤ 2 ^ 64
  f3 : (s.gpr .x3).toNat + Spec.Ecdsa.scratchWords * 8 ≤ 2 ^ 64

/-- The key's bytes, at `x0`. -/
abbrev pkB (s : State) : List Byte := Spec.Ecdsa.bytesAt s.mem (s.gpr .x0) (2 * I.curve.len + 1)

/-- The verification, of the bytes at `pk`, `e` and `sg`, as the function returns it. -/
abbrev vres (m : Mem) (pk : Addr) (e : Nat) (sg : Addr) : BitVec 32 :=
  if Spec.Ecdsa.verify I.curve (Spec.Ecdsa.bytesAt m pk (2 * I.curve.len + 1)) e
    (Spec.Ecdsa.bytesAt m sg (2 * I.curve.len)) then 1 else 0

/-- `hashed`'s contract, by register, with the tables `K`. -/
def hashR (K : List (String × List (BitVec 64))) (st : Nat) : Contract isa where
  pre s := IPre I st (stripConsts K s) ∧ ConstsOk K st s
  post s s' := (s'.gpr .x0).setWidth 32 =
    vres I s.mem (s.gpr .x0) (Spec.Ecdsa.hashToInt I.curve (hashOf s)) (s.gpr .x3)
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.dit = s₂.dit ∧ s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧
    s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧
    s₁.gpr .x5 = s₂.gpr .x5 ∧
    (pkB I s₁ ++ hashOf s₁ ++ Spec.Ecdsa.bytesAt s₁.mem (s₁.gpr .x3) (2 * I.curve.len)).map (·.toNat) =
      (pkB I s₂ ++ hashOf s₂ ++ Spec.Ecdsa.bytesAt s₂.mem (s₂.gpr .x3) (2 * I.curve.len)).map (·.toNat) ∧
    ∀ c ∈ K, s₁.syms c.1 = s₂.syms c.1

/-- The contract of the verification that takes the `len` bytes, by register. -/
def coreR (K : List (String × List (BitVec 64))) (st : Nat) : Contract isa where
  pre s := KPre I st (stripConsts K s) ∧ ConstsOk K st s
  post s s' := (s'.gpr .x0).setWidth 32 =
    vres I s.mem (s.gpr .x0)
      (Spec.Ecdsa.hashToInt I.curve (Spec.Ecdsa.bytesAt s.mem (s.gpr .x1) I.curve.len)) (s.gpr .x2)
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.dit = s₂.dit ∧ s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧
    s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧
    (pkB I s₁ ++ Spec.Ecdsa.bytesAt s₁.mem (s₁.gpr .x1) I.curve.len ++
        Spec.Ecdsa.bytesAt s₁.mem (s₁.gpr .x2) (2 * I.curve.len)).map (·.toNat) =
      (pkB I s₂ ++ Spec.Ecdsa.bytesAt s₂.mem (s₂.gpr .x1) I.curve.len ++
        Spec.Ecdsa.bytesAt s₂.mem (s₂.gpr .x2) (2 * I.curve.len)).map (·.toNat) ∧
    ∀ c ∈ K, s₁.syms c.1 = s₂.syms c.1

/-! ## Running the verification on the bytes -/

/-- Verified code run from `s` with narrower permissions: its run from `s`. -/
theorem WP.narrowRun {c : Prog isa} {P : State → Prop} {Q : State → State → Prop}
    (hv : ∀ s, P s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ Q s s') {s : State}
    {rd wr : List Region} (hpre : P (s.withRegions rd wr)) (hc : Covers (rd ++ wr) (s.rd ++ s.wr))
    (hw : Covers wr s.wr) :
    WP isa c s fun s' => abiPreserved s s' ∧ Q (s.withRegions rd wr) (s'.withRegions rd wr) := by
  obtain ⟨t, s₁, he, ha, hq⟩ := hv _ hpre
  obtain ⟨hr, hwr, -⟩ := Exec.rdwr he
  simp only [State.withRegions_rd, State.withRegions_wr] at hr hwr
  obtain he' := Exec.widen he (rd := s.rd) (wr := s.wr) (by simpa using hc) (by simpa using hw)
  simp only [State.withRegions_withRegions, State.withRegions_self] at he'
  obtain e : (s₁.withRegions s.rd s.wr).withRegions rd wr = s₁ := by
    rw [State.withRegions_withRegions, ← hr, ← hwr]; rfl
  exact ⟨t, _, he', ⟨ha.1, ha.2.1, ha.2.2⟩, by rw [e]; exact hq⟩

theorem length_constRegs (K : List (String × List (BitVec 64))) (s : State) :
    (constRegs K s).length = K.length := by simp [constRegs, Abi.constRegions]

theorem covers_self {r : Region} {rs : List Region} (h : r ∈ rs) :
    ∃ r' ∈ rs, ∃ off, r.base = r'.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r'.len :=
  ⟨r, h, 0, by simp, by omega_using []⟩

/-- The state after `convert` (`u`) and the moves of the arguments (`v`). -/
structure VFacts (s u v : State) : Prop where
  x0 : v.gpr .x0 = s.gpr .x0
  x1 : v.gpr .x1 = s.gpr .x5
  x2 : v.gpr .x2 = s.gpr .x3
  x3 : v.gpr .x3 = s.gpr .x4
  mem : v.mem = u.mem
  rd : v.rd = s.rd
  wr : v.wr = s.wr
  sp : v.sp = s.sp
  pres : ∀ r ∈ preserved, v.gpr r = s.gpr r
  vpres : ∀ r ∈ preservedV, (v.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64
  syms : v.syms = s.syms

/-- The verification's readable regions: the key, the `len` bytes, the
signature, and the tables. -/
abbrev rdV (K : List (String × List (BitVec 64))) (s : State) : List Region :=
  [⟨s.gpr .x0, 2 * I.curve.len + 1⟩, ⟨s.gpr .x5, I.curve.len⟩, ⟨s.gpr .x3, 2 * I.curve.len⟩] ++ constRegs K s

/-- Its writable region: `scratch`. -/
abbrev wrV (s : State) : List Region := [⟨s.gpr .x4, Spec.Ecdsa.scratchWords * 8⟩]

section
variable {I} {wide : Bool} {K : List (String × List (BitVec 64))} {st : Nat}

theorem hs_rd {s : State} (hs : (hashR I K st).pre s) :
    s.rd = [⟨s.gpr .x0, 2 * I.curve.len + 1⟩, ⟨s.gpr .x1, (s.gpr .x2).toNat⟩,
      ⟨s.gpr .x3, 2 * I.curve.len⟩] ++ constRegs K s := by
  have e := hs.1.rd
  simp only [stripConsts, State.withRegions_rd, State.withRegions_gpr] at e
  rw [← List.take_append_drop (s.rd.length - K.length) s.rd, e, hs.2.1]

theorem cpre_of (hL : 8 * I.curve.len = Spec.Ecdsa.nBits I.curve + if wide then 7 else 0)
    (h66 : I.curve.len ≤ 66) {s : State} (hs : (hashR I K st).pre s) : CPre I.curve.len s := by
  have hp := hs.1
  obtain hn := nBits_pos I.curve
  have hwr : s.wr = [⟨s.gpr .x4, Spec.Ecdsa.scratchWords * 8⟩, ⟨s.gpr .x5, 80⟩] := hp.wr
  have f5 : (s.gpr .x5).toNat + 80 ≤ 2 ^ 64 := hp.f5
  have f1 : (s.gpr .x1).toNat + (s.gpr .x2).toNat ≤ 2 ^ 64 := hp.f1
  refine ⟨by split at hL <;> omega_arith, h66,
    fun i hi => ⟨⟨s.gpr .x1, (s.gpr .x2).toNat⟩, ?_, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩,
    fun i hi => ⟨⟨s.gpr .x5, 80⟩, ?_, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩,
    fun i hi => ⟨⟨s.gpr .x5, 80⟩, ?_, Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩, hp.d15.symm, f5, f1⟩
  · rw [hs_rd hs]; simp
  · rw [hwr]; simp
  · rw [hwr]; simp

/-- The arguments' moves write no preserved vector register. -/
theorem args_keepsV : (Code.block args : Prog isa).allInstrs keepsV = true := by
  simp [Code.allInstrs_eq, instrs, args, mov, keepsV, vdstOf]

theorem args_ok {s u : State} (hu : CPost I.curve.len wide s u) (hsy : u.syms = s.syms) :
    WP isa (.block args) u (VFacts s u) := by
  refine WP.mono_syms (WP.preservedV (Q := fun v => v.gpr .x0 = s.gpr .x0 ∧ v.gpr .x1 = s.gpr .x5 ∧
      v.gpr .x2 = s.gpr .x3 ∧ v.gpr .x3 = s.gpr .x4 ∧ v.mem = u.mem ∧ v.rd = s.rd ∧ v.wr = s.wr ∧
      v.sp = s.sp ∧ (∀ r ∈ preserved, v.gpr r = s.gpr r))
    (wp_mov fun v₁ g₁ => wp_mov fun v₂ g₂ => wp_mov fun v g₃ => WP.block_nil ?_) args_keepsV) fun v ⟨hv, hvv⟩ hsv =>
      ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2, fun r hr => (hvv r hr).trans (hu.vpres r hr), hsv.trans hsy⟩
  have k := hu.keep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
  · rw [g₃.other _ (by decide), g₂.other _ (by decide), g₁.other _ (by decide), k.gpr _ (by decide)]
  · rw [g₃.other _ (by decide), g₂.other _ (by decide), g₁.gpr, k.gpr _ (by decide)]
  · rw [g₃.other _ (by decide), g₂.gpr, g₁.other _ (by decide), k.gpr _ (by decide)]
  · rw [g₃.gpr, g₂.other _ (by decide), g₁.other _ (by decide), k.gpr _ (by decide)]
  · rw [g₃.mem, g₂.mem, g₁.mem]
  · rw [g₃.rd, g₂.rd, g₁.rd, k.rd]
  · rw [g₃.wr, g₂.wr, g₁.wr, k.wr]
  · rw [g₃.sp, g₂.sp, g₁.sp, hu.sp]
  · have h1 : r ∉ clob := by
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain h2 : r ≠ .x1 ∧ r ≠ .x2 ∧ r ≠ .x3 := by
      simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [g₃.other _ h2.2.2, g₂.other _ h2.2.1, g₁.other _ h2.1, k.gpr _ h1]

theorem vpre (h66 : I.curve.len ≤ 66) {s u v : State} (hs : (hashR I K st).pre s)
    (hu : CPost I.curve.len wide s u) (hv : VFacts s u v) :
    (coreR I K st).pre (v.withRegions (rdV I K s) (wrV s)) ∧
      Covers (rdV I K s ++ wrV s) (v.rd ++ v.wr) ∧ Covers (wrV s) v.wr := by
  obtain ⟨hp, hk⟩ := hs
  obtain hrdS := hs_rd ⟨hp, hk⟩
  have hwr : s.wr = [⟨s.gpr .x4, Spec.Ecdsa.scratchWords * 8⟩, ⟨s.gpr .x5, 80⟩] := hp.wr
  obtain ⟨va0, va1, va2, va3, vmem, vrd, vwr, vsp, -, -, hsy'⟩ := hv
  obtain hL80 : I.curve.len ≤ 80 := by omega_using [h66]
  have f0 := hp.f0
  have f3 := hp.f3
  have f4 := hp.f4
  have f5 : (s.gpr .x5).toNat + 80 ≤ 2 ^ 64 := hp.f5
  obtain hcR : constRegs K v = constRegs K s := by simp only [constRegs, hsy']
  let rd' : List Region := rdV I K s
  let wr' : List Region := wrV s
  obtain hsc : (⟨s.gpr .x4, Spec.Ecdsa.scratchWords * 8⟩ : Region) ∈ s.wr := by rw [hwr]; simp
  obtain hbf : (⟨s.gpr .x5, 80⟩ : Region) ∈ s.wr := by rw [hwr]; simp
  obtain hstrip : stripConsts K (v.withRegions rd' wr') =
      (v.withRegions [⟨s.gpr .x0, 2 * I.curve.len + 1⟩, ⟨s.gpr .x5, I.curve.len⟩,
        ⟨s.gpr .x3, 2 * I.curve.len⟩] wr') := by
    simp only [stripConsts, State.withRegions_rd, State.withRegions_withRegions, State.withRegions_wr, rd']
    congr 1
    rw [List.length_append, length_constRegs, List.take_left' (by simp)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hstrip]
    have hb := hp.below
    simp only [stripConsts_sp, stripConsts_gpr] at hb
    refine ⟨by rw [State.withRegions_sp, vsp]; exact hp.stk,
      by simp only [State.withRegions_rd, State.withRegions_gpr, va0, va1, va2],
      by simp only [State.withRegions_wr, State.withRegions_gpr, va3, wr'], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [State.withRegions_gpr, va0, va3]; exact hp.d04
    · simp only [State.withRegions_gpr, va1, va3]
      exact (hp.d45.sub_right (sub_prefix _ hL80)).symm
    · simp only [State.withRegions_gpr, va2, va3]; exact hp.d34
    · intro r hr
      simp only [State.withRegions_sp, vsp] at hr
      obtain ⟨b0, -, b3, b4, b5⟩ := hb r hr
      simp only [State.withRegions_gpr, va0, va1, va2, va3]
      exact ⟨b0, b5.sub_right (sub_prefix _ hL80), b3, b4⟩
    · simp only [State.withRegions_gpr, va0]; exact f0
    · simp only [State.withRegions_gpr, va1]; omega_using [h66, f5]
    · simp only [State.withRegions_gpr, va2]; exact f3
    · simp only [State.withRegions_gpr, va3]; exact f4
  · have htab : ∀ t ∈ constRegs K s, t.base.toNat + t.len ≤ 2 ^ abi.ptrBits ∧ (∀ r ∈ s.wr, t.Disjoint r) ∧
        ∀ r ∈ abi.reserved st s, t.Disjoint r := hk.2.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (rd'.drop (rd'.length - K.length)) = constRegs K v
      rw [hcR]
      simp only [rd', List.length_append, length_constRegs, List.length_cons, List.length_nil]
      rw [show 0 + 1 + 1 + 1 + K.length - K.length = 3 by omega_using [], List.drop_left' (by simp)]
    · intro c hc i hi
      show v.mem.readW (v.syms c.1 + BitVec.ofNat 64 (8 * i)) 64 = c.2.getD i 0
      obtain ht : (⟨s.syms c.1, 8 * c.2.length⟩ : Region) ∈ constRegs K s :=
        List.mem_map_of_mem (f := fun c => (⟨s.syms c.1, 8 * c.2.length⟩ : Region)) hc
      obtain hfit : (s.syms c.1).toNat + 8 * c.2.length ≤ 2 ^ 64 := (htab _ ht).1
      rw [hsy', vmem, Frame.readW hu.frame (r := ⟨s.syms c.1, 8 * c.2.length⟩)
        (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi, hfit]))
        (fun r' hr' => by
          simp only [List.mem_singleton] at hr'; subst hr'
          exact (htab _ ht).2.1 _ hbf) (by decide)]
      exact hk.2.1 c hc i hi
    · intro t ht
      rw [show constRegs K (v.withRegions rd' wr') = constRegs K s from hcR] at ht
      obtain ⟨a, b, c⟩ := htab t ht
      refine ⟨a, fun r hr => b r ?_, fun r hr => c r ?_⟩
      · simp only [State.withRegions_wr, List.mem_singleton] at hr; subst hr; exact hsc
      · simpa [abi, State.withRegions_sp, vsp] using hr
    · intro t ht
      rw [show constRegs K (v.withRegions rd' wr') = constRegs K s from hcR] at ht
      exact hk.2.2.2 t ht
  · refine Covers.of_sub fun r hr => ?_
    rw [vrd, vwr]
    simp only [rdV, wrV, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | rfl | rfl | hr | hr
    · exact covers_self (by rw [hrdS]; simp)
    · exact ⟨_, List.mem_append_right _ hbf, 0, by simp, by simp; omega_using [h66]⟩
    · exact covers_self (by rw [hrdS]; simp)
    · exact covers_self (by rw [hrdS]; simp [hr])
    · simp only [List.not_mem_nil, or_false] at hr; subst hr
      exact covers_self (List.mem_append_right _ hsc)
  · refine Covers.of_sub fun r hr => ?_
    simp only [wrV, List.mem_singleton] at hr; subst hr
    rw [vwr]; exact covers_self hsc

theorem vpost {s u v : State}
    (hs : (hashR I K st).pre s) (hu : CPost I.curve.len wide s u) (hv : VFacts s u v) :
    Spec.Ecdsa.bytesAt v.mem (s.gpr .x5) I.curve.len = fixedDigest I.curve.len wide (hashOf s) ∧
      Spec.Ecdsa.bytesAt v.mem (s.gpr .x0) (2 * I.curve.len + 1) =
        Spec.Ecdsa.bytesAt s.mem (s.gpr .x0) (2 * I.curve.len + 1) ∧
      Spec.Ecdsa.bytesAt v.mem (s.gpr .x3) (2 * I.curve.len) =
        Spec.Ecdsa.bytesAt s.mem (s.gpr .x3) (2 * I.curve.len) := by
  have hp := hs.1
  have f0 := hp.f0
  have f3 := hp.f3
  refine ⟨bytesAt_ext (length_fixedDigest _ _ _) fun i hi => by rw [hv.mem]; exact hu.buf i hi, ?_, ?_⟩
  · rw [hv.mem]; exact bytesAt_frame hu.frame hp.d05 (by omega_using [f0])
  · rw [hv.mem]; exact bytesAt_frame hu.frame hp.d35 (by omega_using [f0])

end

theorem hashed_correct {wide : Bool} {K : List (String × List (BitVec 64))} {st : Nat} {core : Prog isa}
    (hL : 8 * I.curve.len = Spec.Ecdsa.nBits I.curve + if wide then 7 else 0) (h66 : I.curve.len ≤ 66)
    (hcv : ∀ s, (coreR I K st).pre s →
      ∃ t s', Exec isa core s t s' ∧ abiPreserved s s' ∧ (coreR I K st).post s s')
    (s : State) (hs : (hashR I K st).pre s) :
    ∃ t s', Exec isa (hashed I.curve.len wide core) s t s' ∧ abiPreserved s s' ∧ (hashR I K st).post s s' := by
  obtain hW : WP isa (hashed I.curve.len wide core) s fun s' => abiPreserved s s' ∧ (hashR I K st).post s s' := by
    unfold hashed
    refine WP.seq (WP.mono_syms (convert_ok wide (cpre_of hL h66 hs)) fun u hu hsy => ?_)
    refine WP.seq (WP.mono (args_ok hu hsy) fun v hv => ?_)
    obtain ⟨hpre, hc, hw⟩ := vpre h66 hs hu hv
    refine WP.mono (WP.narrowRun hcv hpre hc hw) fun s' ⟨habi, hpost⟩ =>
      ⟨⟨fun r hr => (habi.1 r hr).trans (hv.pres r hr), habi.2.1.trans hv.sp,
        fun r hr => (habi.2.2 r hr).trans (hv.vpres r hr)⟩, ?_⟩
    obtain ⟨e1, e2, e3⟩ := vpost hs hu hv
    obtain hq : (s'.gpr .x0).setWidth 32 = vres I v.mem (s.gpr .x0)
        (Spec.Ecdsa.hashToInt I.curve (Spec.Ecdsa.bytesAt v.mem (s.gpr .x5) I.curve.len)) (s.gpr .x3) := by
      have := hpost
      simp only [coreR, State.withRegions_gpr, State.withRegions_mem, hv.x0, hv.x1, hv.x2] at this
      exact this
    show (s'.gpr .x0).setWidth 32 = vres I s.mem (s.gpr .x0) (Spec.Ecdsa.hashToInt I.curve (hashOf s)) (s.gpr .x3)
    rw [hq, e1, hashToInt_fixedDigest hL]
    simp only [vres, e2, e3]
  obtain ⟨t, s', he, ha, hq⟩ := hW
  exact ⟨t, s', he, ha, hq⟩

/-! ## Constant time -/

/-- Inlined verified code: two runs, from states that narrow to ones its
contract relates, leak the same. -/
theorem RelCT.inlineV {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hct : ConstantTime isa k.pre k.pub c) {P : State → State → Prop}
    (hP : ∀ s₁ s₂, P s₁ s₂ → ∃ rd₁ wr₁ rd₂ wr₂ : List Region,
      k.pre (s₁.withRegions rd₁ wr₁) ∧ k.pre (s₂.withRegions rd₂ wr₂) ∧
      k.pub (s₁.withRegions rd₁ wr₁) (s₂.withRegions rd₂ wr₂) ∧
      Covers (rd₁ ++ wr₁) (s₁.rd ++ s₁.wr) ∧ Covers wr₁ s₁.wr ∧
      Covers (rd₂ ++ wr₂) (s₂.rd ++ s₂.wr) ∧ Covers wr₂ s₂.wr) :
    RelCT isa P c fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨rd₁, wr₁, rd₂, wr₂, p₁, p₂, hpub, c₁, w₁, c₂, w₂⟩ := hP _ _ hp
  obtain ⟨_, n₁⟩ := trace_narrow hv p₁ c₁ w₁ e₁
  obtain ⟨_, n₂⟩ := trace_narrow hv p₂ c₂ w₂ e₂
  exact ⟨hct _ _ _ _ _ _ p₁ p₂ hpub n₁ n₂, trivial⟩

/-- The arguments' moves leak nothing. -/
theorem args_taint : (taint.check (Taint.ofRegs [.x0, .x3, .x4, .x5]) (.block args)
    (.block [] 256)).isSome = true := by
  decide

section
variable {I} {wide : Bool} {K : List (String × List (BitVec 64))} {st : Nat}

/-- Two runs as `hashR` relates them. -/
abbrev HP (s₁ s₂ : State) : Prop := (hashR I K st).pre s₁ ∧ (hashR I K st).pre s₂ ∧ (hashR I K st).pub s₁ s₂

theorem hashed_ct {core : Prog isa}
    (hL : 8 * I.curve.len = Spec.Ecdsa.nBits I.curve + if wide then 7 else 0) (h66 : I.curve.len ≤ 66)
    (hcv : ∀ s, (coreR I K st).pre s →
      ∃ t s', Exec isa core s t s' ∧ abiPreserved s s' ∧ (coreR I K st).post s s')
    (hct : ConstantTime isa (coreR I K st).pre (coreR I K st).pub core) {hc : Taint.Hint taint.T}
    (htc : (taint.check (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5]) (convert I.curve.len wide) hc).isSome = true) :
    ConstantTime isa (hashR I K st).pre (hashR I K st).pub (hashed I.curve.len wide core) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  unfold hashed
  refine RelCT.seq (R := fun (u₁ u₂ : State) => (∃ σ₁ σ₂ x₁ x₂ : State, u₁ = x₁ ∧ u₂ = x₂ ∧ HP (I := I) (K := K) (st := st) σ₁ σ₂ ∧
      (CPost I.curve.len wide σ₁ x₁ ∧ x₁.syms = σ₁.syms) ∧ (CPost I.curve.len wide σ₂ x₂ ∧ x₂.syms = σ₂.syms)) ∧
      u₁.dit = u₂.dit)
    ?_ (RelCT.seq (R := fun (v₁ v₂ : State) => (∃ σ₁ σ₂ x₁ x₂ : State, HP (I := I) (K := K) (st := st) σ₁ σ₂ ∧
      CPost I.curve.len wide σ₁ x₁ ∧ VFacts σ₁ x₁ v₁ ∧ CPost I.curve.len wide σ₂ x₂ ∧ VFacts σ₂ x₂ v₂) ∧
      v₁.dit = v₂.dit) ?_ ?_)
  · refine RelCT.and_dit (DitDet.of_noWrite (convert_noDit wide)) (fun _ _ h => h.2.2.2.1) ?_
    refine ((RelCT.taint (A := taint) (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5]) (fun s₁ s₂ h => ?_) htc).wpDep
      (F := fun (s t : State) => CPost I.curve.len wide s t ∧ t.syms = s.syms) fun s₁ s₂ h =>
        ⟨WP.mono_syms (convert_ok wide (cpre_of hL h66 h.1)) fun _ a sy => ⟨a, sy⟩,
          WP.mono_syms (convert_ok wide (cpre_of hL h66 h.2.1)) fun _ a sy => ⟨a, sy⟩⟩).mono (fun _ _ h => h)
      fun t₁ t₂ ⟨_, σ₁, σ₂, hp, a₁, a₂⟩ => ⟨σ₁, σ₂, t₁, t₂, rfl, rfl, hp, a₁, a₂⟩
    obtain ⟨-, -, psp, -, p0, p1, p2, p3, p4, p5, -⟩ := h
    refine ⟨psp, fun r hr => ?_⟩
    simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption
  · refine RelCT.and_dit (DitDet.of_noWrite (by decide)) (fun _ _ h => h.2) ?_
    refine RelCT.mono (P := fun u₁ u₂ => ∃ σ₁ σ₂ x₁ x₂ : State, u₁ = x₁ ∧ u₂ = x₂ ∧
        HP (I := I) (K := K) (st := st) σ₁ σ₂ ∧ (CPost I.curve.len wide σ₁ x₁ ∧ x₁.syms = σ₁.syms) ∧
        (CPost I.curve.len wide σ₂ x₂ ∧ x₂.syms = σ₂.syms)) ?_ (fun _ _ h => h.1) fun _ _ h => h
    refine RelCT.exists_ fun σ₁ => RelCT.exists_ fun σ₂ => RelCT.exists_ fun x₁ => RelCT.exists_ fun x₂ => ?_
    refine ((RelCT.taint (A := taint) (Taint.ofRegs [.x0, .x3, .x4, .x5]) (fun s₁ s₂ h => ?_) args_taint).wp
      (F₁ := fun v => (HP (I := I) (K := K) (st := st) σ₁ σ₂ ∧ CPost I.curve.len wide σ₁ x₁ ∧
        CPost I.curve.len wide σ₂ x₂) ∧ VFacts σ₁ x₁ v) (F₂ := VFacts σ₂ x₂)
      fun u₁ u₂ ⟨e₁, e₂, hp, ⟨c₁, y₁⟩, ⟨c₂, y₂⟩⟩ => by
        subst e₁ e₂; exact ⟨WP.mono (args_ok c₁ y₁) fun _ h => ⟨⟨hp, c₁, c₂⟩, h⟩, args_ok c₂ y₂⟩).mono
      (fun _ _ h => h) fun v₁ v₂ ⟨_, ⟨⟨hp, c₁, c₂⟩, f₁⟩, f₂⟩ => ⟨σ₁, σ₂, x₁, x₂, hp, c₁, f₁, c₂, f₂⟩
    obtain ⟨e₁, e₂, ⟨-, -, psp, -, p0, -, -, p3, p4, p5, -⟩, ⟨c₁, -⟩, ⟨c₂, -⟩⟩ := h
    subst e₁ e₂
    have k₁ := c₁.keep
    have k₂ := c₂.keep
    refine ⟨by rw [c₁.sp, c₂.sp, psp], fun r hr => ?_⟩
    simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [k₁.gpr _ (by decide), k₂.gpr _ (by decide), p0]
    · rw [k₁.gpr _ (by decide), k₂.gpr _ (by decide), p3]
    · rw [k₁.gpr _ (by decide), k₂.gpr _ (by decide), p4]
    · rw [k₁.gpr _ (by decide), k₂.gpr _ (by decide), p5]
  · refine RelCT.inlineV hcv hct fun v₁ v₂ ⟨⟨σ₁, σ₂, x₁, x₂, hp, c₁, f₁, c₂, f₂⟩, hd⟩ => ?_
    obtain ⟨q₁, cv₁, cw₁⟩ := vpre h66 hp.1 c₁ f₁
    obtain ⟨q₂, cv₂, cw₂⟩ := vpre h66 hp.2.1 c₂ f₂
    refine ⟨_, _, _, _, q₁, q₂, ?_, cv₁, cw₁, cv₂, cw₂⟩
    obtain ⟨psp, -, p0, p1, p2, p3, p4, p5, pl, psy⟩ := hp.2.2
    obtain ⟨b₁, k₁, g₁⟩ := vpost hp.1 c₁ f₁
    obtain ⟨b₂, k₂, g₂⟩ := vpost hp.2.1 c₂ f₂
    obtain ⟨ek, eh, eg⟩ := bytes_of_leak (by simp only [pkB, length_bytesAt])
      (by simp only [hashOf, length_bytesAt, p2]) pl
    refine ⟨by simp only [State.withRegions_sp, f₁.sp, f₂.sp, psp], by simp only [State.withRegions_dit, hd],
      by simp only [State.withRegions_gpr, f₁.x0, f₂.x0, p0],
      by simp only [State.withRegions_gpr, f₁.x1, f₂.x1, p5], by simp only [State.withRegions_gpr, f₁.x2, f₂.x2, p3],
      by simp only [State.withRegions_gpr, f₁.x3, f₂.x3, p4], ?_, fun c hc => ?_⟩
    · simp only [pkB, State.withRegions_mem, State.withRegions_gpr, f₁.x0, f₁.x1, f₁.x2, f₂.x0, f₂.x1, f₂.x2]
      rw [b₁, k₁, g₁, b₂, k₂, g₂]
      simp only [pkB] at ek
      rw [ek, eh, eg]
    · show v₁.syms c.1 = v₂.syms c.1
      rw [f₁.syms, f₂.syms]; exact psy c hc
end

/-! ## The contracts of `Spec/`, by register -/

section
variable {I}

theorem scratch_bytes : Spec.Ecdsa.scratchWords * 8 = 8192 := rfl

theorem stripConsts_nil (s : State) : stripConsts [] s = s := by
  simp [stripConsts, State.withRegions]

theorem constsOk_nil (st : Nat) (s : State) : ConstsOk [] st s := by
  simp [ConstsOk, constRegs, Abi.constRegions, Abi.constsHeld]

/-- The verification's precondition under `abi`, from `KPre`. -/
theorem core_pre {s : State} (h : KPre I 0 s) : (Proof.Ecdsa.verifyContract I abi 0).pre s := by
  sig_pre [Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig, Spec.Ecdsa.scratchWords,
    AArch64.abi, AArch64.argRegs]
  have hwr := h.wr
  rw [scratch_bytes] at hwr
  exact ⟨h.rd, hwr, h.d03, h.d13, h.d23, h.f0, h.f1, h.f2, h.f3⟩

theorem core_post {s s' : State} (h : (Proof.Ecdsa.verifyContract I abi 0).post s s') :
    (s'.gpr .x0).setWidth 32 = vres I s.mem (s.gpr .x0)
      (Spec.Ecdsa.hashToInt I.curve (Spec.Ecdsa.bytesAt s.mem (s.gpr .x1) I.curve.len)) (s.gpr .x2) := by
  sig_post [Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig, Spec.Ecdsa.scratchWords,
    AArch64.abi, AArch64.argRegs] at h
  exact h

theorem core_pub {s₁ s₂ : State} (h : s₁.sp = s₂.sp ∧ s₁.dit = s₂.dit ∧ s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧
    s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧
    (pkB I s₁ ++ Spec.Ecdsa.bytesAt s₁.mem (s₁.gpr .x1) I.curve.len ++
        Spec.Ecdsa.bytesAt s₁.mem (s₁.gpr .x2) (2 * I.curve.len)).map (·.toNat) =
      (pkB I s₂ ++ Spec.Ecdsa.bytesAt s₂.mem (s₂.gpr .x1) I.curve.len ++
        Spec.Ecdsa.bytesAt s₂.mem (s₂.gpr .x2) (2 * I.curve.len)).map (·.toNat)) :
    (Proof.Ecdsa.verifyContract I abi 0).pub s₁ s₂ := by
  sig_pub [Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig, Spec.Ecdsa.scratchWords,
    AArch64.abi, AArch64.argRegs]
  obtain ⟨psp, pd, p0, p1, p2, p3, pl⟩ := h
  exact ⟨psp, pd, pl, p0, p1, p2, p3⟩

/-- The verification, run as `coreR` describes it, from its proof under `abi`. -/
theorem coreR_nil {core : Prog isa} (h : Verified target core (Proof.Ecdsa.verifyContract I abi 0)) :
    (∀ s, (coreR I [] 0).pre s → ∃ t s', Exec isa core s t s' ∧ abiPreserved s s' ∧ (coreR I [] 0).post s s') ∧
      ConstantTime isa (coreR I [] 0).pre (coreR I [] 0).pub core := by
  obtain ⟨hc, hct, -⟩ := h
  obtain hp : ∀ s, (coreR I [] 0).pre s → (Proof.Ecdsa.verifyContract I abi 0).pre s := fun s hs => by
    have := hs.1; rw [stripConsts_nil] at this; exact core_pre this
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => ?_⟩
  · obtain ⟨t, s', he, ha, hq⟩ := hc s (hp s hs)
    exact ⟨t, s', he, ha, core_post hq⟩
  · obtain ⟨psp, pd, p0, p1, p2, p3, pl, -⟩ := hpub
    exact hct _ _ _ _ _ _ (hp _ h₁) (hp _ h₂) (core_pub ⟨psp, pd, p0, p1, p2, p3, pl⟩) e₁ e₂

/-- The same, from its proof under `abi.withConsts` of its tables. -/
theorem coreR_cons {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    {core : Prog isa} (h : Verified target core (Proof.Ecdsa.verifyContract I (abi.withConsts (c₀ :: cs)) 0)) :
    (∀ s, (coreR I (c₀ :: cs) 0).pre s →
      ∃ t s', Exec isa core s t s' ∧ abiPreserved s s' ∧ (coreR I (c₀ :: cs) 0).post s s') ∧
      ConstantTime isa (coreR I (c₀ :: cs) 0).pre (coreR I (c₀ :: cs) 0).pub core := by
  obtain ⟨hc, hct, -⟩ := h
  obtain hp : ∀ s, (coreR I (c₀ :: cs) 0).pre s → (Proof.Ecdsa.verifyContract I (abi.withConsts (c₀ :: cs)) 0).pre s :=
    fun s hs => pre_consts.mpr ⟨core_pre hs.1, hs.2⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => ?_⟩
  · obtain ⟨t, s', he, ha, hq⟩ := hc s (hp s hs)
    exact ⟨t, s', he, ha, core_post (post_consts.mp hq)⟩
  · obtain ⟨psp, pd, p0, p1, p2, p3, pl, psy⟩ := hpub
    exact hct _ _ _ _ _ _ (hp _ h₁) (hp _ h₂)
      (pub_consts.mpr ⟨core_pub ⟨psp, pd, p0, p1, p2, p3, pl⟩, psy⟩)
      e₁ e₂

end

/-! ## `hashed`, under the contracts of `Spec/` -/

section
variable {I}

/-- `hashed`'s contract under `abi`, with the buffer as a last argument. -/
abbrev innerA : Contract isa :=
  Sig.scratchContract abi I.verifyHashSig "buf" .u8 80 (Curry.const (fun _ => True) _) (hPost I) true 0
    (some (hLeak I))

/-- The same under `abi.withConsts`. -/
abbrev innerK (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64))) : Contract isa :=
  Sig.scratchContract (abi.withConsts (c₀ :: cs)) I.verifyHashSig "buf" .u8 80 (Curry.const (fun _ => True) _)
    (hPost I) true 0 (some (hLeak I))

theorem inner_ipre {s : State} (h : (innerA (I := I)).pre s) : IPre I 0 s := by
  sig_pre [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, hPost,
    Spec.Ecdsa.Instance.verifyHashSig, Spec.Ecdsa.scratchWords, AArch64.abi, AArch64.argRegs] at h
  obtain ⟨hrd, hwr, d04, d05, d14, d15, d34, d35, d45, f0, f1, f3, f4, f5⟩ := h
  exact ⟨.inl rfl, hrd, hwr, d04, d05, d14, d15, d34, d35, d45, by simp [stackBelow], f0, f1, f3, f4, f5⟩

theorem inner_post {s s' : State} (h : (hashR I [] 0).post s s') : (innerA (I := I)).post s s' := by
  sig_post [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, hPost,
    Spec.Ecdsa.Instance.verifyHashSig, Spec.Ecdsa.scratchWords, AArch64.abi, AArch64.argRegs]
  exact h

theorem inner_pub {K : List (String × List (BitVec 64))} {s₁ s₂ : State} (h : (innerA (I := I)).pub s₁ s₂)
    (hsy : ∀ c ∈ K, s₁.syms c.1 = s₂.syms c.1) : (hashR I K 0).pub s₁ s₂ := by
  sig_pub_keep [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, hPost, hLeak, Option.map,
    Spec.Ecdsa.Instance.verifyHashSig, Spec.Ecdsa.scratchWords, AArch64.abi, AArch64.argRegs] at h
  obtain ⟨psp, pd, pl, p0, p1, p2, p3, p4, p5⟩ := h
  exact ⟨psp, pd, p0, p1, p2, p3, p4, p5, pl, hsy⟩

/-- `hashed` under `abi`. -/
theorem hashed_verified_nil {wide : Bool} {core : Prog isa}
    (hL : 8 * I.curve.len = Spec.Ecdsa.nBits I.curve + if wide then 7 else 0) (h66 : I.curve.len ≤ 66)
    (hcore : Verified target core (Proof.Ecdsa.verifyContract I abi 0)) {hc : Taint.Hint taint.T}
    (htc : (taint.check (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5]) (convert I.curve.len wide) hc).isSome = true)
    (hsat : ∃ s, (innerA (I := I)).pre s) :
    Verified target (hashed I.curve.len wide core) (innerA (I := I)) := by
  obtain ⟨hcv, hct⟩ := coreR_nil hcore
  refine Verified.of_correct (T := target) (k := hashR I [] 0) (k' := innerA (I := I))
    (hashed_correct I hL h66 hcv) (hashed_ct hL h66 hcv hct htc)
    ⟨fun s hs => ⟨by rw [stripConsts_nil]; exact inner_ipre hs, constsOk_nil 0 s⟩,
      fun s s' _ h => inner_post h, fun s₁ s₂ _ _ h => inner_pub h fun _ h => absurd h List.not_mem_nil, hsat⟩

/-- `hashed` under `abi.withConsts` of the verification's tables. -/
theorem hashed_verified_cons {wide : Bool} {core : Prog isa} {c₀ : String × List (BitVec 64)}
    {cs : List (String × List (BitVec 64))}
    (hL : 8 * I.curve.len = Spec.Ecdsa.nBits I.curve + if wide then 7 else 0) (h66 : I.curve.len ≤ 66)
    (hcore : Verified target core (Proof.Ecdsa.verifyContract I (abi.withConsts (c₀ :: cs)) 0)) {hc : Taint.Hint taint.T}
    (htc : (taint.check (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5]) (convert I.curve.len wide) hc).isSome = true)
    (hsat : ∃ s, (innerK (I := I) c₀ cs).pre s) :
    Verified target (hashed I.curve.len wide core) (innerK (I := I) c₀ cs) := by
  obtain ⟨hcv, hct⟩ := coreR_cons hcore
  refine Verified.of_correct (T := target) (k := hashR I (c₀ :: cs) 0) (k' := innerK (I := I) c₀ cs)
    (hashed_correct I hL h66 hcv) (hashed_ct hL h66 hcv hct htc) ⟨fun s hs => ?_,
      fun s s' _ h => post_consts.mpr (inner_post h), fun s₁ s₂ _ _ h => ?_, hsat⟩
  · obtain ⟨h₁, h₂⟩ := pre_consts.mp hs
    exact ⟨inner_ipre h₁, h₂⟩
  · obtain ⟨h₁, h₂⟩ := pub_consts.mp h
    exact inner_pub h₁ h₂

/-- `hPost` does not read the memory on return. -/
theorem hPost_out : ∀ vs m m₁ m₂ r, vs.length = (I.verifyHashSig.words abi.ptrBits).length →
    Curry.apply (I.verifyHashSig.words abi.ptrBits) (hPost I) vs m m₁ r →
      Curry.apply (I.verifyHashSig.words abi.ptrBits) (hPost I) vs m m₂ r := by
  intro vs m m₁ m₂ r hlen h
  have h5 : vs.length = 5 := by
    simpa [Spec.Ecdsa.Instance.verifyHashSig, Sig.words, Param.words] using hlen
  match vs, h5 with
  | [_, _, _, _, _], _ => exact h

/-- `vg_ecdsa_<curve>_verify` under `abi`, from the verification of the `len` bytes. -/
theorem verifyHash_verified_nil {wide : Bool} {core : Prog isa}
    (hL : 8 * I.curve.len = Spec.Ecdsa.nBits I.curve + if wide then 7 else 0) (h66 : I.curve.len ≤ 66)
    (hcore : Verified target core (Proof.Ecdsa.verifyContract I abi 0)) {hc : Taint.Hint taint.T}
    (htc : (taint.check (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5]) (convert I.curve.len wide) hc).isSome = true)
    (hsat : ∃ s, (I.verifyHashContract abi 80).pre s) :
    Verified target (verifyHash I.curve.len wide core) (I.verifyHashContract abi 80) := by
  obtain ⟨s₀, h₀⟩ := hsat
  obtain hk : (I.verifyHashSig.words abi.ptrBits).length < 8 := by
    simp [Spec.Ecdsa.Instance.verifyHashSig, Sig.words, Param.words]
  obtain hb : 0 < 80 ∧ 80 < 4096 ∧ 80 % 16 = 0 ∧ 80 * Elem.u8.size ≤ 80 := by decide
  exact Verified.stackScratch (sig := I.verifyHashSig) (nm := "buf") (e := .u8) (n := 80)
    (pre := Curry.const (fun _ => True) _) (post := hPost I) (wa := true) (stack := 0) (bytes := 80)
    (hashed_verified_nil hL h66 hcore htc ⟨_, narrow_pre (nm := "buf") hk hb h₀⟩) hk hb
    (fun vs m m₁ m₂ r hl _ _ => hPost_out vs m m₁ m₂ r hl) ⟨s₀, h₀⟩

/-- `vg_ecdsa_<curve>_verify` under `abi.withConsts`, from the verification of the `len` bytes. -/
theorem verifyHash_verified_cons {wide : Bool} {core : Prog isa} {c₀ : String × List (BitVec 64)}
    {cs : List (String × List (BitVec 64))}
    (hL : 8 * I.curve.len = Spec.Ecdsa.nBits I.curve + if wide then 7 else 0) (h66 : I.curve.len ≤ 66)
    (hcore : Verified target core (Proof.Ecdsa.verifyContract I (abi.withConsts (c₀ :: cs)) 0)) {hc : Taint.Hint taint.T}
    (htc : (taint.check (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5]) (convert I.curve.len wide) hc).isSome = true)
    (hsat : ∃ s, (I.verifyHashContract (abi.withConsts (c₀ :: cs)) 80).pre s) :
    Verified target (verifyHash I.curve.len wide core) (I.verifyHashContract (abi.withConsts (c₀ :: cs)) 80) := by
  obtain ⟨s₀, h₀⟩ := hsat
  obtain hk : (I.verifyHashSig.words abi.ptrBits).length < 8 := by
    simp [Spec.Ecdsa.Instance.verifyHashSig, Sig.words, Param.words]
  obtain hb : 0 < 80 ∧ 80 < 4096 ∧ 80 % 16 = 0 ∧ 80 * Elem.u8.size ≤ 80 := by decide
  exact Verified.stackScratchC (sig := I.verifyHashSig) (nm := "buf") (e := .u8) (n := 80)
    (pre := Curry.const (fun _ => True) _) (post := hPost I) (wa := true) (stack := 0) (bytes := 80)
    (hashed_verified_cons hL h66 hcore htc ⟨_, narrowK_pre (nm := "buf") (post := hPost I) hk hb h₀⟩) hk hb
    (fun vs m m₁ m₂ r hl _ _ => hPost_out vs m m₁ m₂ r hl) ⟨s₀, h₀⟩

end

/-! ## Satisfiability -/

section
variable {I}

/-- `s₀`, for the verification of the `len` bytes, with `len` in `x2`, `sig`
in `x3` and `scratch` in `x4`: the hash is the `len` bytes. -/
def hashSatState (L : Nat) (s₀ : State) : State :=
  { s₀ with gpr := fun r => match r with
      | .x2 => BitVec.ofNat 64 L | .x3 => s₀.gpr .x2 | .x4 => s₀.gpr .x3 | r => s₀.gpr r }

theorem hashSat_abi (h66 : I.curve.len ≤ 66) {s₀ : State} (h₀ : (Proof.Ecdsa.verifyContract I abi 0).pre s₀)
    (hsp : 80 ≤ s₀.sp.toNat) (hd : ∀ r ∈ s₀.rd ++ s₀.wr, (⟨s₀.sp - 80#64, 80⟩ : Region).Disjoint r) :
    (I.verifyHashContract abi 80).pre (hashSatState I.curve.len s₀) := by
  sig_pre [Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig, Spec.Ecdsa.scratchWords,
    AArch64.abi, AArch64.argRegs] at h₀
  obtain ⟨hrd, hwr, d0, d1, d2, f0, f1, f2, f3⟩ := h₀
  sig_pre [Spec.Ecdsa.Instance.verifyHashContract, Spec.Ecdsa.Instance.verifyHashSig, Spec.Ecdsa.scratchWords,
    AArch64.abi, AArch64.argRegs, stackBelow]
  obtain hL : (BitVec.ofNat 64 I.curve.len).toNat = I.curve.len := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [h66])
  simp only [hL]
  rw [hrd, hwr] at hd
  refine ⟨hsp, hrd, hwr, d0, d1, d2, hd _ (by simp), hd _ (by simp), hd _ (by simp), hd _ (by simp),
    f0, f1, f2, f3⟩

/-- A state satisfying `verifyHashContract`'s precondition under `abi`, from one of
the verification's whose 80 bytes below the stack pointer are free. -/
theorem hashSat_nil (h66 : I.curve.len ≤ 66) {s₀ : State} (h₀ : (Proof.Ecdsa.verifyContract I abi 0).pre s₀)
    (hsp : 80 ≤ s₀.sp.toNat) (hd : ∀ r ∈ s₀.rd ++ s₀.wr, (⟨s₀.sp - 80#64, 80⟩ : Region).Disjoint r) :
    ∃ s, (I.verifyHashContract abi 80).pre s :=
  ⟨_, hashSat_abi h66 h₀ hsp hd⟩

/-- The same under `abi.withConsts`. -/
theorem hashSat_cons_at {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    (h66 : I.curve.len ≤ 66) {s₀ : State} (h₀ : (Proof.Ecdsa.verifyContract I (abi.withConsts (c₀ :: cs)) 0).pre s₀)
    (hsp : 80 ≤ s₀.sp.toNat) (hd : ∀ r ∈ s₀.rd ++ s₀.wr, (⟨s₀.sp - 80#64, 80⟩ : Region).Disjoint r) :
    (I.verifyHashContract (abi.withConsts (c₀ :: cs)) 80).pre (hashSatState I.curve.len s₀) := by
  obtain ⟨h₁, hk⟩ := pre_consts.mp h₀
  refine pre_consts.mpr ⟨?_, ?_⟩
  · exact hashSat_abi h66 h₁ hsp fun r hr => hd r (by
      simp only [stripConsts, State.withRegions_rd, State.withRegions_wr, List.mem_append] at hr ⊢
      exact hr.imp (fun h => List.mem_of_mem_take h) id)
  · obtain ⟨k1, k2, k3, k4⟩ := hk
    refine ⟨k1, k2, fun t ht => ⟨(k3 t ht).1, (k3 t ht).2.1, fun r hr => ?_⟩, k4⟩
    obtain hr' : r = ⟨s₀.sp - 80#64, 80⟩ := by
      simpa [abi, stackBelow, hashSatState] using hr
    subst hr'
    obtain htd : t ∈ s₀.rd := by
      rw [← List.take_append_drop (s₀.rd.length - (c₀ :: cs).length) s₀.rd, k1]; exact List.mem_append_right _ ht
    exact (hd _ (List.mem_append_left _ htd)).symm

/-- `hashSat_cons_at`, as the contract's witness. -/
theorem hashSat_cons {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    (h66 : I.curve.len ≤ 66) {s₀ : State} (h₀ : (Proof.Ecdsa.verifyContract I (abi.withConsts (c₀ :: cs)) 0).pre s₀)
    (hsp : 80 ≤ s₀.sp.toNat) (hd : ∀ r ∈ s₀.rd ++ s₀.wr, (⟨s₀.sp - 80#64, 80⟩ : Region).Disjoint r) :
    ∃ s, (I.verifyHashContract (abi.withConsts (c₀ :: cs)) 80).pre s :=
  ⟨_, hashSat_cons_at h66 h₀ hsp hd⟩

end

end VG.Proof.Ecdsa.Verify.AArch64.Hash
