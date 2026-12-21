module
public import Rind.X86_64.RsazMulStart
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

/-- One multiplicand before the optional exchange of the two input pointers. -/
structure Input (s : S) (rest : List Region) (p : Addr) : Prop where
  size : p.toNat + 320 ≤ 2 ^ 64
  read : ⟨p, 320⟩ ∈ s.vg.rd ++ rest
  off : Off p (s.vg.gpr .rsp)
  sep : s.vg.gpr .rdi = p ∨ Sep (s.vg.gpr .rdi) p
  bnd : ∀ k, k < 36 → (word320 s.vg.mem p (8 * k)).toNat ≤ 671088640
  top : ∀ k, 36 ≤ k → k < 40 → word320 s.vg.mem p (8 * k) = 0

theorem exchange {s : S} {n : Nat} {rest : List Region} (h : Pre s n rest) :
    Input s rest (aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)) ∧
    Input s rest (bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)) ∧
    limbs (word320 s.vg.mem (aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx))) 36 *
      limbs (word320 s.vg.mem (bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx))) 36 =
    limbs (word320 s.vg.mem (s.vg.gpr .rsi)) 36 * limbs (word320 s.vg.mem (s.vg.gpr .rdx)) 36 := by
  have a : Input s rest (s.vg.gpr .rsi) := ⟨h.hA, h.rA, h.oA, h.sA, h.bA, h.zA⟩
  have b : Input s rest (s.vg.gpr .rdx) := ⟨h.hB, h.rB, h.oB, h.sB, h.bB, h.zB⟩
  unfold aOf bOf
  split
  · exact ⟨a, b, rfl⟩
  · exact ⟨b, a, Nat.mul_comm _ _⟩

theorem off_word {M M' : Mem} {X sp : Addr} (hX : X.toNat + 320 ≤ 2 ^ 64) (oX : Off X sp)
    (hMy : ∀ y : Addr, y.toNat + 1024 ≤ sp.toNat ∨ sp.toNat ≤ y.toNat → M y = M' y)
    (c : Nat) (c8 : c % 8 = 0) : word320 M X c = word320 M' X c := by
  unfold word320; split
  · apply readW_congr; intro k hk
    apply hMy
    have : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
    have : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
    unfold Off at oX; bv_omega
  · rfl

theorem high_zero {M : Mem} {X : Addr}
    (z : ∀ k, 36 ≤ k → k < 40 → word320 M X (8 * k) = 0)
    (c : Nat) (c8 : c % 8 = 0) (c288 : 288 ≤ c) : word320 M X c = 0 := by
  by_cases hc : c < 320
  · obtain ⟨k, rfl⟩ : ∃ k, c = 8 * k := ⟨c / 8, by omega⟩
    exact z k (by omega) (by omega)
  · simp [word320, hc]

theorem limb_bound {M : Mem} {X : Addr} {b : Nat}
    (h : ∀ k, k < 36 → (word320 M X (8 * k)).toNat ≤ b)
    (z : ∀ k, 36 ≤ k → k < 40 → word320 M X (8 * k) = 0)
    (c : Nat) (c8 : c % 8 = 0) : (word320 M X c).toNat ≤ b := by
  by_cases hc : c < 288
  · obtain ⟨k, rfl⟩ : ∃ k, c = 8 * k := ⟨c / 8, by omega⟩
    exact h k (by omega)
  · rw [high_zero z c c8 (by omega)]; simp

/-- All facts needed past the prologue, modulus copy and setup. -/
structure Ready (s u : S) (A N B F : Addr) (n : Nat) (rest : List Region) : Prop where
  ctx : Ctx u A N B F (n + ((s.vg.gpr .rsp).toNat - F.toNat)) rest
  init : Inv u u A N B F 0
  prod : limbs (word320 u.vg.mem A) 36 * limbs (word320 u.vg.mem B) 36 =
    limbs (word320 s.vg.mem (s.vg.gpr .rsi)) 36 * limbs (word320 s.vg.mem (s.vg.gpr .rdx)) 36
  modulus : limbs (word320 u.vg.mem N) 36 = limbs (word320 s.vg.mem (s.vg.gpr .rcx)) 36
  near : (s.vg.gpr .rsp).toNat < F.toNat + 1024
  far : F.toNat + 112 ≤ (s.vg.gpr .rsp).toNat
  saved : ∀ y, (s.vg.gpr .rsp).toNat ≤ y.toNat + 48 → y.toNat < (s.vg.gpr .rsp).toNat →
    u.vg.mem y = pushes s.vg.mem (s.vg.gpr .rsp) s.vg.gpr y
  keeps : ∀ y, 320 ≤ (y - s.vg.gpr .rdi).toNat →
    y.toNat + 1024 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat → u.vg.mem y = s.vg.mem y
  top : ∀ k, 36 ≤ k → k < 40 → word320 u.vg.mem (s.vg.gpr .rdi) (8 * k) = 0
  rdi : u.vg.gpr .rdi = s.vg.gpr .rdi + 128#64
  rbp : u.vg.gpr .rbp = s.vg.gpr .rsp
  r8 : u.vg.gpr .r8 = s.vg.gpr .r8
  rd : u.vg.rd = s.vg.rd
  lo : u.lo = s.lo

theorem setup_top (M : Mem) (R : Addr) (k : Nat) (h1 : 36 ≤ k) (h2 : k < 40) :
    word320 (M.writeW (R + 288#64) 0#256) R (8 * k) = 0 := by
  rw [word320, ite_eq_left (by omega)]
  have e : R + BitVec.ofNat 64 (8 * k) = R + 288#64 + BitVec.ofNat 64 (8 * (k - 36)) := by
    rw [show (288#64 : BitVec 64) = BitVec.ofNat 64 288 from rfl, off_off]; congr 2; omega
  rw [e, readW_writeW256 _ _ _ _ (by omega)]; simp [qword256]

set_option maxHeartbeats 3000000 in
theorem ready_of_setup {s s₁ s₂ s₃ : S} {n : Nat} {rest : List Region} (h : Pre s n rest)
    (P : Pro s s₁ (s.vg.gpr .rsp) n rest)
    (Md : Mid s₁ s₂ (s.vg.gpr .rsp) (s.vg.gpr .rcx) n rest)
    (St : Setup s₂ s₃ (bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)) (s.vg.gpr .rdi)
      (n + ((s.vg.gpr .rsp).toNat - (sp2Of (s.vg.gpr .rsp) (s.vg.gpr .rcx)).toNat)) rest) :
    Ready s s₃ (aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)) (nOf (s.vg.gpr .rsp) (s.vg.gpr .rcx))
      (bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)) (frame64 (s₂.vg.gpr .rsp)) n rest := by
  obtain ⟨pA, pB, prod⟩ := exchange h
  have prsi : s₂.vg.gpr .rsi = aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx) + 128#64 :=
    (Md.gpr .rsi (by decide) (by decide)).trans P.rsi
  have pr13 : s₂.vg.gpr .r13 = bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx) :=
    (Md.gpr .r13 (by decide) (by decide)).trans P.r13
  have prcx := Md.rcx
  have spLo := Md.sp2
  have spHi := Md.sp2'
  have mem := Md.mem
  have loc := Md.nloc
  have nw := Md.nw
  have sp := Md.rsp
  rw [← sp] at St spLo spHi mem loc
  generalize aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx) = A at prsi pA prod ⊢
  generalize bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx) = B at pr13 pB prod St ⊢
  generalize nOf (s.vg.gpr .rsp) (s.vg.gpr .rcx) = N at prcx loc nw ⊢
  have hF := frame64_toNat (s₂.vg.gpr .rsp)
  have sm := St.mem
  have sw := St.wr
  generalize eF : frame64 (s₂.vg.gpr .rsp) = F at hF sm sw ⊢
  have hF1 : F.toNat ≤ (s₂.vg.gpr .rsp).toNat := by rw [hF]; exact Nat.div_mul_le_self _ _
  have hF2 : (s₂.vg.gpr .rsp).toNat ≤ F.toNat + 63 := by rw [hF]; omega
  have hlo := h.lo
  have hR := h.hR
  have oR := h.oR
  unfold Off at oR
  have sep : ∀ X : Addr, Off X (s.vg.gpr .rsp) →
      X.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ X.toNat := by
    intro X hX; unfold Off at hX; omega
  have far1 : ∀ y : Addr, y.toNat + 1024 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat →
      s₁.vg.mem y = s.vg.mem y := fun y hy => by rw [P.mem]; exact pushes_other _ _ _ _ (by omega) (by omega)
  have far2 : ∀ y : Addr, y.toNat + 1024 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat →
      s₂.vg.mem y = s.vg.mem y := fun y hy => (mem y (by omega)).trans (far1 y hy)
  have w : ∀ X : Addr, Input s rest X → ∀ c, c % 8 = 0 → word320 s₃.vg.mem X c = word320 s.vg.mem X c := by
    intro X a
    rw [sm]
    exact arr_keep _ _ _ F X a.size hR (by omega) (sep _ a.off) a.sep
      (fun c c8 _ => off_word a.size a.off far2 c c8) (fun c c8 hc _ => high_zero a.top c c8 hc)
  have wA := w A pA
  have wB := w B pB
  have rd := St.rd.trans (Md.rd.trans P.rd)
  rw [show n + ((s.vg.gpr .rsp).toNat - (s₂.vg.gpr .rsp).toNat) + ((s₂.vg.gpr .rsp).toNat - F.toNat) =
      n + ((s.vg.gpr .rsp).toNat - F.toNat) by omega] at sw
  have pN : N.toNat + 320 ≤ 2 ^ 64 ∧ (N.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ N.toNat) ∧
      InRegions (s₃.vg.rd ++ s₃.vg.wr) N 320 ∧ ∀ c, c % 8 = 0 → word320 s₃.vg.mem N c = word320 s.vg.mem (s.vg.gpr .rcx) c := by
    rw [rd, sw, sm]
    have old : ∀ c, c % 8 = 0 → c < 320 → word320 s₂.vg.mem N c = word320 s.vg.mem (s.vg.gpr .rcx) c :=
      fun c c8 hc => (nw c c8 hc).trans (off_word h.hM h.oM far1 c c8)
    have z := fun c c8 hc (ht : c < 320) => (old c c8 ht).trans (high_zero h.zM c c8 hc)
    have keep : ∀ c, c % 8 = 0 → word320 s₂.vg.mem N c = word320 s.vg.mem (s.vg.gpr .rcx) c := by
      intro c c8
      by_cases hc : c < 320
      · exact old c c8 hc
      · simp [word320, hc]

    rcases loc with e | ⟨e, hN⟩
    · subst N
      exact ⟨h.hM, sep _ h.oM, ⟨_, mem_wr h.rM, by simp [Region.Contains]⟩,
        fun c c8 => (arr_keep _ _ _ _ _ h.hM hR (by omega) (sep _ h.oM) (Or.inr h.sM) (fun _ _ _ => rfl) z c c8).trans (keep c c8)⟩
    · have hNt : N.toNat = (s₂.vg.gpr .rsp).toNat + 64 := by rw [e]; bv_omega
      refine ⟨by omega, by omega, ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩,
        fun c c8 => (arr_keep _ _ _ _ _ (by omega) hR (by omega) (Or.inr (by omega)) (Or.inr (by unfold Sep; omega))
          (fun _ _ _ => rfl) z c c8).trans (keep c c8)⟩
      simp only [Region.Contains]; bv_omega
  obtain ⟨hN, sepN, rN, wN⟩ := pN
  have eq8 := (St.gpr .r8 (by decide)).trans ((Md.gpr .r8 (by decide) (by decide)).trans (P.gpr .r8 (by decide)))
  have ctx : Ctx s₃ A N B F (n + ((s.vg.gpr .rsp).toNat - F.toNat)) rest := {
    wr := sw
    n32 := by omega
    hF := by omega
    hA := pA.size
    hN := hN
    hB := pB.size
    sA := sep _ pA.off
    sN := sepN
    sB := sep _ pB.off
    rA := by rw [sw, rd]; exact ⟨_, mem_wr pA.read, by simp [Region.Contains]⟩
    rN := rN
    rB := by rw [sw, rd]; exact ⟨_, mem_wr pB.read, by simp [Region.Contains]⟩
    bA := fun c c8 => by rw [wA c c8]; exact limb_bound pA.bnd pA.top c c8
    bN := fun c c8 => by rw [wN c c8]; exact limb_bound h.bM h.zM c c8
    bB := fun c c8 => by rw [wB c c8]; exact limb_bound pB.bnd pB.top c c8
    za := fun c c8 hc => by rw [wA c c8]; exact high_zero pA.top c c8 hc
    zn := fun c c8 hc => by rw [wN c c8]; exact high_zero h.zM c c8 hc
    hk := by rw [eq8, wN 0 rfl]; exact h.hk }
  have hb0 : s₂.vg.mem.readW B 64 = word320 s₃.vg.mem B 0 := by
    rw [wB 0 rfl, ← off_word pB.size pB.off far2 0 rfl]; simp [word320]
  have init := start_inv s₂ s₃ A N B F _ _ rest St eF hR ctx.hF (sep _ h.oR) prsi prcx pr13 hb0
  refine ⟨ctx, init, ?_, limbs_congr 36 (fun k _ => wN _ (by omega)), by omega, by omega, ?_, ?_, ?_,
    (St.gpr .rdi (by decide)).trans ((Md.gpr .rdi (by decide) (by decide)).trans P.rdi),
    (St.gpr .rbp (by decide)).trans ((Md.gpr .rbp (by decide) (by decide)).trans P.rbp),
    eq8, rd, St.lo.trans (Md.lo.trans P.lo)⟩
  · rw [limbs_congr 36 (fun k _ => wA _ (by omega)), limbs_congr 36 (fun k _ => wB _ (by omega)), prod]
  · intro y h1 h2
    rw [sm, writeW_other _ _ _ _ (by simp only [Nat.reduceDiv]; bv_omega),
      writeW_other _ _ _ _ (by simp only [Nat.reduceDiv]; bv_omega), mem _ (by omega), P.mem]
  · intro y h1 h2
    rw [sm, writeW_other _ _ _ _ (by simp only [Nat.reduceDiv]; bv_omega),
      writeW_other _ _ _ _ (by simp only [Nat.reduceDiv]; bv_omega), far2 _ h2]
  · rw [sm]; exact setup_top _ _

end rind.x86_64.rsaz_mul
