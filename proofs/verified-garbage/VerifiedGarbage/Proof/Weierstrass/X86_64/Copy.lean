module

public import VerifiedGarbage.Impl.Weierstrass.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
public import VerifiedGarbage.Proof.Mont.X86_64.Csub
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# Short Weierstrass curves on x86-64: copies, selections and constants

`copy n o a` writes `[a]` to `[o]` (`copy_ok`), `sel n o a b` writes `[a]` or
`[b]` to `[o]` by the mask `rcx` (`sel_ok`; `o` may be `a` or `b`), `selPt`
does so for the three coordinates of a point (`selPt_ok`), and `setConst n o x`
writes `x` (`setConst_ok`). Each changes only `[o]` and `rax` (and `rdx` for
the selections), and keeps the regions.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Proof.Mont.X86_64 VG.Proof.Mont
open VG.Proof.X25519.X86_64 (Keeps)

/-- `[o] = [a]`, for `o` at or below `a` or apart from it. -/
theorem copy_ok {size : Nat} : ∀ (n : Nat) {s : State} {base : Addr} {o a : Nat},
    Scr s base size → o + 8 * n ≤ size → a + 8 * n ≤ size → (o ≤ a ∨ a + 8 * n ≤ o) →
    WP isa (.block (copy n o a)) s fun s' =>
      wordsVal s'.mem base o n = wordsVal s.mem base a n ∧ KeepRegs [.rax] s s' ∧
      Outside base o (8 * n) s.mem s'.mem
  | 0, _, _, _, _, _, _, _, _ => WP.block_nil ⟨rfl, ⟨fun _ _ => rfl, rfl, rfl⟩, Outside.refl _ _ _ _⟩
  | n + 1, s, base, o, a, hs, ho, ha, hsep => by
    have hn := hs.nowrap
    rw [copy, WP.block_append_iff]
    refine WP.mono (show WP isa (.block [.mov .rax (.mem (sc a)), .store (sc o) .rax]) s
        (fun s₁ => s₁.mem = s.mem.writeW (off base o) (word s.mem base a) ∧ KeepRegs [.rax] s s₁) by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, Option.map_some,
        State.load64, State.store64, ea_sc, RegUpd.gpr_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg,
        RegUpd.mem_setReg, reduceCtorEq, ite_true, ite_false, hs.rdi, ld_sc hs (d := a) (by omega_arith),
        st_sc hs (d := o) (by omega_arith), Option.some.injEq, exists_eq_left']
      refine ⟨trivial, ⟨fun r hr => ?_, rfl, rfl⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s₁ ⟨m₁, k₁⟩ => ?_
    have hs₁ := hs.of_keepRegs k₁ (by decide)
    have O₁ : Outside base o 8 s.mem s₁.mem := by rw [m₁]; exact writeW_outside _ _ _ (by omega_arith)
    have e₁ : wordsVal s₁.mem base (a + 8) n = wordsVal s.mem base (a + 8) n :=
      O₁.wordsVal (by omega_arith) (by omega_arith)
    refine WP.mono (copy_ok n hs₁ (o := o + 8) (a := a + 8) (by omega_arith) (by omega_arith) (by omega_arith))
      fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
    refine ⟨?_, k₁.trans k₂, fun x hx => by rw [O₂ x (by omega_arith), O₁ x (by omega_arith)]⟩
    rw [wordsVal, O₂.word (by omega_arith) (by omega_arith), m₁, word_writeW_self, e₂, e₁, wordsVal]

/-- `[o] = [b]` if the mask `rcx` is all ones (`c`), `[a]` if it is zero; `o`
at or below `a` and `b`, or apart from them. -/
theorem sel_ok {size : Nat} (c : Bool) : ∀ (n : Nat) {s : State} {base : Addr} {o a b : Nat},
    Scr s base size → s.gpr .rcx = (if c then BitVec.allOnes 64 else 0) →
    o + 8 * n ≤ size → a + 8 * n ≤ size → b + 8 * n ≤ size →
    (o ≤ a ∨ a + 8 * n ≤ o) → (o ≤ b ∨ b + 8 * n ≤ o) →
    WP isa (.block (sel n o a b)) s fun s' =>
      wordsVal s'.mem base o n = (if c then wordsVal s.mem base b n else wordsVal s.mem base a n) ∧
      KeepRegs [.rax, .rdx] s s' ∧ Outside base o (8 * n) s.mem s'.mem
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => WP.block_nil ⟨by cases c <;> rfl,
      ⟨fun _ _ => rfl, rfl, rfl⟩, Outside.refl _ _ _ _⟩
  | n + 1, s, base, o, a, b, hs, hc, ho, ha, hb, hsa, hsb => by
    have hn := hs.nowrap
    rw [sel, WP.block_append_iff]
    refine WP.mono (show WP isa (.block [.mov .rax (.mem (sc a)), .mov .rdx (.mem (sc b)),
        .alu .xor .rdx (.reg .rax), .alu .and .rdx (.reg .rcx), .alu .xor .rax (.reg .rdx),
        .store (sc o) .rax]) s (fun s₁ => s₁.mem = s.mem.writeW (off base o)
          (if c then word s.mem base b else word s.mem base a) ∧ KeepRegs [.rax, .rdx] s s₁) by
      apply WP.of_runBlock
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.map_some,
        Option.bind_some, State.load64, State.store64, ea_sc, RegUpd.gpr_setReg,
        RegUpd.gpr_arithFlags, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg,
        RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, RegUpd.mem_arithFlags, reduceCtorEq, ite_true,
        ite_false, hs.rdi, hc, ld_sc hs (d := a) (by omega_arith), ld_sc hs (d := b) (by omega_arith),
        st_sc hs (d := o) (by omega_arith), Option.some.injEq, exists_eq_left', sel_word]
      refine ⟨trivial, ⟨fun r hr => ?_, rfl, rfl⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]) fun s₁ ⟨m₁, k₁⟩ => ?_
    have hs₁ := hs.of_keepRegs k₁ (by decide)
    have O₁ : Outside base o 8 s.mem s₁.mem := by rw [m₁]; exact writeW_outside _ _ _ (by omega_arith)
    have ea : wordsVal s₁.mem base (a + 8) n = wordsVal s.mem base (a + 8) n :=
      O₁.wordsVal (by omega_arith) (by omega_arith)
    have eb : wordsVal s₁.mem base (b + 8) n = wordsVal s.mem base (b + 8) n :=
      O₁.wordsVal (by omega_arith) (by omega_arith)
    refine WP.mono (sel_ok c n hs₁ (o := o + 8) (a := a + 8) (b := b + 8)
      (by rw [k₁.gpr _ (by decide), hc]) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith))
      fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
    refine ⟨?_, k₁.trans k₂, fun x hx => by rw [O₂ x (by omega_arith), O₁ x (by omega_arith)]⟩
    rw [wordsVal, O₂.word (by omega_arith) (by omega_arith), m₁, word_writeW_self, e₂, ea, eb]
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true, wordsVal]

/-- `o = b` if the mask `rcx` is all ones (`c`), `a` if it is zero, for points
whose slots are in the working space, with `o`'s apart from each other and
from `a`'s and `b`'s. -/
theorem selPt_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (c : Bool)
    (hc : s.gpr .rcx = (if c then BitVec.allOnes 64 else 0)) {n : Nat} {o a b : Pt}
    (hin : ∀ d ∈ [o.x, o.y, o.z, a.x, a.y, a.z, b.x, b.y, b.z], d + 8 * n ≤ size)
    (hoo : (o.x + 8 * n ≤ o.y ∨ o.y + 8 * n ≤ o.x) ∧ (o.x + 8 * n ≤ o.z ∨ o.z + 8 * n ≤ o.x) ∧
      (o.y + 8 * n ≤ o.z ∨ o.z + 8 * n ≤ o.y))
    (hab : ∀ d ∈ [o.x, o.y, o.z], ∀ e ∈ [a.x, a.y, a.z, b.x, b.y, b.z], d + 8 * n ≤ e ∨ e + 8 * n ≤ d) :
    WP isa (.block (selPt n o a b)) s fun s' =>
      wordsVal s'.mem base o.x n = (if c then wordsVal s.mem base b.x n else wordsVal s.mem base a.x n) ∧
      wordsVal s'.mem base o.y n = (if c then wordsVal s.mem base b.y n else wordsVal s.mem base a.y n) ∧
      wordsVal s'.mem base o.z n = (if c then wordsVal s.mem base b.z n else wordsVal s.mem base a.z n) ∧
      KeepRegs [.rax, .rdx] s s' ∧
      ∀ x, (ofs base x < o.x ∨ o.x + 8 * n ≤ ofs base x) → (ofs base x < o.y ∨ o.y + 8 * n ≤ ofs base x) →
        (ofs base x < o.z ∨ o.z + 8 * n ≤ ofs base x) → s'.mem x = s.mem x := by
  have hn := hs.nowrap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hin hab
  obtain ⟨iox, ioy, ioz, iax, iay, iaz, ibx, iby, ibz⟩ := hin
  obtain ⟨⟨xax, xay, xaz, xbx, xby, xbz⟩, ⟨yax, yay, yaz, ybx, yby, ybz⟩, ⟨zax, zay, zaz, zbx, zby, zbz⟩⟩ := hab
  obtain ⟨xy, xz, yz⟩ := hoo
  -- `omega` would split every disjunction of the context: give it the facts it needs.
  rw [selPt, List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel_ok c n hs hc iox iax ibx (by omega_using [xax]) (by omega_using [xbx]))
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok c n hs₁ (by rw [k₁.gpr _ (by decide), hc]) ioy iay iby (by omega_using [yay])
    (by omega_using [yby])) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (sel_ok c n hs₂ (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), hc]) ioz iaz ibz
    (by omega_using [zaz]) (by omega_using [zbz])) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  refine ⟨?_, ?_, ?_, (k₁.trans k₂).trans k₃, fun x h₁ h₂ h₃ => by rw [O₃ x h₃, O₂ x h₂, O₁ x h₁]⟩
  · rw [O₃.wordsVal (d := o.x) (by omega_using [xz]) (by omega_using [iox, hn]),
      O₂.wordsVal (d := o.x) (by omega_using [xy]) (by omega_using [iox, hn]), e₁]
  · rw [O₃.wordsVal (d := o.y) (by omega_using [yz]) (by omega_using [ioy, hn]), e₂,
      O₁.wordsVal (d := b.y) (by omega_using [xby]) (by omega_using [iby, hn]),
      O₁.wordsVal (d := a.y) (by omega_using [xay]) (by omega_using [iay, hn])]
  · rw [e₃, O₂.wordsVal (d := b.z) (by omega_using [ybz]) (by omega_using [ibz, hn]),
      O₂.wordsVal (d := a.z) (by omega_using [yaz]) (by omega_using [iaz, hn]),
      O₁.wordsVal (d := b.z) (by omega_using [xbz]) (by omega_using [ibz, hn]),
      O₁.wordsVal (d := a.z) (by omega_using [xaz]) (by omega_using [iaz, hn])]

/-- `o = a` unless `c`, in place: `selPt n o a o`, for `o`'s words apart from
each other and from `a`'s. -/
theorem selPtKeep_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (c : Bool)
    (hc : s.gpr .rcx = (if c then BitVec.allOnes 64 else 0)) {n : Nat} {o a : Pt}
    (hin : ∀ d ∈ [o.x, o.y, o.z, a.x, a.y, a.z], d + 8 * n ≤ size)
    (hoo : (o.x + 8 * n ≤ o.y ∨ o.y + 8 * n ≤ o.x) ∧ (o.x + 8 * n ≤ o.z ∨ o.z + 8 * n ≤ o.x) ∧
      (o.y + 8 * n ≤ o.z ∨ o.z + 8 * n ≤ o.y))
    (hab : ∀ d ∈ [o.x, o.y, o.z], ∀ e ∈ [a.x, a.y, a.z], d + 8 * n ≤ e ∨ e + 8 * n ≤ d) :
    WP isa (.block (selPt n o a o)) s fun s' =>
      wordsVal s'.mem base o.x n = (if c then wordsVal s.mem base o.x n else wordsVal s.mem base a.x n) ∧
      wordsVal s'.mem base o.y n = (if c then wordsVal s.mem base o.y n else wordsVal s.mem base a.y n) ∧
      wordsVal s'.mem base o.z n = (if c then wordsVal s.mem base o.z n else wordsVal s.mem base a.z n) ∧
      KeepRegs [.rax, .rdx] s s' ∧
      ∀ x, (ofs base x < o.x ∨ o.x + 8 * n ≤ ofs base x) → (ofs base x < o.y ∨ o.y + 8 * n ≤ ofs base x) →
        (ofs base x < o.z ∨ o.z + 8 * n ≤ ofs base x) → s'.mem x = s.mem x := by
  have hn := hs.nowrap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hin hab
  obtain ⟨iox, ioy, ioz, iax, iay, iaz⟩ := hin
  obtain ⟨⟨xax, xay, xaz⟩, ⟨yax, yay, yaz⟩, ⟨zax, zay, zaz⟩⟩ := hab
  obtain ⟨xy, xz, yz⟩ := hoo
  rw [selPt, List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel_ok c n hs hc iox iax iox (by omega_using [xax]) (Or.inl (Nat.le_refl _)))
    fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok c n hs₁ (by rw [k₁.gpr _ (by decide), hc]) ioy iay ioy (by omega_using [yay])
    (Or.inl (Nat.le_refl _))) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keepRegs k₂ (by decide)
  refine WP.mono (sel_ok c n hs₂ (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), hc]) ioz iaz ioz
    (by omega_using [zaz]) (Or.inl (Nat.le_refl _))) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  refine ⟨?_, ?_, ?_, (k₁.trans k₂).trans k₃, fun x h₁ h₂ h₃ => by rw [O₃ x h₃, O₂ x h₂, O₁ x h₁]⟩
  · rw [O₃.wordsVal (d := o.x) (by omega_using [xz]) (by omega_using [iox, hn]),
      O₂.wordsVal (d := o.x) (by omega_using [xy]) (by omega_using [iox, hn]), e₁]
  · rw [O₃.wordsVal (d := o.y) (by omega_using [yz]) (by omega_using [ioy, hn]), e₂,
      O₁.wordsVal (d := o.y) (by omega_using [xy]) (by omega_using [ioy, hn]),
      O₁.wordsVal (d := a.y) (by omega_using [xay]) (by omega_using [iay, hn])]
  · rw [e₃, O₂.wordsVal (d := o.z) (by omega_using [yz]) (by omega_using [ioz, hn]),
      O₂.wordsVal (d := a.z) (by omega_using [yaz]) (by omega_using [iaz, hn]),
      O₁.wordsVal (d := o.z) (by omega_using [xz]) (by omega_using [ioz, hn]),
      O₁.wordsVal (d := a.z) (by omega_using [xaz]) (by omega_using [iaz, hn])]

/-! ## Constants -/

theorem storeRax_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d : Nat}
    (hd : d + 8 ≤ size) :
    WP isa (.block [.store (sc d) .rax]) s fun s' =>
      s'.mem = s.mem.writeW (off base d) (s.gpr .rax) ∧ s'.gpr = s.gpr ∧ KeepRegs [.rax] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, store_sc hs hd, Option.some.injEq,
    exists_eq_left']
  exact ⟨trivial, trivial, ⟨fun _ _ => rfl, rfl, rfl⟩⟩

/-- One word of `setConst`. -/
def constStep (o x j : Nat) : List Instr := constLoad x j ++ ([.store (sc (o + 8 * j)) .rax] : List Instr)

theorem setConst_eq (n o x : Nat) : setConst n o x = (List.range n).flatMap (constStep o x) := rfl

theorem wordLoad_ok (s : State) (w : Nat) :
    WP isa (.block [wordLoad w]) s fun s' => s'.gpr .rax = BitVec.ofNat 64 w ∧ Keeps [.rax] s s' := by
  apply WP.of_runBlock
  unfold wordLoad
  by_cases h0 : w = 0
  · simp only [h0, ite_true, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32, readSrc32,
      Option.bind_some, State.setReg32, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self,
      BitVec.xor_self]
    refine ⟨rfl, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]
  · by_cases h32 : w < 2 ^ 32
    · simp only [h0, h32, ite_true, ite_false, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32,
        Option.map_some, State.setReg32, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
      refine ⟨BitVec.eq_of_toNat_eq ?_, fun r hr => ?_, rfl, rfl, rfl⟩
      · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        simp only [RegUpd.gpr_setReg_of_ne _ _ hr]
    · simp only [h0, h32, ite_false, runBlock_cons, runStep_some, runBlock_nil, exec,
        Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
      refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [RegUpd.gpr_setReg_of_ne _ _ hr]

theorem constLoad_ok (s : State) (x j : Nat)
    (h : j ≠ 0 → s.gpr .rax = BitVec.ofNat 64 (x >>> (64 * (j - 1)))) :
    WP isa (.block (constLoad x j)) s fun s' =>
      s'.gpr .rax = BitVec.ofNat 64 (x >>> (64 * j)) ∧ Keeps [.rax] s s' := by
  have hm (a : Nat) : BitVec.ofNat 64 (a % 2 ^ 64) = BitVec.ofNat 64 a :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.mod_mod])
  by_cases hc : j ≠ 0 ∧ x >>> (64 * j) % 2 ^ 64 = x >>> (64 * (j - 1)) % 2 ^ 64
  · rw [constLoad, ite_eq_left hc]
    refine WP.block_nil ⟨?_, fun _ _ => rfl, rfl, rfl, rfl⟩
    rw [h hc.1, ← hm, ← hc.2, hm]
  · rw [constLoad, ite_eq_right hc]
    refine WP.mono (wordLoad_ok s _) fun s' ⟨e, k⟩ => ⟨?_, k⟩
    rw [e, hm]

theorem constSteps_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {o x : Nat} :
    ∀ k, o + 8 * k ≤ size →
    WP isa (.block ((List.range k).flatMap (constStep o x))) s fun s' =>
      ((∀ j < k, word s'.mem base (o + 8 * j) = BitVec.ofNat 64 (x >>> (64 * j))) ∧
        (k ≠ 0 → s'.gpr .rax = BitVec.ofNat 64 (x >>> (64 * (k - 1))))) ∧
      KeepRegs [.rax] s s' ∧ Outside base o (8 * k) s.mem s'.mem
  | 0, _ => WP.block_nil ⟨⟨fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd rfl h⟩,
      ⟨fun _ _ => rfl, rfl, rfl⟩, Outside.refl _ _ _ _⟩
  | k + 1, hk => by
    have hn := hs.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (constSteps_ok hs k (by omega_arith)) fun s₁ ⟨⟨e₁, r₁⟩, k₁, O₁⟩ => ?_
    have hs₁ := hs.of_keepRegs k₁ (by decide)
    rw [constStep, WP.block_append_iff]
    refine WP.mono (constLoad_ok s₁ x k r₁) fun s₂ ⟨r₂, k₂⟩ => ?_
    have hs₂ := hs₁.of_keeps k₂ (by decide)
    refine WP.mono (storeRax_ok hs₂ (d := o + 8 * k) (by omega_arith)) fun s₃ ⟨m₃, g₃, k₃⟩ => ?_
    rw [r₂, k₂.2.1] at m₃
    have O₃ : Outside base (o + 8 * k) 8 s₁.mem s₃.mem := by
      rw [m₃]; exact writeW_outside _ _ _ (by omega_arith)
    refine ⟨⟨fun j hj => ?_, fun _ => ?_⟩, (k₁.trans (Keeps.regs k₂)).trans k₃,
      (O₁.mono (Nat.le_refl _) (by omega_arith)).trans (O₃.mono (by omega_arith) (by omega_arith))⟩
    · rcases Nat.lt_or_ge j k with h | h
      · rw [O₃.word (by omega_arith) (by omega_arith), e₁ j h]
      · obtain rfl : j = k := by omega_arith
        rw [m₃, word_writeW_self]
    · rw [g₃, r₂, Nat.add_sub_cancel]

/-- `[o] = x`. -/
theorem setConst_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {n o x : Nat}
    (ho : o + 8 * n ≤ size) (hx : x < 2 ^ (64 * n)) :
    WP isa (.block (setConst n o x)) s fun s' =>
      wordsVal s'.mem base o n = x ∧ KeepRegs [.rax] s s' ∧ Outside base o (8 * n) s.mem s'.mem := by
  rw [setConst_eq]
  exact WP.mono (constSteps_ok hs n ho) fun s' ⟨⟨e, _⟩, k, O⟩ =>
    ⟨wordsVal_of_shifts _ _ o n x hx e, k, O⟩

end VG.Proof.Weierstrass.X86_64
