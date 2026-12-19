module

import VerifiedGarbage.Proof.Weierstrass.AArch64.ProdLit
import VerifiedGarbage.Proof.Mont.AArch64.RegMod
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Mont.AArch64.Blocks
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Lit

public import VerifiedGarbage.Proof.Weierstrass.Env
public import VerifiedGarbage.Proof.Weierstrass.AArch64.MontFnG
public import VerifiedGarbage.Proof.Weierstrass.AArch64.MontCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.P521Call
import VerifiedGarbage.Proof.Mont.AArch64.P521
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.Mont.AArch64.P256Square
public import VerifiedGarbage.Impl.Mont.AArch64.P256Square
public import VerifiedGarbage.Proof.Ed25519.AArch64.Step
public import VerifiedGarbage.Proof.Ed25519.Word64
import VerifiedGarbage.Proof.Ed25519.AArch64.RowAcc
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Mont.AArch64.Ops
import VerifiedGarbage.Proof.Mont.AArch64.Chain
import VerifiedGarbage.Proof.Mont.AArch64.Csub
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# Field programs on AArch64

`fprog M ops` runs the field operations `ops` on slots of the working space
(`fprog_ok`), one by one with `mul_ok`, `add_ok` and `sub_ok`: on slots that
are apart from each other, from the modulus and from the temporary area
(`Proof.Mont.Lay`), what the slots stand for (`toM`) follows `runOps ops`, the program
on environments (`Inv`). A slot is read only once it holds a number below
`m`: either it did at the start (`V`) or an earlier operation wrote it
(`Proof.Weierstrass.readsOk`). Only the registers `clob n`, the slots written and the temporary
area change (`ProgKeep`).

The complete addition `rcb` is such a program, and computes `rcbAdd`
(`rcb_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass VG.Proof.Mont.AArch64 VG.Proof.Mont

/-- Products of at most four words are never calls. -/
theorem callOf_small {M : Mod} (h : M.n ≤ 4) : Mont.callOf M = none := by
  unfold Mont.callOf; split
  · have h6 : (6 == M.n) = false := by simp only [beq_eq_false_iff_ne]; omega_arith
    have h8 : (8 == M.n) = false := by simp only [beq_eq_false_iff_ne]; omega_arith
    have h9 : (9 == M.n) = false := by simp only [beq_eq_false_iff_ne]; omega_arith
    simp only [Mont.fns, List.find?_cons, List.find?_nil, Impl.Weierstrass.Mont.p384p,
      Impl.Weierstrass.Mont.p521p, Impl.Weierstrass.Mont.p384n, Impl.Weierstrass.Mont.p521n,
      Impl.Weierstrass.Mont.brainpoolp512r1p, Impl.Weierstrass.Mont.brainpoolp512r1n,
      Impl.Weierstrass.Mont.brainpoolp384r1p, Impl.Weierstrass.Mont.brainpoolp384r1n, h6, h8, h9,
      Bool.false_and, Option.map_none]
  · rfl

/-- The slots `Sl`, the modulus and the temporary area are at offsets that
loads and stores can encode; and if the products are calls of a function, it
is one that computes them (`Mont.ModOk`). -/
structure Aligned (M : Mod) (Sl : Nat → Prop) : Prop where
  sl : ∀ x, Sl x → x % 8 = 0
  mod : ModA M
  call : ∀ f m', Mont.callOf M = some (f, m') → Mont.ModOk M.n m'

/-- The slots `l` are below the working space of the function the products
call, if they are calls, as its offsets must be. -/
def Low (M : Mod) (l : List Nat) : Prop :=
  Mont.callOf M = none ∨ ∀ x ∈ l, x + 8 * M.n ≤ Mont.own M.n

theorem Low.small {M : Mod} (hn : M.n ≤ 4) (l : List Nat) : Low M l := .inl (callOf_small hn)

theorem Low.mono {M : Mod} {l l' : List Nat} (h : Low M l) (hl : ∀ x ∈ l', x ∈ l) : Low M l' :=
  h.imp id fun h x hx => h x (hl x hx)

theorem Low.of_call {M : Mod} {l : List Nat}
    (h : ∀ f m', Mont.callOf M = some (f, m') → ∀ x ∈ l, x + 8 * M.n ≤ Mont.own M.n) : Low M l := by
  cases hc : Mont.callOf M with
  | none => exact .inl hc
  | some c => exact .inr (h c.1 c.2 hc)

/-- The state holds the environment `E` in Montgomery's form in the slots
`V`, below `m`, with the modulus in place. -/
structure Inv (M : Mod) (base : Addr) (size m : Nat) [NeZero m] (Sl : Nat → Prop) (V : List Nat)
    (E : Nat → Fin m) (s : State) : Prop where
  scr : Scr s base size
  mod : ModOkA M size m s.mem base
  sl : ∀ x ∈ V, Sl x
  lt : ∀ x ∈ V, wordsVal s.mem base x M.n < m
  val : ∀ x ∈ V, toM m (2 ^ (64 * M.n)) (wordsVal s.mem base x M.n) = E x

theorem Inv.sub {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} {V V' : List Nat}
    {E : Nat → Fin m} {s : State} (h : Inv M base size m Sl V E s) (hV : ∀ x ∈ V', x ∈ V) :
    Inv M base size m Sl V' E s :=
  ⟨h.scr, h.mod, fun x hx => h.sl x (hV x hx), fun x hx => h.lt x (hV x hx),
    fun x hx => h.val x (hV x hx)⟩

/-- What a program writing the slots `W` keeps: the registers but `clob`,
the regions, and the memory but the slots `W` and the temporary area. -/
structure ProgKeep (M : Mod) (base : Addr) (W : List Nat) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ clob M.n → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  mem : ∀ x, (∀ w ∈ W, ofs base x < w ∨ w + 8 * M.n ≤ ofs base x) →
    (ofs base x < M.tmp ∨ M.tmp + 8 * M.n ≤ ofs base x) → s'.mem x = s.mem x

theorem ProgKeep.refl (M : Mod) (base : Addr) (W : List Nat) (s : State) : ProgKeep M base W s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem ProgKeep.mono {M : Mod} {base : Addr} {W W' : List Nat} {s s' : State}
    (h : ProgKeep M base W s s') (hW : ∀ w ∈ W, w ∈ W') : ProgKeep M base W' s s' :=
  ⟨h.gpr, h.rd, h.wr, h.sp, fun x hx ht => h.mem x (fun w hw => hx w (hW w hw)) ht⟩

theorem x0_not_clob' (n : Nat) : Reg.x0 ∉ clob n := fun h => absurd (mem_clobAll h) (by decide)

theorem ProgKeep.scr {M : Mod} {base : Addr} {W : List Nat} {s s' : State} {size : Nat}
    (h : ProgKeep M base W s s') (hs : Scr s base size) : Scr s' base size :=
  ⟨(h.gpr _ (x0_not_clob' _)).trans hs.x0, h.wr ▸ hs.wr, hs.nowrap, hs.enc⟩

/-- A number in memory apart from what an operation writes. -/
theorem opKeep_wordsVal {M : Mod} {base : Addr} {o : Nat} {s s' : State}
    (h : OpKeep M base o s s') : ∀ {k y : Nat}, (y + 8 * k ≤ o ∨ o + 8 * M.n ≤ y) →
      (y + 8 * k ≤ M.tmp ∨ M.tmp + 8 * M.n ≤ y) → y + 8 * k ≤ 2 ^ 64 →
      wordsVal s'.mem base y k = wordsVal s.mem base y k
  | 0, _, _, _, _ => rfl
  | k + 1, y, ho, ht, hy => by
    simp only [wordsVal]
    have hw : word s'.mem base y = word s.mem base y :=
      Mem.readW_congr fun i hi => h.mem _ (by rw [ofs_off base (by omega_arith)]; omega_arith)
        (by rw [ofs_off base (by omega_arith)]; omega_arith)
    rw [opKeep_wordsVal h (k := k) (y := y + 8) (by omega_arith) (by omega_arith) (by omega_arith), hw]

/-- An operation writing `o`, which then holds `v`, keeps the invariant. -/
theorem Inv.update {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    {V : List Nat} {E : Nat → Fin m} {s s' : State} (hI : Inv M base size m Sl V E s) {o : Nat}
    (ho : Sl o) (hk : OpKeep M base o s s') (hr : wordsVal s'.mem base o M.n < m) {v : Fin m}
    (hv : toM m (2 ^ (64 * M.n)) (wordsVal s'.mem base o M.n) = v) :
    Inv M base size m Sl (o :: V) (Fun.update E o v) s' := by
  have hn := hI.scr.nowrap
  have hlo := hL.le o ho
  have hmo := hL.mo o ho
  have hto := hL.tmp o ho
  have hM := hI.mod
  have heq : ∀ x, Sl x → x ≠ o → wordsVal s'.mem base x M.n = wordsVal s.mem base x M.n :=
    fun x hx hxo => by
      have := hL.apart x o hx ho hxo
      have := hL.tmp x hx
      have := hL.le x hx
      exact opKeep_wordsVal hk (by omega_arith) (by omega_arith) (by omega_arith)
  refine ⟨⟨(hk.gpr _ (x0_not_clob' _)).trans hI.scr.x0, hk.wr ▸ hI.scr.wr, hn, hI.scr.enc⟩,
    ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep, ?_, hM.inv, hM.red, hM.call⟩, ?_, ?_, ?_⟩
  · have := hM.mo
    have := hM.sep
    rw [opKeep_wordsVal hk (by omega_arith) (by omega_arith) (by omega_arith)]
    exact hM.val
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ho
    · exact hI.sl x hx
  · intro x hx
    by_cases hxo : x = o
    · subst hxo; exact hr
    · rw [heq x (hI.sl x (List.mem_of_ne_of_mem hxo hx)) hxo]
      exact hI.lt x (List.mem_of_ne_of_mem hxo hx)
  · intro x hx
    by_cases hxo : x = o
    · subst hxo; rw [Fun.update_self]; exact hv
    · have hx' := List.mem_of_ne_of_mem hxo hx
      rw [heq x (hI.sl x hx') hxo, Fun.update_of_ne hxo]
      exact hI.val x hx'

/-- Multiplication dispatches squaring only for validated P-256 coefficients. -/
theorem mulOp_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkA M size m s.mem base) (hA : ModA M) {o a b : Nat} (ho : o + 8 * M.n ≤ size)
    (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size) (ho8 : o % 8 = 0) (ha8 : a % 8 = 0)
    (hb8 : b % 8 = 0) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (.block (opCode M (.mul o a b))) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n < m ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a M.n * wordsVal s.mem base b M.n % m := by
  rw [opCode]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl,hsup⟩ := h
    obtain ⟨hn,rfl⟩ := Mont.AArch64.P256Square.supported_mod hsup hM.red
    refine WP.mono (Mont.AArch64.P256Square.square_ok hs hn hM hA
      (by simpa only [hn] using ho) (by simpa only [hn] using hb) ho8 hb8
      (by simpa only [hn] using hB)) fun s' ⟨hk,hlt,he⟩ => ?_
    exact ⟨hk.toOpKeep hn, by simpa only [hn] using hlt, by rw [hn]; exact he⟩
  · exact mul_ok hs hM hA ho ha hb ho8 ha8 hb8 hB

/-- The modulus P-521's operations are for. -/
theorem P521.supported_mod {M : Mod} {m : Nat} (h : P521.supported M = true) (hr : M.ok m = true) :
    M.n = 9 ∧ m = Impl.Mont.AArch64.P521.prime := by
  simp only [P521.supported, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have hk := Mod.ok_red hr
  rw [h.1, h.2, show Red.ofModulus 9 Impl.Mont.AArch64.P521.prime =
    .friendly [.zero, .zero, .zero, .zero, .zero, .zero, .zero, .pow2 9, .zero] by decide +kernel] at hk
  simp only [Red.ok, Bool.and_eq_true, beq_iff_eq] at hk
  have hv := hk.1.2
  rw [show mwVal [.zero, .zero, .zero, .zero, .zero, .zero, .zero, .pow2 9, .zero] = 2 ^ 457 by decide +kernel] at hv
  have hp : Impl.Mont.AArch64.P521.prime = 2 ^ 64 * 2 ^ 457 - 1 := by decide +kernel
  have hm := hk.1.1.2
  rw [hp, hv]
  omega_using [hm]

theorem addOp_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkA M size m s.mem base) (hA : ModA M) {o a b : Nat}
    (ho : o+8*M.n ≤ size) (ha : a+8*M.n ≤ size) (hb : b+8*M.n ≤ size)
    (ho8 : o%8 = 0) (ha8 : a%8 = 0) (hb8 : b%8 = 0)
    (hAlt : wordsVal s.mem base a M.n < m) (hBlt : wordsVal s.mem base b M.n < m) :
    WP isa (.block (opCode M (.add o a b))) s fun t => OpKeep M base o s t ∧
      wordsVal t.mem base o M.n = (wordsVal s.mem base a M.n+wordsVal s.mem base b M.n)%m := by
  rw [opCode]
  split
  · rename_i h
    obtain ⟨hn,hm⟩ := P521.supported_mod h hM.red
    simp only [hn, hm] at ho ha hb hAlt hBlt ⊢
    exact WP.mono (Mont.AArch64.P521.add_ok hs ho ha hb ho8 ha8 hb8 hAlt hBlt) fun t ⟨hk,he⟩ => ⟨Mont.AArch64.P521.toOpKeep hn hk,he⟩
  · exact add_ok hs hM hA ho ha hb ho8 ha8 hb8 (by omega_arith)

theorem subOp_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkA M size m s.mem base) (hMA : ModA M) {o a b : Nat}
    (ho : o+8*M.n ≤ size) (ha : a+8*M.n ≤ size) (hb : b+8*M.n ≤ size)
    (ho8 : o%8 = 0) (ha8 : a%8 = 0) (hb8 : b%8 = 0)
    (hA : wordsVal s.mem base a M.n < m) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (.block (opCode M (.sub o a b))) s fun t => OpKeep M base o s t ∧
      wordsVal t.mem base o M.n = (wordsVal s.mem base a M.n+m-wordsVal s.mem base b M.n)%m := by
  rw [opCode]
  split
  · rename_i h
    obtain ⟨hn,hm⟩ := P521.supported_mod h hM.red
    simp only [hn, hm] at ho ha hb hA hB ⊢
    exact WP.mono (Mont.AArch64.P521.sub_ok hs ho ha hb ho8 ha8 hb8 hA hB) fun t ⟨hk,he⟩ => ⟨Mont.AArch64.P521.toOpKeep hn hk,he⟩
  · exact sub_ok hs hM hMA ho ha hb ho8 ha8 hb8 hA hB

/-- Hand-composed negation blocks use the general subtraction directly. -/
theorem subRaw_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl) (hAl : Aligned M Sl) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s) {o a b : Nat}
    (hS : ∀ x ∈ (FOp.sub o a b).out::(FOp.sub o a b).ins, Sl x)
    (hR : ∀ x ∈ (FOp.sub o a b).ins, x ∈ V) :
    WP isa (.block (VG.Impl.Mont.AArch64.sub M o a b)) s fun t =>
      OpKeep M base o s t ∧ Inv M base size m Sl (o::V) ((FOp.sub o a b).run E) t := by
  simp only [FOp.out,FOp.ins,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at hS hR
  have hA := hI.lt a hR.1
  have hB := hI.lt b hR.2
  refine WP.mono (sub_ok hI.scr hI.mod hAl.mod (hL.le o hS.1) (hL.le a hS.2.1)
    (hL.le b hS.2.2) (hAl.sl o hS.1) (hAl.sl a hS.2.1) (hAl.sl b hS.2.2) hA hB)
    fun t ⟨hk,he⟩ => ⟨hk,hI.update hL hS.1 hk ?_ ?_⟩
  · rw [he]; exact Nat.mod_lt _ (by omega_arith)
  · rw [he,toM_sub (by omega_arith),hI.val a hR.1,hI.val b hR.2]

/-- One operation. -/
theorem fop_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s) {op : FOp} (hS : ∀ x ∈ op.out :: op.ins, Sl x)
    (hR : ∀ x ∈ op.ins, x ∈ V) :
    WP isa (.block (opCode M op)) s fun s' =>
      OpKeep M base op.out s s' ∧ Inv M base size m Sl (op.out :: V) (op.run E) s' := by
  cases op with
  | mul o a b =>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hS hR
    refine WP.mono (mulOp_ok hI.scr hI.mod hAl.mod (hL.le o hS.1) (hL.le a hS.2.1) (hL.le b hS.2.2)
      (hAl.sl o hS.1) (hAl.sl a hS.2.1) (hAl.sl b hS.2.2) (hI.lt b hR.2)) fun s' ⟨hk, hlt, heq⟩ => ⟨hk, hI.update hL hS.1 hk hlt ?_⟩
    rw [toM_mul hm heq, hI.val a hR.1, hI.val b hR.2]
  | add o a b =>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hS hR
    have hA := hI.lt a hR.1
    have hB := hI.lt b hR.2
    refine WP.mono (addOp_ok hI.scr hI.mod hAl.mod (hL.le o hS.1) (hL.le a hS.2.1) (hL.le b hS.2.2)
      (hAl.sl o hS.1) (hAl.sl a hS.2.1) (hAl.sl b hS.2.2) hA hB) fun s' ⟨hk, heq⟩ => ⟨hk, hI.update hL hS.1 hk ?_ ?_⟩
    · rw [heq]; exact Nat.mod_lt _ (by omega_arith)
    · rw [heq, toM_add, hI.val a hR.1, hI.val b hR.2]
  | sub o a b =>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hS hR
    have hA := hI.lt a hR.1
    have hB := hI.lt b hR.2
    refine WP.mono (subOp_ok hI.scr hI.mod hAl.mod (hL.le o hS.1) (hL.le a hS.2.1) (hL.le b hS.2.2)
      (hAl.sl o hS.1) (hAl.sl a hS.2.1) (hAl.sl b hS.2.2) hA hB)
      fun s' ⟨hk, heq⟩ => ⟨hk, hI.update hL hS.1 hk ?_ ?_⟩
    · rw [heq]; exact Nat.mod_lt _ (by omega_arith)
    · rw [heq, toM_sub (by omega_arith), hI.val a hR.1, hI.val b hR.2]

theorem fprog_cons (M : Mod) (op : FOp) (ops : List FOp) :
    fprog M (op :: ops) = opCode M op ++ fprog M ops := rfl

/-- A field program. -/
theorem fprog_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) :
    ∀ (ops : List FOp) {V : List Nat} {E : Nat → Fin m} {s : State},
      Inv M base size m Sl V E s → (∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) →
      readsOk ops V = true →
      WP isa (.block (fprog M ops)) s fun s' => ProgKeep M base (ops.map FOp.out) s s' ∧
        Inv M base size m Sl (validAfter ops V) (runOps ops E) s'
  | [], _, _, s, hI, _, _ => WP.block_nil ⟨ProgKeep.refl _ _ _ s, hI⟩
  | op :: ops, V, E, s, hI, hS, hR => by
    simp only [readsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR
    rw [fprog_cons, WP.block_append_iff]
    refine WP.mono (fop_ok hL hAl hm hI (hS op (List.mem_cons_self ..)) hR.1) fun s₁ ⟨k₁, I₁⟩ => ?_
    refine WP.mono (fprog_ok hL hAl hm ops I₁ (fun op' h => hS op' (List.mem_cons_of_mem _ h)) hR.2)
      fun s₂ ⟨k₂, I₂⟩ => ⟨⟨fun r hr => (k₂.gpr r hr).trans (k₁.gpr r hr), k₂.rd.trans k₁.rd,
        k₂.wr.trans k₁.wr, k₂.sp.trans k₁.sp, fun x hx ht => ?_⟩, I₂⟩
    rw [List.map_cons] at hx
    rw [k₂.mem x (fun w hw => hx w (List.mem_cons_of_mem _ hw)) ht,
      k₁.mem x (hx _ (List.mem_cons_self ..)) ht]

set_option exponentiation.threshold 1024 in
/-- One operation, a call for a product modulo a modulus whose products are
calls. -/
theorem opProg_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s) {op : FOp} (hS : ∀ x ∈ op.out :: op.ins, Sl x)
    (hLow : Low M (op.out :: op.ins)) (hR : ∀ x ∈ op.ins, x ∈ V) :
    WP isa (opProg M op) s fun s' =>
      OpKeep M base op.out s s' ∧ Inv M base size m Sl (op.out :: V) (op.run E) s' := by
  cases op with
  | mul o a b =>
    cases hc : Mont.callOf M with
    | none =>
      simp only [opProg, hc]
      exact fop_ok hL hAl hm hI hS hR
    | some c =>
      obtain ⟨f, m'⟩ := c
      simp only [opProg, hc]
      have hH := hAl.call f m' hc
      have hown : ∀ x ∈ FOp.out (.mul o a b) :: FOp.ins (.mul o a b), x + 8 * M.n ≤ Mont.own M.n :=
        hLow.resolve_left (by rw [hc]; simp)
      have ht : M.tmp = Mont.moAt M.n := by
        rw [Mont.callOf] at hc; split at hc
        · rename_i h; exact h
        · cases hc
      obtain rfl := hI.mod.call f m' hc
      simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hS hR
      simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hown
      by_cases hsq : (a == b && sparseOk M.n m') = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hsq
        obtain ⟨rfl, hsp⟩ := hsq
        obtain ⟨hn6, hm'⟩ := Mont.sparseOk_eq hsp
        subst hm'
        simp only [hsp, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        refine WP.mono (Mont.sqrCall_ok hI.scr hI.mod hn6 ht hown.1 hown.2.1 (hI.lt a hR.1))
          fun s' ⟨hk, hlt, heq⟩ => ⟨hk, hI.update hL hS.1 hk hlt ?_⟩
        rw [toM_mul hm heq, hI.val a hR.1]
      · simp only [Bool.not_eq_true] at hsq
        simp only [hsq, Bool.false_eq_true, ↓reduceIte]
        by_cases hf : P521.isField M.n m' = true
        · simp only [hf, ↓reduceIte]
          refine WP.mono (Mont.fieldCall521_ok hI.scr hI.mod hf ht hown.1 hown.2.1 hown.2.2 (hI.lt a hR.1) (hI.lt b hR.2))
            fun s' ⟨hk, hlt, heq⟩ => ⟨hk, hI.update hL hS.1 hk hlt ?_⟩
          rw [toM_mul hm heq, hI.val a hR.1, hI.val b hR.2]
        · simp only [Bool.not_eq_true] at hf
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          refine WP.mono (Mont.mulCall_ok hI.scr hI.mod hH ht hown.1 hown.2.1 hown.2.2
            (hI.lt b hR.2)) fun s' ⟨hk, hlt, heq⟩ => ⟨hk, hI.update hL hS.1 hk hlt ?_⟩
          rw [toM_mul hm heq, hI.val a hR.1, hI.val b hR.2]
  | add o a b => exact fop_ok hL hAl hm hI hS hR
  | sub o a b => exact fop_ok hL hAl hm hI hS hR

/-- A sequence of codes of field operations, each right on its own. -/
theorem progs_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} {code : FOp → Prog isa}
    {Ok : FOp → Prop} (hc : ∀ (op : FOp) {V : List Nat} {E : Nat → Fin m} {s : State}, Ok op →
      Inv M base size m Sl V E s → (∀ x ∈ op.out :: op.ins, Sl x) → (∀ x ∈ op.ins, x ∈ V) →
      WP isa (code op) s fun s' =>
        OpKeep M base op.out s s' ∧ Inv M base size m Sl (op.out :: V) (op.run E) s') :
    ∀ (ops : List FOp) {V : List Nat} {E : Nat → Fin m} {s : State},
      Inv M base size m Sl V E s → (∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) →
      (∀ op ∈ ops, Ok op) → readsOk ops V = true →
      WP isa (progs (ops.map code)) s fun s' => ProgKeep M base (ops.map FOp.out) s s' ∧
        Inv M base size m Sl (validAfter ops V) (runOps ops E) s'
  | [], _, _, s, hI, _, _, _ => WP.block_nil ⟨ProgKeep.refl _ _ _ s, hI⟩
  | [op], V, E, s, hI, hS, hLo, hR => by
    simp only [readsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR
    refine WP.mono (hc op (hLo op (List.mem_cons_self ..)) hI (hS op (List.mem_cons_self ..))
      hR.1) fun s₁ ⟨k₁, I₁⟩ =>
      ⟨⟨k₁.gpr, k₁.rd, k₁.wr, k₁.sp, fun x hx ht => k₁.mem x (hx _ (List.mem_cons_self ..)) ht⟩, I₁⟩
  | op :: op' :: ops, V, E, s, hI, hS, hLo, hR => by
    rw [readsOk, Bool.and_eq_true, List.all_eq_true] at hR
    simp only [decide_eq_true_eq] at hR
    show WP isa (.seq (code op) (progs ((op' :: ops).map code))) s _
    refine WP.seq (WP.mono (hc op (hLo op (List.mem_cons_self ..)) hI (hS op (List.mem_cons_self ..))
      hR.1) fun s₁ ⟨k₁, I₁⟩ => ?_)
    refine WP.mono (progs_ok hc (op' :: ops) I₁ (fun op'' h => hS op'' (List.mem_cons_of_mem _ h))
      (fun op'' h => hLo op'' (List.mem_cons_of_mem _ h)) hR.2)
      fun s₂ ⟨k₂, I₂⟩ => ⟨⟨fun r hr => (k₂.gpr r hr).trans (k₁.gpr r hr), k₂.rd.trans k₁.rd,
        k₂.wr.trans k₁.wr, k₂.sp.trans k₁.sp, fun x hx ht => ?_⟩, I₂⟩
    rw [List.map_cons] at hx
    rw [k₂.mem x (fun w hw => hx w (List.mem_cons_of_mem _ hw)) ht,
      k₁.mem x (hx _ (List.mem_cons_self ..)) ht]

/-- A field program, a call for each product modulo a modulus whose products
are calls. -/
private theorem opProgs_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) (ops : List FOp) {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x)
    (hLo : ∀ op ∈ ops, Low M (op.out :: op.ins)) (hR : readsOk ops V = true) :
    WP isa (progs (ops.map (opProg M))) s fun s' => ProgKeep M base (ops.map FOp.out) s s' ∧
      Inv M base size m Sl (validAfter ops V) (runOps ops E) s' :=
  progs_ok (Ok := fun op => Low M (op.out :: op.ins))
    (fun _ {_ _ _} hLow hI hS hR => opProg_ok hL hAl hm hI hS hLow hR) ops hI hS hLo hR

private theorem Inv.of_same_mem {M : Mod} {base : Addr} {size m : Nat} [NeZero m]
    {Sl : Nat → Prop} {V : List Nat} {E : Nat → Fin m} {s t : State}
    (h : Inv M base size m Sl V E s) (hs : Scr t base size) (hm : t.mem = s.mem) :
    Inv M base size m Sl V E t :=
  ⟨hs, hm ▸ h.mod, h.sl, fun x hx => hm ▸ h.lt x hx, fun x hx => hm ▸ h.val x hx⟩

/-! ## Programs whose products are calls of the field's shared product -/

open VG.Proof.Ed25519.AArch64 (Keeps read_x)

private abbrev NoVec (is : List Instr) : Prop := ∀ i ∈ is, vdstOf i = none

private theorem NoVec.append {a b : List Instr} (ha : NoVec a) (hb : NoVec b) : NoVec (a ++ b) :=
  List.forall_mem_append.mpr ⟨ha, hb⟩

private theorem loads_novec : ∀ (ts : List Reg) (a : Nat), NoVec (loads ts a)
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | _ :: ts, _ => List.forall_mem_cons.mpr ⟨rfl, loads_novec ts _⟩

private theorem stores_novec : ∀ (ts : List Reg) (a : Nat), NoVec (stores ts a)
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | _ :: ts, _ => List.forall_mem_cons.mpr ⟨rfl, stores_novec ts _⟩

private theorem chain_novec {op op' : Reg → Reg → Reg → Instr} (h : ∀ d n k, vdstOf (op d n k) = none)
    (h' : ∀ d n k, vdstOf (op' d n k) = none) : ∀ (ts : List Reg) (b : Nat), NoVec (chain op op' ts b)
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | _ :: ts, _ => List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_cons.mpr ⟨h _ _ _, chain_novec h' h' ts _⟩⟩

private theorem diffsR_novec : ∀ (f : Bool) (ts ds : List Reg) (mo : Nat), NoVec (diffsR f ts ds mo)
  | _, [], _, _ => fun _ h => absurd h (by simp [diffsR])
  | _, _ :: _, [], _ => fun _ h => absurd h (by simp [diffsR])
  | f, _ :: ts, _ :: ds, _ => List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_cons.mpr
      ⟨by cases f <;> rfl, diffsR_novec false ts ds _⟩⟩

private theorem selectsR_novec : ∀ (ts ds : List Reg), NoVec (selectsR ts ds)
  | [], _ => fun _ h => absurd h (by simp [selectsR])
  | _ :: _, [] => fun _ h => absurd h (by simp [selectsR])
  | _ :: ts, _ :: ds => List.forall_mem_cons.mpr ⟨rfl, selectsR_novec ts ds⟩

private theorem addMasked_novec : ∀ (f : Bool) (ts : List Reg) (mo : Nat), NoVec (addMasked f ts mo)
  | _, [], _ => fun _ h => absurd h (by simp [addMasked])
  | f, _ :: ts, _ => List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_cons.mpr
      ⟨by cases f <;> rfl, addMasked_novec false ts _⟩⟩⟩

private theorem add_novec (M : Mod) (o a b : Nat) : NoVec (Impl.Mont.AArch64.add M o a b) := by
  unfold Impl.Mont.AArch64.add csubR
  refine List.forall_mem_cons.mpr ⟨rfl, ?_⟩
  exact (((loads_novec _ _).append (chain_novec (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _)).append
    (by simp [NoVec, vdstOf])).append (((diffsR_novec _ _ _ _).append (by simp [NoVec, vdstOf])).append
      (selectsR_novec _ _)) |>.append (stores_novec _ _)

private theorem sub_novec (M : Mod) (o a b : Nat) : NoVec (Impl.Mont.AArch64.sub M o a b) := by
  unfold Impl.Mont.AArch64.sub
  refine List.forall_mem_cons.mpr ⟨rfl, ?_⟩
  exact ((((loads_novec _ _).append (chain_novec (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _)).append
    (by simp [NoVec, vdstOf])).append (addMasked_novec _ _ _)).append (stores_novec _ _)

/-- What the products' calls need of the registers they take the pointers in. -/
private structure ProdRegs (n : Nat) : Prop where
  n10 : n < 10
  pa : PtrOk n (prodA n)
  pb : PtrOk n (prodB n)
  po : prodO n ∉ clob n
  oa : prodO n ≠ prodA n
  ob : prodO n ≠ prodB n
  ab : prodA n ≠ prodB n
  ms : MsOk n (prodM n)
  msn : (prodM n).length ≤ n
  msd : (prodM n).Nodup
  mso : prodO n ∉ prodM n
  msa : prodA n ∉ prodM n
  msb : prodB n ∉ prodM n
  msk : ∀ r ∈ prodM n, r ∈ clob n ∨ r ∈ (prodKept n).map Prod.fst
  x0 : Reg.x0 ∉ (prodKept n).map Prod.fst
  x30m : Reg.x30 ∉ prodM n
  x30 : Reg.x30 ∉ clob n
  link : ∀ r ∈ [prodO n, prodA n, prodB n, .x0], r ∉ linkRegs
  lane : ∀ k ∈ prodKept n, k.2.2 < 2
  lanes : ((prodKept n).map fun k => (k.2.1, k.2.2)).Nodup
  regs : ((prodKept n).map Prod.fst).Nodup

private theorem msPtr_of {n : Nat} (h : ∀ r ∈ prodM n, r ∉ [Reg.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x16, .x17] ∧ r ∉ acc n) :
    ∀ r ∈ prodM n, PtrOk n r := fun r hr => ⟨(h r hr).1, (h r hr).2⟩

private theorem prodRegs : ∀ P ∈ prodFields, ProdRegs P.n := by
  intro P hP
  simp only [prodFields, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact { pa := ⟨by decide, by decide⟩, pb := ⟨by decide, by decide⟩, ms := ⟨msPtr_of (by decide), by decide⟩
            n10 := by decide, po := by decide, oa := by decide, ob := by decide
            ab := by decide, msn := by decide, msd := by decide, mso := by decide
            msa := by decide, msb := by decide, msk := by decide, x0 := by decide
            x30m := by decide, x30 := by decide, link := by decide, lane := by decide
            lanes := by decide, regs := by decide }

private theorem prodBody_novec {P : ProdField} (hP : P ∈ prodFields) :
    ∀ i ∈ instrs (prodBody P), vdstOf i = none := by
  have h : ∀ P ∈ prodFields, (prodBody P).allInstrs (fun i => vdstOf i == none) = true := by
    simp only [prodFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> lit_decide
  have h := h P hP
  rw [Code.allInstrs_eq, List.all_eq_true] at h
  exact fun i hi => by simpa using h i hi

private theorem prodLayout_eq {M : Mod} {P : ProdField} (h : prodLayout M P = true) :
    ∃ t, M = prodMod P t := by
  refine ⟨M.tmp, ?_⟩
  cases M
  rename_i n mo tmp minv red tight adx sparse inl fnN fnMod fn
  cases red <;> cases fnMod <;> cases fn <;> simp_all [prodLayout, prodMod, Bool.and_eq_true]

theorem prodField_eq {M : Mod} {P : ProdField} (h : prodField? M = some P) :
    P ∈ prodFields ∧ ∃ t, M = prodMod P t :=
  ⟨List.mem_of_find?_eq_some h, prodLayout_eq (List.find?_some h)⟩

/-- What a program of calls of the shared product keeps: `ProgKeep`'s, but the
registers `prodKept`, and the lanes they are kept in. -/
private structure SharedKeep (M : Mod) (base : Addr) (W : List Nat) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ clob M.n → r ∉ (prodKept M.n).map Prod.fst → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  mem : ∀ x, (∀ w ∈ W, ofs base x < w ∨ w + 8 * M.n ≤ ofs base x) →
    (ofs base x < M.tmp ∨ M.tmp + 8 * M.n ≤ ofs base x) → s'.mem x = s.mem x
  v30 : s'.v .v30 = s.v .v30
  v31 : s'.v .v31 = s.v .v31
  v27 : s'.v .v27 = s.v .v27
  held : ∀ r ∈ prodHeld M.n, s'.gpr r = s.gpr r

private theorem SharedKeep.trans {M : Mod} {base : Addr} {w : Nat} {W : List Nat} {s s' s'' : State}
    (h : SharedKeep M base [w] s s') (k : SharedKeep M base W s' s'') : SharedKeep M base (w :: W) s s'' :=
  ⟨fun r hr hk => (k.gpr r hr hk).trans (h.gpr r hr hk), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp,
    fun x hx ht => (k.mem x (fun w hw => hx w (List.mem_cons_of_mem _ hw)) ht).trans
      (h.mem x (fun w hw => hx w (List.mem_singleton.mp hw ▸ List.mem_cons_self ..)) ht),
    k.v30.trans h.v30, k.v31.trans h.v31, k.v27.trans h.v27, fun r hr => (k.held r hr).trans (h.held r hr)⟩

/-- The registers of `prodLoad` hold the words of `m`, and `minv`. -/
private def Held (P : ProdField) (m : Nat) (s : State) : Prop :=
  P.n = 4 → s.gpr .x6 = BitVec.ofNat 64 P.minv ∧
    ∀ j r, (prodM P.n)[j]? = some r → (s.gpr r).toNat = m / 2 ^ (64 * j) % 2 ^ 64

private theorem Held.keep {P : ProdField} {m : Nat} {s t : State} (h : Held P m s)
    (hk : ∀ r ∈ prodHeld P.n, t.gpr r = s.gpr r) : Held P m t := fun h4 =>
  have e : prodHeld P.n = .x6 :: prodM P.n := by rw [prodHeld, ite_eq_left_of_eq_true _ _ (eq_true h4)]
  ⟨(hk _ (by rw [e]; simp)).trans (h h4).1, fun j r hj => by
    rw [hk r (by rw [e]; exact List.mem_cons_of_mem _ (List.mem_of_getElem? hj))]; exact (h h4).2 j r hj⟩

private theorem const64_novec (r : Reg) (v : BitVec 64) : ∀ i ∈ const64 r v, vdstOf i = none := by
  have mk : ∀ k, ∀ i ∈ movkNz r v k, vdstOf i = none := fun k i hi => by
    unfold movkNz at hi
    split at hi
    · exact absurd hi List.not_mem_nil
    · rw [List.mem_singleton] at hi; subst hi; rfl
  intro i hi
  unfold const64 at hi
  repeat' split at hi
  all_goals simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
  · rcases hi with rfl | (hi | hi) | hi <;> first | rfl | exact mk _ _ hi
  · rcases hi with rfl | hi | hi <;> first | rfl | exact mk _ _ hi
  · rcases hi with rfl | hi <;> first | rfl | exact mk _ _ hi
  · subst hi; rfl

private theorem prodLoad_ok {P : ProdField} {size m : Nat} {s : State} {base : Addr} {tmp : Nat} (hs : Scr s base size)
    (hM : ModOkA (prodMod P tmp) size m s.mem base) (hA : ModA (prodMod P tmp)) :
    WP isa (.block (prodLoad P)) s fun t => Held P m t ∧ Keeps (prodHeld P.n) s t ∧ t.v = s.v := by
  unfold prodLoad
  split
  · next h4 =>
    have nv : ∀ i ∈ loadsR .x0 (prodM P.n) P.mo ++ const64 .x6 (BitVec.ofNat 64 P.minv), vdstOf i = none := by
      refine List.forall_mem_append.mpr ⟨?_, const64_novec _ _⟩
      rw [h4]
      simp [prodM, loadsR, vdstOf]
    have hmo : P.mo + 8 * P.n ≤ size := hM.mo
    refine WP.mono (Mont.WP.block_novec nv (Q := fun t => Held P m t ∧ Keeps (prodHeld P.n) s t) ?_)
      fun t ⟨⟨h, k⟩, v⟩ => ⟨h, k, v⟩
    rw [WP.block_append_iff]
    refine WP.mono (loadsEach_ok (prodM P.n) hs.ptr (a := P.mo) (by rw [h4] at hmo ⊢; exact hmo) hA.mo
      (by rw [h4]; decide) (by rw [h4]; decide)) fun s₁ ⟨l₁, k₁⟩ => ?_
    refine WP.mono (const64_ok s₁ .x6 _) fun t ⟨e, k⟩ => ⟨fun _ => ⟨e, fun j r hj => ?_⟩, ?_⟩
    · have hr := List.mem_of_getElem? hj
      have h6 : r ≠ .x6 := by
        rw [h4] at hr
        exact (by decide : ∀ r ∈ prodM 4, r ≠ Reg.x6) r hr
      have hj4 : j < P.n := by
        obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hj
        rw [h4] at hl ⊢; exact hl
      rw [k.gpr r (by simpa using h6), l₁ j r hj, ← hM.val]
      exact (wordsVal_word hj4).symm
    · rw [show prodHeld P.n = .x6 :: prodM P.n by rw [prodHeld, ite_eq_left_of_eq_true _ _ (eq_true h4)]]
      exact (k₁.mono fun _ h => List.mem_cons_of_mem _ h).trans (k.mono fun _ h => by
        rw [List.mem_singleton] at h; rw [h]; exact List.mem_cons_self)
  · next h4 =>
    exact WP.block_nil ⟨fun h => absurd h h4, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem held_apart : ∀ r ∈ Reg.x6 :: prodM 4, r ∉ linkRegs ∧ r ∉ [prodO 4, prodA 4, prodB 4] := by decide

private theorem prodBody_held {P : ProdField} (hP : P ∈ prodFields) :
    ∀ r ∈ prodHeld P.n, ∀ i ∈ instrs (prodBody P), clobbers i r = false := by
  have h : ∀ P ∈ prodFields, (prodHeld P.n).all (fun r => (prodBody P).allInstrs (fun i => !clobbers i r)) = true := by
    simp only [prodFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> lit_decide
  intro r hr i hi
  have h := List.all_eq_true.mp (h P hP) r hr
  rw [Code.allInstrs_eq, List.all_eq_true] at h
  simpa using h i hi

/-- The sums and differences of four words write none of the registers of `prodLoad`. -/
private theorem opCode_held {M : Mod} : ∀ op : FOp, (∀ o a b, op ≠ .mul o a b) →
    ∀ r ∈ prodHeld M.n, ∀ i ∈ opCode M op, clobbers i r = false := by
  intro op hop r hr i hi
  unfold prodHeld at hr
  split at hr
  · next h4 =>
    have h : (opCode M op).all (fun i => [Reg.x6, .x14, .x15, .x24, .x25].all fun r => !clobbers i r) = true := by
      cases M
      dsimp only at h4
      subst h4
      cases op with
      | mul o a b => exact absurd rfl (hop o a b)
      | add o a b => rfl
      | sub o a b => rfl
    rw [h4] at hr
    have := List.all_eq_true.mp (List.all_eq_true.mp h i hi) r hr
    simpa using this
  · exact absurd hr List.not_mem_nil

private theorem prodPtrs_ok {n : Nat} (R : ProdRegs n) {o a b : Nat} (ho : o < 4096) (ha : a < 4096) (hb : b < 4096)
    (s : State) :
    WP isa (.block [.addImm .x (prodO n) .x0 o, .addImm .x (prodA n) .x0 a, .addImm .x (prodB n) .x0 b]) s fun t =>
      t.gpr (prodO n) = off (s.gpr .x0) o ∧ t.gpr (prodA n) = off (s.gpr .x0) a ∧
      t.gpr (prodB n) = off (s.gpr .x0) b ∧ Keeps [prodO n, prodA n, prodB n] s t ∧ t.v = s.v := by
  have hx : ∀ r ∈ [prodO n, prodA n, prodB n], Reg.x0 ≠ r := fun r hr h => R.x0 (by
    subst h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> simp [prodKept, ← h])
  have h0 := hx _ List.mem_cons_self
  have h1 := hx (prodA n) (by simp)
  apply WP.of_runBlock
  simp only [runBlock_cons, exec_addImm_x ho, exec_addImm_x ha, exec_addImm_x hb, runStep_some, runBlock_nil,
    read_x, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left', RegUpd.gpr_write_of_ne _ _ _ h0,
    RegUpd.gpr_write_of_ne _ _ _ h1, RegUpd.gpr_write_self, RegUpd.gpr_write_of_ne _ _ _ R.oa,
    RegUpd.gpr_write_of_ne _ _ _ R.ob, RegUpd.gpr_write_of_ne _ _ _ R.ab]
  refine ⟨trivial, trivial, trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [RegUpd.gpr_write_of_ne _ _ _ hr.2.2, RegUpd.gpr_write_of_ne _ _ _ hr.2.1,
    RegUpd.gpr_write_of_ne _ _ _ hr.1]

/-- A call of a function that takes the pointers, changes `clob` and writes `[o]`. -/
private theorem sharedCall_ok {P : ProdField} (hP : P ∈ prodFields) {tmp : Nat} {base : Addr} {size m : Nat}
    {s : State} (hs₀ : Scr s base size) {o a b : Nat} (ho : o < 4096) (ha : a < 4096) (hb : b < 4096)
    (lo : o + 8 * P.n ≤ size) (la : a + 8 * P.n ≤ size) (lb : b + 8 * P.n ≤ size) (n0 : 0 < P.n)
    (hH : Held P m s) {f : String} {c : Prog isa} (nv : ∀ i ∈ instrs c, vdstOf i = none)
    (nh : ∀ r ∈ prodHeld P.n, ∀ i ∈ instrs c, clobbers i r = false) {V : Nat → Prop}
    (body : ∀ q, Scr q base size → q.mem = s.mem → Held P m q → Ptr q (prodA P.n) (off base a) (8 * P.n) →
      Ptr q (prodB P.n) (off base b) (8 * P.n) → PtrW q (prodO P.n) (off base o) (8 * P.n) →
      (∀ x, wordsVal q.mem (off base x) 0 P.n = wordsVal s.mem base x P.n) →
      WP isa c q fun t => OpKeepRegs P.n (prodM P.n) (off base o) 0 q t ∧ V (wordsVal t.mem (off base o) 0 P.n)) :
    WP isa (.seq (.block [.addImm .x (prodO P.n) .x0 o, .addImm .x (prodA P.n) .x0 a, .addImm .x (prodB P.n) .x0 b])
      (.call f c)) s fun t => SharedKeep (prodMod P tmp) base [o] s t ∧ V (wordsVal t.mem base o P.n) := by
  have R := prodRegs P hP
  have hsz : size ≤ 32768 := hs₀.enc
  have hnw := hs₀.nowrap
  refine WP.seq (WP.mono (prodPtrs_ok R ho ha hb s) fun q ⟨qo, qa, qb, kq, qv⟩ => ?_)
  rw [hs₀.x0] at qo qa qb
  have link : ∀ r ∈ [prodO P.n, prodA P.n, prodB P.n, Reg.x0], q.callEntry.gpr r = q.gpr r :=
    fun r hr => State.callEntry_gpr q (R.link r hr)
  have hx0 : Reg.x0 ∉ [prodO P.n, prodA P.n, prodB P.n] := fun h => R.x0 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> simp [prodKept, ← h])
  have hs : Scr q.callEntry base size :=
    ⟨(link .x0 (by simp)).trans ((kq.gpr _ hx0).trans hs₀.x0), by
      rw [State.callEntry_wr, kq.wr]; exact hs₀.wr, hnw, hsz⟩
  have hmem : q.callEntry.mem = s.mem := kq.mem
  have ptr : ∀ {d e : Nat}, d + 8 ≤ 8 * P.n → e + 8 * P.n ≤ size →
      InRegions (q.callEntry.rd ++ q.callEntry.wr) (off base e + BitVec.ofNat 64 d) 8 := fun {d e} hd he => by
    show InRegions _ (off (off base e) d) 8
    rw [Mont.off_off]
    have := hs.ld (d := e + d) (by omega_using [hd, he])
    rwa [hs.x0] at this
  have hpa : Ptr q.callEntry (prodA P.n) (off base a) (8 * P.n) :=
    ⟨(link _ (by simp)).trans qa, fun d hd => ptr hd la, by omega_using [la, hsz]⟩
  have hpb : Ptr q.callEntry (prodB P.n) (off base b) (8 * P.n) :=
    ⟨(link _ (by simp)).trans qb, fun d hd => ptr hd lb, by omega_using [lb, hsz]⟩
  have hpo : PtrW q.callEntry (prodO P.n) (off base o) (8 * P.n) := by
    refine ⟨(link _ (by simp)).trans qo, fun d hd => ?_, by omega_using [lo, hsz], ?_⟩
    · show InRegions _ (off (off base o) d) 8
      rw [Mont.off_off]
      have := hs.st (d := o + d) (by omega_using [lo, hd])
      rwa [hs.x0] at this
    · simp only [off]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [lo, hsz]),
        Nat.mod_eq_of_lt (by omega_using [hnw, lo, n0])]
      omega_using [hnw, lo]
  have ev : ∀ x, wordsVal q.callEntry.mem (off base x) 0 P.n = wordsVal s.mem base x P.n := fun x => by
    rw [Mont.wordsVal_off, Nat.add_zero, hmem]
  have keep : ∀ r ∈ prodHeld P.n, q.callEntry.gpr r = s.gpr r := fun r hr => by
    have hr' := hr
    unfold prodHeld at hr'
    split at hr'
    · next h4 =>
      rw [h4] at hr'
      have h : r ∉ linkRegs ∧ r ∉ [prodO 4, prodA 4, prodB 4] := held_apart r hr'
      rw [State.callEntry_gpr q h.1, kq.gpr r (by rw [h4]; exact h.2)]
    · exact absurd hr' List.not_mem_nil
  obtain ⟨tr, t, et, kt, lt⟩ := body q.callEntry hs hmem (hH.keep keep) hpa hpb hpo ev
  have vec : ∀ r, t.v r = s.v r := fun r => by
    rw [Exec.vec (fun i hi => vclobbers_of_none (nv i hi) r) et, State.callEntry_v, qv]
  have ret : isa.ret q.callEntry t = some t := by
    simp only [isa, VG.AArch64.ret, kt.gpr _ R.x30 R.x30m, ite_true]
  have out : Outside base o (8 * P.n) s.mem t.mem := by
    have h : Outside (off base o) 0 (8 * P.n) q.callEntry.mem t.mem := kt.mem
    rw [hmem] at h
    exact Mont.Outside.of_off h (by omega_using [lo, hsz])
  have val : wordsVal t.mem (off base o) 0 P.n = wordsVal t.mem base o P.n := by
    rw [Mont.wordsVal_off, Nat.add_zero]
  rw [val] at lt
  have rd : t.rd = s.rd := kt.rd.trans kq.rd
  have wr : t.wr = s.wr := kt.wr.trans kq.wr
  have sp : t.sp = s.sp := kt.sp.trans kq.sp
  refine ⟨_, t, Exec.call (call_callEntry q) et ret, ⟨fun r hr hk => ?_, rd, wr, sp, fun x hx _ => ?_, vec _, vec _, vec _,
    fun r hr => ?_⟩, lt⟩
  · change r ∉ clob P.n at hr
    change r ∉ (prodKept P.n).map Prod.fst at hk
    have hk' : r ≠ .x30 ∧ r ≠ prodO P.n ∧ r ≠ prodA P.n ∧ r ≠ prodB P.n := by
      simp only [prodKept, List.map_append, List.mem_append, not_or] at hk
      simpa using hk.1
    rw [kt.gpr r hr (fun h => (R.msk r h).elim hr hk), State.callEntry_gpr q (by
      simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hr (h ▸ (by simp [clob])), fun h => hr (h ▸ (by simp [clob])), hk'.1⟩),
      kq.gpr r (by simp [hk'.2.1, hk'.2.2.1, hk'.2.2.2])]
  · exact out x (hx o (List.mem_singleton_self _))
  · change r ∈ prodHeld P.n at hr
    have hr' := hr
    unfold prodHeld at hr'
    split at hr'
    · next h4 =>
      rw [h4] at hr'
      have h : r ∉ linkRegs ∧ r ∉ [prodO 4, prodA 4, prodB 4] := held_apart r hr'
      rw [Exec.gpr (fun i hi => nh r hr i hi) et (.inr h.1), State.callEntry_gpr q h.1,
        kq.gpr r (by rw [h4]; exact h.2)]
    · exact absurd hr' List.not_mem_nil

/-- A call of the shared product, whatever its first factor. -/
private theorem prodCallRaw_ok {P : ProdField} (hP : P ∈ prodFields) {tmp : Nat} {base : Addr} {size m : Nat}
    {s : State} (hs₀ : Scr s base size) (hM : ModOkA (prodMod P tmp) size m s.mem base)
    (hA : ModA (prodMod P tmp)) {o a b : Nat} (ho : o < 4096) (ha : a < 4096) (hb : b < 4096)
    (lo : o + 8 * P.n ≤ size) (la : a + 8 * P.n ≤ size) (lb : b + 8 * P.n ≤ size)
    (hB : wordsVal s.mem base b P.n < m) (hH : Held P m s) :
    WP isa (prodCall P o a b) s fun t => SharedKeep (prodMod P tmp) base [o] s t ∧
      wordsVal t.mem base o P.n < m ∧ wordsVal t.mem base o P.n * 2 ^ (64 * P.n) % m =
        wordsVal s.mem base a P.n * wordsVal s.mem base b P.n % m := by
  have R := prodRegs P hP
  refine sharedCall_ok hP hs₀ ho ha hb lo la lb hM.n0 hH (prodBody_novec hP) (prodBody_held hP)
    (V := fun v => v < m ∧ v * 2 ^ (64 * P.n) % m = wordsVal s.mem base a P.n * wordsVal s.mem base b P.n % m)
    fun q hs hmem hq hpa hpb hpo ev => ?_
  have hB' : wordsVal q.mem (off base b) 0 P.n < m := by rw [ev]; exact hB
  have hM' : ModOkW (prodMod P tmp) size m q.mem base := by rw [hmem]; exact hM.toW
  have z0 : 0 + 8 * P.n ≤ 8 * P.n := by omega_using []
  have body : WP isa (prodBody P) q fun t => OpKeepRegs P.n (prodM P.n) (off base o) 0 q t ∧
      wordsVal t.mem (off base o) 0 P.n < m ∧ wordsVal t.mem (off base o) 0 P.n * 2 ^ (64 * P.n) % m =
        wordsVal q.mem (off base a) 0 P.n * wordsVal q.mem (off base b) 0 P.n % m := by
    unfold prodBody
    split
    · next h4 =>
      obtain ⟨h6, hw⟩ := hq h4
      exact mulHeld_ok hs (M := prodMod P tmp) hM' R.n10 hA hpa hpb hpo R.pa R.pb R.po rfl R.ms (o := 0) (a := 0)
        (b := 0) z0 z0 z0 rfl rfl rfl hB' (fun j r hj => by
          apply BitVec.eq_of_toNat_eq
          rw [hw j r hj, ← hM'.val]
          exact wordsVal_word (by
            obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hj
            exact Nat.lt_of_lt_of_le hl R.msn)) h6
    · exact mulKeep_ok hs (M := prodMod P tmp) hM' R.n10 hA hpa hpb hpo R.pa R.pb R.po rfl R.ms R.msn R.msd R.msa R.msb
        R.mso (o := 0) (a := 0) (b := 0) z0 z0 z0 rfl rfl rfl hB'
  refine WP.mono body fun t ⟨k, lt, eq⟩ => ⟨k, lt, ?_⟩
  rw [eq, ev, ev]

private theorem sumRegs : ∀ P ∈ prodFields,
    (prodA P.n ∉ Reg.x7 :: low P.n ∧ prodB P.n ∉ Reg.x7 :: .x2 :: low P.n) ∧
    prodO P.n ∉ Reg.x7 :: top P.n :: .x2 :: .x17 :: low P.n ++ dRegs P.n := by
  simp only [prodFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide

private theorem sumBodies_keep {P : ProdField} (hP : P ∈ prodFields) :
    (∀ i ∈ instrs (sumBody P), vdstOf i = none) ∧ (∀ i ∈ instrs (diffBody P), vdstOf i = none) ∧
    (∀ r ∈ prodHeld P.n, ∀ i ∈ instrs (sumBody P), clobbers i r = false) ∧
    ∀ r ∈ prodHeld P.n, ∀ i ∈ instrs (diffBody P), clobbers i r = false := by
  have h : ∀ P ∈ prodFields, ∀ c ∈ [sumBody P, diffBody P], c.allInstrs (fun i => vdstOf i == none) = true ∧
      (prodHeld P.n).all (fun r => c.allInstrs (fun i => !clobbers i r)) = true := by
    simp only [prodFields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      lit_decide
  have h := h P hP
  have v : ∀ c ∈ [sumBody P, diffBody P], ∀ i ∈ instrs c, vdstOf i = none := fun c hc i hi => by
    have h := (h c hc).1
    rw [Code.allInstrs_eq, List.all_eq_true] at h
    simpa using h i hi
  have k : ∀ c ∈ [sumBody P, diffBody P], ∀ r ∈ prodHeld P.n, ∀ i ∈ instrs c, clobbers i r = false :=
    fun c hc r hr i hi => by
      have h := List.all_eq_true.mp (h c hc).2 r hr
      rw [Code.allInstrs_eq, List.all_eq_true] at h
      simpa using h i hi
  exact ⟨v _ (by simp), v _ (by simp), k _ (by simp), k _ (by simp)⟩

private theorem OpKeepR.regs {n : Nat} {ms : List Reg} {po : Addr} {o : Nat} {s s' : State} (h : OpKeepR n po o s s') :
    OpKeepRegs n ms po o s s' := ⟨fun r hr _ => h.gpr r hr, h.rd, h.wr, h.sp, h.mem⟩

/-- A call of the shared sum. -/
private theorem sumCallRaw_ok {P : ProdField} (hP : P ∈ prodFields) {tmp : Nat} {base : Addr} {size m : Nat}
    {s : State} (hs₀ : Scr s base size) (hM : ModOkA (prodMod P tmp) size m s.mem base)
    (hA : ModA (prodMod P tmp)) {o a b : Nat} (ho : o < 4096) (ha : a < 4096) (hb : b < 4096)
    (lo : o + 8 * P.n ≤ size) (la : a + 8 * P.n ≤ size) (lb : b + 8 * P.n ≤ size)
    (hAl : wordsVal s.mem base a P.n < m) (hB : wordsVal s.mem base b P.n < m) (hH : Held P m s) :
    WP isa (sumCall P o a b) s fun t => SharedKeep (prodMod P tmp) base [o] s t ∧
      wordsVal t.mem base o P.n = (wordsVal s.mem base a P.n + wordsVal s.mem base b P.n) % m := by
  have R := prodRegs P hP
  obtain ⟨⟨ra, rb⟩, ro⟩ := sumRegs P hP
  obtain ⟨nv, -, nh, -⟩ := sumBodies_keep hP
  refine sharedCall_ok hP hs₀ ho ha hb lo la lb hM.n0 hH nv nh
    (V := fun v => v = (wordsVal s.mem base a P.n + wordsVal s.mem base b P.n) % m)
    fun q hs hmem hq hpa hpb hpo ev => ?_
  refine WP.mono (addR_okW hs (M := prodMod P tmp) (m := m) (by rw [hmem]; exact hM.toW) R.n10 hA hpo hpa hpb ra rb ro (by
    show wordsVal q.mem (off base a) 0 P.n + wordsVal q.mem (off base b) 0 P.n < 2 * m
    rw [ev, ev]; omega_using [hAl, hB])) fun t ⟨k, e⟩ => ⟨OpKeepR.regs k, e.trans ?_⟩
  show (wordsVal q.mem (off base a) 0 P.n + wordsVal q.mem (off base b) 0 P.n) % m = _
  rw [ev, ev]

/-- A call of the shared difference. -/
private theorem diffCallRaw_ok {P : ProdField} (hP : P ∈ prodFields) {tmp : Nat} {base : Addr} {size m : Nat}
    {s : State} (hs₀ : Scr s base size) (hM : ModOkA (prodMod P tmp) size m s.mem base)
    (hA : ModA (prodMod P tmp)) {o a b : Nat} (ho : o < 4096) (ha : a < 4096) (hb : b < 4096)
    (lo : o + 8 * P.n ≤ size) (la : a + 8 * P.n ≤ size) (lb : b + 8 * P.n ≤ size)
    (hAl : wordsVal s.mem base a P.n < m) (hB : wordsVal s.mem base b P.n < m) (hH : Held P m s) :
    WP isa (diffCall P o a b) s fun t => SharedKeep (prodMod P tmp) base [o] s t ∧
      wordsVal t.mem base o P.n = (wordsVal s.mem base a P.n + m - wordsVal s.mem base b P.n) % m := by
  have R := prodRegs P hP
  obtain ⟨⟨ra, rb⟩, ro⟩ := sumRegs P hP
  obtain ⟨-, nv, -, nh⟩ := sumBodies_keep hP
  refine sharedCall_ok hP hs₀ ho ha hb lo la lb hM.n0 hH nv nh
    (V := fun v => v = (wordsVal s.mem base a P.n + m - wordsVal s.mem base b P.n) % m)
    fun q hs hmem hq hpa hpb hpo ev => ?_
  refine WP.mono (subR_okW hs (M := prodMod P tmp) (m := m) (by rw [hmem]; exact hM.toW) R.n10 hA hpo hpa hpb ra rb ro
    (by show wordsVal q.mem (off base a) 0 P.n < m; rw [ev]; exact hAl)
    (by show wordsVal q.mem (off base b) 0 P.n < m; rw [ev]; exact hB)) fun t ⟨k, e⟩ => ⟨OpKeepR.regs k, e.trans ?_⟩
  show (wordsVal q.mem (off base a) 0 P.n + m - wordsVal q.mem (off base b) 0 P.n) % m = _
  rw [ev, ev]

/-- A call of the shared product of more than four words, its pointers set. -/
theorem prodCallAt_ok {P : ProdField} (hP : P ∈ prodFields) (hn4 : P.n ≠ 4) {tmp : Nat} {base : Addr} {size m : Nat}
    {q : State} (hq : Scr q base size) (hM : ModOkA (prodMod P tmp) size m q.mem base)
    (hA : ModA (prodMod P tmp)) {o a b : Nat} (qo : q.gpr (prodO P.n) = off base o)
    (qa : q.gpr (prodA P.n) = off base a) (qb : q.gpr (prodB P.n) = off base b)
    (lo : o + 8 * P.n ≤ size) (la : a + 8 * P.n ≤ size) (lb : b + 8 * P.n ≤ size)
    (hB : wordsVal q.mem base b P.n < m) :
    WP isa (.call P.name (prodBody P)) q fun t => KeepRegs (.x30 :: prodM P.n ++ clob P.n) q t ∧ t.v = q.v ∧
      Outside base o (8 * P.n) q.mem t.mem ∧
      wordsVal t.mem base o P.n < m ∧ wordsVal t.mem base o P.n * 2 ^ (64 * P.n) % m =
        wordsVal q.mem base a P.n * wordsVal q.mem base b P.n % m := by
  have R := prodRegs P hP
  have hsz : size ≤ 32768 := hq.enc
  have hnw := hq.nowrap
  have link : ∀ r ∈ [prodO P.n, prodA P.n, prodB P.n, Reg.x0], q.callEntry.gpr r = q.gpr r :=
    fun r hr => State.callEntry_gpr q (R.link r hr)
  have hs : Scr q.callEntry base size := ⟨(link .x0 (by simp)).trans hq.x0, hq.wr, hnw, hsz⟩
  have hmem : q.callEntry.mem = q.mem := State.callEntry_mem q
  have ptr : ∀ {d e : Nat}, d + 8 ≤ 8 * P.n → e + 8 * P.n ≤ size →
      InRegions (q.callEntry.rd ++ q.callEntry.wr) (off base e + BitVec.ofNat 64 d) 8 := fun {d e} hd he => by
    show InRegions _ (off (off base e) d) 8
    rw [Mont.off_off]
    have := hs.ld (d := e + d) (by omega_using [hd, he])
    rwa [hs.x0] at this
  have hpa : Ptr q.callEntry (prodA P.n) (off base a) (8 * P.n) :=
    ⟨(link _ (by simp)).trans qa, fun d hd => ptr hd la, by omega_using [la, hsz]⟩
  have hpb : Ptr q.callEntry (prodB P.n) (off base b) (8 * P.n) :=
    ⟨(link _ (by simp)).trans qb, fun d hd => ptr hd lb, by omega_using [lb, hsz]⟩
  have n0 : 0 < P.n := hM.n0
  have hpo : PtrW q.callEntry (prodO P.n) (off base o) (8 * P.n) := by
    refine ⟨(link _ (by simp)).trans qo, fun d hd => ?_, by omega_using [lo, hsz], ?_⟩
    · show InRegions _ (off (off base o) d) 8
      rw [Mont.off_off]
      have := hs.st (d := o + d) (by omega_using [lo, hd])
      rwa [hs.x0] at this
    · simp only [off]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [lo, hsz]),
        Nat.mod_eq_of_lt (by omega_using [hnw, lo, n0])]
      omega_using [hnw, lo]
  have ev : ∀ x, wordsVal q.callEntry.mem (off base x) 0 P.n = wordsVal q.mem base x P.n := fun x => by
    rw [Mont.wordsVal_off, Nat.add_zero, hmem]
  have z0 : 0 + 8 * P.n ≤ 8 * P.n := by omega_using []
  obtain ⟨tr, t, et, kt, lt, eq⟩ := mulKeep_ok hs (M := prodMod P tmp) (m := m) (by rw [hmem]; exact hM.toW) R.n10 hA
    hpa hpb hpo R.pa R.pb R.po rfl R.ms R.msn R.msd R.msa R.msb R.mso (o := 0) (a := 0) (b := 0) z0 z0 z0 rfl rfl rfl
    (by show wordsVal q.callEntry.mem (off base b) 0 P.n < m; rw [ev]; exact hB)
  have et : Exec isa (prodBody P) q.callEntry tr t := by
    unfold prodBody; rw [ite_eq_right_of_eq_false _ _ (eq_false hn4)]; exact et
  have ret : isa.ret q.callEntry t = some t := by
    simp only [isa, VG.AArch64.ret, kt.gpr _ R.x30 R.x30m, ite_true]
  have out : Outside base o (8 * P.n) q.mem t.mem := by
    have h : Outside (off base o) 0 (8 * P.n) q.callEntry.mem t.mem := kt.mem
    rw [hmem] at h
    exact Mont.Outside.of_off h (by omega_using [lo, hsz])
  have val : wordsVal t.mem (off base o) 0 P.n = wordsVal t.mem base o P.n := by
    rw [Mont.wordsVal_off, Nat.add_zero]
  change wordsVal t.mem (off base o) 0 P.n < m at lt
  change wordsVal t.mem (off base o) 0 P.n * 2 ^ (64 * P.n) % m =
    wordsVal q.callEntry.mem (off base a) 0 P.n * wordsVal q.callEntry.mem (off base b) 0 P.n % m at eq
  rw [val] at lt
  rw [val, ev, ev] at eq
  refine ⟨_, t, Exec.call (call_callEntry q) et ret, ⟨fun r hr => ?_, kt.rd, kt.wr, kt.sp⟩, funext fun r => ?_, out, lt, eq⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append, not_or] at hr
    rw [kt.gpr r hr.2.2 hr.2.1, State.callEntry_gpr q (by
      simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hr.2.2 (h ▸ (by simp [clob])), fun h => hr.2.2 (h ▸ (by simp [clob])), hr.1⟩)]
  · rw [Exec.vec (fun i hi => vclobbers_of_none (prodBody_novec hP i hi) r) et, State.callEntry_v]

/-- A call of the shared product. -/
private theorem prodCall_ok {P : ProdField} (hP : P ∈ prodFields) {tmp : Nat} {base : Addr} {size m : Nat}
    [NeZero m] {Sl : Nat → Prop} (hL : Lay (prodMod P tmp) size Sl)
    (hAl : Aligned (prodMod P tmp) Sl) (hm : UnitMod m (2 ^ (64 * P.n))) {V : List Nat}
    {E : Nat → Fin m} {s : State} (hI : Inv (prodMod P tmp) base size m Sl V E s) {o a b : Nat}
    (ho : o < 4096) (ha : a < 4096) (hb : b < 4096)
    (hS : ∀ x ∈ (FOp.mul o a b).out :: (FOp.mul o a b).ins, Sl x) (hR : ∀ x ∈ (FOp.mul o a b).ins, x ∈ V)
    (hH : Held P m s) :
    WP isa (prodCall P o a b) s fun t => SharedKeep (prodMod P tmp) base [o] s t ∧
      Inv (prodMod P tmp) base size m Sl (o :: V) ((FOp.mul o a b).run E) t := by
  simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hS hR
  refine WP.mono (prodCallRaw_ok hP hI.scr hI.mod hAl.mod ho ha hb (hL.le o hS.1) (hL.le a hS.2.1) (hL.le b hS.2.2)
    (hI.lt b hR.2) hH) fun t ⟨k, lt, eq⟩ => ⟨k, ?_⟩
  have hup := hI.update (o := o) (s' := { s with mem := t.mem }) hL hS.1
    ⟨fun _ _ => rfl, rfl, rfl, rfl, fun x hx ht => k.mem x (fun w hw => List.mem_singleton.mp hw ▸ hx) ht⟩ lt (v := E a * E b) (by
      show toM m (2 ^ (64 * P.n)) (wordsVal t.mem base o P.n) = E a * E b
      rw [← hI.val a hR.1, ← hI.val b hR.2]
      exact toM_mul hm eq)
  exact hup.of_same_mem ⟨(k.gpr _ (x0_not_clob' _) (prodRegs P hP).x0).trans hI.scr.x0, k.wr ▸ hI.scr.wr,
    hI.scr.nowrap, hI.scr.enc⟩ rfl

/-- One operation of a shared program. -/
private theorem opShared_ok {P : ProdField} (hP : P ∈ prodFields) {tmp : Nat} {base : Addr} {size m : Nat}
    [NeZero m] {Sl : Nat → Prop} (hL : Lay (prodMod P tmp) size Sl)
    (hAl : Aligned (prodMod P tmp) Sl) (hm : UnitMod m (2 ^ (64 * P.n))) {V : List Nat}
    {E : Nat → Fin m} {s : State} (hI : Inv (prodMod P tmp) base size m Sl V E s) {op : FOp}
    (hlt : prodSlots [op] = true) (hS : ∀ x ∈ op.out :: op.ins, Sl x) (hR : ∀ x ∈ op.ins, x ∈ V)
    (hH : Held P m s) :
    WP isa (opShared P (prodMod P tmp) op) s fun t => SharedKeep (prodMod P tmp) base [op.out] s t ∧
      Inv (prodMod P tmp) base size m Sl (op.out :: V) (op.run E) t := by
  have hn9 : (P.n == 9) = false := by
    simp only [prodFields, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hsup : P521.supported (prodMod P tmp) = false := by simp [P521.supported, prodMod, hn9]
  have line : NoVec (opCode (prodMod P tmp) op) → (∀ o a b, op ≠ .mul o a b) →
      WP isa (.block (opCode (prodMod P tmp) op)) s fun t =>
        SharedKeep (prodMod P tmp) base [op.out] s t ∧
        Inv (prodMod P tmp) base size m Sl (op.out :: V) (op.run E) t := fun nv hop => by
    obtain ⟨tr, t, et, kt, it⟩ := fop_ok hL hAl hm hI hS hR
    have vec : ∀ r, t.v r = s.v r := fun r => Exec.vec (c := .block _) (fun i hi => vclobbers_of_none (nv i hi) r) et
    exact ⟨tr, t, et, ⟨fun r hr _ => kt.gpr r hr, kt.rd, kt.wr, kt.sp,
      fun x hx ht => kt.mem x (hx _ (List.mem_singleton_self _)) ht, vec _, vec _, vec _,
      fun r hr => Exec.gpr (c := .block _) (fun i hi => opCode_held op hop r hr i hi) et (.inl rfl)⟩, it⟩
  have called : ∀ {o : Nat} {v : Fin m} {t : State}, SharedKeep (prodMod P tmp) base [o] s t → Sl o →
      wordsVal t.mem base o P.n < m → toM m (2 ^ (64 * P.n)) (wordsVal t.mem base o P.n) = v →
      Inv (prodMod P tmp) base size m Sl (o :: V) (Fun.update E o v) t := fun {o v t} k ho lt e =>
    (hI.update (o := o) (s' := { s with mem := t.mem }) hL ho
      ⟨fun _ _ => rfl, rfl, rfl, rfl, fun x hx ht => k.mem x (fun w hw => List.mem_singleton.mp hw ▸ hx) ht⟩ lt
      e).of_same_mem ⟨(k.gpr _ (x0_not_clob' _) (prodRegs P hP).x0).trans hI.scr.x0, k.wr ▸ hI.scr.wr,
        hI.scr.nowrap, hI.scr.enc⟩ rfl
  cases op with
  | mul o a b =>
    simp only [prodSlots, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
    exact prodCall_ok hP hL hAl hm hI hlt.1.1 hlt.1.2 hlt.2 hS hR hH
  | add o a b =>
    simp only [opShared]
    split
    · rename_i hf
      simp only [sumFits, Bool.and_eq_true, decide_eq_true_eq] at hf
      simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hS hR
      refine WP.mono (sumCallRaw_ok hP hI.scr hI.mod hAl.mod hf.1.1 hf.1.2 hf.2 (hL.le o hS.1) (hL.le a hS.2.1)
        (hL.le b hS.2.2) (hI.lt a hR.1) (hI.lt b hR.2) hH) fun t ⟨k, e⟩ => ⟨k, called (o := o) k hS.1 ?_ ?_⟩
      · rw [e]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))
      · rw [e, toM_add]; exact congr (congrArg _ (hI.val a hR.1)) (hI.val b hR.2)
    · exact line (by rw [opCode, ite_eq_right (by simp [hsup])]; exact add_novec _ _ _ _) (by simp)
  | sub o a b =>
    simp only [opShared]
    split
    · rename_i hf
      simp only [sumFits, Bool.and_eq_true, decide_eq_true_eq] at hf
      simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hS hR
      refine WP.mono (diffCallRaw_ok hP hI.scr hI.mod hAl.mod hf.1.1 hf.1.2 hf.2 (hL.le o hS.1) (hL.le a hS.2.1)
        (hL.le b hS.2.2) (hI.lt a hR.1) (hI.lt b hR.2) hH) fun t ⟨k, e⟩ => ⟨k, called (o := o) k hS.1 ?_ ?_⟩
      · rw [e]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))
      · rw [e, toM_sub (Nat.le_trans (Nat.le_of_lt (show wordsVal s.mem base b P.n < m from hI.lt b hR.2)) (Nat.le_add_left _ _))]; exact congr (congrArg _ (hI.val a hR.1)) (hI.val b hR.2)
    · exact line (by rw [opCode, ite_eq_right (by simp [hsup])]; exact sub_novec _ _ _ _) (by simp)

private theorem progsShared_ok {P : ProdField} (hP : P ∈ prodFields) {tmp : Nat} {base : Addr} {size m : Nat}
    [NeZero m] {Sl : Nat → Prop} (hL : Lay (prodMod P tmp) size Sl)
    (hAl : Aligned (prodMod P tmp) Sl) (hm : UnitMod m (2 ^ (64 * P.n))) :
    ∀ (ops : List FOp) {V : List Nat} {E : Nat → Fin m} {s : State},
      Inv (prodMod P tmp) base size m Sl V E s → prodSlots ops = true →
      (∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) → readsOk ops V = true → Held P m s →
      WP isa (progs (ops.map (opShared P (prodMod P tmp)))) s fun t =>
        SharedKeep (prodMod P tmp) base (ops.map FOp.out) s t ∧
        Inv (prodMod P tmp) base size m Sl (validAfter ops V) (runOps ops E) t
  | [], _, _, s, hI, _, _, _, _ => WP.block_nil ⟨⟨fun _ _ _ => rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, hI⟩
  | [op], V, E, s, hI, hlt, hS, hR, hH => by
    simp only [readsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR
    exact opShared_ok hP hL hAl hm hI hlt (hS op (List.mem_cons_self ..)) hR.1 hH
  | op :: op' :: ops, V, E, s, hI, hlt, hS, hR, hH => by
    rw [readsOk, Bool.and_eq_true, List.all_eq_true] at hR
    simp only [decide_eq_true_eq] at hR
    have hlt₁ : prodSlots [op] = true := by
      simp only [prodSlots, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlt ⊢; exact hlt.1
    have hlt₂ : prodSlots (op' :: ops) = true := by
      simp only [prodSlots, List.all_cons, Bool.and_eq_true] at hlt ⊢; exact hlt.2
    refine WP.seq (WP.mono (opShared_ok hP hL hAl hm hI hlt₁
      (hS op (List.mem_cons_self ..)) hR.1 hH) fun s₁ ⟨k₁, I₁⟩ => ?_)
    exact WP.mono (progsShared_ok hP hL hAl hm (op' :: ops) I₁ hlt₂
      (fun q h => hS q (List.mem_cons_of_mem _ h)) hR.2 (hH.keep k₁.held)) fun s₂ ⟨k₂, I₂⟩ => ⟨k₁.trans k₂, I₂⟩

/-- A shared program's calls between keeping `prodKept`'s registers in lanes and restoring them. -/
private theorem kept_ok {P : ProdField} (hP : P ∈ prodFields) {tmp : Nat} {base : Addr}
    {size m : Nat} {W : List Nat} {body : Prog isa} {s : State} {Q : Mem → Prop} (hs : Scr s base size)
    (hM : ModOkA (prodMod P tmp) size m s.mem base) (hA : ModA (prodMod P tmp))
    (h : ∀ a, Scr a base size → a.mem = s.mem → Held P m a → WP isa body a fun t =>
      SharedKeep (prodMod P tmp) base W a t ∧ Q t.mem) :
    WP isa (.seq (.block (((prodKept P.n).map fun k => .vop (.ins .d2 k.2.1 k.2.2 k.1)) ++ prodLoad P)) (.seq body
      (.block ((prodKept P.n).map fun k => .umov .x k.1 k.2.1 k.2.2)))) s fun z =>
      ProgKeep (prodMod P tmp) base W s z ∧ Q z.mem := by
  have R := prodRegs P hP
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (insOf_ok (prodKept P.n) s R.lane R.lanes)
    fun c ⟨cg, cm, crd, cwr, csp, clane, _⟩ => ?_
  have hc : Scr c base size := ⟨(congrFun cg _).trans hs.x0, cwr ▸ hs.wr, hs.nowrap, hs.enc⟩
  refine WP.mono (prodLoad_ok hc (cm ▸ hM) hA) fun a ⟨ha, ka, av⟩ => ?_
  have hsub : ∀ r ∈ prodHeld P.n, r ∈ clob P.n ∨ r ∈ (prodKept P.n).map Prod.fst := fun r hr => by
    unfold prodHeld at hr
    split at hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl (by simp [clob])
      · exact R.msk r hr
    · exact absurd hr List.not_mem_nil
  have ag : ∀ r, r ∉ prodHeld P.n → a.gpr r = s.gpr r := fun r hr => (ka.gpr r hr).trans (congrFun cg r)
  have h0 : Reg.x0 ∉ prodHeld P.n := fun h => (hsub _ h).elim (x0_not_clob' _) R.x0
  have am : a.mem = s.mem := ka.mem.trans cm
  have ard : a.rd = s.rd := ka.rd.trans crd
  have awr : a.wr = s.wr := ka.wr.trans cwr
  have asp : a.sp = s.sp := ka.sp.trans csp
  have alane : ∀ k ∈ prodKept P.n, laneOf a k.2.1 k.2.2 = s.gpr k.1 := fun k hk => by
    rw [laneOf, av]; exact clane k hk
  refine WP.seq (WP.mono (h a (hc.of_keeps ka h0) am ha) fun t ⟨kt, it⟩ => ?_)
  refine WP.mono (umovOf_ok (prodKept P.n) t R.lane R.regs) fun z ⟨zm, zrd, zwr, zsp, zl, zg⟩ => ?_
  refine ⟨⟨fun r hr => ?_, zrd.trans (kt.rd.trans ard), zwr.trans (kt.wr.trans awr), zsp.trans (kt.sp.trans asp),
    fun x hx ht => by rw [zm, kt.mem x hx ht, am]⟩, zm ▸ it⟩
  by_cases hk : r ∈ (prodKept P.n).map Prod.fst
  · obtain ⟨k, hkk, rfl⟩ := List.mem_map.mp hk
    have hv : t.v k.2.1 = a.v k.2.1 := by
      simp only [prodKept, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hkk
      rcases hkk with (rfl | rfl | rfl | rfl) | hkk
      · exact kt.v31
      · exact kt.v31
      · exact kt.v30
      · exact kt.v30
      · split at hkk
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkk
          rcases hkk with rfl | rfl <;> exact kt.v27
        · exact absurd hkk List.not_mem_nil
    rw [zl k hkk, laneOf, hv]
    exact alane k hkk
  · rw [zg r hk, kt.gpr r hr hk, ag r fun h => (hsub r h).elim hr hk]

/-- A shared program keeps what the program inline does. -/
private theorem fprogShared_ok {P : ProdField} (hP : P ∈ prodFields) {tmp : Nat} {base : Addr} {size m : Nat}
    [NeZero m] {Sl : Nat → Prop} (hL : Lay (prodMod P tmp) size Sl)
    (hAl : Aligned (prodMod P tmp) Sl) (hm : UnitMod m (2 ^ (64 * P.n))) {ops : List FOp} {V : List Nat}
    {E : Nat → Fin m} {s : State} (hI : Inv (prodMod P tmp) base size m Sl V E s)
    (hlt : prodSlots ops = true) (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) (hR : readsOk ops V = true) :
    WP isa (fprogShared P (prodMod P tmp) ops) s fun t =>
      ProgKeep (prodMod P tmp) base (ops.map FOp.out) s t ∧
      Inv (prodMod P tmp) base size m Sl (validAfter ops V) (runOps ops E) t := by
  refine WP.mono (kept_ok hP (tmp := tmp) (W := ops.map FOp.out) hI.scr hI.mod hAl.mod
    (Q := fun m' => Inv (prodMod P tmp) base size m Sl (validAfter ops V) (runOps ops E) { s with mem := m' })
    fun a as am ah => WP.mono (progsShared_ok hP hL hAl hm ops (hI.of_same_mem as am) hlt hS hR ah) fun t ⟨kt, it⟩ =>
      ⟨kt, it.of_same_mem ⟨hI.scr.x0, hI.scr.wr, hI.scr.nowrap, hI.scr.enc⟩ rfl⟩) fun z ⟨k, i⟩ =>
    ⟨k, i.of_same_mem (k.scr hI.scr) rfl⟩

/-- A field program, a call for each product modulo a modulus whose products
are calls, and for each product of a shared program. -/
theorem fprogB_ok {M : Mod} {share : Bool} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) (ops : List FOp) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s) (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x)
    (hLo : ∀ op ∈ ops, Low M (op.out :: op.ins)) (hR : readsOk ops V = true) :
    WP isa (fprogB M ops share) s fun s' => ProgKeep M base (ops.map FOp.out) s s' ∧
      Inv M base size m Sl (validAfter ops V) (runOps ops E) s' := by
  cases share with
  | false => exact opProgs_ok hL hAl hm ops hI hS hLo hR
  | true =>
    unfold fprogB
    dsimp only
    split
    · rename_i P h
      obtain ⟨hP, t, rfl⟩ := prodField_eq h
      split
      · rename_i hlt
        exact fprogShared_ok hP hL hAl hm hI hlt hS hR
      · exact opProgs_ok hL hAl hm ops hI hS hLo hR
    · exact opProgs_ok hL hAl hm ops hI hS hLo hR

private theorem blocks_eq_wp : ∀ (ls : List (List Instr)) {s : State} {Q : State → Prop},
    WP isa (.block ls.flatten) s Q → WP isa (blocks ls) s Q
  | [], _, _, h => h
  | [b], _, _, h => by simpa [blocks] using h
  | b :: c :: bs, s, Q, h => by
    rw [List.flatten_cons, WP.block_append_iff] at h
    exact WP.seq (WP.mono h fun _ h' => blocks_eq_wp (c :: bs) h')

/-- A field program of code that runs once. -/
theorem fprogOnce_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) (ops : List FOp) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s) (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) (hR : readsOk ops V = true) :
    WP isa (fprogOnce M ops) s fun s' => ProgKeep M base (ops.map FOp.out) s s' ∧
      Inv M base size m Sl (validAfter ops V) (runOps ops E) s' := by
  have inline := blocks_eq_wp (ops.map (opCode M)) (by
    rw [← List.flatMap_def]; exact fprog_ok hL hAl hm ops hI hS hR)
  unfold fprogOnce
  split
  · rename_i P h
    obtain ⟨hP, t, rfl⟩ := prodField_eq h
    split
    · rename_i hlt
      exact fprogShared_ok hP hL hAl hm hI hlt hS hR
    · exact inline
  · exact inline

/-- A product of code that runs once. -/
theorem mulOnce_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkA M size m s.mem base) (hA : ModA M) {o a b : Nat} (ho : o + 8 * M.n ≤ size)
    (ha : a + 8 * M.n ≤ size) (hb : b + 8 * M.n ≤ size) (ho8 : o % 8 = 0) (ha8 : a % 8 = 0)
    (hb8 : b % 8 = 0) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (mulOnce M o a b) s fun s' => OpKeep M base o s s' ∧
      wordsVal s'.mem base o M.n < m ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a M.n * wordsVal s.mem base b M.n % m := by
  unfold mulOnce
  split
  · rename_i P h
    obtain ⟨hP, t, rfl⟩ := prodField_eq h
    split
    · rename_i hlt
      simp only [prodSlots, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
      refine WP.mono (kept_ok hP (tmp := t) (W := [o]) (body := prodCall P o a b) hs hM hA
        (Q := fun m' => wordsVal m' base o P.n < m ∧ wordsVal m' base o P.n * 2 ^ (64 * P.n) % m =
          wordsVal s.mem base a P.n * wordsVal s.mem base b P.n % m) fun q qs qm qh => ?_) fun z ⟨k, lt, eq⟩ =>
        ⟨⟨k.gpr, k.rd, k.wr, k.sp, fun x hx ht => k.mem x (fun w hw => List.mem_singleton.mp hw ▸ hx) ht⟩, lt, eq⟩
      rw [← qm]
      exact prodCallRaw_ok hP qs (qm ▸ hM) hA hlt.1.1 hlt.1.2 hlt.2 ho ha hb (qm ▸ hB) qh
    · exact mul_ok hs hM hA ho ha hb ho8 ha8 hb8 hB
  · exact mul_ok hs hM hA ho ha hb ho8 ha8 hb8 hB

/-- A program of code that runs once, whose first two operations are products of which only
the second factors need be below the modulus: `K` is what the state they and then the rest
leave gives, whatever the registers `clob` hold. -/
theorem fprogOnce_conv {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkA M size m s.mem base) {o₁ a₁ b₁ o₂ a₂ b₂ : Nat} {op : FOp} {ops : List FOp}
    (hle : ∀ x ∈ [o₁, a₁, b₁, o₂, a₂, b₂], x + 8 * M.n ≤ size ∧ x % 8 = 0) {K : State → Prop}
    (hK : ∀ t z : State, z.mem = t.mem → (∀ r, r ∉ clob M.n → z.gpr r = t.gpr r) → z.rd = t.rd → z.wr = t.wr →
      K t → K z)
    (h₁ : wordsVal s.mem base b₁ M.n < m)
    (h₂ : ∀ s₁, OpKeep M base o₁ s s₁ → ModOkA M size m s₁.mem base ∧ wordsVal s₁.mem base b₂ M.n < m)
    (h₃ : ∀ s₁ s₂, OpKeep M base o₁ s s₁ → wordsVal s₁.mem base o₁ M.n < m →
      wordsVal s₁.mem base o₁ M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a₁ M.n * wordsVal s.mem base b₁ M.n % m →
      OpKeep M base o₂ s₁ s₂ → wordsVal s₂.mem base o₂ M.n < m →
      wordsVal s₂.mem base o₂ M.n * 2 ^ (64 * M.n) % m =
        wordsVal s₁.mem base a₂ M.n * wordsVal s₁.mem base b₂ M.n % m →
      ∃ V E, Inv M base size m Sl V E s₂ ∧ (∀ q ∈ op :: ops, ∀ x ∈ q.out :: q.ins, Sl x) ∧
        readsOk (op :: ops) V = true ∧ ∀ s₃, ProgKeep M base ((op :: ops).map FOp.out) s₂ s₃ →
          Inv M base size m Sl (validAfter (op :: ops) V) (runOps (op :: ops) E) s₃ → K s₃) :
    WP isa (fprogOnce M (.mul o₁ a₁ b₁ :: .mul o₂ a₂ b₂ :: op :: ops)) s K := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hle
  obtain ⟨lo₁, la₁, lb₁, lo₂, la₂, lb₂⟩ := hle
  have inline : WP isa (blocks ((FOp.mul o₁ a₁ b₁ :: .mul o₂ a₂ b₂ :: op :: ops).map (opCode M))) s K := by
    refine blocks_eq_wp _ ?_
    rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons, WP.block_append_iff]
    refine WP.mono (mulOp_ok hs hM hAl.mod lo₁.1 la₁.1 lb₁.1 lo₁.2 la₁.2 lb₁.2 h₁) fun s₁ ⟨k₁, t₁, e₁⟩ => ?_
    have hs₁ : Scr s₁ base size := ⟨(k₁.gpr _ (x0_not_clob' _)).trans hs.x0, k₁.wr ▸ hs.wr, hs.nowrap, hs.enc⟩
    rw [WP.block_append_iff]
    refine WP.mono (mulOp_ok hs₁ (h₂ s₁ k₁).1 hAl.mod lo₂.1 la₂.1 lb₂.1 lo₂.2 la₂.2 lb₂.2 (h₂ s₁ k₁).2)
      fun s₂ ⟨k₂, t₂, e₂⟩ => ?_
    obtain ⟨V, E, I, hS, hR, fin⟩ := h₃ s₁ s₂ k₁ t₁ e₁ k₂ t₂ e₂
    rw [← List.flatMap_def]
    exact WP.mono (fprog_ok hL hAl hm _ I hS hR) fun s₃ ⟨k, i⟩ => fin s₃ k i
  unfold fprogOnce
  split
  · rename_i P h
    obtain ⟨hP, tmp, rfl⟩ := prodField_eq h
    split
    · rename_i hlt
      have hlt₃ : prodSlots (op :: ops) = true := by
        simp only [prodSlots, List.all_cons, Bool.and_eq_true] at hlt ⊢; exact hlt.2.2
      simp only [prodSlots, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlt
      obtain ⟨⟨⟨po₁, pa₁⟩, pb₁⟩, ⟨⟨po₂, pa₂⟩, pb₂⟩, -⟩ := hlt
      have R := prodRegs P hP
      have scr : ∀ {W : List Nat} {a t : State}, Scr a base size → SharedKeep (prodMod P tmp) base W a t →
          Scr t base size := fun as k =>
        ⟨(k.gpr _ (x0_not_clob' _) R.x0).trans as.x0, k.wr ▸ as.wr, as.nowrap, as.enc⟩
      have virt : ∀ {o : Nat} {a t : State}, SharedKeep (prodMod P tmp) base [o] a t →
          OpKeep (prodMod P tmp) base o { s with mem := a.mem } { s with mem := t.mem } := fun k =>
        ⟨fun _ _ => rfl, rfl, rfl, rfl, fun x hx ht => k.mem x (fun w hw => List.mem_singleton.mp hw ▸ hx) ht⟩
      refine WP.mono (kept_ok hP (tmp := tmp) (W := o₁ :: o₂ :: (op :: ops).map FOp.out) hs hM hAl.mod
        (Q := fun m' => K { s with mem := m' }) fun a as am ah => ?_) fun z ⟨k, q⟩ =>
        hK { s with mem := z.mem } z rfl k.gpr k.rd k.wr q
      have sa : ({ s with mem := a.mem } : State) = s := by rw [am]
      refine WP.seq (WP.mono (prodCallRaw_ok hP as (am ▸ hM) hAl.mod po₁ pa₁ pb₁ lo₁.1 la₁.1 lb₁.1 (am ▸ h₁) ah)
        fun t₁ ⟨k₁, l₁, e₁⟩ => ?_)
      have v₁ := virt k₁
      rw [sa] at v₁
      rw [am] at e₁
      have m₁ := h₂ _ v₁
      refine WP.seq (WP.mono (prodCallRaw_ok hP (scr as k₁) m₁.1 hAl.mod po₂ pa₂ pb₂ lo₂.1 la₂.1 lb₂.1 m₁.2 (ah.keep k₁.held))
        fun t₂ ⟨k₂, l₂, e₂⟩ => ?_)
      obtain ⟨V, E, I, hS, hR, fin⟩ := h₃ _ _ v₁ l₁ e₁ (virt k₂) l₂ e₂
      refine WP.mono (progsShared_ok hP hL hAl hm (op :: ops) (I.of_same_mem (scr (scr as k₁) k₂) rfl) hlt₃ hS hR ((ah.keep k₁.held).keep k₂.held))
        fun t₃ ⟨k₃, I₃⟩ => ⟨k₁.trans (k₂.trans k₃), fin { s with mem := t₃.mem }
          ⟨fun _ _ => rfl, rfl, rfl, rfl, k₃.mem⟩ (I₃.of_same_mem ⟨hs.x0, hs.wr, hs.nowrap, hs.enc⟩ rfl)⟩
    · exact inline
  · exact inline

/-- The sums and differences of four words write no vector register. -/
theorem opCode_novec {M : Mod} (h4 : M.n = 4) : ∀ op : FOp, (∀ o a b, op ≠ .mul o a b) →
    ∀ i ∈ opCode M op, vdstOf i = none
  | .mul o a b, h => absurd rfl (h o a b)
  | .add o a b, _ => by
    have hs : P521.supported M = false := by simp [P521.supported, h4]
    simp [opCode, hs, VG.Impl.Mont.AArch64.add, zero7, VG.Impl.Mont.AArch64.loads, chain, low, acc, top, csubR, stores, ld, st, diffsR, selectsR, dRegs, h4, vdstOf]
  | .sub o a b, _ => by
    have hs : P521.supported M = false := by simp [P521.supported, h4]
    simp [opCode, hs, VG.Impl.Mont.AArch64.sub, zero7, VG.Impl.Mont.AArch64.loads, chain, low, acc, addMasked, stores, ld, st, h4, vdstOf]

/-- One field operation between the save of the link and its restoring. -/
theorem opProgL_ok {f : String} {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl) (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) {op : FOp} (hS : ∀ x ∈ op.out :: op.ins, Sl x)
    (hf : regsFit M [op] = true) (hR : ∀ x ∈ op.ins, x ∈ V) :
    WP isa (opProgL f M op) s fun s' =>
      Mont.LinkKeep M base [op.out] s s' ∧ Inv M base size m Sl (op.out :: V) (op.run E) s' := by
  simp only [regsFit, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨h4, hf⟩ := hf
  have other (hop : ∀ o a b, op ≠ .mul o a b) : WP isa (.block (opCode M op)) s fun s' =>
      Mont.LinkKeep M base [op.out] s s' ∧ Inv M base size m Sl (op.out :: V) (op.run E) s' :=
    WP.mono (Mont.WP.block_novec (opCode_novec h4 op hop) (fop_ok hL hAl hm hI hS hR)) fun s' ⟨⟨k, I⟩, v⟩ =>
      ⟨⟨fun r hr _ => k.gpr r hr, k.rd, k.wr, k.sp, v, fun x hx ht => k.mem x (hx _ (List.mem_singleton_self _)) ht⟩, I⟩
  cases op with
  | mul o a b =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hf
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hS hR
    refine WP.mono (Mont.mulRegsBare_ok hI.scr hI.mod hAl.mod h4 (hL.le o hS.1) (hL.le a hS.2.1) (hL.le b hS.2.2)
      hf.1 hf.2 (hAl.sl o hS.1) (hI.lt b hR.2))
      fun s' ⟨hk, hlt, heq⟩ => ⟨hk, ?_⟩
    let s₀ : State := {s with gpr := fun r => if r = .x30 then s'.gpr .x30 else s.gpr r}
    have hI₀ : Inv M base size m Sl V E s₀ := hI.of_same_mem
      ⟨hI.scr.x0, hI.scr.wr, hI.scr.nowrap, hI.scr.enc⟩ rfl
    have hok : OpKeep M base o s₀ s' :=
      ⟨fun r hr => by
        show _ = if r = .x30 then s'.gpr .x30 else s.gpr r
        split
        · next h => rw [h]
        · next h => exact hk.gpr r hr h, hk.rd, hk.wr, hk.sp, fun x hx ht => hk.mem x (by simpa using hx) ht⟩
    refine hI₀.update hL hS.1 hok hlt ?_
    rw [toM_mul hm heq, hI.val a hR.1, hI.val b hR.2]
  | add o a b => exact other (by simp)
  | sub o a b => exact other (by simp)

/-- The operations between the save of the link and its restoring. -/
theorem progsL_ok {f : String} {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl) (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) :
    ∀ (ops : List FOp) {V : List Nat} {E : Nat → Fin m} {s : State},
      Inv M base size m Sl V E s → (∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) →
      (∀ op ∈ ops, regsFit M [op] = true) → readsOk ops V = true →
      WP isa (progs (ops.map (opProgL f M))) s fun s' => Mont.LinkKeep M base (ops.map FOp.out) s s' ∧
        Inv M base size m Sl (validAfter ops V) (runOps ops E) s'
  | [], _, _, s, hI, _, _, _ => WP.block_nil ⟨⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, hI⟩
  | [op], V, E, s, hI, hS, hf, hR => by
    simp only [readsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR
    exact opProgL_ok hL hAl hm hI (hS op (List.mem_cons_self ..)) (hf op (List.mem_cons_self ..)) hR.1
  | op :: op' :: ops, V, E, s, hI, hS, hf, hR => by
    rw [readsOk, Bool.and_eq_true, List.all_eq_true] at hR
    simp only [decide_eq_true_eq] at hR
    show WP isa (.seq (opProgL f M op) (progs ((op' :: ops).map (opProgL f M)))) s _
    refine WP.seq (WP.mono (opProgL_ok hL hAl hm hI (hS op (List.mem_cons_self ..)) (hf op (List.mem_cons_self ..))
      hR.1) fun s₁ ⟨k₁, I₁⟩ => ?_)
    refine WP.mono (progsL_ok hL hAl hm (op' :: ops) I₁ (fun op'' h => hS op'' (List.mem_cons_of_mem _ h))
      (fun op'' h => hf op'' (List.mem_cons_of_mem _ h)) hR.2)
      fun s₂ ⟨k₂, I₂⟩ => ⟨⟨fun r hr h => (k₂.gpr r hr h).trans (k₁.gpr r hr h), k₂.rd.trans k₁.rd,
        k₂.wr.trans k₁.wr, k₂.sp.trans k₁.sp, k₂.v.trans k₁.v, fun x hx ht => ?_⟩, I₂⟩
    rw [List.map_cons] at hx
    rw [k₂.mem x (fun w hw => hx w (List.mem_cons_of_mem _ hw)) ht,
      k₁.mem x (fun w hw => hx w (by rw [List.mem_singleton.mp hw]; exact List.mem_cons_self ..)) ht]

/-- `fprogOnce_conv`, of `fprogOnceL`. -/
theorem fprogOnceL_conv {f : Option String} {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {s : State} (hs : Scr s base size)
    (hM : ModOkA M size m s.mem base) {o₁ a₁ b₁ o₂ a₂ b₂ : Nat} {op : FOp} {ops : List FOp}
    (hle : ∀ x ∈ [o₁, a₁, b₁, o₂, a₂, b₂], x + 8 * M.n ≤ size ∧ x % 8 = 0) {K : State → Prop}
    (hK : ∀ t z : State, z.mem = t.mem → (∀ r, r ∉ clob M.n → z.gpr r = t.gpr r) → z.rd = t.rd → z.wr = t.wr →
      K t → K z)
    (h₁ : wordsVal s.mem base b₁ M.n < m)
    (h₂ : ∀ s₁, OpKeep M base o₁ s s₁ → ModOkA M size m s₁.mem base ∧ wordsVal s₁.mem base b₂ M.n < m)
    (h₃ : ∀ s₁ s₂, OpKeep M base o₁ s s₁ → wordsVal s₁.mem base o₁ M.n < m →
      wordsVal s₁.mem base o₁ M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a₁ M.n * wordsVal s.mem base b₁ M.n % m →
      OpKeep M base o₂ s₁ s₂ → wordsVal s₂.mem base o₂ M.n < m →
      wordsVal s₂.mem base o₂ M.n * 2 ^ (64 * M.n) % m =
        wordsVal s₁.mem base a₂ M.n * wordsVal s₁.mem base b₂ M.n % m →
      ∃ V E, Inv M base size m Sl V E s₂ ∧ (∀ q ∈ op :: ops, ∀ x ∈ q.out :: q.ins, Sl x) ∧
        readsOk (op :: ops) V = true ∧ ∀ s₃, ProgKeep M base ((op :: ops).map FOp.out) s₂ s₃ →
          Inv M base size m Sl (validAfter (op :: ops) V) (runOps (op :: ops) E) s₃ → K s₃) :
    WP isa (fprogOnceL f M (.mul o₁ a₁ b₁ :: .mul o₂ a₂ b₂ :: op :: ops)) s K := by
  have once := fprogOnce_conv hL hAl hm hs hM hle hK h₁ h₂ h₃
  unfold fprogOnceL
  split
  · rename_i f _
    split
    · next h =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hle
      obtain ⟨lo₁, la₁, lb₁, lo₂, la₂, lb₂⟩ := hle
      have hf : ∀ q ∈ op :: ops, regsFit M [q] = true := fun q hq => by
        simp only [regsFit, Bool.and_eq_true, List.all_eq_true] at h ⊢
        exact ⟨h.1, fun o ho => h.2 o (by
          rw [List.mem_singleton.mp ho]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))⟩
      simp only [regsFit, List.all_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨h4, ⟨pa₁, pb₁⟩, ⟨pa₂, pb₂⟩, -⟩ := h
      have scr : ∀ {W : List Nat} {a t : State}, Scr a base size → Mont.LinkKeep M base W a t → Scr t base size :=
        fun as k => ⟨(k.gpr _ (x0_not_clob' _) (by decide)).trans as.x0, k.wr ▸ as.wr, as.nowrap, as.enc⟩
      have virt : ∀ {o : Nat} {a t : State}, Mont.LinkKeep M base [o] a t →
          OpKeep M base o { s with mem := a.mem } { s with mem := t.mem } := fun k =>
        ⟨fun _ _ => rfl, rfl, rfl, rfl, fun x hx ht => k.mem x (fun w hw => List.mem_singleton.mp hw ▸ hx) ht⟩
      refine WP.seq (WP.mono (insOf_ok [(.x30, .v29, 0)] s (by simp) (by simp))
        fun a ⟨ag, am, ard, awr, asp, al, _⟩ => ?_)
      have as : Scr a base size := hs.of_keepRegs (rs := []) ⟨fun r _ => congrFun ag r, ard, awr, asp⟩ (by decide)
      have sa : ({ s with mem := a.mem } : State) = s := by rw [am]
      have body : WP isa (progs ((FOp.mul o₁ a₁ b₁ :: .mul o₂ a₂ b₂ :: op :: ops).map (opProgL f M))) a fun t =>
          t.v = a.v ∧ (∀ r, r ∉ clob M.n → r ≠ .x30 → t.gpr r = a.gpr r) ∧ t.rd = a.rd ∧ t.wr = a.wr ∧
          K { s with mem := t.mem } := by
        refine WP.seq (WP.mono (Mont.mulRegsBare_ok as (am ▸ hM) hAl.mod h4 lo₁.1 la₁.1 lb₁.1 pa₁ pb₁ lo₁.2 (am ▸ h₁))
          fun t₁ ⟨k₁, l₁, e₁⟩ => ?_)
        have v₁ := virt k₁
        rw [sa] at v₁
        rw [am] at e₁
        have m₁ := h₂ _ v₁
        refine WP.seq (WP.mono (Mont.mulRegsBare_ok (scr as k₁) m₁.1 hAl.mod h4 lo₂.1 la₂.1 lb₂.1 pa₂ pb₂ lo₂.2 m₁.2)
          fun t₂ ⟨k₂, l₂, e₂⟩ => ?_)
        obtain ⟨V, E, I, hS, hR, fin⟩ := h₃ _ _ v₁ l₁ e₁ (virt k₂) l₂ e₂
        exact WP.mono (progsL_ok hL hAl hm (op :: ops) (I.of_same_mem (scr (scr as k₁) k₂) rfl) hS hf hR)
          fun t₃ ⟨k₃, I₃⟩ => ⟨k₃.v.trans (k₂.v.trans k₁.v),
            fun r hr h => (k₃.gpr r hr h).trans ((k₂.gpr r hr h).trans (k₁.gpr r hr h)),
            k₃.rd.trans (k₂.rd.trans k₁.rd), k₃.wr.trans (k₂.wr.trans k₁.wr),
            fin { s with mem := t₃.mem } ⟨fun _ _ => rfl, rfl, rfl, rfl, k₃.mem⟩
              (I₃.of_same_mem ⟨hs.x0, hs.wr, hs.nowrap, hs.enc⟩ rfl)⟩
      refine WP.seq (WP.mono body fun t ⟨tv, tg, trd, twr, q⟩ => ?_)
      refine WP.mono (umovOf_ok [(.x30, .v29, 0)] t (by simp) (by simp)) fun z ⟨zm, zrd, zwr, _, zl, zg⟩ => ?_
      refine hK { s with mem := t.mem } z zm (fun r hr => ?_) (zrd.trans (trd.trans ard)) (zwr.trans (twr.trans awr)) q
      by_cases hx : r = .x30
      · rw [hx, zl (.x30, .v29, 0) (by simp)]
        show laneOf t .v29 0 = _
        rw [laneOf, tv]
        exact al (.x30, .v29, 0) (by simp)
      · rw [zg r (by simpa using hx), tg r hr hx, ag]
    · exact once
  · exact once

/-- A field program whose products are calls. -/
theorem fprogL_ok {f : Option String} {v : VReg} {l : Nat} (hl : l < 2) {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) (ops : List FOp) {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x)
    (hLo : ∀ op ∈ ops, Low M (op.out :: op.ins)) (hR : readsOk ops V = true) :
    WP isa (fprogL f M ops v l) s fun s' => ProgKeep M base (ops.map FOp.out) s s' ∧
      Inv M base size m Sl (validAfter ops V) (runOps ops E) s' := by
  unfold fprogL
  split
  · split
    · exact fprogB_ok hL hAl hm ops hI hS hLo hR
    split
    · next h =>
      have hf : ∀ op ∈ ops, regsFit M [op] = true := fun op hop => by
        simp only [regsFit, Bool.and_eq_true, List.all_eq_true] at h ⊢
        exact ⟨h.1, fun o ho => h.2 o (by rw [List.mem_singleton.mp ho]; exact hop)⟩
      refine WP.seq (WP.mono (insOf_ok [(.x30, v, l)] s (by simpa using hl) (by simp))
        fun a ⟨ag, am, ard, awr, asp, al, _⟩ => ?_)
      have ka : KeepRegs [] s a := ⟨fun r _ => congrFun ag r, ard, awr, asp⟩
      have Ia := hI.of_same_mem (hI.scr.of_keepRegs ka (by decide)) am
      refine WP.seq (WP.mono (progsL_ok hL hAl hm ops Ia hS hf hR) fun t ⟨kt, It⟩ => ?_)
      refine WP.mono (umovOf_ok [(.x30, v, l)] t (by simpa using hl) (by simp)) fun z ⟨zm, zrd, zwr, zsp, zl, zg⟩ => ?_
      have h30 : z.gpr .x30 = s.gpr .x30 := by
        rw [zl (.x30, v, l) (by simp)]
        show laneOf t v l = _
        rw [laneOf, kt.v]
        exact al (.x30, v, l) (by simp)
      refine ⟨⟨fun r hr => ?_, zrd.trans (kt.rd.trans ard), zwr.trans (kt.wr.trans awr), zsp.trans (kt.sp.trans asp),
        fun x hx ht => by rw [zm, kt.mem x hx ht, am]⟩, ?_⟩
      · by_cases h : r = .x30
        · rw [h, h30]
        · rw [zg r (by simpa using h), kt.gpr r hr h, ag]
      · exact It.of_same_mem (It.scr.of_keepRegs (rs := [.x30])
          ⟨fun r hr => zg r (by simpa using hr), zrd, zwr, zsp⟩ (by decide)) zm
    · exact fprogB_ok hL hAl hm ops hI hS hLo hR
  · exact fprogB_ok hL hAl hm ops hI hS hLo hR

/-- A formula of the ladder. -/
theorem ladProg_ok {f : Option String} {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop}
    (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) (ops : List FOp) {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x)
    (hLo : ∀ op ∈ ops, Low M (op.out :: op.ins)) (hR : readsOk ops V = true) :
    WP isa (ladProg f M ops) s fun s' => ProgKeep M base (ops.map FOp.out) s s' ∧
      Inv M base size m Sl (validAfter ops V) (runOps ops E) s' := by
  unfold ladProg
  split
  · exact fprogL_ok (by decide) hL hAl hm ops hI hS hLo hR
  · exact fprogB_ok hL hAl hm ops hI hS hLo hR

/-! ## The complete addition -/

/-- `o = p + q` by `rcb`, on slots of `Sl` that are apart (`RcbApart`; `p` may
be `q`), from a state holding `E`, in particular `p`, `q`, `a` and `3b`
(`rcbR`): `o` holds `rcbAdd` of their values, and the slots but those `rcb`
writes (`rcbW`) keep theirs. -/
theorem rcb_ok {M : Mod} {share : Bool} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {S : RcbSlots} {p q o : Pt} (hA : RcbApart S p q o)
    (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x) (hLow : Low M (rcbW S o ++ rcbR S p q)) {V : List Nat}
    {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (fprogB M (rcb S p q o) share) s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl (rcbW S o ++ V) (runOps (rcb S p q o) E) s' ∧
      (runOps (rcb S p q o) E o.x, runOps (rcb S p q o) E o.y, runOps (rcb S p q o) E o.z) =
        VG.Proof.Weierstrass.rcbAdd (E S.a) (E S.b3) (E p.x) (E p.y) (E p.z) (E q.x) (E q.y)
          (E q.z) ∧
      ∀ x, x ∉ rcbW S o → runOps (rcb S p q o) E x = E x := by
  have hR : readsOk (rcb S p q o) V = true := by
    rw [rcb_eq_rename]
    exact readsOk_mono (readsOk_rename _ rcbN_reads) hV
  refine WP.mono (fprogB_ok hL hAl hm _ hI (fun op hop x hx => hSl x (rcb_slots op hop x hx))
    (fun op hop => hLow.mono (rcb_slots op hop)) hR)
    fun s' ⟨hk, hI'⟩ => ⟨hk.mono fun w hw => ?_, hI'.sub fun x hx => ?_, rcb_run hA E,
      fun x hx => runOps_of_not_out _ _ fun op hop h => hx (h ▸ rcb_out op hop)⟩
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    exact rcb_out op hop
  · rw [mem_validAfter]
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inr (rcb_out_mem hx)
    · exact Or.inl hx

/-- A formula on numbered slots, renamed to `p`, `q` and `o`, run by the code `code` of a
field program: it writes only `rcbW S o`, and its result is what the numbered formula computes. -/
theorem ofN_progs_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} {code : List FOp → Prog isa}
    (hc : ∀ (ops : List FOp) {V : List Nat} {E : Nat → Fin m} {s : State}, Inv M base size m Sl V E s →
      (∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) → (∀ op ∈ ops, Low M (op.out :: op.ins)) → readsOk ops V = true →
      WP isa (code ops) s fun s' => ProgKeep M base (ops.map FOp.out) s s' ∧
        Inv M base size m Sl (validAfter ops V) (runOps ops E) s')
    {N : List FOp} (hN : NumOk N) {S : RcbSlots}
    {p q o : Pt} (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x)
    (hLow : Low M (rcbW S o ++ rcbR S p q)) {V : List Nat}
    {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (code (ofN N S p q o)) s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z] ++ V) (runOps (ofN N S p q o) E) s' ∧
      (runOps (ofN N S p q o) E o.x, runOps (ofN N S p q o) E o.y, runOps (ofN N S p q o) E o.z) =
        (runOps N (fun y => E (rcbσ S p q o y)) 6, runOps N (fun y => E (rcbσ S p q o y)) 7,
          runOps N (fun y => E (rcbσ S p q o y)) 8) := by
  have hR : readsOk (ofN N S p q o) V = true := readsOk_mono (ofN_readsOk hN S p q o) hV
  refine WP.mono (hc _ hI (fun op hop x hx => hSl x (ofN_slots op hop x hx))
    (fun op hop => hLow.mono (ofN_slots op hop)) hR)
    fun s' ⟨hk, hI'⟩ => ⟨hk.mono fun w hw => ?_, hI'.sub fun x hx => ?_, ?_⟩
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    exact ofN_out hN op hop
  · rw [mem_validAfter]
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inr (ofN_out_mem hN hx)
    · exact Or.inl hx
  · exact congr (congrArg Prod.mk (ofN_run hN hA E 6))
      (congr (congrArg Prod.mk (ofN_run hN hA E 7)) (ofN_run hN hA E 8))

/-- `ofN_progs_ok`, of `fprogB`. -/
theorem ofN_ok {M : Mod} {share : Bool} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {N : List FOp} (hN : NumOk N) {S : RcbSlots}
    {p q o : Pt} (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x)
    (hLow : Low M (rcbW S o ++ rcbR S p q)) {V : List Nat}
    {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (fprogB M (ofN N S p q o) share) s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z] ++ V) (runOps (ofN N S p q o) E) s' ∧
      (runOps (ofN N S p q o) E o.x, runOps (ofN N S p q o) E o.y, runOps (ofN N S p q o) E o.z) =
        (runOps N (fun y => E (rcbσ S p q o y)) 6, runOps N (fun y => E (rcbσ S p q o y)) 7,
          runOps N (fun y => E (rcbσ S p q o y)) 8) :=
  ofN_progs_ok (fun ops {_ _ _} hI hS hLo hR => fprogB_ok hL hAl hm ops hI hS hLo hR) hN hA hSl hLow hI hV

/-- `o = p + q` by Algorithm 4 (`a = -3`, with `b` in `S.b3`). -/
theorem rcb3_ok {M : Mod} {share : Bool} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {S : RcbSlots} {p q o : Pt}
    (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x) (hLow : Low M (rcbW S o ++ rcbR S p q))
    {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (fprogB M (rcb3 S p q o) share) s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z] ++ V) (runOps (rcb3 S p q o) E) s' ∧
      (runOps (rcb3 S p q o) E o.x, runOps (rcb3 S p q o) E o.y, runOps (rcb3 S p q o) E o.z) =
        VG.Proof.Weierstrass.rcbAdd3 (E S.b3) (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) (E q.z) := by
  rw [rcb3_eq]
  exact WP.mono (ofN_ok hL hAl hm rcb3N_ok hA hSl hLow hI hV) fun s' ⟨k, I, v⟩ =>
    ⟨k, I, v.trans (rcb3N_run _)⟩

/-- `rcb3_ok`, its products calls where the function is given. -/
theorem rcb3L_ok {f : Option String} {v : VReg} {l : Nat} (hl : l < 2) {M : Mod} {base : Addr} {size m : Nat}
    [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hAl : Aligned M Sl) (hm : UnitMod m (2 ^ (64 * M.n))) {S : RcbSlots} {p q o : Pt}
    (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x) (hLow : Low M (rcbW S o ++ rcbR S p q))
    {V : List Nat} {E : Nat → Fin m}
    {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V) :
    WP isa (fprogL f M (rcb3 S p q o) v l) s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z] ++ V) (runOps (rcb3 S p q o) E) s' ∧
      (runOps (rcb3 S p q o) E o.x, runOps (rcb3 S p q o) E o.y, runOps (rcb3 S p q o) E o.z) =
        VG.Proof.Weierstrass.rcbAdd3 (E S.b3) (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) (E q.z) := by
  rw [rcb3_eq]
  exact WP.mono (ofN_progs_ok (fun ops {_ _ _} hI hS hLo hR => fprogL_ok hl hL hAl hm ops hI hS hLo hR)
    rcb3N_ok hA hSl hLow hI hV) fun s' ⟨k, I, v⟩ => ⟨k, I, v.trans (rcb3N_run _)⟩

end VG.Proof.Weierstrass.AArch64
