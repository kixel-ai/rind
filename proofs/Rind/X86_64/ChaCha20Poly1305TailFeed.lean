module
public import Rind.X86_64.ChaCha20Poly1305TailRows
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.spec.chacha20stream (bump keyBlock)
open Rind.X86_64.ChaCha20Poly1305
open rind.x86_64.polyhashad (execBlock_append_of)

/-!
# Feed-forward in the smaller tails

Both directions add the saved rows in descending group order. Each group
uses the same constant and key, but its own saved counter and nonce.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small

open WideFeed (Block packed packed_eq Keeps)

def single (a b c d : XReg) (off : Int) : List Ins :=
  [.xload .paddd a (.sym (k 0)), .xload .paddd b (.op (m .rbp 48)),
   .xload .paddd c (.op (m .rbp 64)), .xload .paddd d (.op (m .rbp off))]

structure Saved (g : State) (st : Block) (i : Nat) (off : Int) : Prop where
  sigma : g.load128 (kAt g.syms 0) = some (row st 0)
  aligned : (kAt g.syms 0).toNat % 16 = 0
  key0 : g.load128 (spillAt g 48) = some (row st 1)
  key1 : g.load128 (spillAt g 64) = some (row st 2)
  ctr : g.load128 (spillAt g off) = some (row (bump st i) 3)
  align : ∀ n ∈ [48, 64, off], (spillAt g n).toNat % 16 = 0

private theorem single_eq {s : S} {g : State} {st : Block} {i : Nat} {a b c d : XReg} (off : Int)
    (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (h : st.length = 16) (frame : novec s.vg = novec g) (slots : Saved g st i off)
    (rows : Rows s.vg a b c d (chacha20.innerBlock^[10] (bump st i))) :
    ∃ t w, execBlock I (single a b c d off) s = some (t, w) ∧
      Rows t.vg a b c d (keyBlock (bump st i)) ∧ Keeps s t [a, b, c, d] := by
  have ld : s.vg.load128 = g.load128 := by
    change (novec s.vg).load128 = (novec g).load128
    rw [frame]
  have bp : ∀ n, spillAt s.vg n = spillAt g n := by
    change ∀ n, spillAt (novec s.vg) n = spillAt (novec g) n
    rw [frame]; exact fun _ => rfl
  have sy : s.vg.syms = g.syms := by
    change (novec s.vg).syms = (novec g).syms
    rw [frame]
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := ne
  obtain ⟨A, B, C, D⟩ := rows
  obtain ⟨sigma, al, k0, k1, ctr, align⟩ := slots
  simp only [execBlock_acc]
  vec_run [single, ea_op_rbp, gpr_setXmm, spillAt_fold, bp, sy, ld, sigma, al, k0, k1, ctr,
    align 48 (by simp), align 64 (by simp), align off (by simp),
    ab.symm, ac.symm, ad.symm, bc.symm, bd.symm, cd.symm, A, B, C, D,
    fun n => WideFeed.feed h n 0 (by decide), fun n => WideFeed.feed h n 1 (by decide),
    fun n => WideFeed.feed h n 2 (by decide), WideFeed.last h]
  refine ⟨_, _, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · simp only [Rows, xmm_setXmm, ab, ac, ad, bc, bd, cd, ↓reduceIte, and_self]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true] at hr
    simp only [xmm_setXmm, ymmHi_setXmm, zmmHi_setXmm, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ↓reduceIte, and_self]

def offset (pair : Bool) (r : Group) : Int :=
  if pair then 160 + 32 * slot r else 96 + 16 * slot r

def adds (pair : Bool) (r : Group) : List Ins :=
  r.apply fun a b c d _ => (if pair then packed else single) a b c d (offset pair r)

def feedCode (d : Width) := (groups d).reverse.flatMap (adds (paired d))

example : SealSse.tail64RoundsAndX1hash_2 = feedCode .s64 ∧ OpenSse.tail64Rounds_2 = feedCode .s64 ∧
    SealSse.tail128RoundsAndX1hash_2.take 8 = feedCode .s128 ∧ OpenSse.tail128Rounds_2.take 8 = feedCode .s128 ∧
    SealSse.tail192RoundsAndX1hash_2.take 12 = feedCode .s192 ∧ OpenSse.tail192Finish.take 12 = feedCode .s192 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example : SealAvx2.tail128RoundsAnd2xhash_2.take 4 = feedCode .a128 ∧ OpenAvx2.tail128Rounds_2.take 4 = feedCode .a128 ∧
    SealAvx2.tail256RoundsAnd2xhash_2.take 8 = feedCode .a256 ∧ OpenAvx2.tail256Done.take 8 = feedCode .a256 ∧
    SealAvx2.tail384RoundsAnd2xhash_2.take 12 = feedCode .a384 ∧ OpenAvx2.tail384Done.take 12 = feedCode .a384 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The counter load is required only for the groups this width actually uses. -/
def Slots (d : Width) (g : State) (st : Block) (i : Nat) : Prop :=
  ∀ r ∈ groups d,
    if paired d then
      g.load256 (kAt g.syms 0) = some (row st 0 ++ row st 0) ∧
      g.load256 (spillAt g 64) = some (row st 1 ++ row st 1) ∧
      g.load256 (spillAt g 96) = some (row st 2 ++ row st 2) ∧
      g.load256 (spillAt g (offset true r)) = some
        (row (bump st (counter d i r true)) 3 ++ row (bump st (counter d i r false)) 3)
    else Saved g st (counter d i r false) (offset false r)

private def regs (r : Group) := r.apply fun a b c d _ => [a, b, c, d]

private def Holds (d : Width) (g : State) (st : Block) (i : Nat) (r : Group) (f : Block → Block) : Prop :=
  ∀ hi, (hi = true → paired d = true) → get hi r g = words (f (bump st (counter d i r hi)))

variable {d : Width} {s t : S} {g : State} {st : Block} {i : Nat} {r : Group}

private theorem unchanged {q : Group} (h : Keeps s t (regs r)) (ne : q ≠ r) (hi : Bool) :
    get hi q t.vg = get hi q s.vg := by
  have eq (x : XReg) (hx : x ∉ regs r) :
      (if hi then t.vg.ymmHi else t.vg.xmm) x = (if hi then s.vg.ymmHi else s.vg.xmm) x := by
    cases hi
    · exact (h.other x hx).1
    · exact (h.other x hx).2.1
  cases q <;> cases r <;> try contradiction
  all_goals
    simp only [get, lane, Group.apply, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply eq <;> decide

private theorem one (len : st.length = 16) (slots : Slots d g st i) (frame : novec s.vg = novec g)
    (live : r ∈ groups d) (rows : Holds d s.vg st i r (chacha20.innerBlock^[10])) :
    ∃ t w, execBlock I (adds (paired d) r) s = some (t, w) ∧ Holds d t.vg st i r keyBlock ∧
      Keeps s t (regs r) := by
  have loads := slots r live
  have lo := rows false (by simp)
  cases p : paired d with
  | false =>
    rw [ite_eq_right (by simp [p])] at loads
    cases r <;> simp only [get, lane, Group.apply, words, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at lo
    all_goals
      obtain ⟨t, w, e, out, keep⟩ := single_eq _ (by decide) len frame loads lo
      refine ⟨t, w, e, ?_, keep⟩
      intro hi valid
      cases hi
      · exact Prod.ext out.1 (Prod.ext out.2.1 (Prod.ext out.2.2.1 out.2.2.2))
      · simp [p] at valid
  | true =>
    rw [ite_eq_left p] at loads
    obtain ⟨sigma, k0, k1, ctr⟩ := loads
    have hi := rows true (fun _ => p)
    cases r <;> simp only [get, lane, Group.apply, words, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at lo hi
    all_goals
      obtain ⟨t, w, e, ⟨l, u⟩, keep⟩ := packed_eq _ (by decide) len frame sigma k0 k1 ctr ⟨lo, hi⟩
      refine ⟨t, w, e, ?_, keep⟩
      intro upper _
      cases upper
      · exact Prod.ext l.1 (Prod.ext l.2.1 (Prod.ext l.2.2.1 l.2.2.2))
      · exact Prod.ext u.1 (Prod.ext u.2.1 (Prod.ext u.2.2.1 u.2.2.2))

private theorem batch (len : st.length = 16) (slots : Slots d g st i) (rs : List Group)
    (live : ∀ r ∈ rs, r ∈ groups d) (distinct : rs.Nodup) (frame : novec s.vg = novec g)
    (initial : ∀ r ∈ rs, Holds d s.vg st i r (chacha20.innerBlock^[10])) :
    ∃ t w, execBlock I (rs.flatMap (adds (paired d))) s = some (t, w) ∧
      (∀ r ∈ rs, Holds d t.vg st i r keyBlock) ∧ (∀ q ∉ rs, ∀ hi, get hi q t.vg = get hi q s.vg) ∧
      novec t.vg = novec s.vg ∧ t.lo = s.lo ∧ t.k = s.k := by
  induction rs generalizing s with
  | nil => exact ⟨s, [], rfl, by simp, fun _ _ _ => rfl, rfl, rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    obtain ⟨u, _, e, out, keep⟩ := one len slots frame (live r (by simp)) (initial r (by simp))
    have next (q : Group) (mem : q ∈ rs) : Holds d u.vg st i q (chacha20.innerBlock^[10]) := by
      intro hi valid
      rw [unchanged keep (show q ≠ r by rintro rfl; contradiction)]
      exact initial q (List.mem_cons_of_mem _ mem) hi valid
    obtain ⟨t, _, et, outs, still, scalar, lo, k⟩ :=
      ih (fun q h => live q (List.mem_cons_of_mem _ h)) nodup (keep.scalar.trans frame) next
    rw [List.flatMap_cons]
    refine ⟨t, _, execBlock_append_of e et, ?_, ?_, scalar.trans keep.scalar, lo.trans keep.lo, k.trans keep.k⟩
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | mem
      · intro hi valid
        rw [still _ fresh]
        exact out hi valid
      · exact outs q mem
    · intro q miss hi
      simp only [List.mem_cons, not_or] at miss
      exact (still q miss.2 hi).trans (unchanged keep miss.1 hi)

/-- Both directions return one to six consecutive keystream blocks without changing memory. -/
theorem feed (len : st.length = 16) (slots : Slots d s.vg st i)
    (initial : Blocks d s.vg st i (chacha20.innerBlock^[10])) :
    ∃ t w, execBlock I (feedCode d) s = some (t, w) ∧ Blocks d t.vg st i keyBlock ∧
      novec t.vg = novec s.vg ∧ t.lo = s.lo ∧ t.k = s.k := by
  have distinct : (groups d).reverse.Nodup := by cases d <;> simp [groups]
  obtain ⟨t, w, e, out, _, f⟩ := batch len slots (groups d).reverse
    (fun _ h => List.mem_reverse.mp h) distinct (s := s) rfl (fun r h => initial r (List.mem_reverse.mp h))
  exact ⟨t, w, e, fun r h => out r (List.mem_reverse.mpr h), f⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.feed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.feed
