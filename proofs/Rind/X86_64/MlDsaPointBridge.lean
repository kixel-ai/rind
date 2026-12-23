module
public import Rind.X86_64.Abi
public import Rind.X86_64.MlDsaPointAsm
public import Rind.X86_64.MlDsaTables
public import Rind.X86_64.SysVProof
import Rind.MlDsaCall
@[expose] public section

/-! The generic call rule gives the pointwise proofs their entry state and
turns their result into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64
open rind.x86_64.mldsa rind.x86_64.sysv Rind.X86_64.MlDsa rind.x86_64.asm rind.spec.s2n.mldsa

namespace rind.x86_64.point

/-- The two table prefixes printed by rind-asm are exactly the words read
by the proofs and the tables extracted from s2n-bignum. -/
theorem registered_tables :
    (Rind.X86_64.inlineStatics.any fun t => t.staticPath == "rind::low::x86_64::mldsa::POINTWISE_QDATA" &&
      t.words == qwords 1) = true ∧
    (Rind.X86_64.inlineStatics.any fun t => t.staticPath == "rind::low::x86_64::mldsa::qdata::QDATA" &&
      t.words == qwords 4) = true ∧
    qwords 1 = MlDsaTables.pointwiseConsts.map (BitVec.ofInt 32) ∧
    qwords 4 = MlDsaTables.pointwiseAccConsts.map (BitVec.ofInt 32) := by
  decide +kernel

abbrev Coeffs := Std.Array I32 256#usize
abbrev Rows (n : Usize) := Std.Array low.generic.mldsa_poly.MldsaPoly n

def word {n : Usize} (p : Rows n) (i : Nat) := ((p.val[i / 256]!).val[i % 256]!).val

/-- `bs` are the bytes of `n` integers, each given by `x`. -/
def Ints (bs : List (BitVec 8)) (n : Nat) (x : Nat → Int) : Prop :=
  ∃ ws : List (BitVec 32), bs = le ws ∧ ws.map (·.toInt) = (List.range n).map x

/-- What the four descriptions share. `x` and `y` index the coefficients of `a` and `b`. -/
structure Describes (d : CallDesc Coeffs) (n : Nat) (c a b q : List (BitVec 8)) (x y : Nat → Int) : Prop where
  args : d.args = [(.rdi, .refMut c 32), (.rsi, .ref a 32), (.rdx, .ref b 32), (.rcx, .ref q 32)]
  stack : d.stack = 0
  clobbers : d.clobbers = [.rax, .rcx, .rdi, .rdx, .rsi]
  c : c.length = 1024
  a : Ints a (256*n) x
  b : Ints b (256*n) y
  q : q.length = (if n = 1 then 64 else 2496) ∧ ∃ rest, q = le (qwords n ++ rest)

theorem Ints.length {bs : List (BitVec 8)} {n : Nat} {x : Nat → Int} : Ints bs n x → bs.length = 4 * n
  | ⟨ws, e, hx⟩ => by rw [e, le_length (k := 4), show ws.length = n by simpa using congrArg List.length hx]

/-- Coefficients whose bytes memory holds. -/
theorem coeffs {m : Mem} {p : Addr} {n k : Nat} {bs : List (BitVec 8)} {x : Nat → Int}
    (h : memoryBytes m p k = bs) (hx : Ints bs n x) : ∀ i < n, coeff m p i = x i := fun i hi => by
  obtain ⟨ws, rfl, hx⟩ := hx
  have len : ws.length = n := by simpa using congrArg List.length hx
  have e := List.getElem_of_eq hx (i := i) (by simp [len, hi])
  simp only [List.getElem_map, List.getElem_range] at e
  exact (congrArg BitVec.toInt (read_le (k := 4) (by decide) h i (by omega))).trans e

theorem words_eq {m : Mem} {p : Addr} {k : Nat} {ws rest : List (BitVec 32)}
    (h : memoryBytes m p k = le (ws ++ rest)) (len : ws.length = 16) : words m p = ws := by
  apply List.ext_getElem (by simp [words, len])
  intro i h1 h2
  simp only [words, List.getElem_map, List.getElem_range]
  exact (read_le (k := 4) (by decide) h i (by rw [List.length_append]; omega)).trans (List.getElem_append_left h2)

private theorem cells' (p : Coeffs) :
    (p.val.map (·.bv)).map (·.toInt) = (List.range 256).map fun i => (p.val[i]!).val := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp at h1
  simp [h1]

theorem cells (p : Coeffs) : Ints (bytes p) 256 fun i => (p.val[i]!).val :=
  ⟨_, flatMap_le IScalar.bv p.val, cells' p⟩

/-- Row `i / 256` of consecutive rows holds coefficient `i`. -/
theorem flat {n : Usize} (p : Rows n) : Ints (bytes p) (256*n.val) (word p) := by
  refine ⟨p.val.flatMap (·.val.map (·.bv)), ?_, ?_⟩
  · rw [le, List.flatMap_assoc]
    exact List.flatMap_congr fun row _ => flatMap_le IScalar.bv row.val
  unfold word
  rw [← p.property]
  induction p.val with
  | nil => rfl
  | cons row rest ih =>
    rw [List.flatMap_cons, List.map_append, ih, cells', List.length_cons, Nat.mul_succ 256 rest.length,
      Nat.add_comm (256 * rest.length), List.range_add, List.map_append, List.map_map]
    refine congrArg₂ _ (List.map_congr_left fun i hi => ?_) (List.map_congr_left fun i _ => ?_)
    · have := List.mem_range.mp hi
      simp [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
    · simp [Nat.add_div_left]

theorem prefix_bytes {n : Usize} (q : Std.Array I32 n) {ws : List (BitVec 32)}
    (h : (q.val.take 16).map (·.bv) = ws) : ∃ rest, bytes q = le (ws ++ rest) :=
  ⟨(q.val.drop 16).map (·.bv), by
    rw [← h, ← List.map_append, List.take_append_drop]; exact flatMap_le IScalar.bv q.val⟩

section
variable {d : CallDesc Coeffs} {n : Nat} {c a b q : List (BitVec 8)} {x y : Nat → Int}

/-- The generic rule gives the entry state that the proofs assume. -/
theorem bridge (h : Describes d n c a b q x y) {s : S} (e : Entry d s)
    (hx : Bounded n (if n = 1 then 75423752 else 8380416) x) (hy : Bounded n 75423752 y) :
    Pre n s ∧ (∀ k < 256*n, input s .rsi k = x k) ∧ (∀ k < 256*n, input s .rdx k = y k) := by
  obtain ⟨args, -, rd, wr, -, shared⟩ := e
  have la : a.length = 1024*n := by rw [h.a.length]; omega
  have lb : b.length = 1024*n := by rw [h.b.length]; omega
  have reads : refs d.args s.vg.gpr = [src s .rsi n, src s .rdx n, table s n] := by
    simp [h.args, refs, la, lb, h.q.1, src, table]
  have writes : refMuts d.args s.vg.gpr = [out s] := by simp [h.args, refMuts, h.c, out]
  rw [h.args] at args
  simp only [List.forall_mem_cons, Arg.At] at args
  obtain ⟨⟨-, ac⟩, ⟨ma, aa⟩, ⟨mb, ab⟩, ⟨mq, aq⟩, -⟩ := args
  rw [reads] at rd shared
  rw [writes, h.stack] at wr
  have sep := fun r hr => shared r hr (out s) (by rw [owned, writes]; exact .tail _ (.head _))
  have ax := coeffs ma h.a
  have ay := coeffs mb h.b
  refine ⟨⟨rd, wr, sep _ (.head _), sep _ (.tail _ (.head _)), sep _ (.tail _ (.tail _ (.head _))), ac, aa, ab, aq,
    words_eq (mq.trans h.q.2.choose_spec) (by unfold qwords; split <;> rfl), ?_, ?_⟩, ax, ay⟩
  · intro k hk; rw [show input s .rsi k = x k from ax k hk]; exact hx k hk
  · intro k hk; rw [show input s .rdx k = y k from ay k hk]; exact hy k hk

/-- A proof of the block gives Rust's result. -/
theorem result (h : Describes d n c a b q x y) {rust : Result Coeffs} {prog : Prog I} (sound : abi.Sound (d.call rust prog))
    (correct : ∀ s, Pre n s → ∃ t u, Exec I prog s t u ∧ Post n s u)
    (hx : Bounded n (if n = 1 then 75423752 else 8380416) x) (hy : Bounded n 75423752 y) :
    rust ⦃ r => ∀ j < 256, ResultAt n x y (fun i => (r.val[i]!).val) j ⦄ := by
  refine sound _ fun s e => ?_
  obtain ⟨pre, ax, ay⟩ := bridge h e hx hy
  obtain ⟨t, u, run, p⟩ := correct s pre
  have writes : refMuts d.args s.vg.gpr = [out s] := by simp [h.args, refMuts, h.c, out]
  have rest := p.frame.rest
  simp only [other, Prod.mk.injEq] at rest
  refine ⟨t, u, run, ⟨fun r hr => p.frame.gpr r ?_, fun _ => ?_, rest.2.2.1, ?_⟩, ?_⟩
  · rw [h.clobbers] at hr; exact fun m => hr (by revert m; cases r <;> decide)
  · exact Prod.ext rest.1 (Prod.ext rest.2.1 rest.2.2.2.2.2.2)
  · intro a ha
    exact p.done.mem a (ha _ (by rw [owned, writes]; exact .tail _ (.head _)))
  intro r hr j hj
  change bytes r = contents _ (refMuts d.args s.vg.gpr) at hr
  rw [writes, contents, List.flatMap_singleton] at hr
  have res := p.done.result j hj
  unfold ResultAt at res ⊢
  have view := coeffs (n := 256) (x := fun i => (r.val[i]!).val) hr.symm (cells r) j hj
  change coeff u.vg.mem (s.vg.gpr .rdi) j = _ at view
  rw [view, accSum_congr hj ax ay] at res
  exact res
end

/-- The product of two polynomials. -/
theorem mldsa_pointwise_spec (c a b : Coeffs) (qdata : Std.Array I32 16#usize)
    (hq : qdata.val.map (·.bv) = qwords 1)
    (ha : Bounded 1 (if 1 = 1 then 75423752 else 8380416) fun i => (a.val[i]!).val)
    (hb : Bounded 1 75423752 fun i => (b.val[i]!).val) :
    low.x86_64.mldsa_pointwise.mldsa_pointwise c a b qdata ⦃ r => ∀ j < 256,
      ResultAt 1 (fun i => (a.val[i]!).val) (fun i => (b.val[i]!).val) (fun i => (r.val[i]!).val) j ⦄ :=
  result (h := {
    args := rfl, stack := rfl, clobbers := rfl
    c := by simp
    a := cells a
    b := cells b
    q := ⟨by simp, prefix_bytes _ (by rw [List.take_of_length_le (by simp), hq])⟩ }) (sysv_x86_64_call.mldsa (.l1 c a b qdata)) mldsa_pointwise_correct.1 ha hb

theorem mldsa_pointwise_acc_l4_spec (c : Coeffs) (a b : Rows 4#usize) (qdata : Std.Array I32 624#usize)
    (hq : (qdata.val.take 16).map (·.bv) = qwords 4)
    (ha : Bounded 4 (if 4 = 1 then 75423752 else 8380416) (word a)) (hb : Bounded 4 75423752 (word b)) :
    low.x86_64.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4 c a b qdata ⦃ r => ∀ j < 256,
      ResultAt 4 (word a) (word b) (fun i => (r.val[i]!).val) j ⦄ :=
  result (h := {
    args := rfl, stack := rfl, clobbers := rfl
    c := by simp
    a := flat a
    b := flat b
    q := ⟨by simp, prefix_bytes _ hq⟩ }) (sysv_x86_64_call.mldsa (.l4 c a b qdata)) mldsa_pointwise_acc_l4_correct.1 ha hb

theorem mldsa_pointwise_acc_l5_spec (c : Coeffs) (a b : Rows 5#usize) (qdata : Std.Array I32 624#usize)
    (hq : (qdata.val.take 16).map (·.bv) = qwords 5)
    (ha : Bounded 5 (if 5 = 1 then 75423752 else 8380416) (word a)) (hb : Bounded 5 75423752 (word b)) :
    low.x86_64.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5 c a b qdata ⦃ r => ∀ j < 256,
      ResultAt 5 (word a) (word b) (fun i => (r.val[i]!).val) j ⦄ :=
  result (h := {
    args := rfl, stack := rfl, clobbers := rfl
    c := by simp
    a := flat a
    b := flat b
    q := ⟨by simp, prefix_bytes _ hq⟩ }) (sysv_x86_64_call.mldsa (.l5 c a b qdata)) mldsa_pointwise_acc_l5_correct.1 ha hb

theorem mldsa_pointwise_acc_l7_spec (c : Coeffs) (a b : Rows 7#usize) (qdata : Std.Array I32 624#usize)
    (hq : (qdata.val.take 16).map (·.bv) = qwords 7)
    (ha : Bounded 7 (if 7 = 1 then 75423752 else 8380416) (word a)) (hb : Bounded 7 75423752 (word b)) :
    low.x86_64.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7 c a b qdata ⦃ r => ∀ j < 256,
      ResultAt 7 (word a) (word b) (fun i => (r.val[i]!).val) j ⦄ :=
  result (h := {
    args := rfl, stack := rfl, clobbers := rfl
    c := by simp
    a := flat a
    b := flat b
    q := ⟨by simp, prefix_bytes _ hq⟩ }) (sysv_x86_64_call.mldsa (.l7 c a b qdata)) mldsa_pointwise_acc_l7_correct.1 ha hb

end rind.x86_64.point
