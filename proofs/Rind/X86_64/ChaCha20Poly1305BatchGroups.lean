module
public import Rind.X86_64.ChaCha20Poly1305BatchAvx
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (bump keyBlock ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# The full groups preceding the last open or seal loop

The highest live register group is the first to be stored. After each
group, the remaining registers still describe consecutive blocks, and
the next offset follows the last completed byte.
-/

namespace rind.x86_64.chacha20poly1305asm.Batch

open WideFeed (Block)
open Interleave (Group)
open Interleave.Small (Width Blocks paired groups get words)

def stride (p : Bool) : Nat := if p then 2 else 1

def leading : Width → List Group
  | .s64 | .a128 => []
  | .s128 | .a256 => [.second]
  | .s192 | .a384 => [.third, .second]

def count (d : Width) := (leading d).length * stride (paired d)

def group (p : Bool) (r : Group) (o : Nat) := if p then avx r o else sse r o

def code (p : Bool) : List Group → Nat → List Ins
  | [], _ => []
  | r :: rs, o => group p r o ++ code p rs (o + 64 * stride p)

def Live (p : Bool) (g : State) (st : Block) (i : Nat) (r : Group) : Prop :=
  ∀ hi : Bool, (hi → p) → get hi r g = words (keyBlock (bump st (i + 1 + hi.toNat)))

def Available (p : Bool) (g : State) (st : Block) : Nat → List Group → Prop
  | i, [] => OpenXor.GroupRows p g st i
  | i, r :: rs => Live p g st i r ∧ Available p g st (i + stride p) rs

variable {b : Buffer} {j o i n : Nat} {s t : S} {r : Group} {st : Block} {p : Bool} {d : Width}

theorem available (h : Blocks d s.vg st i keyBlock) :
    Available (paired d) s.vg st i (leading d) := by
  cases d <;> first
    | exact OpenXor.last_group h
    | exact ⟨h .second (by simp [groups]), OpenXor.last_group h⟩
    | exact ⟨h .third (by simp [groups]), h .second (by simp [groups]), OpenXor.last_group h⟩

private theorem keep (f : Other r s t) (rs : List Group) (nr : r ∉ rs) (ne : r ≠ .first)
    (a : Available p s.vg st i rs) : Available p t.vg st i rs := by
  induction rs generalizing i with
  | nil =>
    intro hi ok
    rw [f _ ne.symm]
    exact a hi ok
  | cons q rs ih =>
    rw [Available] at a ⊢
    obtain ⟨neq, outside⟩ := not_or.mp (mt List.mem_cons.mpr nr)
    exact ⟨fun hi ok => (f _ (Ne.symm neq) hi).trans (a.1 hi ok), ih outside a.2⟩

private theorem one_group (h : At b j o s) (fit : j + o + 64 * stride p ≤ b.len)
    (len : st.length = 16) (ks : b.ks = ksOf st n) (idx : j + o = 64 * i) (rows : Live p s.vg st i r) :
    ∃ t w, execBlock I (group p r o) s = some (t, w) ∧ At b j (o + 64 * stride p) t ∧
      Buffer.Keeps s t ∧ Other r s t := by
  cases p
  · exact sse_eq h fit len ks idx (rows false (by simp))
  · exact avx_eq h fit len ks idx (fun hi => rows hi (by simp))

theorem run (h : At b j o s) (rs : List Group) (unique : (rs ++ [Group.first]).Nodup)
    (fit : j + o + 64 * (rs.length * stride p) ≤ b.len)
    (len : st.length = 16) (ks : b.ks = ksOf st n) (idx : j + o = 64 * i)
    (rows : Available p s.vg st i rs) :
    ∃ t w, execBlock I (code p rs o) s = some (t, w) ∧ At b j (o + 64 * (rs.length * stride p)) t ∧
      Buffer.Keeps s t ∧ OpenXor.GroupRows p t.vg st (i + rs.length * stride p) := by
  induction rs generalizing i o s with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
    exact ⟨s, [], rfl, h, .refl _, rows⟩
  | cons r rs ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton, not_or] at unique
    rw [List.length_cons, Nat.succ_mul rs.length, Nat.mul_add] at fit
    rw [Available] at rows
    obtain ⟨u, _, e, hu, f, other⟩ := one_group h (by omega) len ks idx rows.1
    have more := keep other rs unique.1.1 unique.1.2 rows.2
    obtain ⟨t, _, run, ht, g, last⟩ := ih hu unique.2 (by omega) (by omega) more
    rw [List.length_cons, Nat.succ_mul rs.length, Nat.mul_add,
      show o + (64 * (rs.length * stride p) + 64 * stride p) = o + 64 * stride p + 64 * (rs.length * stride p) by omega,
      show i + (rs.length * stride p + stride p) = i + stride p + rs.length * stride p by omega]
    exact ⟨t, _, execBlock_append_of e run, ht, f.trans g, last⟩

theorem leading_eq (c : b.Cursor (64 * i) s) (wr : InRegions s.vg.wr b.ptr b.len)
    (fit : 64 * (i + count d) ≤ b.len) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (rows : Blocks d s.vg st i keyBlock) :
    ∃ t w, execBlock I (code (paired d) (leading d) 0) s = some (t, w) ∧
      At b (64*i) (64 * count d) t ∧ Buffer.Keeps s t ∧ OpenXor.GroupRows (paired d) t.vg st (i + count d) := by
  have uniq : (leading d ++ [Group.first]).Nodup := by cases d <;> simp [leading]
  have e := run (start c wr) _ uniq (by rw [Nat.add_zero, ← Nat.mul_add]; exact fit) len ks rfl (available rows)
  simpa only [Nat.zero_add, count] using e

end rind.x86_64.chacha20poly1305asm.Batch

/-- info: 'rind.x86_64.chacha20poly1305asm.Batch.leading_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Batch.leading_eq
