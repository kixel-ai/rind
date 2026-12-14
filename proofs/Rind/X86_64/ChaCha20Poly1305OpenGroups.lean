module
public import Rind.X86_64.ChaCha20Poly1305BatchGroups
public import Rind.X86_64.ChaCha20Poly1305OpenPath
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf keyBlock)
open Rind.X86_64.ChaCha20Poly1305

/-!
# All six register-only open tails

The displacement advances by one block or pair at a time. Only after
the final permutation do both pointers and the remaining length catch
up with the completed stores.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail

open WideFeed (Block)
open Batch (count leading)

def adjust (p : Bool) (k : Nat) : List Ins :=
  let o := 64 * k
  let sub : Ins := .vg (.alu .sub .rbx (.imm o))
  let move : List Ins := [.lea .rsi (m .rsi o), .lea .rdi (m .rdi o)]
  if o = 0 then [] else if p then move ++ [sub] else sub :: move

def stores (d : Width) := Batch.code (paired d) (leading d) 0 ++ OpenXor.order (paired d) ++ adjust (paired d) (count d)

example : OpenSse.tail64Rounds_2 = feedCode .s64 ++ stores .s64 ∧
    OpenSse.tail128Rounds_2 = feedCode .s128 ++ stores .s128 ∧
    OpenSse.tail192Finish = feedCode .s192 ++ stores .s192 := ⟨rfl, rfl, rfl⟩

example : OpenAvx2.tail128Rounds_2 = feedCode .a128 ++ stores .a128 ∧
    OpenAvx2.tail256Done = feedCode .a256 ++ stores .a256 ∧
    OpenAvx2.tail384Done = feedCode .a384 ++ stores .a384 := ⟨rfl, rfl, rfl⟩

variable {s u t : S} {b : Buffer} {st : Block} {i n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region} {d : Width} {q : OpenTail}

private theorem adjusted (s : S) (p : Bool) (k : Nat) (bound : k ≤ 6) :
    let o := BitVec.ofNat 64 (64 * k)
    ∃ t, execBlock I (adjust p k) s = some (t, []) ∧ Buffer.Keeps s t ∧
      t.vg.gpr .rsi = s.vg.gpr .rsi + o ∧ t.vg.gpr .rdi = s.vg.gpr .rdi + o ∧
      t.vg.gpr .rbx = s.vg.gpr .rbx - o ∧ t.vg.mem = s.vg.mem ∧
      t.vg.xmm = s.vg.xmm ∧ t.vg.ymmHi = s.vg.ymmHi := by
  dsimp only
  by_cases z : k = 0
  · subst k
    simp only [adjust, Nat.mul_zero, ↓reduceIte]
    exact ⟨s,rfl,.refl _,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm,(BitVec.sub_zero _).symm,rfl,rfl,rfl⟩
  have pos : 1 ≤ k := by omega
  cases p <;> interval_cases k
  all_goals
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rfl
    refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    intro r hr
    simp only [List.mem_cons, not_or] at hr
    first
    | change (if r = .rdi then _ else if r = .rsi then _ else if r = .rbx then _ else s.vg.gpr r) = _
    | change (if r = .rbx then _ else if r = .rdi then _ else if r = .rsi then _ else s.vg.gpr r) = _
    simp [hr.1, hr.2.1, hr.2.2.1]

theorem after_groups {p : Bool} {k : Nat} (bound : k ≤ 6) (hu : Batch.At b (64*i) (64*k) u)
    (f : Buffer.Keeps s u) (last : OpenXor.GroupRows p u.vg st (i+k))
    (fit : 64 * (i + k) ≤ b.len) (left : b.len ≤ 64 * (i + k) + OpenXor.width p * 4)
    (len : st.length = 16) (ks : b.ks = ksOf st n) :
    ∃ t w, execBlock I (OpenXor.order p ++ adjust p k) u = some (t, w) ∧ OpenXor.Inv p b s (64 * (i + k)) t := by
  obtain ⟨v, perm, g, regs, mem, ready⟩ := OpenXor.arrange last len ks
  obtain ⟨t, move, a, src, dst, rem, mt, lo, hi⟩ := adjusted v p k bound
  refine ⟨t, _, execBlock_append_of perm move, (f.trans g).trans a,
    ⟨?_, ?_, ?_, ?_⟩, ?_, left⟩
  · rw [src, regs, hu.src, Buffer.atByte, Buffer.atByte, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [dst, regs, hu.dst, Buffer.atByte, Buffer.atByte, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [rem, regs]
    have bound := b.bound
    have h := hu.len
    have small : 64 * k < 2^64 := by omega
    have num : (BitVec.ofNat 64 (64 * k)).toNat = 64 * k := Nat.mod_eq_of_lt small
    rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 _).toNat ≤ _; omega), num, h]
    omega
  · rw [mt, mem, Nat.mul_add]; exact hu.done
  · intro k hk lt
    have eq : OpenXor.data p t.vg = OpenXor.data p v.vg := by
      cases p
      · exact lo
      · funext r; change t.vg.ymm r = v.vg.ymm r; rw [State.ymm, lo, hi]; rfl
    rw [eq]; exact ready k hk lt

private theorem to_loop (c : b.Cursor (64 * i) s) (wr : InRegions s.vg.wr b.ptr b.len)
    (fit : 64 * (i + count d) ≤ b.len) (left : b.len ≤ 64 * (i + count d) + OpenXor.width (paired d) * 4)
    (len : st.length = 16) (ks : b.ks = ksOf st n) (rows : Blocks d s.vg st i keyBlock) :
    ∃ t w, execBlock I (stores d) s = some (t, w) ∧ OpenXor.Inv (paired d) b s (64 * (i + count d)) t := by
  obtain ⟨u, _, e, hu, f, last⟩ := Batch.leading_eq c wr fit len ks rows
  obtain ⟨t, _, run, out⟩ := after_groups (by cases d <;> decide) hu f last fit left len ks
  rw [stores, List.append_assoc]
  exact ⟨t, _, execBlock_append_of e run, out⟩

/-- The entry bounds also justify every full-group store preceding the last register group. -/
def fits (q : OpenTail) (b : Buffer) (i : Nat) :=
  64 * (i + count (width q)) ≤ b.len ∧
  b.len ≤ 64 * (i + count (width q)) + OpenXor.width (paired (width q)) * 4

def openCode (q : OpenTail) : Prog I :=
  .seq (.seq (.block (Init.setup (width q))) (code q))
    (.seq (.block (stores (width q))) (OpenXor.suffix (paired (width q))))

theorem through_return (h : Entry q s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (range' : range (s.vg.gpr .rbx).toNat q) (fit : fits q b i) :
    ∃ t w, Exec I (openCode q) s w t ∧ b.Returned false s t key aad rest := by
  obtain ⟨u, _, run, blocks, scratch, c, acc⟩ := fed h range'
  have frame := h.frame.refresh scratch
  obtain ⟨v, _, stores, inv⟩ := to_loop c frame.writable fit.1 fit.2 h.start.len (n := n) ks blocks
  obtain ⟨t, _, e, ret⟩ := OpenXor.finish_open inv fit.1 c.done frame acc
  exact ⟨t, _, Exec.seq run (Exec.seq (Exec.block stores) e), ret.refresh h.frame.stack scratch⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small.OpenTail
