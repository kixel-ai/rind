module
public import Rind.X86_64.ChaCha20Poly1305BatchGroups
public import Rind.X86_64.ChaCha20Poly1305Pending
public import Rind.X86_64.ChaCha20Poly1305Scratch
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf keyBlock)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Full groups before seal's last four vectors

The full stores leave RDI at the start of the ciphertext that still
needs authentication. RCX gives its length, including zero when the
last group is the only one.
-/

namespace rind.x86_64.chacha20poly1305asm

theorem SealHash.Stream.of_rows {p : Bool} {b : Buffer} {s : S} {j : Nat}
    (rows : OpenXor.Rows p b j s.vg) (left : b.len ≤ j + OpenXor.width p * 4) :
    SealHash.Stream p b s j (.xmm0 :: SealHash.rest p) := by
  have h0 := rows 0 (by decide)
  have h1 := rows 1 (by decide)
  have h2 := rows 2 (by decide)
  have h3 := rows 3 (by decide)
  cases p
  all_goals
    simp only [OpenXor.width, ↓reduceIte, Bool.false_eq_true] at left h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3, SealHash.Stream.past _ _ _ (by
      simp only [OpenXor.width, ↓reduceIte, Bool.false_eq_true]; omega)⟩

namespace Interleave.Small.Seal

open WideFeed (Block)
open Batch (count leading)
open SealHash (Pending value)

def adjust (p : Bool) (k : Nat) : List Ins :=
  let o := 64 * k
  let sub : Ins := .vg (.alu .sub .rbx (.imm o))
  let move : Ins := .lea .rsi (m .rsi o)
  if o = 0 then SealSse.xorlEcxEcx else
    .vg (.mov .rcx (.imm o)) :: if p then [move, sub] else [sub, move]

def stores (d : Width) := Batch.code (paired d) (leading d) 0 ++ OpenXor.order (paired d) ++ adjust (paired d) (count d)

example : SealSse.tail64RoundsAndX1hash_2 ++ SealSse.xorlEcxEcx = feedCode .s64 ++ stores .s64 ∧
    SealSse.tail128RoundsAndX1hash_2 = feedCode .s128 ++ stores .s128 ∧
    SealSse.tail192RoundsAndX1hash_2 = feedCode .s192 ++ stores .s192 := ⟨rfl, rfl, rfl⟩

example : SealAvx2.tail128RoundsAnd2xhash_2 ++ SealAvx2.xorlEcxEcx = feedCode .a128 ++ stores .a128 ∧
    SealAvx2.tail256RoundsAnd2xhash_2 = feedCode .a256 ++ stores .a256 ∧
    SealAvx2.tail384RoundsAnd2xhash_2 = feedCode .a384 ++ stores .a384 := ⟨rfl, rfl, rfl⟩

variable {s u t : S} {b : Buffer} {st : Block} {i n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {regions : List Region} {d : Width}

private theorem adjusted (s : S) (p : Bool) (k : Nat) (bound : k ≤ 6) :
    let o := BitVec.ofNat 64 (64 * k)
    ∃ t, execBlock I (adjust p k) s = some (t, []) ∧ Buffer.Control s t ∧
      t.vg.gpr .rsi = s.vg.gpr .rsi + o ∧ t.vg.gpr .rdi = s.vg.gpr .rdi ∧
      t.vg.gpr .rbx = s.vg.gpr .rbx - o ∧ t.vg.gpr .rcx = o ∧ t.vg.mem = s.vg.mem ∧
      t.vg.xmm = s.vg.xmm ∧ t.vg.ymmHi = s.vg.ymmHi ∧ ∀ a, Acc s a → Acc t a := by
  dsimp only
  by_cases z : k = 0
  · subst k
    simp only [adjust, Nat.mul_zero, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rfl
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, (BitVec.add_zero _).symm, rfl,
      (BitVec.sub_zero _).symm, ?_, rfl,rfl,rfl,fun _ h => ⟨h.lt,h.mod⟩⟩
    change (((s.vg.gpr .rcx).setWidth 32 ^^^ (s.vg.gpr .rcx).setWidth 32).setWidth 64) = _
    rw [BitVec.xor_self]; rfl
  have pos : 1 ≤ k := by omega
  cases p <;> interval_cases k
  all_goals
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rfl
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_, rfl, ?_, ?_, rfl, rfl, rfl, fun _ h => ⟨h.lt,h.mod⟩⟩
  all_goals rfl

theorem after_groups {p : Bool} {k : Nat} (bound : k ≤ 6) (hu : Batch.At b (64*i) (64*k) u)
    (f : Buffer.Keeps s u) (last : OpenXor.GroupRows p u.vg st (i+k))
    (fit : 64 * (i + k) ≤ b.len) (left : b.len ≤ 64 * (i + k) + OpenXor.width p * 4)
    (len : st.length = 16) (ks : b.ks = ksOf st n)
    (acc : Acc s (value b r0 r1 aad (64*i))) :
    ∃ t w, execBlock I (OpenXor.order p ++ adjust p k) u = some (t, w) ∧
      Pending p b s r0 r1 aad (64 * (i + k)) (64*i) t := by
  obtain ⟨v, perm, g, regs, mem, ready⟩ := OpenXor.arrange last len ks
  obtain ⟨t, move, a, src, dst, rem, cnt, mt, lo, hi, keep⟩ := adjusted v p k bound
  have bound := b.bound
  have num : (BitVec.ofNat 64 (64 * k)).toNat = 64 * k := Nat.mod_eq_of_lt (by omega)
  refine ⟨t, _, execBlock_append_of perm move, (f.trans g).control.trans a,
    ?_, by rw [dst, regs, hu.dst], ?_, ?_, ?_, by omega, keep _ ((f.trans g).acc acc), ?_⟩
  · rw [src, regs, hu.src, Buffer.atByte, Buffer.atByte, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [rem, regs]
    have h := hu.len
    rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 _).toNat ≤ _; omega), num, h]
    omega
  · rw [cnt, num]; omega
  · rw [mt, mem, Nat.mul_add]; exact hu.done
  · apply (SealHash.Stream.of_rows ready left).congr
    intro r _
    cases p
    · exact congrFun lo _
    · change t.vg.ymm r = v.vg.ymm r
      rw [State.ymm, lo, hi]; rfl

theorem to_loop (c : b.Cursor (64 * i) s) (wr : InRegions s.vg.wr b.ptr b.len)
    (fit : 64 * (i + count d) ≤ b.len) (left : b.len ≤ 64 * (i + count d) + OpenXor.width (paired d) * 4)
    (len : st.length = 16) (ks : b.ks = ksOf st n) (rows : Blocks d s.vg st i keyBlock)
    (acc : Acc s (value b r0 r1 aad (64*i))) :
    ∃ t w, execBlock I (stores d) s = some (t, w) ∧
      Pending (paired d) b s r0 r1 aad (64 * (i + count d)) (64*i) t := by
  obtain ⟨u, _, e, hu, f, last⟩ := Batch.leading_eq c wr fit len ks rows
  obtain ⟨t, _, run, out⟩ := after_groups (by cases d <;> decide) hu f last fit left len ks acc
  rw [stores, List.append_assoc]
  exact ⟨t, _, execBlock_append_of e run, out⟩

end Interleave.Small.Seal

end rind.x86_64.chacha20poly1305asm
