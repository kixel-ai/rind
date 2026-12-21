module
public import Rind.X86_64.ChaCha20Poly1305TailEntry
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305

/-!
# The pending hash counts in seal

SSE4.1 hands over a full three or four blocks. The first AVX2 batch
has already advanced the input by 320 bytes. Later AVX2 batches hash
their first 32 bytes before entering the tail, leaving 480.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal

open SealHash (value)
open WideFeed (Block)

variable {s t : S} {b : Buffer} {st : Block} {i j : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

inductive Advance | firstSse | nextSse | firstAvx

namespace Advance

def paired : Advance → Bool
  | .firstAvx => true
  | _ => false

def initial : Advance → Bool
  | .nextSse => false
  | _ => true

def offset : Advance → Nat
  | .firstAvx => 320
  | _ => 0

def amount (d : Advance) := gap d.paired d.initial - d.offset

def code : Advance → List Ins
  | .firstSse => SealSse.mainInit.drop 12
  | .nextSse => (SealSse.mainLoopXor.drop 12).take 4
  | .firstAvx => SealAvx2.initRounds_2.drop 8

example : SealSse.mainInit = Batch.sse .first 128 ++ code .firstSse ∧
    SealSse.mainLoopXor = Batch.sse .first 192 ++ code .nextSse ++ SealSse.cmpq192Rbx ∧
    SealAvx2.initRounds_2 = Batch.loads 0 [.xmm0,.xmm4,.xmm8,.xmm12] ++
      Batch.stores true 320 [.xmm0,.xmm4,.xmm8,.xmm12] ++ code .firstAvx := ⟨rfl,rfl,rfl⟩

private theorem execute (s : S) (d : Advance) :
    let c := gap d.paired d.initial / 16 - (if d.paired then 20 else 10)
    let o := BitVec.ofNat 64 d.amount
    ∃ t, execBlock I d.code s = some (t, []) ∧ Buffer.Control s t ∧
      t.vg.gpr .rsi = s.vg.gpr .rsi + o ∧ t.vg.gpr .rdi = s.vg.gpr .rdi ∧
      t.vg.gpr .rbx = s.vg.gpr .rbx - o ∧ t.vg.gpr .rcx = BitVec.ofNat 64 c ∧
      t.vg.gpr .r8 = BitVec.ofNat 64 (10-c) ∧ t.vg.mem = s.vg.mem ∧ ∀ a, Acc s a → Acc t a := by
  dsimp only
  cases d
  all_goals
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => ⟨h.lt,h.mod⟩⟩

/-- Run the pointer and count updates after the last store, before comparing the remaining length. -/
theorem finish (d : Advance) (src : s.vg.gpr .rsi = b.atByte (j + d.offset))
    (dst : s.vg.gpr .rdi = b.atByte j) (len : (s.vg.gpr .rbx).toNat = b.len - (j+d.offset))
    (le : 64*i ≤ b.len) (bytes : j + gap d.paired d.initial = 64*i)
    (acc : Acc s (value b r0 r1 aad j)) :
    ∃ t, execBlock I d.code s = some (t, []) ∧ Buffer.Control s t ∧ t.vg.mem = s.vg.mem ∧
      t.vg.gpr .rsi = b.atByte (64*i) ∧ (t.vg.gpr .rbx).toNat = b.len - 64*i ∧
      Queued d.paired d.initial t b i j r0 r1 aad := by
  obtain ⟨t, e, f, rsi, rdi, rbx, rcx, r8, mem, keep⟩ := execute s d
  have offset : j + d.offset + d.amount = 64*i := by
    rw [← bytes, Nat.add_assoc]; cases d <;> rfl
  refine ⟨t, e, f, mem, ?_, ?_, rdi.trans dst, bytes, keep _ acc, rcx, r8⟩
  · rw [rsi, src, Buffer.atByte, Buffer.atByte, ← offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have num : (BitVec.ofNat 64 d.amount).toNat = d.amount := by cases d <;> rfl
    rw [rbx, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 d.amount).toNat ≤ _; omega), num, len]
    omega

end Advance

def reset : List Ins :=
  [.lea .rdi (m .rdi 32), .vg (.mov .rcx (.imm 10)), .vg (.alu .xor .r8 (.reg .r8))]

theorem main_exit : SealAvx2.mainLoopRoundsEntry_2 = SealHash.Mode.pair.hash polyMulx ++ reset := rfl

private theorem reset_eq (s : S) :
    ∃ t, execBlock I reset s = some (t, []) ∧ Buffer.Control s t ∧
      t.vg.gpr .rsi = s.vg.gpr .rsi ∧ t.vg.gpr .rdi = s.vg.gpr .rdi + 32 ∧
      t.vg.gpr .rbx = s.vg.gpr .rbx ∧ t.vg.gpr .rcx = 10 ∧ t.vg.gpr .r8 = 0 ∧
      t.vg.mem = s.vg.mem ∧ ∀ a, Acc s a → Acc t a := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · rfl
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl, rfl, rfl, BitVec.xor_self, rfl, fun _ h => ⟨h.lt,h.mod⟩⟩

theorem next_avx (h : Boundary true s b st i kp r0 r1 key aad rest)
    (dst : s.vg.gpr .rdi = b.atByte j) (bytes : j + 512 = 64*i) (acc : Acc s (value b r0 r1 aad j)) :
    ∃ t w, execBlock I SealAvx2.mainLoopRoundsEntry_2 s = some (t, w) ∧
      Boundary true t b st i kp r0 r1 key aad rest ∧ Queued true false t b i (j+32) r0 r1 aad ∧
      Buffer.Control s t := by
  obtain ⟨u, _, e, f, out⟩ := SealHash.hashes polyMulx_multiplies .pair dst h.done
    (by change j + 32 ≤ 64*i; omega) h.le (by omega) h.frame acc
  obtain ⟨t, run, g, src, ptr, len, cnt, r8, mem, keep⟩ := reset_eq u
  have ctrl := f.toControl.trans g
  rw [main_exit]
  refine ⟨t, _, execBlock_append_of e run, h.same ctrl (src.trans f.src) (len.trans f.len) (mem.trans f.mem),
    ⟨?_, by change j+32+480 = 64*i; omega, keep _ out, cnt, r8⟩, ctrl⟩
  rw [ptr, f.dst, SealHash.next]
  change s.vg.gpr .rdi + 32 = _
  rw [dst, Buffer.atByte, Buffer.atByte, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.next_avx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.next_avx
