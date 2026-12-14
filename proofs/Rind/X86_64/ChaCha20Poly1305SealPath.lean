module
public import Rind.X86_64.ChaCha20Poly1305SealGroups
public import Rind.X86_64.ChaCha20Poly1305OpenBranch
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open rind.chacha20poly1305mem
open rind.spec.chacha20stream (ksOf keyBlock)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Seal from tail entry through return

The tail first hashes the preceding batch's pending ciphertext. Its
own full groups create a second gap, closed by the common suffix.
-/

namespace rind.x86_64.chacha20poly1305asm

namespace SealHash

variable {b : Buffer} {s u : S} {j n k : Nat}

theorem hash_prefix {written : Nat} (done : b.Done s.vg.mem written) (le : written ≤ b.len)
    (fit : k ≤ written) (gap : j + 16*n = k)
    (aligned : j % 16 = 0) (r0 r1 : Addr) (aad : List VG.Byte) :
    Interleave.hashed s (b.atByte j) r0 r1 (value b r0 r1 aad j) n = value b r0 r1 aad k := by
  have bound := b.bound
  have eq := MemOut.bytes done j (16*n) (by rw [List.length_take, Buffer.length]; omega)
    (by rw [List.length_take, Buffer.length]; omega)
  rw [List.drop_take, List.take_take, min_eq_left (by omega)] at eq
  unfold Interleave.hashed value Buffer.atByte
  rw [eq, ← padBlocks_append _ (j/16) _ _ _ (by rw [List.length_take, Buffer.length]; omega),
    ← List.take_add, gap]

/-- Counter stores must also miss the mask used for a partial block. -/
structure SavedMask (b : Buffer) (s : S) : Prop extends Mask b s where
  stack : Mem.Sep (s.vg.gpr .rsp) 320 (Partial.maskAddr s.vg.syms (b.len % 16)) 16

theorem SavedMask.refresh (h : SavedMask b s) (f : Buffer.Scratch s u) : Mask (b.refresh s u) u := by
  let ptr := Partial.maskAddr s.vg.syms (b.len % 16)
  have eq : u.vg.mem.readW ptr 128 = s.vg.mem.readW ptr 128 := by
    apply Mem.readW_congr
    intro i hi
    apply f.mem
    right
    have a := Mem.sub_ofNat_toNat ptr (show i < 2^64 by omega)
    by_contra! lt
    exact h.stack _ lt (by change (_ - ptr).toNat < 16; omega)
  refine ⟨by rw [f.syms]; exact h.aligned, ?_, by rw [f.syms]; exact h.sep⟩
  change u.vg.load128 (Partial.maskAddr _ (b.len % 16)) = _
  rw [f.syms, State.load128, f.rd, f.wr, eq]
  exact h.load

def suffix (p : Bool) : Prog I := .seq (Pending.code p) (.seq (xorCode p) (Finish.code true p))

end SealHash

namespace Interleave.Small.Seal

open WideFeed (Block)
open Batch (count)
open SealHash (SavedMask value suffix)

structure Entry (d : Width) (initial : Bool) (s : S) (b : Buffer) (st : Block) (i j : Nat)
    (kp r0 r1 : Addr) (key aad : List VG.Byte) (rest : List Region) : Prop where
  start : Init.Start d s st i (s.vg.gpr .rdi) r0 r1 (value b r0 r1 aad j) (pending d initial)
  cnt : s.vg.gpr .rcx = BitVec.ofNat 64 (extraCount d initial)
  r8 : s.vg.gpr .r8 = BitVec.ofNat 64 (10 - extraCount d initial)
  src : s.vg.gpr .rsi = b.atByte (64*i)
  dst : s.vg.gpr .rdi = b.atByte j
  len : (s.vg.gpr .rbx).toNat = b.len - 64*i
  done : b.Done s.vg.mem (64*i)
  gap : j + 16 * pending d initial = 64*i
  base : (s.vg.gpr .rbp - s.vg.gpr .rsp).toNat ≤ 32
  frame : b.Frame s kp r0 r1 key aad rest
  mask : 0 < b.len % 16 → SavedMask b s

def rounds (d : Width) : Prog I :=
  seqs [.block (Init.setup d), .loop (seqs [.loop (seqs [.block SealAvx2.testqRcxRcx,
    .ite .le (.block []) (.block (extra d)), .block (fused d)]) .g, .block [.dec .r8]]) .ge]

def branch (d : Width) : Prog I :=
  match d with
  | .s64 => seqs [rounds d, .block SealSse.tail64RoundsAndX1hash_2, .block SealSse.xorlEcxEcx]
  | .s128 => .seq (rounds d) (.block SealSse.tail128RoundsAndX1hash_2)
  | .s192 => .seq (rounds d) (.block SealSse.tail192RoundsAndX1hash_2)
  | .a128 => .seq (.seq (rounds d) (.block SealAvx2.tail128RoundsAnd2xhash_2)) (.block SealAvx2.xorlEcxEcx)
  | .a256 => .seq (rounds d) (.block SealAvx2.tail256RoundsAnd2xhash_2)
  | .a384 => .seq (rounds d) (.block SealAvx2.tail384RoundsAnd2xhash_2)

variable {s u t : S} {b : Buffer} {st : Block} {i j n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region} {d : Width} {initial : Bool}

private theorem join (r : Runs (rounds d) s u) (f : Runs (.block (feedCode d ++ stores d)) u t) :
    Runs (branch d) s t := by
  cases d
  · obtain ⟨_, a, c⟩ := Runs.cut (x := SealSse.tail64RoundsAndX1hash_2) (y := SealSse.xorlEcxEcx) f
    exact r.seq (a.seq c)
  · exact r.seq f
  · exact r.seq f
  · obtain ⟨_, a, c⟩ := Runs.cut (x := SealAvx2.tail128RoundsAnd2xhash_2) (y := SealAvx2.xorlEcxEcx) f
    exact (r.seq a).seq c
  · exact r.seq f
  · exact r.seq f

theorem through_return (h : Entry d initial s b st i j kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (fit : 64 * (i + count d) ≤ b.len) (left : b.len ≤ 64 * (i + count d) + OpenXor.width (paired d) * 4) :
    ∃ t, Runs (.seq (branch d) (suffix (paired d))) s t ∧ b.Returned true s t key aad rest := by
  obtain ⟨u, _, e, ready⟩ := path initial h.start h.cnt h.r8
  have scratch := ready.scratch h.base
  have frame := h.frame.refresh scratch
  have gap := h.gap
  have c : (b.refresh s u).Cursor (64*i) u := by
    refine ⟨(ready.keep _ (by decide)).trans h.src, ?_, ?_, h.done.refresh h.frame.stack scratch⟩
    · rw [ready.dst, h.dst]
      change b.atByte j + _ = b.atByte (64*i)
      rw [Buffer.atByte, Buffer.atByte, ← gap, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [ready.keep .rbx (by decide)]; exact h.len
  have acc : Acc u (value (b.refresh s u) r0 r1 aad (64*i)) := by
    have out := ready.acc
    rw [h.dst, SealHash.hash_prefix h.done (by omega) (le_refl _) gap (by omega)] at out
    rw [value, Buffer.refresh_output h.frame.stack]
    exact out
  obtain ⟨v, _, store, pending⟩ := to_loop c frame.writable fit left h.start.len (n := n) ks ready.blocks acc
  obtain ⟨t, _, run, ret⟩ := pending.finish frame c.done fit (by omega) (by omega)
    (fun pos => (h.mask pos).refresh scratch)
  have whole : Runs (.seq (.block (Init.setup d)) (.seq (.loop (schedule d s r0 r1
      (value b r0 r1 aad j)).outer .ge) (.block (feedCode d)))) s u := ⟨_, e⟩
  obtain ⟨_, setup, tail⟩ := whole.split
  obtain ⟨_, loop, feed⟩ := tail.split
  have start := join (d := d) (setup.seq loop) (feed.append ⟨_, Exec.block store⟩)
  exact ⟨t, start.seq ⟨_, run⟩, ret.refresh h.frame.stack scratch⟩

end Interleave.Small.Seal

end rind.x86_64.chacha20poly1305asm
