module
public import Rind.X86_64.ChaCha20Poly1305Abi
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (bump keyBlock ksOf clampW)
open rind.spec.poly1305 (padBlocks leNum)
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

namespace rind.x86_64.chacha20poly1305asm.Entry

open WideFeed (Block)

variable {s t u : S} {b : Buffer} {st : Block} {n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

/-!
# A call satisfying the shared precondition

Use a one-byte message and one-byte AAD. The stack, Data and
the static each have a separate address range.
-/

def image (a : Addr) : Mem := fun x =>
  if (x-a).toNat < 448 then (consts.flatMap BitVec.toLEBytes)[(x-a).toNat]! else 0

private theorem image_read (a : Addr) :
    bytesAt (image a) a 448 = consts.flatMap BitVec.toLEBytes := by
  have size (ws : List Addr) : (ws.flatMap BitVec.toLEBytes).length = 8*ws.length := by
    simp [List.length_flatMap,BitVec.toLEBytes_length,List.sum_replicate,Nat.mul_comm]
  apply List.ext_getElem (by rw [poly1305.bytesAt_length,size]; rfl)
  intro i hi hj
  rw [poly1305.bytesAt_length] at hi
  simp only [bytesAt,List.getElem_map,List.getElem_range,image,Mem.sub_ofNat_toNat _ (by omega : i < 2^64),
    hi,↓reduceIte]
  exact chacha20stream.getElem!_lt' _ _ hj

private theorem word_bytes (ws : List Addr) (i : Nat) (hi : i < ws.length) :
    ((ws.flatMap BitVec.toLEBytes).drop (8*i)).take 8 = ws[i]!.toLEBytes := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have len : x.toLEBytes.length = 8 := by simp [BitVec.toLEBytes_length]
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero,List.drop_zero,List.take_left' len]
      rfl
    | succ i =>
      rw [show 8*(i+1) = 8+8*i by omega,← List.drop_drop,List.drop_left' len,
        ih i (by simp at hi; omega)]
      simp [List.getElem!_eq_getElem?_getD]

private theorem image_word (a : Addr) (i : Nat) (hi : i < consts.length) :
    (image a).readW (a + BitVec.ofNat 64 (8*i)) 64 = consts[i]! := by
  change i < 56 at hi
  apply chacha20stream.toLEBytes_inj
  rw [← word_bytes consts i hi,← image_read a,poly1305.bytesAt_drop _ _ (by omega),
    poly1305.bytesAt_take _ _ (by omega)]
  exact read_bytes _ _ 8

def witness : S where
  vg := { gpr := fun r => if r = .rdi ∨ r = .rsi then 256 else if r = .rcx then 384
            else if r = .r9 then 512 else if r = .rsp then 4096 else 1,
          cf := none, zf := none, sf := none, of := none,
          mem := image 1024, rd := [⟨384,1⟩,⟨512,48⟩,⟨1024,448⟩],
          wr := [⟨4096,8⟩,⟨256,1⟩], syms := fun _ => 1024 }
  lo := 0

theorem pre_witness : Pre witness := by
  refine ⟨⟨rfl,by decide,rfl,rfl,by decide,by decide,image_word 1024,?_,?_⟩,by decide⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> intro x hx hy <;>
      simp [stackBase,buf,adRegion,dataRegion,static,witness,show consts.length = 56 from rfl] at hx hy <;>
      bv_omega
  · change Mem.Sep 1024 448 256 1
    intro x hx hy
    bv_omega

end rind.x86_64.chacha20poly1305asm.Entry
