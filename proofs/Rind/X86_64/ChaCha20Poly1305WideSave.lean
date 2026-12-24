module
public import Rind.X86_64.ChaCha20Poly1305WideEnd
public import Rind.X86_64.ChaCha20Poly1305TailEntry
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305

/-!
# Saving four counter rows

SSE4.1 writes up the stack, AVX2 down. The feed-forward reads depend
only on which slots were written, since each occurs exactly once.
-/

namespace rind.x86_64.chacha20poly1305asm.WideInit

open OpenXor (width data)
open Interleave.Small.Init (wideLoad)

abbrev Index := Fin 4

def reg : Index → XReg
  | 0 => .xmm12
  | 1 => .xmm13
  | 2 => .xmm14
  | _ => .xmm15

def off (p : Bool) (j : Index) : Int := (if p then 160 else 96) + ↑(width p * j.val)

def order (p : Bool) : List Index := if p then [3,2,1,0] else [0,1,2,3]

def put (p : Bool) (j : Index) : Ins :=
  if p then .vmovdqaStore .l256 (m .rbp (off p j)) (reg j) else .movdqaStore (m .rbp (off p j)) (reg j)

def code (p : Bool) := wideLoad p ++ (order p).map (put p)

example : SealSse.mainLoop = code false ∧ SealAvx2.tail512 = code true ∧
    OpenSse.tail256 = code false ++ [.vg (.alu .xor .r8 (.reg .r8))] ∧
    OpenAvx2.tail512 = code true ++ [.vg (.alu .xor .rcx (.reg .rcx)), .vg (.mov .r8 (.reg .rsi))] :=
  ⟨rfl,rfl,rfl,rfl⟩

example : OpenSse.mainLoop_1 = code false ++ [.vg (.mov .rcx (.imm 4)), .vg (.mov .r8 (.reg .rsi))] ∧
    OpenAvx2.mainLoop_1 = code true ++ [.vg (.alu .xor .rcx (.reg .rcx))] ∧
    SealAvx2.mainLoop = code true ++ [.vg (.mov .rcx (.imm 10))] := ⟨rfl,rfl,rfl⟩

def addr (p : Bool) (g : State) (j : Index) := spillAt g (off p j)

def Outside (p : Bool) (g : State) (js : List Index) (before after : Mem) :=
  ∀ a w, (∀ j ∈ js, width p ≤ (a - addr p g j).toNat ∧ w / 8 ≤ (addr p g j - a).toNat) →
    after.readW a w = before.readW a w

variable {p : Bool} {s t : S} {b : Buffer} {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

theorem bound (p : Bool) (j : Index) :
    48 ≤ (BitVec.ofInt 64 (off p j)).toNat ∧ (BitVec.ofInt 64 (off p j)).toNat + width p ≤ 288 ∧
      (BitVec.ofInt 64 (off p j)).toNat % width p = 0 := by
  revert p j; decide +kernel

theorem writable (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest) (p : Bool) (j : Index) :
    InRegions s.vg.wr (addr p s.vg j) (width p) := by
  rw [frame.wr]
  refine inR (List.mem_cons_self ..) ?_
  exact le_trans (layout.stack (bound p j).2.1) (by decide : 320 ≤ 376)

private theorem separate (p : Bool) (g : State) (j k : Index) (ne : j ≠ k) :
    Sep (width p) (addr p g j) (addr p g k) := by
  unfold Sep addr spillAt
  have cancel (a b c : Addr) : a+b-(a+c) = b-c := by bv_omega
  rw [cancel, cancel]
  revert p j k; decide +kernel

private theorem one (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest) (p : Bool) (j : Index)
    (m : Mem) :
    execBlock I [put p j] {s with vg := s.vg.withMem m} =
      some ({s with vg := s.vg.withMem (m.writeW (addr p s.vg j) (data p s.vg (reg j)))},
        [.addr (addr p s.vg j)]) := by
  have a := layout.align _ _ (by cases p <;> decide) (bound p j).2.2
  have wr := writable layout frame p j
  unfold addr at wr
  rw [execBlock_acc]
  cases p
  · change _ % 16 = 0 at a
    change InRegions _ _ 16 at wr
    vec_run [put, addr, data, ea_rbp, gpr_withMem, spillAt_fold, a, store128_withMem, wr,
      xmm_withMem, Bool.false_eq_true]
    rfl
  · change _ % 32 = 0 at a
    change InRegions _ _ 32 at wr
    vec_run [put, addr, data, ea_rbp, gpr_withMem, spillAt_fold, a, store256_withMem, wr,
      State.ymm, xmm_withMem, ymmHi_withMem]
    rfl

private theorem save (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest)
    (p : Bool) (js : List Index) (unique : js.Nodup) (m : Mem) :
    ∃ mm w, execBlock I (js.map (put p)) {s with vg := s.vg.withMem m} =
      some ({s with vg := s.vg.withMem mm},w) ∧
      (∀ j ∈ js, mm.readW (addr p s.vg j) (8 * width p) = data p s.vg (reg j)) ∧
      Outside p s.vg js m mm := by
  induction js generalizing m with
  | nil => exact ⟨m, [], rfl, by simp, fun _ _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨miss, nd⟩ := List.nodup_cons.mp unique
    obtain ⟨mm, _, run, saved, other⟩ := ih nd (m.writeW (addr p s.vg j) (data p s.vg (reg j)))
    refine ⟨mm, _, execBlock_append_of (one layout frame p j m) run, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | live
      · rw [other _ _ (by
          intro l hl
          rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
          exact separate p _ l k (by rintro rfl; contradiction))]
        exact Mem.readW_writeW_self _ _ (width p) _ (by cases p <;> decide)
      · exact saved k live
    · intro a w safe
      rw [other a w (fun l hl => safe l (List.mem_cons_of_mem _ hl))]
      apply readW_writeW_disj
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
      exact safe _ (by simp)

theorem run (layout : Layout s) (frame : b.Frame s kp r0 r1 key aad rest) (p : Bool) :
    ∃ mm w, execBlock I ((order p).map (put p)) s = some ({s with vg := s.vg.withMem mm},w) ∧
      (∀ j, mm.readW (addr p s.vg j) (8 * width p) = data p s.vg (reg j)) ∧
      Outside p s.vg (order p) s.vg.mem mm := by
  obtain ⟨mm, _, e, stored, out⟩ := save layout frame p (order p) (by cases p <;> decide) s.vg.mem
  have all : ∀ p j, j ∈ order p := by decide +kernel
  exact ⟨mm, _, e, fun j => stored j (all p j), out⟩

end rind.x86_64.chacha20poly1305asm.WideInit
