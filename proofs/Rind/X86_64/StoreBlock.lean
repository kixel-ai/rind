module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.HashBlocksBridge
@[expose] public section

/-!
# `ghash::store_block`, proven

`store_block_correct`: rind's naked function `low::x86_64::ghash::store_block_asm`
writes RSI and then RDX to the 16 bytes at RDI and nothing else, and its time
depends on that pointer alone. So `store_words` and `one_store` are the block
of their words, however they write it.
-/

open VG VG.X86_64 rind.vale rind.x86_64.asm rind.x86_64.hashBlocks
open rind.x86_64.taint hiding step

namespace rind.x86_64.storeBlock

/-- RDI points to 16 writable bytes. -/
def Pre (s : S) : Prop := InRegions s.vg.wr (s.vg.gpr .rdi) 16

/-- The words at RDI, RSI's first, and nothing else changed. -/
structure Post (s u : S) : Prop where
  gpr : u.vg.gpr = s.vg.gpr
  mxcsr : u.vg.mxcsr = s.vg.mxcsr
  mem : u.vg.mem = s.vg.mem.writeW (s.vg.gpr .rdi) (s.vg.gpr .rdx ++ s.vg.gpr .rsi)

def Pub (s t : S) : Prop := s.vg.gpr .rdi = t.vg.gpr .rdi

theorem run {s : S} (h : Pre s) : WP I Rind.X86_64.GhashClmul.storeBlock s (Post s) := by
  have joined (u v : BitVec 64) : XBinOp.eval .punpcklqdq ((0 : BitVec 64) ++ u) ((0 : BitVec 64) ++ v) = v ++ u := by
    change lo ((0 : BitVec 64) ++ v) ++ lo ((0 : BitVec 64) ++ u) = v ++ u
    rw [lo_append, lo_append]
  have put (g : VG.X86_64.State) (hg : g.gpr .rdi = s.vg.gpr .rdi) (hw : g.wr = s.vg.wr) :
      runBlock I [.vg (.movdquStore (Rind.X86_64.GhashClmul.m .rdi 0) .xmm0)] (on s g) =
        some (on s { g with mem := g.mem.writeW (s.vg.gpr .rdi) (g.xmm .xmm0) }) := by
    have : I.exec (.vg (.movdquStore (Rind.X86_64.GhashClmul.m .rdi 0) .xmm0)) (on s g) =
        some (on s { g with mem := g.mem.writeW (s.vg.gpr .rdi) (g.xmm .xmm0) }) := by
      change (g.store128 (g.gpr .rdi + BitVec.ofInt 64 0) (g.xmm .xmm0)).map _ = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hg, State.store128, ite_eq_left (by rw [hw]; exact h)]
      rfl
    rw [runBlock, this]; rfl
  rw [Rind.X86_64.GhashClmul.storeBlock]
  apply start
  simp only [Rind.X86_64.GhashClmul.x]
  rw [run_x, run_x, run_x]
  refine ⟨_, put _ rfl rfl, rfl, rfl, congrArg (s.vg.mem.writeW _) ?_⟩
  rw [← joined]
  simp

theorem check_store_block :
    (check [] Rind.X86_64.GhashClmul.storeBlock (entry [.rdi])).isSome = true := by decide +kernel

theorem store_block_correct :
    (∀ s, Pre s → WP I Rind.X86_64.GhashClmul.storeBlock s (Post s)) ∧
      ConstantTime I Pre Pub Rind.X86_64.GhashClmul.storeBlock := by
  refine ⟨fun s h => run h, ?_⟩
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp check_store_block
  refine fun s₁ s₂ t₁ t₂ s₁' s₂' _ _ hdi e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial
      (Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide), fun hf => absurd hf (by decide),
        fun _ hn => absurd hn (by simp)⟩ rfl) e₁ e₂
  cases r <;> first | assumption | exact absurd hr (by decide)

end rind.x86_64.storeBlock

open Aeneas Aeneas.Std Result rind.simd rind.abi

namespace rind.x86_64
open rind.x86_64.aes

theorem ok_of_spec_eq {α : Type} {m : Result α} {x : α} (h : m ⦃ r => r = x ⦄) : m = ok x := by
  cases m with
  | ret v => rw [(WP.spec_ok v).mp h]
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem store_block_eq (out : Std.Array U8 16#usize) (l h : U64) :
    low.x86_64.ghash.store_block out l h = ok (storeBytes (h.bv ++ l.bv)) := by
  refine ok_of_spec_eq (sysv_x86_64_call.ghashclmul (.storeBlock out l h) _ fun s e => ?_)
  have args := e.args
  simp only [List.forall_mem_cons, Arg.At] at args
  obtain ⟨-, low, high, -⟩ := args
  have inside : ⟨s.vg.gpr .rdi, 16⟩ ∈ s.vg.wr := by
    rw [e.wr]
    simp [refMuts]
  obtain ⟨tr, u, run, post⟩ := storeBlock.run (s := s) ⟨_, inside, by simp [Region.Contains]⟩
  refine ⟨tr, u, run, sysv.Frame.of (changed := []) rfl ⟨rfl, rfl, rfl⟩ (fun g _ => congrFun post.gpr g) post.mxcsr
    fun y hy => ?_, fun r hr => ?_⟩
  · have away := hy ⟨s.vg.gpr .rdi, 16⟩ (List.mem_cons_of_mem _ (by simp [refMuts]))
    simp only [Region.Contains] at away
    rw [post.mem]
    exact rind.asm.write_other _ _ _ _ _ (by omega)
  · have held : bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) 16 := by
      simpa [refMuts] using contents_one hr
    have := row_of (xs := [r]) (by simpa using held.symm) (i := 0) (by simp)
    rw [post.mem, low, high] at this
    have value : decodeKeyBlock r = h.bv ++ l.bv := by
      simpa [row, Mem.readW_writeW_self _ _ 16 _ (by decide)] using this.symm
    rw [← value, store_decode]

theorem store_words_eq (l h : U64) : low.x86_64.ghash.store_words l h = ok (storeBytes (h.bv ++ l.bv)) :=
  store_block_eq _ l h

/-- `one_store` changes how a block is written, not what is. -/
theorem one_store_eq (b : Std.Array U8 16#usize) : low.x86_64.ghash.one_store b = ok b := by
  have join (x hi : U128) (h : hi.bv = x.bv >>> 64) :
      (UScalar.cast .U64 hi).bv ++ (UScalar.cast .U64 x).bv = x.bv := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk : k < 128 := hk
    simp only [UScalar.cast_bv_eq]
    rw [BitVec.getLsbD_append]
    by_cases c : k < 64
    · simp [c]
    · simp [c, h, show k - 64 < 64 by omega, show 64 + (k - 64) = k by omega]
  refine ok_of_spec_eq ?_
  unfold low.x86_64.ghash.one_store
  simp only [lift, bind_ok]
  step as ⟨hi, _, hhi⟩
  rw [store_words_eq]
  refine (WP.spec_ok _).2 ?_
  erw [join _ hi hhi, from_le_bytes_bv]
  exact store_decode b

theorem one_store_spec (b : Std.Array U8 16#usize) : low.x86_64.ghash.one_store b ⦃ r => r = b ⦄ := by
  rw [one_store_eq, WP.spec_ok]

end rind.x86_64
