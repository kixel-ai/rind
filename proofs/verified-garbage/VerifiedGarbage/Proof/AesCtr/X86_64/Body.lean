module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
public import VerifiedGarbage.Impl.AesCtr.X86_64
public import VerifiedGarbage.Proof.AesCbc.X86_64.Loop
public import VerifiedGarbage.Proof.AesCtr.Ctr32
public import VerifiedGarbage.Proof.AesCtr.Spec
import VerifiedGarbage.Proof.AesCbc.X86_64.Body
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import Lean.DocString.Parser
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.AesCtr.Inc
import VerifiedGarbage.Proof.AesCbc.X86_64.Block
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.Framework.Mem

/-! ### `AesCtr.X86_64.Steps`, which this module and modules that import it used -/

section

/-!
# AES-CTR on x86-64: the code between the calls

The straight-line pieces of an iteration, run once each: the number of
blocks of the call (`count`, `min left (2³² − lo32 t)`), its arguments
(`args`), the advance past them with ZF set if the counter's last 32 bits
wrapped around (`adv`), and the carry into the first 96 bits (`carry`, whose
block is `t + 2³²`: `carryMem_bytes`).
-/

@[expose] public section

namespace VG.Proof.AesCtr.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesCtr.X86_64
open VG.Impl.AesCbc.X86_64 (at_ cOff)
open VG.Proof.AesCbc.X86_64 (offset_nat)
open VG.Spec.Aes (bytesAt)

theorem countA_ok (s : State) {Q : Addr} (hq : s.gpr .r12 = Q)
    (rq : InRegions (s.rd ++ s.wr) (Q + BitVec.ofNat 64 12) 4) :
    ∃ s', runBlock isa [.mov32 .rax (.mem (at_ .r12 12)), .bswap32 .rax] s = some s' ∧
      s'.gpr .rax = (rv32 (s.mem.readW (Q + BitVec.ofNat 64 12) 32)).setWidth 64 ∧
      (∀ r, r ≠ .rax → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [runBlock_cons, at_, exec, readSrc32, State.load32, State.ea, offset_nat, State.setReg32, hq, rq]
    rfl, ?_⟩
  refine ⟨?_, fun r hr => by simp [gpr_setReg, State.setReg32, hr], rfl, rfl, rfl⟩
  simp only [gpr_setReg, ite_true, State.setReg32]
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  rfl

theorem countB1_ok (s : State) {c : BitVec 32} (ha : s.gpr .rax = c.setWidth 64) :
    ∃ s', runBlock isa [.movImm64 .rcx 0x100000000, .alu .sub .rcx (.reg .rax)] s = some s' ∧
      s'.gpr .rcx = 0x100000000 - c.setWidth 64 ∧
      (∀ r, r ≠ .rcx → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some]
    exact rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gpr_setReg, ha]
  · intro r hr; simp [gpr_setReg, hr]
  all_goals rfl

theorem countB2_ok (s : State) {a b : BitVec 64} (h14 : s.gpr .r14 = a) (hc : s.gpr .rcx = b) :
    ∃ s', runBlock isa [.alu .cmp .r14 (.reg .rcx), .cmov .b .rcx (.reg .r14)] s = some s' ∧
      s'.gpr .rcx = (if a.toNat < b.toNat then a else b) ∧
      (∀ r, r ≠ .rcx → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, execCmov, eval,
      cf_arithFlags, Option.bind_some, Option.map_some]
    exact rfl, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : a.toNat < b.toNat <;> simp [gpr_setReg, h14, hc, h]
  · intro r hr
    by_cases h : (s.gpr .r14).toNat < (s.gpr .rcx).toNat <;> simp [gpr_setReg, hr, h]
  all_goals
    by_cases h : (s.gpr .r14).toNat < (s.gpr .rcx).toNat <;> simp [h] <;> rfl

/-- The counter block plus `2³²`: a carry into its first 96 bits. -/
theorem carry_ok (s : State) {Q : Addr} (hq : s.gpr .r12 = Q)
    (r0 : InRegions (s.rd ++ s.wr) Q 8) (r8 : InRegions (s.rd ++ s.wr) (Q + BitVec.ofNat 64 8) 8)
    (w0 : InRegions s.wr Q 8) (w8 : InRegions s.wr (Q + BitVec.ofNat 64 8) 8) :
    ∃ s', runBlock isa carry s = some s' ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → s'.gpr r = s.gpr r) ∧
      bytesAt s'.mem Q 16 = Spec.Ctr.ofNat (Spec.Ctr.toNat (bytesAt s.mem Q 16) + 2 ^ 32) 16 ∧
      Frame [⟨Q, 16⟩] s.mem s'.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  -- Modified by rind to keep unrelated flags folded during external kernel replay.
  have store (t : State) (a : Addr) (v : BitVec 64) :
      t.store64 a v = if InRegions t.wr a 8 then some (t.setMem (t.mem.writeW a v)) else none := rfl
  refine ⟨_, by
    simp only [reduceCtorEq, ↓reduceIte, carry, runBlock_cons, runStep_some, runBlock_nil, at_, exec, readSrc,
      State.load64, store, State.setMem_gpr, State.setMem_mem, State.setMem_wr,
      State.ea, offset_nat, execAlu, Option.bind_some, Option.map_some,
      gpr_setReg, gpr_arithFlags, mem_setReg, mem_arithFlags, rd_setReg, wr_setReg,
      wr_arithFlags, cf_setReg, cf_arithFlags, hq, BitVec.add_zero, r0, r8, w0, w8]
    exact rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h₁ h₂ h₃
    simp [gpr_setReg, h₁, h₂, h₃]
  · have e : (4294967296 : BitVec 64).toNat = 2 ^ 32 := rfl
    apply AesCtr.add_words64
    · rw [BitVec.toNat_add, e]; rfl
    · rw [show ∀ x, rv64 x = bswap64 x from fun _ => rfl, show ∀ x, rv64 x = bswap64 x from fun _ => rfl]
      generalize bswap64 (s.mem.readW (Q + BitVec.ofNat 64 8) 64) = L
      generalize bswap64 (s.mem.readW Q 64) = H
      have hL := L.isLt
      rw [BitVec.toNat_add, BitVec.toNat_add, e]
      have e₀ : (BitVec.signExtend 64 (0 : BitVec 32)).toNat = 0 := rfl
      rw [e₀]
      by_cases h : 2 ^ 64 ≤ L.toNat + 2 ^ 32
      · rw [show (L.toNat + 2 ^ 32) / 2 ^ 64 = 1 by omega_using [h]]
        simp only [h, decide_true, BitVec.ofBool_true]
        have e₁ : (BitVec.setWidth 64 (1 : BitVec 1)).toNat = 1 := rfl
        rw [e₁]
        omega_using []
      · rw [show (L.toNat + 2 ^ 32) / 2 ^ 64 = 0 by omega_using [h]]
        simp only [h, decide_false, BitVec.ofBool_false]
        have e₁ : (BitVec.setWidth 64 (0 : BitVec 1)).toNat = 0 := rfl
        rw [e₁]
        omega_using []
  · exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains_base Q (d := 8) (n := 8) (k := 16) (by decide) (by decide))).writeW
      (List.mem_singleton_self _) _ (by simpa using Offset.contains_base Q (d := 0) (n := 8) (k := 16) (by decide) (by decide))
  all_goals rfl


theorem args_ok (s : State) :
    ∃ s', runBlock isa args s = some s' ∧
      s'.gpr .rdi = s.gpr .rbx ∧ s'.gpr .rsi = s.gpr .rbp ∧ s'.gpr .rdx = s.gpr .r12 ∧
      s'.gpr .r8 = s.gpr .rcx ∧ s'.gpr .rcx = s.gpr .r13 ∧ s'.gpr .r9 = s.gpr .r15 ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by simp only [args, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, Option.map_some]; rfl, ?_⟩
  refine ⟨by simp [gpr_setReg], by simp [gpr_setReg], by simp [gpr_setReg], by simp [gpr_setReg],
    by simp [gpr_setReg], by simp [gpr_setReg], fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [gpr_setReg]

theorem store_ok (s : State) {S : Addr} (hs : s.gpr .r15 = S) (ws : InRegions s.wr (S + BitVec.ofNat 64 2048) 8) :
    ∃ s', runBlock isa [.store (at_ .r15 cOff) .rcx] s = some s' ∧ s'.gpr = s.gpr ∧
      s'.mem = s.mem.writeW (S + BitVec.ofNat 64 2048) (s.gpr .rcx) ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [cOff, runBlock_cons, runStep_some, runBlock_nil, at_, exec, State.store64, State.ea, offset_nat, hs, ws,
      ite_true]
    exact rfl, ?_, ?_, ?_, ?_⟩
  all_goals rfl

theorem advA_ok (s : State) {S P : Addr} {left m : Nat} (hs : s.gpr .r15 = S) (h13 : s.gpr .r13 = P)
    (h14 : s.gpr .r14 = BitVec.ofNat 64 left) (hm : s.mem.readW (S + BitVec.ofNat 64 2048) 64 = BitVec.ofNat 64 m)
    (hml : m ≤ left) (h16 : 16 * m < 2 ^ 64)
    (rs : InRegions (s.rd ++ s.wr) (S + BitVec.ofNat 64 2048) 8) :
    ∃ s', runBlock isa [.mov .rax (.mem (at_ .r15 cOff)), .alu .sub .r14 (.reg .rax), .shift .shl .rax 4,
        .alu .add .r13 (.reg .rax)] s = some s' ∧
      s'.gpr .r14 = BitVec.ofNat 64 (left - m) ∧ s'.gpr .r13 = P + BitVec.ofNat 64 (16 * m) ∧
      (∀ r, r ≠ .rax → r ≠ .r13 → r ≠ .r14 → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
      s'.wr = s.wr := by
  refine ⟨_, by
    simp only [cOff, runBlock_cons, runStep_some, runBlock_nil, at_, exec, readSrc, State.load64, State.ea, offset_nat,
      execAlu, execShift, hs, rs, Option.bind_some, Option.map_some, gpr_setReg, gpr_arithFlags,
      gpr_setFlags, reduceCtorEq, ↓reduceIte, Nat.reduceLeDiff, and_self]
    exact rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gpr_setReg, gpr_arithFlags, gpr_setFlags, reduceCtorEq, ↓reduceIte, h14, hm]
    rw [Offset.ofNat_sub_ofNat hml]
  · simp only [gpr_setReg, ↓reduceIte, h13, hm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have hm' : m < 2 ^ 64 := by omega_using [h16]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm', Nat.shiftLeft_eq]
    omega_using []
  · intro r h₁ h₂ h₃
    simp [gpr_setReg, gpr_setFlags, h₁, h₂, h₃]
  all_goals rfl

theorem advB_ok (s : State) {Q : Addr} (hq : s.gpr .r12 = Q)
    (rq : InRegions (s.rd ++ s.wr) (Q + BitVec.ofNat 64 12) 4) :
    ∃ s', runBlock isa [.mov32 .rax (.mem (at_ .r12 12)), .alu32 .test .rax (.reg .rax)] s = some s' ∧
      s'.zf = some (s.mem.readW (Q + BitVec.ofNat 64 12) 32 == 0) ∧
      (∀ r, r ≠ .rax → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine ⟨_, by
    simp only [runBlock_cons, runStep_some, runBlock_nil, at_, exec, readSrc32, State.load32, State.ea, offset_nat,
      State.setReg32, execAlu32, hq, rq, ite_true, Option.bind_some, Option.map_some]
    exact rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [zf_arithFlags, gpr_setReg, ite_true, BitVec.and_self]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  · intro r hr; simp [gpr_setReg, hr]
  all_goals rfl

end VG.Proof.AesCtr.X86_64

end

end

/-!
# AES-CTR on x86-64: one call

`iter_wp`: one run of `body` takes AES-CBC's loop invariant for `ctrMode`
(`Proof/AesCbc/X86_64/Loop.lean`) from `k` blocks to `k + mOf s₀ k`, the
blocks of the call, for any implementation of `vg_aes_ctr32` (`Ctr32Impl`),
and sets ZF if no blocks are left. The call gives CTR's output on its
blocks (`AesCtr.ctr32_crypt`), and the counter block it leaves, with the
carry into the first 96 bits if its last 32 bits wrapped around, is CTR's
(`AesCtr.ctr32_next`, `AesCtr.ctr32_wrap`).
-/

@[expose] public section

namespace VG.Proof.AesCtr.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesCtr.X86_64
open VG.Impl.AesCbc.X86_64 (save setup restore at_ cOff)
open VG.Proof.AesCbc (Mode)
open VG.Proof.AesCbc.X86_64
open VG.Proof.Aes.X86_64 (Ctr32Impl)
open VG.Proof.AesGcm.X86_64 (CtrCall CtrPost ctr_call)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Ctr (next toNat ofNat)

/-- The blocks of the call after `k` blocks: what is left, but no further
than where the last 32 bits of the counter block wrap around. -/
def mOf (s₀ : State) (k : Nat) : Nat := min (N s₀ - k) (2 ^ 32 - (toNat (iv0 s₀) + k) % 2 ^ 32)

theorem length_iv0 (s₀ : State) : (iv0 s₀).length = 16 := Proof.Cmac.bytesAt_length _ _ _

theorem mOf_pos {s₀ : State} {k : Nat} (hk : k < N s₀) : 0 < mOf s₀ k := by
  unfold mOf; have := Nat.mod_lt (toNat (iv0 s₀) + k) (show 0 < 2 ^ 32 by decide); omega_using [hk]

theorem mOf_le (s₀ : State) (k : Nat) : mOf s₀ k ≤ N s₀ - k := Nat.min_le_left _ _

theorem lo32_mOf (s₀ : State) (k : Nat) : AesCtr.lo32 (next (iv0 s₀) k) + mOf s₀ k ≤ 2 ^ 32 := by
  rw [AesCtr.lo32_next (length_iv0 s₀)]; unfold mOf; omega_using []

theorem chainK_ctr (s₀ : State) {k : Nat} (hk : k ≤ N s₀) : chainK AesCtr.ctrMode s₀ k = next (iv0 s₀) k := by
  rw [chainK, AesCtr.ctrMode_chain, List.length_take, Proof.AesCbc.length_blocksAt, Nat.min_eq_left hk]

section
variable {s₀ : State} (hp : UPre s₀)
include hp

theorem UPre.seg_wrap {k m : Nat} (hk : k < N s₀) (hkm : k + m ≤ N s₀) : (blk s₀ k).toNat + 16 * m ≤ 2 ^ 64 := by
  have := hp.data_wrap
  have : (blk s₀ k).toNat = (Dp s₀).toNat + 16 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 16 * k) (by omega_using [hk, this]),
      Nat.mod_eq_of_lt (by omega_using [hk, this])]
  omega_arith

omit hp in
theorem UPre.seg_sub {k m : Nat} (hkm : k + m ≤ N s₀) : Region.Sub ⟨blk s₀ k, 16 * m⟩ (dataR s₀) :=
  Offset.sub_base _ (by omega_using [hkm])

/-- The arguments of the call after `k` blocks. -/
theorem UPre.ctrCall {k : Nat} (hk : k < N s₀) {s : State}
    (rdi : s.gpr .rdi = W s₀) (rsi : s.gpr .rsi = s₀.gpr .rsi) (rdx : s.gpr .rdx = Iv s₀)
    (rcx : s.gpr .rcx = blk s₀ k) (r8 : s.gpr .r8 = BitVec.ofNat 64 (mOf s₀ k)) (r9 : s.gpr .r9 = S s₀)
    (rsp : s.gpr .rsp = s₀.gpr .rsp) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) :
    CtrCall s (W s₀) (Iv s₀) (blk s₀ k) (S s₀) (R s₀) (mOf s₀ k) where
  rdi := rdi
  rsi := by rw [rsi, rsi_ofNat]
  rdx := rdx
  rcx := rcx
  r8 := r8
  r9 := r9
  rounds := hp.rounds
  wrap := UPre.seg_wrap hp hk (by have := mOf_le s₀ k; omega_using [hk, this])
  kc := hp.sch_iv
  kd := hp.sch_data.sub_right (UPre.seg_sub (s₀ := s₀) (by have := mOf_le s₀ k; omega_using [hk, this]))
  ks := hp.sch_scr.sub_right (Region.sub_prefix (by decide))
  cd := hp.iv_data.sub_right (UPre.seg_sub (s₀ := s₀) (by have := mOf_le s₀ k; omega_using [hk, this]))
  cs := hp.iv_scr.sub_right (Region.sub_prefix (by decide))
  ds := (hp.data_scr.sub_left (UPre.seg_sub (s₀ := s₀) (by have := mOf_le s₀ k; omega_using [hk, this]))).sub_right (Region.sub_prefix (by decide))
  stkK := by rw [rsp]; exact hp.stk_sch
  stkC := by rw [rsp]; exact hp.stk_iv
  stkD := by rw [rsp]; exact hp.stk_data.sub_right (UPre.seg_sub (s₀ := s₀) (by have := mOf_le s₀ k; omega_using [hk, this]))
  stkS := by rw [rsp]; exact hp.stk_scr.sub_right (Region.sub_prefix (by decide))
  reads := by
    rw [hrd, hwr, hp.rd, hp.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨schR s₀, by simp, 0, by simp, by simp⟩
    · exact ⟨ivR s₀, by simp, 0, by simp, by simp⟩
    · exact ⟨dataR s₀, by simp, 16 * k, rfl, by simp; have := mOf_le s₀ k; omega_using [hk, this]⟩
    · exact ⟨scrR s₀, by simp, 0, by simp, by simp⟩
  writes := by
    rw [hwr, hp.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨ivR s₀, by simp, 0, by simp, by simp⟩
    · exact ⟨dataR s₀, by simp, 16 * k, rfl, by simp; have := mOf_le s₀ k; omega_using [hk, this]⟩
    · exact ⟨scrR s₀, by simp, 0, by simp, by simp⟩

/-- What the code before the call leaves. -/
structure Pre (s₀ : State) (k : Nat) (s s₁ : State) : Prop where
  call : CtrCall s₁ (W s₀) (Iv s₀) (blk s₀ k) (S s₀) (R s₀) (mOf s₀ k)
  saved : ∀ r ∈ calleeSaved, s₁.gpr r = s.gpr r
  mem : s₁.mem = s.mem.writeW (S s₀ + BitVec.ofNat 64 2048) (BitVec.ofNat 64 (mOf s₀ k))
  rd : s₁.rd = s.rd
  wr : s₁.wr = s.wr

omit hp in
theorem count_eq : count ++ args = ([.mov32 .rax (.mem (at_ .r12 12)), .bswap32 .rax] : List Instr) ++
    (([.movImm64 .rcx 0x100000000, .alu .sub .rcx (.reg .rax)] : List Instr) ++
      (([.alu .cmp .r14 (.reg .rcx), .cmov .b .rcx (.reg .r14)] : List Instr) ++
        (([.store (at_ .r15 cOff) .rcx] : List Instr) ++ args))) := rfl

theorem pre_wp {k : Nat} (hk : k < N s₀) {s : State} (h : LInv AesCtr.ctrMode s₀ k s) :
    WP isa (.block (count ++ args)) s (Pre s₀ k s) := by
  have hR : s.rd ++ s.wr = [schR s₀, ivR s₀, dataR s₀, scrR s₀] := by rw [h.rd, h.wr, hp.rd, hp.wr]; rfl
  have hW : s.wr = [ivR s₀, dataR s₀, scrR s₀] := by rw [h.wr, hp.wr]
  have hb : N s₀ < 2 ^ 64 := (s₀.gpr .r8).isLt
  obtain ⟨s₁, run₁, rax₁, g₁, mem₁, rd₁, wr₁⟩ := countA_ok s h.r12
    (by rw [hR]; exact in_rw (r := ivR s₀) (by simp) (Offset.contains_base _ (by decide) (by decide)))
  obtain ⟨s₂, run₂, rcx₂, g₂, mem₂, rd₂, wr₂⟩ := countB1_ok s₁ rax₁
  obtain ⟨s₃, run₃, rcx₃, g₃, mem₃, rd₃, wr₃⟩ := countB2_ok s₂
    (by rw [g₂ _ (by decide), g₁ _ (by decide), h.r14]) rcx₂
  obtain ⟨s₄, run₄, gpr₄, mem₄, rd₄, wr₄⟩ := store_ok s₃ (S := S s₀)
    (by rw [g₃ _ (by decide), g₂ _ (by decide), g₁ _ (by decide), h.r15])
    (by rw [wr₃, wr₂, wr₁, hW]; exact in_rw (by simp) cSv0)
  obtain ⟨s₅, run₅, rdi₅, rsi₅, rdx₅, r8₅, rcx₅, r9₅, cs₅, mem₅, rd₅, wr₅⟩ := args_ok s₄
  rw [count_eq, WP.block_append_iff]
  refine WP.of_runBlock ⟨s₁, run₁, ?_⟩
  rw [WP.block_append_iff]
  refine WP.of_runBlock ⟨s₂, run₂, ?_⟩
  rw [WP.block_append_iff]
  refine WP.of_runBlock ⟨s₃, run₃, ?_⟩
  rw [WP.block_append_iff]
  refine WP.of_runBlock ⟨s₄, run₄, WP.of_runBlock ⟨s₅, run₅, ?_⟩⟩
  -- The number of blocks.
  have hiv : bytesAt s.mem (Iv s₀) 16 = next (iv0 s₀) k := by rw [h.iv, chainK_ctr s₀ (by omega_using [hk])]
  have hlo := lo32_bytesAt s.mem (Iv s₀)
  rw [hiv, AesCtr.lo32_next (length_iv0 s₀)] at hlo
  have hm : s₃.gpr .rcx = BitVec.ofNat 64 (mOf s₀ k) := by
    rw [rcx₃]
    generalize hc : rv32 (s.mem.readW (Iv s₀ + BitVec.ofNat 64 12) 32) = c at hlo
    have e := sub32_toNat c
    have hl : (BitVec.ofNat 64 (N s₀ - k)).toNat = N s₀ - k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hb])]
    unfold mOf
    rw [e, hl, hlo]
    have hcl := c.isLt
    by_cases hlt : N s₀ - k < 2 ^ 32 - c.toNat
    · simp only [hlt, ↓reduceIte]
      rw [Nat.min_eq_left (by omega_using [hlt])]
    · simp only [hlt, ↓reduceIte]
      rw [Nat.min_eq_right (by omega_using [hlt])]
      apply BitVec.eq_of_toNat_eq
      rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [])]
  have keep (r : Reg) (hr : r ∈ calleeSaved) : s₅.gpr r = s.gpr r := by
    have h1 : r ≠ .rax := calleeSaved_ne_rax hr
    have h2 : r ≠ .rcx := by rintro rfl; simp [calleeSaved] at hr
    rw [cs₅ r hr, gpr₄, g₃ r h2, g₂ r h2, g₁ r h1]
  have g4 (r : Reg) (hr : r ∈ calleeSaved) : s₄.gpr r = s.gpr r := by
    have h1 : r ≠ .rax := calleeSaved_ne_rax hr
    have h2 : r ≠ .rcx := by rintro rfl; simp [calleeSaved] at hr
    rw [gpr₄, g₃ r h2, g₂ r h2, g₁ r h1]
  refine ⟨UPre.ctrCall hp hk
    (by rw [rdi₅, g4 .rbx (by simp [calleeSaved]), h.rbx]) (by rw [rsi₅, g4 .rbp (by simp [calleeSaved]), h.rbp])
    (by rw [rdx₅, g4 .r12 (by simp [calleeSaved]), h.r12]) (by rw [rcx₅, g4 .r13 (by simp [calleeSaved]), h.r13])
    (by rw [r8₅, gpr₄, hm]) (by rw [r9₅, g4 .r15 (by simp [calleeSaved]), h.r15])
    (by rw [keep .rsp (by simp [calleeSaved]), h.rsp]) (by rw [rd₅, rd₄, rd₃, rd₂, rd₁, h.rd])
    (by rw [wr₅, wr₄, wr₃, wr₂, wr₁, h.wr]), keep, ?_, by rw [rd₅, rd₄, rd₃, rd₂, rd₁],
    by rw [wr₅, wr₄, wr₃, wr₂, wr₁]⟩
  rw [mem₅, mem₄, hm, mem₃, mem₂, mem₁]

end

end VG.Proof.AesCtr.X86_64
