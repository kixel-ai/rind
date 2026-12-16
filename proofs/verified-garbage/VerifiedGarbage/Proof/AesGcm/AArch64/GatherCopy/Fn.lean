module

-- separate module: the copy's correctness and timing, apart from its residue proof and the general path, so that
-- editing either rebuilds only it

public import VerifiedGarbage.Spec.Gcm.Contiguous
public import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.AesGcm.AArch64.Gather.Fn
public import VerifiedGarbage.Impl.AesGcm.AArch64.GatherCopy
import VerifiedGarbage.Proof.AesGcm.ScratchGather
import VerifiedGarbage.Proof.AesGcm.CtxFrame
public import VerifiedGarbage.Proof.AesGcm.SealBuffers
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.Gcm.SealGather
import VerifiedGarbage.Proof.AesGcm.AArch64.Loops
import VerifiedGarbage.Proof.AesGcm.AArch64.Env
import VerifiedGarbage.Proof.AesGcm.AArch64.OneEntry
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.AesGcm.AArch64.Gather.LoopCT
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Aes.AArch64.CodeLit
meta import VerifiedGarbage.Impl.AesGcm.AArch64.GatherCopy
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Gather.LoopCT
meta import VerifiedGarbage.Proof.Framework.AArch64.RelCT
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Aes.AArch64.CodeLit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.AesGcm.AArch64.Gather.Verified
import VerifiedGarbage.Proof.Framework.TacticTemplate

/-!
# `vg_aes_gcm_seal_gather_prepared`'s copy, AArch64: correctness and constant time

The call of `vg_aes_gcm_seal_contiguous_prepared` in place (`callPre`), the
copy's correctness (`copySeal_wp`) and constant time (`copySeal_ct`), and the
contract of `vg_aes_gcm_seal_gather_prepared` it is proven against
(`copySeal_verified`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.AArch64.GatherCopy

section

/-! ## The call of `vg_aes_gcm_seal_contiguous_prepared` in place (AArch64)

What a call of `vg_aes_gcm_seal_contiguous_prepared(ctx = x0, rounds = x1,
nonce = x2, nonce_len = x3, aad = x4, aad_len = x5, src = x6, dst = x7,
len = [sp], tag = [sp + 8])` with `src = dst` needs (`callPre`), and what its
contract gives (`call_pre`, `call_post`, `call_pub`).
-/
open VG VG.AArch64

/-- The contract of the callee, with the stack it uses. -/
abbrev calleeContract : Contract isa := Spec.Gcm.sealContiguousPreparedContract AArch64.abi 2672 .narrow

/-- What a call in place needs: the regions of the key context (392 bytes),
the nonce, the additional data, the stack arguments, the data and the tag,
apart as the contract says, and the prepared context. -/
def callPre (s : State) : Prop :=
  let ctx : Region := ⟨s.gpr .x0, 392⟩
  let nonce : Region := ⟨s.gpr .x2, (s.gpr .x3).toNat⟩
  let aad : Region := ⟨s.gpr .x4, (s.gpr .x5).toNat⟩
  let data : Region := ⟨s.gpr .x7, (stackArg s 0).toNat⟩
  let tag : Region := ⟨stackArg s 1, 16⟩
  let arg : Region := ⟨stackArgAddr s 0, 16⟩
  let stk : Region := ⟨s.sp - BitVec.ofNat 64 2672, 2672⟩
  s.gpr .x7 = s.gpr .x6 ∧
  s.rd = [ctx, nonce, aad, arg] ∧ s.wr = [data, tag] ∧
    ctx.Disjoint data ∧ ctx.Disjoint tag ∧ nonce.Disjoint data ∧ nonce.Disjoint tag ∧
    aad.Disjoint data ∧ aad.Disjoint tag ∧ data.Disjoint tag ∧ data.Disjoint arg ∧ tag.Disjoint arg ∧
    stk.Disjoint ctx ∧ stk.Disjoint nonce ∧ stk.Disjoint aad ∧ stk.Disjoint data ∧ stk.Disjoint tag ∧
    stk.Disjoint arg ∧
    (s.gpr .x0).toNat + 392 ≤ 2 ^ 64 ∧ (s.gpr .x2).toNat + (s.gpr .x3).toNat ≤ 2 ^ 64 ∧
    (s.gpr .x4).toNat + (s.gpr .x5).toNat ≤ 2 ^ 64 ∧ (s.gpr .x7).toNat + (stackArg s 0).toNat ≤ 2 ^ 64 ∧
    (stackArg s 1).toNat + 16 ≤ 2 ^ 64 ∧ 2672 ≤ s.sp.toNat ∧ s.sp.toNat + 16 ≤ 2 ^ 64 ∧
    ((s.gpr .x1).toNat = 10 ∨ (s.gpr .x1).toNat = 12 ∨ (s.gpr .x1).toNat = 14) ∧
    Spec.Gcm.PreparedRepr s.mem (s.gpr .x0) .narrow

theorem call_pre {s : State} (h : callPre s) : calleeContract.pre s := by
  obtain ⟨e₇, h⟩ := h
  have he : s.gpr .x6 = s.gpr .x7 := e₇.symm
  sig_split h
  rename_i a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ a₁₉ a₂₀ a₂₁ a₂₂ a₂₃ a₂₄ a₂₅'
  have a₂₆ := h
  clear h
  sig_pre [calleeContract, Spec.Gcm.sealContiguousPreparedContract, Spec.Gcm.sealContiguousSig,
    Spec.Gcm.sealPreparedPre, Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow, AArch64.abi, AArch64.argRegs,
    stackArgs_two, List.append_eq, List.range, List.range.loop]
  sig_reduce [calleeContract, Spec.Gcm.sealContiguousPreparedContract, Spec.Gcm.sealContiguousSig,
    Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow, AArch64.abi, AArch64.argRegs, List.getD, List.range,
    List.range.loop]
  sig_and_intros
  all_goals try rw [ite_eq_left he]
  all_goals try simp only [ List.filter_cons, List.filter_nil, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    List.filterMap_cons, List.filterMap_nil, Bool.cond_true, Bool.cond_false, Sig.conj_cons,
    Sig.conj_nil, and_true]
  try sig_and_intros
  all_goals first
    | with_reducible assumption
    | trivial
    | omega
    | exact Region.Disjoint.symm ‹_›

/-- What the call leaves: the encryption of the data in place, and its tag. -/
theorem call_post {s s' : State} (h : calleeContract.post s s') (e₇ : s.gpr .x7 = s.gpr .x6) :
    ∀ key, Spec.Gcm.KeyRounds s.mem (s.gpr .x0) (s.gpr .x1).toNat key →
      Spec.Gcm.aesGcmEncrypt key 16 (Spec.Aes.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat)
          (Spec.Aes.bytesAt s.mem (s.gpr .x6) (stackArg s 0).toNat)
          (Spec.Aes.bytesAt s.mem (s.gpr .x4) (s.gpr .x5).toNat) =
        (Spec.Aes.bytesAt s'.mem (s.gpr .x6) (stackArg s 0).toNat, Spec.Aes.bytesAt s'.mem (stackArg s 1) 16) := by
  sig_post [calleeContract, Spec.Gcm.sealContiguousPreparedContract, Spec.Gcm.sealContiguousSig,
    Spec.Gcm.sealContiguousPost, Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow, AArch64.abi, AArch64.argRegs,
    stackArgs_two, List.append_eq, List.range, List.range.loop] at h
  intro key hk
  have := h key hk
  rwa [e₇] at this

/-- Two calls whose arguments agree, on contexts with the same count, agree
on what the callee's contract makes public. -/
theorem call_pub {s₁ s₂ : State} (h : s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧
    s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.gpr .x4 = s₂.gpr .x4 ∧
    s₁.gpr .x5 = s₂.gpr .x5 ∧ s₁.gpr .x6 = s₂.gpr .x6 ∧ s₁.gpr .x7 = s₂.gpr .x7 ∧ s₁.sp = s₂.sp ∧
    stackArg s₁ 0 = stackArg s₂ 0 ∧ stackArg s₁ 1 = stackArg s₂ 1 ∧ s₁.dit = s₂.dit)
    (hc : Spec.Gcm.powerCount s₁.mem (s₁.gpr .x0) .narrow = Spec.Gcm.powerCount s₂.mem (s₂.gpr .x0) .narrow) :
    calleeContract.pub s₁ s₂ := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, aMd⟩ := h
  simp only [Spec.Gcm.Layout.narrow] at hc
  sig_pub [calleeContract, Spec.Gcm.sealContiguousPreparedContract, Spec.Gcm.sealContiguousSig,
    Spec.Gcm.sealPreparedLeak, Spec.Gcm.flagLeak, Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow, AArch64.abi,
    AArch64.argRegs, stackArgs_two, List.append_eq, List.range, List.range.loop]
  sig_reduce [calleeContract, Spec.Gcm.sealContiguousPreparedContract, Spec.Gcm.sealContiguousSig,
    Spec.Gcm.sealPreparedLeak, Spec.Gcm.flagLeak, AArch64.abi, AArch64.argRegs, List.range, List.range.loop]
  sig_and_intros
  all_goals first | with_reducible assumption | trivial | (rw [hc])

end

section

/-! ## `vg_aes_gcm_seal_gather_prepared`'s copy, AArch64: correctness

Untrusted: everything here is checked by Lean. The copy (`copySeal`)
allocates its frame of 32 bytes at `B + 2672`, with `B` the base of the 2704
bytes of stack below the stack pointer (`sp = B + 2704`): `len` at
`B + 2672`, `tag` at `B + 2680` and our return address at `B + 2688`
(`entered_wp`). It gathers the slices to `dst` (`Gather.gather_wp`), clears
what the copy left of them in `v0` and `x14`, and calls
`vg_aes_gcm_seal_contiguous_prepared` on `dst` in place (`call_pre`,
`call_post`); the call keeps our frame, so the return address comes back
from it (`copySeal_wp`).
-/
set_option linter.unusedSimpArgs false


open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.GatherCopy VG.WriteBytes
open VG.Proof.AesGcm.AArch64.Gather (K Nn NL Ad AL Src Cnt Dst L Tg nR aR dsR lsR dR tgR argR gl pt gatherPub
  GatherPre gather_wp gatherRegs GKeeps contains_off add_ofNat_sub_ofNat)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (gathered gatheredLen)
open VG.Proof.AesGcm.AArch64 (bytesAt_frame covers_of_mem covers_cons covers_append covers_prefix)

/-! ## The contract the proof is written against -/

section
variable (s : State)

/-- The prepared key context. -/
abbrev kR : Region := ⟨K s, 392⟩
/-- The stack below the stack pointer. -/
abbrev stkR : Region := ⟨s.sp - BitVec.ofNat 64 2704, 2704⟩

end

/-- What the copy needs, of the regions: `Gather.gatherPreFor`'s, with the
prepared context and 2704 bytes of stack. -/
def copyPre (s : State) : Prop :=
  s.rd = [kR s, nR s, aR s, dsR s] ++ lsR s ++ [argR s] ∧ s.wr = [dR s, tgR s] ∧
    (kR s).Disjoint (dR s) ∧ (kR s).Disjoint (tgR s) ∧ (nR s).Disjoint (dR s) ∧
    (nR s).Disjoint (tgR s) ∧ (aR s).Disjoint (dR s) ∧ (aR s).Disjoint (tgR s) ∧
    (dsR s).Disjoint (dR s) ∧ (dsR s).Disjoint (tgR s) ∧
    (∀ r ∈ lsR s, r.Disjoint (dR s) ∧ r.Disjoint (tgR s)) ∧
    (dR s).Disjoint (tgR s) ∧ (dR s).Disjoint (argR s) ∧ (tgR s).Disjoint (argR s) ∧
    (stkR s).Disjoint (kR s) ∧ (stkR s).Disjoint (nR s) ∧ (stkR s).Disjoint (aR s) ∧
    (stkR s).Disjoint (dsR s) ∧ (∀ r ∈ lsR s, (stkR s).Disjoint r) ∧ (stkR s).Disjoint (argR s) ∧
    (stkR s).Disjoint (dR s) ∧ (stkR s).Disjoint (tgR s) ∧
    (K s).toNat + 392 ≤ 2 ^ 64 ∧ (Nn s).toNat + NL s ≤ 2 ^ 64 ∧ (Ad s).toNat + AL s ≤ 2 ^ 64 ∧
    (Src s).toNat + Cnt s * 16 ≤ 2 ^ 64 ∧ (∀ r ∈ lsR s, r.base.toNat + r.len ≤ 2 ^ 64) ∧
    (Dst s).toNat + L s ≤ 2 ^ 64 ∧ (Tg s).toNat + 16 ≤ 2 ^ 64 ∧
    2704 ≤ s.sp.toNat ∧ s.sp.toNat + 24 ≤ 2 ^ 64 ∧
    ((s.gpr .x1).toNat = 10 ∨ (s.gpr .x1).toNat = 12 ∨ (s.gpr .x1).toNat = 14) ∧ gl s (Cnt s) = L s ∧
    Spec.Gcm.PreparedRepr s.mem (K s) .narrow

/-- What the copy leaves: `Spec.Gcm.sealGatherPost`. -/
def copyPost (s s' : State) : Prop :=
  ∀ key, Spec.Gcm.KeyRounds s.mem (K s) (s.gpr .x1).toNat key →
    Spec.Gcm.aesGcmEncrypt key 16 (bytesAt s.mem (Nn s) (NL s)) (pt s (Cnt s)) (bytesAt s.mem (Ad s) (AL s)) =
      (bytesAt s'.mem (Dst s) (L s), bytesAt s'.mem (Tg s) 16)

/-- The copy's contract. -/
def copyAArch64 : Contract isa where
  pre := copyPre
  post := copyPost
  pub := gatherPub

/-! ## The layout -/

section
variable (s : State)

/-- The base of the 2704 bytes of stack below the stack pointer. -/
abbrev Bs : Addr := s.sp - BitVec.ofNat 64 2704

/-- The frame. -/
abbrev FR : Region := ⟨Bs s + BitVec.ofNat 64 2672, 32⟩

/-- The memory after the entry: the return address at `Bs + 2688`, `len` at
`Bs + 2672` and `tag` at `Bs + 2680`. -/
abbrev eMem : Mem :=
  ((s.mem.write (Bs s + BitVec.ofNat 64 2688) 8 (s.gpr .x30)).write (Bs s + BitVec.ofNat 64 2672) 8
    (stackArg s 1)).write (Bs s + BitVec.ofNat 64 2680) 8 (Tg s)

/-- The memory once the slices are gathered at `dst`. -/
abbrev gMem : Mem := writeBytes (eMem s) (Dst s) (pt s (Cnt s))

/-- The regions the call reads and writes. -/
abbrev rdC : List Region := [kR s, nR s, aR s, ⟨Bs s + BitVec.ofNat 64 2672, 16⟩]
abbrev wrC : List Region := [dR s, tgR s]

end

theorem stackArgAddr_eq (s : State) {B : Addr} (hB : s.sp = B + BitVec.ofNat 64 2704) (i : Nat) :
    stackArgAddr s i = B + BitVec.ofNat 64 (2704 + 8 * i) := by
  rw [stackArgAddr, hB, Offset.add_ofNat_add_ofNat]

/-- What `copyPre` gives, with the stack below the stack pointer at `Bs s`. -/
structure Lay (s : State) : Prop where
  pre : copyPre s
  hB : s.sp = Bs s + BitVec.ofNat 64 2704
  hBn : (Bs s).toNat + 2728 ≤ 2 ^ 64
  bk : (⟨Bs s, 2704⟩ : Region).Disjoint (kR s)
  bn : (⟨Bs s, 2704⟩ : Region).Disjoint (nR s)
  ba : (⟨Bs s, 2704⟩ : Region).Disjoint (aR s)
  bds : (⟨Bs s, 2704⟩ : Region).Disjoint (dsR s)
  bl : ∀ r ∈ lsR s, (⟨Bs s, 2704⟩ : Region).Disjoint r
  bd : (⟨Bs s, 2704⟩ : Region).Disjoint (dR s)
  bt : (⟨Bs s, 2704⟩ : Region).Disjoint (tgR s)
  hargR : argR s = ⟨Bs s + BitVec.ofNat 64 2704, 24⟩
  w₁ : 2704 ≤ s.sp.toNat
  hR : (s.gpr .x1).toNat = 10 ∨ (s.gpr .x1).toNat = 12 ∨ (s.gpr .x1).toNat = 14
  hgl : gl s (Cnt s) = L s
  ods : (Src s).toNat + Cnt s * 16 ≤ 2 ^ 64
  prep : Spec.Gcm.PreparedRepr s.mem (K s) .narrow

theorem lay {s : State} (hs : copyPre s) : Lay s := by
  obtain ⟨rd, wr, kd, kt, nd, nt, ad, at_, dsd, dst, lsdt, dt, darg, targ, bk, bn, ba, bds, bl, barg, bd, bt,
    ok, on, oa, ods, ol, od, ot, w₁, w₂, hR, hgl, prep⟩ := hs
  have hB : s.sp = Bs s + BitVec.ofNat 64 2704 := (BitVec.sub_add_cancel s.sp _).symm
  have hBn : (Bs s).toNat + 2728 ≤ 2 ^ 64 := by
    have e := congrArg BitVec.toNat hB
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    have := (Bs s).isLt
    omega_arith
  exact ⟨⟨rd, wr, kd, kt, nd, nt, ad, at_, dsd, dst, lsdt, dt, darg, targ, bk, bn, ba, bds, bl, barg, bd, bt,
    ok, on, oa, ods, ol, od, ot, w₁, w₂, hR, hgl, prep⟩, hB, hBn, bk, bn, ba, bds, bl, bd, bt,
    by simp only [argR, stackArgAddr_eq s hB, Nat.mul_zero, Nat.add_zero], w₁, hR, hgl, ods, prep⟩

/-- Parts of the stack below the stack pointer. -/
theorem stk_sub (s : State) (d n : Nat) (h' : d + n ≤ 2704) :
    (⟨Bs s + BitVec.ofNat 64 d, n⟩ : Region).Sub ⟨Bs s, 2704⟩ :=
  Offset.sub_base _ h'

theorem frame_eMem (s : State) : Frame [FR s] s.mem (eMem s) :=
  (((Frame.refl _ _).write (List.mem_singleton_self _) _
    (contains_off _ (by decide) (by decide) (by decide))).write (List.mem_singleton_self _) _
    (by simp [Region.Contains])).write (List.mem_singleton_self _) _
    (contains_off _ (by decide) (by decide) (by decide))

namespace Lay

variable {s : State} (h : Lay s)
include h

theorem hA (i : Nat) : stackArgAddr s i = Bs s + BitVec.ofNat 64 (2704 + 8 * i) := stackArgAddr_eq s h.hB i

theorem argIn : argR s ∈ s.rd := by rw [h.pre.1]; simp

theorem inArg (d : Nat) (h₁ : 2704 ≤ d) (h₂ : d + 8 ≤ 2728) (rs : List Region) :
    InRegions (s.rd ++ rs) (Bs s + BitVec.ofNat 64 d) 8 :=
  ⟨_, List.mem_append_left _ h.argIn, by rw [h.hargR]; exact contains_off _ h₁ (by omega_arith) (by omega_arith)⟩

theorem sa (i : Nat) : s.mem.read (Bs s + BitVec.ofNat 64 (2704 + 8 * i)) 8 = stackArg s i := by
  rw [← h.hA]; rfl

theorem sep (d e : Nat) (h₁ : d + 8 ≤ e ∨ e + 8 ≤ d) (hd : d + 8 ≤ 2728) (he : e + 8 ≤ 2728) :
    Mem.Sep (Bs s + BitVec.ofNat 64 d) 8 (Bs s + BitVec.ofNat 64 e) 8 :=
  Offset.sep _ h₁ (by have := h.hBn; omega_arith) (by have := h.hBn; omega_arith)

omit h in
/-- The memory the entry left outside the frame. -/
theorem keepE {r : Region} (hr : r.Disjoint ⟨Bs s, 2704⟩) {x : Addr} (hx : r.Contains x 1) :
    eMem s x = s.mem x :=
  frame_eMem s x fun r' hr' hc => by
    simp only [List.mem_singleton] at hr'; subst hr'
    exact hr x hx (stk_sub s 2672 32 (by decide) x hc)

theorem eArg (i : Nat) (hi : i < 3) : (eMem s).read (Bs s + BitVec.ofNat 64 (2704 + 8 * i)) 8 = stackArg s i := by
  rw [Mem.read_write_sep (h.sep _ 2680 (by omega_arith) (by omega_arith) (by decide)) (by decide),
    Mem.read_write_sep (h.sep _ 2672 (by omega_arith) (by omega_arith) (by decide)) (by decide),
    Mem.read_write_sep (h.sep _ 2688 (by omega_arith) (by omega_arith) (by decide)) (by decide)]
  exact h.sa i

/-- The descriptors and the slices, after the entry. -/
theorem hag : ∀ r ∈ Sig.descRegion 64 (Src s) (Cnt s) :: lsR s, ∀ x, r.Contains x 1 → s.mem x = eMem s x := by
  intro r hr x hx
  refine (keepE ?_ hx).symm
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h.bds.symm
  · exact (h.bl r hr).symm

theorem hpt : gathered 64 (eMem s) (Src s) (Cnt s) = pt s (Cnt s) :=
  Proof.AesGcm.gathered_congr_le (Nat.le_refl _) h.hag

theorem hlen : (pt s (Cnt s)).length = L s := (Proof.Gcm.length_gathered _ _ _ _).trans h.hgl

theorem frame_gMem : Frame [dR s] (eMem s) (gMem s) := by
  refine writeBytes_frame _ _ _ ?_
  simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, h.hlen, Nat.le_refl]

theorem gArg (i : Nat) (hi : i < 3) : (gMem s).read (Bs s + BitVec.ofNat 64 (2704 + 8 * i)) 8 = stackArg s i := by
  rw [← h.eArg i hi]
  refine Frame.read h.frame_gMem (contains_off _ (Nat.le_refl _) (Nat.le_refl _) (by omega_arith)) (fun r hr => ?_)
    (by decide)
  simp only [List.mem_singleton] at hr; subst hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, darg, -⟩ := h.pre
  rw [h.hargR] at darg
  exact (darg.sub_right (Offset.sub _ (show 2704 ≤ 2704 + 8 * i by omega_arith) (by omega_arith))).symm

/-- A doubleword of the frame, once the slices are gathered. -/
theorem gFrame (d : Nat) (hd' : d + 8 ≤ 2704) :
    (gMem s).read (Bs s + BitVec.ofNat 64 d) 8 = (eMem s).read (Bs s + BitVec.ofNat 64 d) 8 :=
  Frame.read h.frame_gMem (Region.contains_self _ _) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact h.bd.symm.sub_right (stk_sub s d 8 hd') |>.symm) (by decide)

end Lay

/-! ## The phases -/

/-- The entry, in the frame at `P`: our return address at `P + 16`, the stack
arguments at `P + 40` (`len`) and `P + 48` (`tag`) at `P` and `P + 8`, and the
one at `P + 32` (`dst`) in `x11`. -/
theorem entry_ok (a : State) {P : Addr} (hsp : a.sp = P)
    (w₁₆ : InRegions a.wr (P + BitVec.ofNat 64 16) 8) (w₀ : InRegions a.wr P 8)
    (w₈ : InRegions a.wr (P + BitVec.ofNat 64 8) 8)
    (r₄₀ : InRegions (a.rd ++ a.wr) (P + BitVec.ofNat 64 40) 8)
    (r₄₈ : InRegions (a.rd ++ a.wr) (P + BitVec.ofNat 64 48) 8)
    (r₃₂ : InRegions (a.rd ++ a.wr) (P + BitVec.ofNat 64 32) 8) :
    WP isa (.block GatherCopy.entry) a fun e =>
      let m₁ := a.mem.write (P + BitVec.ofNat 64 16) 8 (a.gpr .x30)
      let m₂ := m₁.write P 8 (m₁.read (P + BitVec.ofNat 64 40) 8)
      e.mem = m₂.write (P + BitVec.ofNat 64 8) 8 (m₂.read (P + BitVec.ofNat 64 48) 8) ∧
      e.gpr .x11 = e.mem.read (P + BitVec.ofNat 64 32) 8 ∧
      (∀ r, r ≠ .x11 → r ≠ .x16 → r ≠ .x17 → e.gpr r = a.gpr r) ∧ e.sp = a.sp ∧ e.rd = a.rd ∧
      e.wr = a.wr := by
  subst hsp
  have e₀ : a.sp + BitVec.ofNat 64 0 = a.sp := BitVec.add_zero _
  refine Proof.AesGcm.AArch64.WP.run ⟨_, by
    simp only [GatherCopy.entry, runBlock_cons, runStep_some, runBlock_nil, exec, addr, State.load, State.store,
      Size.bytes, Size.bits, State.read, gpr_write, mem_write, rd_write, wr_write, sp_write, Option.bind_some,
      Option.map_some, BitVec.setWidth_eq, e₀, reduceCtorEq, ↓reduceIte, Nat.reduceLT, Nat.reduceMul,
      Nat.reduceMod, and_self, w₁₆, w₀, w₈, r₄₀, r₄₈, r₃₂]; rfl, rfl⟩ fun e he => ?_
  subst he
  exact ⟨rfl, by simp [State.write], fun r h₁ h₂ h₃ => by simp [State.write, h₁, h₂, h₃], rfl, rfl, rfl⟩

/-- After the entry. -/
structure Entered (s e : State) : Prop where
  mem : e.mem = eMem s
  x11 : e.gpr .x11 = Dst s
  gpr : ∀ r, r ≠ .x11 → r ≠ .x16 → r ≠ .x17 → e.gpr r = s.gpr r
  sp : e.sp = Bs s + BitVec.ofNat 64 2672
  rd : e.rd = s.rd
  wr : e.wr = FR s :: s.wr
  v : ∀ r ∈ preservedV, (e.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64

theorem allocated_sp {s : State} (h : Lay s) : (allocated 32 s).sp = Bs s + BitVec.ofNat 64 2672 := by
  show s.sp - BitVec.ofNat 64 32 = _
  rw [h.hB, add_ofNat_sub_ofNat _ (by decide)]

theorem entered_wp {s : State} (h : Lay s) : WP isa (.block GatherCopy.entry) (allocated 32 s) (Entered s) := by
  have asp := allocated_sp h
  have awr : (allocated 32 s).wr = FR s :: s.wr := by
    show (⟨s.sp - BitVec.ofNat 64 32, 32⟩ :: s.wr : List Region) = _
    rw [show s.sp - BitVec.ofNat 64 32 = _ from asp]
  refine WP.mono (WP.preservedV (entry_ok (allocated 32 s) asp
      ⟨_, by rw [awr]; exact List.mem_cons_self .., Offset.contains_base _ (by decide) (by decide)⟩
      ⟨_, by rw [awr]; exact List.mem_cons_self .., by simp [Region.Contains]⟩
      ⟨_, by rw [awr]; exact List.mem_cons_self .., Offset.contains_base _ (by decide) (by decide)⟩
      (by rw [Offset.add_ofNat_add_ofNat]; exact h.inArg 2712 (by decide) (by decide) _)
      (by rw [Offset.add_ofNat_add_ofNat]; exact h.inArg 2720 (by decide) (by decide) _)
      (by rw [Offset.add_ofNat_add_ofNat]; exact h.inArg 2704 (by decide) (by decide) _)) (by lit_decide))
    fun e ⟨⟨me, x11e, ge, spe, rde, wre⟩, ve⟩ => ?_
  simp only [Offset.add_ofNat_add_ofNat, Nat.reduceAdd] at me x11e
  change e.mem = ((s.mem.write _ 8 (s.gpr .x30)).write _ 8 ((s.mem.write _ 8 (s.gpr .x30)).read _ 8)).write _ 8
    (((s.mem.write _ 8 (s.gpr .x30)).write _ 8 ((s.mem.write _ 8 (s.gpr .x30)).read _ 8)).read _ 8) at me
  rw [Mem.read_write_sep (h.sep 2712 2688 (by decide) (by decide) (by decide)) (by decide), h.sa 1,
    Mem.read_write_sep (h.sep 2720 2672 (by decide) (by decide) (by decide)) (by decide),
    Mem.read_write_sep (h.sep 2720 2688 (by decide) (by decide) (by decide)) (by decide), h.sa 2] at me
  refine ⟨me, ?_, ge, by rw [spe, asp], rde, by rw [wre, awr], ve⟩
  rw [x11e, me]
  exact h.eArg 0 (by decide)

/-- `gather`'s precondition after the entry. -/
theorem gatherPre_of {s e : State} (h : Lay s) (he : Entered s e) : GatherPre e (Src s) (Dst s) (Cnt s) (L s) := by
  obtain ⟨rd, wr, kd, kt, nd, nt, ad, at_, dsd, dst, lsdt, dt, darg, targ, bk, bn, ba, bds, bl, barg, bd, bt,
    ok, on, oa, ods, ol, od, ot, w₁, w₂, hR, hgl, -⟩ := h.pre
  obtain ⟨hls, -⟩ := Proof.AesGcm.listed_congr_le (Nat.le_refl _) h.hag
  rw [← he.mem] at hls
  exact { x6 := he.gpr _ (by decide) (by decide) (by decide)
          x7 := by rw [he.gpr _ (by decide) (by decide) (by decide), BitVec.ofNat_toNat, BitVec.setWidth_eq]
          x11 := he.x11
          hcnt := (s.gpr .x7).isLt
          dw := ods
          lt := (stackArg s 1).isLt
          len := by rw [he.mem, Proof.AesGcm.gatheredLen_congr_le (Nat.le_refl _) h.hag]; exact hgl
          dsr := covers_of_mem (List.mem_append_left _ (by rw [he.rd]; show dsR s ∈ s.rd; rw [rd]; simp))
          lsr := fun r hr => covers_of_mem (List.mem_append_left _ (by
            rw [hls] at hr; rw [he.rd]; show r ∈ s.rd; rw [rd]; simp [hr]))
          dw' := covers_of_mem (by rw [he.wr, wr]; simp)
          dsd := dsd
          lsd := fun r hr => (lsdt r (by rw [hls] at hr; exact hr)).1 }

/-- After the gathering. -/
structure Gathered (s g : State) : Prop where
  mem : g.mem = gMem s
  gpr : ∀ r, r ∉ gatherRegs → r ≠ .x11 → r ≠ .x16 → r ≠ .x17 → g.gpr r = s.gpr r
  sp : g.sp = Bs s + BitVec.ofNat 64 2672
  rd : g.rd = s.rd
  wr : g.wr = FR s :: s.wr
  v : ∀ r ∈ preservedV, (g.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64

theorem gathered_wp {s e : State} (h : Lay s) (he : Entered s e) : WP isa SealGather.gather e (Gathered s) := by
  refine WP.mono (WP.preservedV (gather_wp e (gatherPre_of h he)) (by lit_decide)) fun g ⟨⟨mg, kg⟩, vg⟩ => ?_
  rw [he.mem, h.hpt] at mg
  exact ⟨mg, fun r hg h₁₁ h₁₆ h₁₇ => (kg.gpr r hg).trans (he.gpr r h₁₁ h₁₆ h₁₇), kg.sp.trans he.sp,
    kg.rd.trans he.rd, kg.wr.trans he.wr, fun r hr => (vg r hr).trans (he.v r hr)⟩

/-- `wipe` and `callArgs`: `v0` and `x11` … `x17` cleared, and the stack
argument at `sp + 32` in `x6` and `x7`. -/
theorem prep_ok (a : State) (r₃₂ : InRegions (a.rd ++ a.wr) (a.sp + BitVec.ofNat 64 32) 8) :
    WP isa (.block (wipe ++ callArgs)) a fun e => e.gpr .x6 = a.mem.read (a.sp + BitVec.ofNat 64 32) 8 ∧
      e.gpr .x7 = a.mem.read (a.sp + BitVec.ofNat 64 32) 8 ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 →
        r ≠ .x17 → e.gpr r = a.gpr r) ∧
      e.gpr .x11 = 0 ∧ e.gpr .x12 = 0 ∧ e.gpr .x13 = 0 ∧ e.gpr .x14 = 0 ∧ e.gpr .x15 = 0 ∧ e.gpr .x16 = 0 ∧
      e.gpr .x17 = 0 ∧ e.mem = a.mem ∧ e.sp = a.sp ∧ e.rd = a.rd ∧ e.wr = a.wr ∧
      e.v = (fun r => if r = .v0 then 0 else a.v r) ∧ e.c = a.c ∧ e.nf = a.nf ∧ e.zf = a.zf ∧ e.vf = a.vf ∧
      e.dit = a.dit ∧ e.unknowns = a.unknowns := by
  refine Proof.AesGcm.AArch64.WP.run ⟨_, by
    simp only [wipe, callArgs, List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil,
      exec, State.load, Size.bytes, Size.bits, State.read, gpr_write, mem_write, rd_write, wr_write, sp_write,
      Option.bind_some, Option.map_some, BitVec.setWidth_eq, reduceCtorEq, ↓reduceIte, Nat.reduceLT,
      Nat.reduceMul, Nat.reduceMod, and_self, r₃₂, VOp.eval, rd_setV, wr_setV, sp_setV, mem_setV, gpr_setV]; rfl, rfl⟩
    fun e he => ?_
  subst he
  refine ⟨by simp [State.write, State.setV], by simp [State.write, State.setV, State.read],
    fun r h₆ h₇ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ => by simp [State.write, State.setV, h₆, h₇, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅,
      h₁₆, h₁₇], by simp [State.write, State.setV], by simp [State.write, State.setV],
    by simp [State.write, State.setV], by simp [State.write, State.setV], by simp [State.write, State.setV],
    by simp [State.write, State.setV], by simp [State.write, State.setV], rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  funext r
  simp [State.write, State.setV]

/-- Ready for the call. -/
structure Ready (s c : State) : Prop where
  mem : c.mem = gMem s
  x6 : c.gpr .x6 = Dst s
  x7 : c.gpr .x7 = Dst s
  gpr : ∀ r, r ≠ .x6 → r ≠ .x7 → r ∉ gatherRegs → r ≠ .x11 → r ≠ .x16 → r ≠ .x17 →
    c.gpr r = s.gpr r
  sp : c.sp = Bs s + BitVec.ofNat 64 2672
  rd : c.rd = s.rd
  wr : c.wr = FR s :: s.wr
  v : ∀ r ∈ preservedV, (c.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64

theorem ready_wp {s g : State} (h : Lay s) (hg : Gathered s g) :
    WP isa (.block (wipe ++ callArgs)) g (Ready s) := by
  refine WP.mono (prep_ok g
      (by rw [hg.sp, Offset.add_ofNat_add_ofNat, hg.rd, hg.wr]; exact h.inArg 2704 (by decide) (by decide) _))
    fun c ⟨x6c, x7c, gc, _, _, _, _, _, _, _, mc, spc, rdc, wrc, vc, _⟩ => ?_
  rw [hg.sp, Offset.add_ofNat_add_ofNat, hg.mem] at x6c x7c
  have hpv : ∀ r ∈ preservedV, r ≠ .v0 := by decide
  exact ⟨mc.trans hg.mem, x6c.trans (h.gArg 0 (by decide)), x7c.trans (h.gArg 0 (by decide)),
    fun r h₆ h₇ hr h₁₁ h₁₆ h₁₇ => by
      have : r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
        simp only [gatherRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact ⟨hr.2.2.2.1,
          hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
      exact (gc r h₆ h₇ h₁₁ this.1 this.2.1 this.2.2.1 this.2.2.2 h₁₆ h₁₇).trans (hg.gpr r hr h₁₁ h₁₆ h₁₇),
    spc.trans hg.sp, rdc.trans hg.rd, wrc.trans hg.wr,
    fun r hr => by rw [vc]; simp only [hpv r hr, ↓reduceIte]; exact hg.v r hr⟩

/-- The registers at the call. -/
theorem Ready.callGpr {s c : State} (hc : Ready s c) :
    c.callEntry.gpr .x0 = s.gpr .x0 ∧ c.callEntry.gpr .x1 = s.gpr .x1 ∧ c.callEntry.gpr .x2 = s.gpr .x2 ∧
      c.callEntry.gpr .x3 = s.gpr .x3 ∧ c.callEntry.gpr .x4 = s.gpr .x4 ∧ c.callEntry.gpr .x5 = s.gpr .x5 ∧
      c.callEntry.gpr .x6 = Dst s ∧ c.callEntry.gpr .x7 = Dst s := by
  have cg (r : Reg) (h₀ : r ∉ linkRegs) (h₆ : r ≠ .x6) (h₇ : r ≠ .x7) (hg : r ∉ gatherRegs)
      (h₁₁ : r ≠ .x11) (h₁₆ : r ≠ .x16) (h₁₇ : r ≠ .x17) : c.callEntry.gpr r = s.gpr r := by
    rw [c.callEntry_gpr h₀, hc.gpr r h₆ h₇ hg h₁₁ h₁₆ h₁₇]
  exact ⟨cg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    cg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    cg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    cg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    cg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    cg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [c.callEntry_gpr (by decide), hc.x6], by rw [c.callEntry_gpr (by decide), hc.x7]⟩

/-- `len` and `tag`, the call's stack arguments. -/
theorem Ready.stackArgs {s c : State} (h : Lay s) (hc : Ready s c) (rd' wr' : List Region) :
    stackArg ((c.callEntry).withRegions rd' wr') 0 = stackArg s 1 ∧
      stackArg ((c.callEntry).withRegions rd' wr') 1 = Tg s := by
  have c0 : c.mem.read (Bs s + BitVec.ofNat 64 2672) 8 = stackArg s 1 := by
    rw [hc.mem, h.gFrame 2672 (by decide),
      Mem.read_write_sep (h.sep 2672 2680 (by decide) (by decide) (by decide)) (by decide)]
    exact read_write_self _ _ _
  have c1 : c.mem.read (Bs s + BitVec.ofNat 64 2680) 8 = Tg s := by
    rw [hc.mem, h.gFrame 2680 (by decide)]; exact read_write_self _ _ _
  constructor
  · rw [← c0]; simp [stackArg, stackArgAddr, hc.sp, Mem.readW]
  · rw [← c1]; simp [stackArg, stackArgAddr, hc.sp, Mem.readW, Offset.add_ofNat_add_ofNat]

/-- The memory the call finds, changed since the entry only in the frame and at `dst`. -/
theorem frame_gMem' {s : State} (h : Lay s) : Frame [FR s, dR s] s.mem (gMem s) :=
  ((frame_eMem s).mono (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp)).trans
    (h.frame_gMem.mono (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp))

/-- The key context, kept until the call. -/
theorem ctx_gMem {s : State} (h : Lay s) : SealBuffers.Agree s.mem (gMem s) (K s) 392 := by
  obtain ⟨-, -, kd, -⟩ := h.pre
  intro x hx
  refine (frame_gMem' h x fun r hr hcon => ?_).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h.bk.sub_left (stk_sub s 2672 32 (by decide)) _ hcon hx
  · exact kd _ hx hcon

/-- A prepared context of AArch64's layout, in memories that agree on it. -/
theorem preparedRepr_local {m₁ m₂ : Mem} {p : Addr} (h : SealBuffers.Agree m₁ m₂ p 392)
    (hr : Spec.Gcm.PreparedRepr m₁ p .narrow) : Spec.Gcm.PreparedRepr m₂ p .narrow := by
  have ag : ∀ i < 392, m₂ (p + BitVec.ofNat 64 i) = m₁ (p + BitVec.ofNat 64 i) := Proof.AesGcm.agree_of h
  have rw₁ : ∀ d n, d + n / 8 ≤ 392 → m₂.readW (p + BitVec.ofNat 64 d) n = m₁.readW (p + BitVec.ofNat 64 d) n :=
    fun d n hd => Mem.readW_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ag _ (by omega)
  have hH : Spec.Gcm.ctxH m₂ p = Spec.Gcm.ctxH m₁ p := Proof.AesGcm.ctxH_congr fun i hi => ag i (by omega)
  have hc : Spec.Gcm.powerCount m₂ p .narrow = 8 := by
    show (m₂.readW (p + BitVec.ofNat 64 384) 64).toNat = 8
    rw [rw₁ 384 64 (by decide)]; exact hr.2.2.2 8 rfl
  have hc₁ : Spec.Gcm.powerCount m₁ p .narrow = 8 := hr.2.2.2 8 rfl
  have p8 := hr.1 (by omega)
  refine ⟨fun _ k hk => ?_, fun h16 => ?_, fun h48 => ?_, fun n hn => ?_⟩
  · rw [rw₁ _ _ (by omega), rw₁ _ _ (by omega), hH]; exact p8 k hk
  · rw [hc] at h16; omega
  · rw [hc] at h48; omega
  · cases hn; exact hc

/-- What the call needs. -/
theorem Ready.call {s c : State} (h : Lay s) (hc : Ready s c) :
    callPre ((c.callEntry).withRegions (rdC s) (wrC s)) ∧ Covers (rdC s ++ wrC s) (c.rd ++ c.wr) ∧
      Covers (wrC s) c.wr := by
  obtain ⟨rd, wr, kd, kt, nd, nt, ad, at_, dsd, dst, lsdt, dt, darg, targ, -, -, -, -, -, -, -, -,
    ok, on, oa, ods, ol, od, ot, w₁, w₂, hR, hgl, prep⟩ := h.pre
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := hc.callGpr
  obtain ⟨sa0, sa1⟩ := hc.stackArgs h (rdC s) (wrC s)
  have sad0 : stackArgAddr ((c.callEntry).withRegions (rdC s) (wrC s)) 0 = Bs s + BitVec.ofNat 64 2672 := by
    simp [stackArgAddr, hc.sp]
  have hPn : (Bs s + BitVec.ofNat 64 2672).toNat = (Bs s).toNat + 2672 := by
    have := h.hBn
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_arith
  refine ⟨?_, ?_, ?_⟩
  · simp only [callPre, State.withRegions_rd, State.withRegions_wr, State.withRegions_gpr, State.withRegions_sp,
      State.withRegions_mem, State.callEntry_sp, State.callEntry_mem, c0, c1, c2, c3, c4, c5, c6, c7, sa0, sa1,
      sad0, hc.sp, hc.mem, BitVec.add_sub_cancel]
    have stkArg : (⟨Bs s, 2672⟩ : Region).Disjoint ⟨Bs s + BitVec.ofNat 64 2672, 16⟩ := by
      have := Offset.disjoint (Bs s) (d := 0) (n := 2672) (e := 2672) (k := 16) (.inl (by decide)) (by decide)
        (by decide)
      rwa [BitVec.add_zero] at this
    refine ⟨trivial, trivial, trivial, kd, kt, nd, nt, ad, at_, dt, (h.bd.sub_left (stk_sub s 2672 16 (by decide))).symm,
      (h.bt.sub_left (stk_sub s 2672 16 (by decide))).symm, h.bk.sub_left (Region.sub_prefix (by decide)),
      h.bn.sub_left (Region.sub_prefix (by decide)), h.ba.sub_left (Region.sub_prefix (by decide)),
      h.bd.sub_left (Region.sub_prefix (by decide)), h.bt.sub_left (Region.sub_prefix (by decide)), stkArg,
      ok, on, oa, od, ot, by omega_arith, by have := h.hBn; omega_arith, hR,
      preparedRepr_local (ctx_gMem h) prep⟩
  · have inRd {r : Region} (h' : r ∈ [kR s, nR s, aR s]) : Covers [r] (c.rd ++ c.wr) := by
      refine covers_of_mem (List.mem_append_left _ ?_)
      rw [hc.rd, rd]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl | rfl <;> simp
    have hfr : Covers [FR s] (c.rd ++ c.wr) :=
      covers_of_mem (List.mem_append_right _ (by rw [hc.wr]; exact List.mem_cons_self ..))
    have hw' {r : Region} (h' : r ∈ [dR s, tgR s]) : Covers [r] (c.rd ++ c.wr) :=
      covers_of_mem (List.mem_append_right _ (by rw [hc.wr, wr]; exact List.mem_cons_of_mem _ h'))
    exact covers_append (covers_cons (inRd (r := kR s) (by simp)) (covers_cons (inRd (r := nR s) (by simp))
      (covers_cons (inRd (r := aR s) (by simp)) (covers_cons (covers_prefix hfr (by decide))
        Proof.AesGcm.AArch64.covers_nil))))
      (covers_cons (hw' (by simp)) (covers_cons (hw' (by simp)) Proof.AesGcm.AArch64.covers_nil))
  · rw [hc.wr, wr]
    exact covers_cons (covers_of_mem (by simp)) (covers_cons (covers_of_mem (by simp)) Proof.AesGcm.AArch64.covers_nil)

/-- After the call. -/
structure Called (s s' : State) : Prop where
  ra : s'.mem.read (Bs s + BitVec.ofNat 64 2688) 8 = s.gpr .x30
  out : ∀ key, Spec.Gcm.KeyRounds (gMem s) (K s) (s.gpr .x1).toNat key →
    Spec.Gcm.aesGcmEncrypt key 16 (bytesAt (gMem s) (Nn s) (NL s)) (bytesAt (gMem s) (Dst s) (L s))
        (bytesAt (gMem s) (Ad s) (AL s)) =
      (bytesAt s'.mem (Dst s) (L s), bytesAt s'.mem (Tg s) 16)
  gpr : ∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r
  sp : s'.sp = Bs s + BitVec.ofNat 64 2672
  rd : s'.rd = s.rd
  wr : s'.wr = FR s :: s.wr
  v : ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64

theorem called_wp (f : Fn) (hv : Verified target f.code calleeContract) (hd : 16 * f.code.aarch64Depth ≤ 2672)
    {s c : State} (h : Lay s) (hc : Ready s c) :
    WP isa (.call f.name f.code) c (Called s) := by
  obtain ⟨hcp, hcov, hw⟩ := hc.call h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := hc.callGpr
  obtain ⟨sa0, sa1⟩ := hc.stackArgs h (rdC s) (wrC s)
  refine WP.callFV (name := f.name) hv.1 (call_pre hcp) hcov hw
    (fun s' rd' wr' sp' fr' pres' presV' post' => ?_) (by omega_arith)
  have hpost := call_post post' (by simp only [State.withRegions_gpr, c6, c7])
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem, c0, c1, c2, c3, c4, c5, c6,
    sa0, sa1, hc.mem] at hpost
  have hpres : ∀ r ∈ preserved, r ≠ .x30 → r ≠ .x6 ∧ r ≠ .x7 ∧ r ∉ gatherRegs ∧ r ≠ .x11 ∧
      r ≠ .x16 ∧ r ≠ .x17 := by decide
  -- The return address, from the frame, which the call kept.
  have ra : s'.mem.read (Bs s + BitVec.ofNat 64 2688) 8 = s.gpr .x30 := by
    have e : c.mem.read (Bs s + BitVec.ofNat 64 2688) 8 = s.gpr .x30 := by
      rw [hc.mem, h.gFrame 2688 (by decide),
        Mem.read_write_sep (h.sep 2688 2680 (by decide) (by decide) (by decide)) (by decide),
        Mem.read_write_sep (h.sep 2688 2672 (by decide) (by decide) (by decide)) (by decide)]
      exact read_write_self _ _ _
    rw [← e]
    refine Frame.read fr' (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact h.bd.symm.sub_right (stk_sub s 2688 8 (by decide)) |>.symm
    · exact h.bt.symm.sub_right (stk_sub s 2688 8 (by decide)) |>.symm
    · simp only [below, hc.sp, add_ofNat_sub_ofNat _ (show 16 * f.code.aarch64Depth ≤ 2672 by omega_arith)]
      exact Offset.disjoint _ (.inr (by omega_arith)) (by decide) (by have := h.hBn; omega_arith)
  exact ⟨ra, hpost, fun r hr h30 => by
      obtain ⟨h₆, h₇, hg, h₁₁, h₁₆, h₁₇⟩ := hpres r hr h30
      rw [pres' r hr h30, hc.gpr r h₆ h₇ hg h₁₁ h₁₆ h₁₇],
    sp'.trans hc.sp, rd'.trans hc.rd, wr'.trans hc.wr, fun r hr => (presV' r hr).trans (hc.v r hr)⟩

/-- The return address back in `x30`, and the frame freed. -/
theorem ret_wp {s s' : State} (h : Lay s) (hc : Called s s') :
    WP isa (.block [.ldrSp .x30 16]) s' fun z => ∀ m u, Frame [⟨s.sp - BitVec.ofNat 64 32, 32⟩] z.mem m →
      abiPreserved s { freed 32 z with mem := m, unknowns := u } ∧
        copyPost s { freed 32 z with mem := m, unknowns := u } := by
  obtain ⟨rd, wr, kd, kt, nd, nt, ad, at_, dsd, dst, lsdt, dt, darg, targ, -, -, -, -, -, -, -, -,
    ok, on, oa, ods, ol, od, ot, w₁, w₂, hR, hgl, -⟩ := h.pre
  refine WP.mono (Gather.ldrSp_ok (t := .x30) (k := 16) s' (by decide) ?_) fun z ⟨x30z, gz, mz, spz, rdz, wrz, vz⟩ => ?_
  · rw [hc.sp, hc.rd, hc.wr, Offset.add_ofNat_add_ofNat]
    exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), contains_off _ (by decide) (by decide) (by decide)⟩
  rw [hc.sp, Offset.add_ofNat_add_ofNat, hc.ra] at x30z
  intro m u fl
  refine ⟨⟨fun r hr => ?_, ?_, fun r hr => ?_⟩, ?_⟩
  · -- The callee-saved registers.
    show z.gpr r = s.gpr r
    by_cases h30 : r = .x30
    · subst h30; exact x30z
    · rw [gz r h30, hc.gpr r hr h30]
  · -- The stack pointer.
    show z.sp + BitVec.ofNat 64 32 = s.sp
    rw [spz, hc.sp, Offset.add_ofNat_add_ofNat, h.hB]
  · -- The callee-saved vector registers.
    show (z.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64
    rw [vz]; exact hc.v r hr
  · -- The ciphertext and the tag.
    intro key hk
    show Spec.Gcm.aesGcmEncrypt key 16 _ _ _ = (bytesAt m (Dst s) (L s), bytesAt m (Tg s) 16)
    -- The `free` loses the frame's bytes, which lie apart from the data and the tag.
    have e : s.sp - BitVec.ofNat 64 32 = Bs s + BitVec.ofNat 64 2672 := by
      rw [h.hB]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega_using []
    rw [e] at fl
    have hD : bytesAt m (Dst s) (L s) = bytesAt z.mem (Dst s) (L s) :=
      List.map_congr_left fun i hi =>
        lost_byte fl (R := dR s) (h.bd.symm.sub_right (stk_sub s 2672 32 (by decide))) (List.mem_range.mp hi)
    have hT : bytesAt m (Tg s) 16 = bytesAt z.mem (Tg s) 16 :=
      List.map_congr_left fun i hi =>
        lost_byte fl (R := tgR s) (h.bt.symm.sub_right (stk_sub s 2672 32 (by decide))) (List.mem_range.mp hi)
    rw [hD, hT, mz]
    have hfc : Frame [FR s, dR s] s.mem (gMem s) := frame_gMem' h
    have apart {r : Region} (h₁ : (⟨Bs s, 2704⟩ : Region).Disjoint r) (h₂ : r.Disjoint (dR s)) :
        ∀ r' ∈ [FR s, dR s], r.Disjoint r' := by
      intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact h₁.symm.sub_right (stk_sub s 2672 32 (by decide))
      · exact h₂
    have hn : bytesAt (gMem s) (Nn s) (NL s) = bytesAt s.mem (Nn s) (NL s) :=
      bytesAt_frame hfc (apart h.bn nd) (by omega_arith)
    have ha : bytesAt (gMem s) (Ad s) (AL s) = bytesAt s.mem (Ad s) (AL s) :=
      bytesAt_frame hfc (apart h.ba ad) (by omega_arith)
    have hd : bytesAt (gMem s) (Dst s) (L s) = pt s (Cnt s) := by
      rw [← h.hlen]
      exact bytesAt_writeBytes_self _ _ _ (by rw [h.hlen]; exact (stackArg s 1).isLt)
    have hk' : Spec.Gcm.KeyRounds (gMem s) (K s) (s.gpr .x1).toNat key :=
      SealBuffers.keyRounds_local (fun a ha' => ctx_gMem h a (Region.sub_prefix (by decide) a ha')) hk
    have := hc.out key hk'
    rw [hn, ha, hd] at this
    exact this

theorem copySeal_wp (f : Fn) (hv : Verified target f.code calleeContract) (hd : 16 * f.code.aarch64Depth ≤ 2672)
    {s : State} (hs : copyPre s) :
    WP isa (copySeal f) s fun z => abiPreserved s z ∧ copyPost s z := by
  have h := lay hs
  refine WP.alloc ⟨by decide, by decide, by decide⟩ (by have := h.w₁; omega_arith) ?_
  refine WP.seq (WP.mono (entered_wp h) fun e he => ?_)
  refine WP.seq (WP.mono (gathered_wp h he) fun g hg => ?_)
  refine WP.seq (WP.mono (ready_wp h hg) fun c hc => ?_)
  refine WP.seq (WP.mono (called_wp f hv hd h hc) fun s' hs' => ?_)
  exact ret_wp h hs'

end

section

/-! ## `vg_aes_gcm_seal_gather_prepared`'s copy, AArch64: constant time

Untrusted: everything here is checked by Lean. Two runs whose arguments and
descriptors agree (`gatherPub`) leak the same trace: the entry, the call's
arguments and the return address are at the stack pointer; the gathering is
constant time by `Gather.gather_rel`; and the call is constant time by its
callee's contract, whose public arguments agree, the contexts' counts being
8 (`copySeal_ct`).
-/
set_option linter.unusedSimpArgs false


open VG VG.AArch64 VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.GatherCopy
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint ct_of)
open VG.Proof.AesGcm.AArch64.Gather (K Nn NL Ad AL Src Cnt Dst L Tg dsR gatherPub gather_rel)

theorem copySeal_ct (f : Fn) (hv : Verified target f.code calleeContract)
    (hdep : 16 * f.code.aarch64Depth ≤ 2672) :
    ConstantTime isa copyPre gatherPub (copySeal f) := by
  refine ct_of fun σ₁ σ₂ p₁ p₂ hq => ?_
  have h₁ := lay p₁
  have h₂ := lay p₂
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, qsp, qdit, a0, a1, a2, hdesc⟩ := hq
  have hB : Bs σ₁ = Bs σ₂ := by simp only [Bs, qsp]
  refine (RelCT.alloc (P := Eq2 σ₁ σ₂) (R := TT)
    ((?_ : RelCT isa (Eq2 (allocated 32 σ₁) (allocated 32 σ₂)) _ TT).mono
      (fun a b ⟨s, t, ⟨hs, ht⟩, ha, hb⟩ => by subst hs ht; exact ⟨ha, hb⟩) fun _ _ h => h)).mono
    (fun _ _ h => h) fun _ _ _ => trivial
  -- The entry.
  refine rel_seq (rel_taint [] (by rw [allocated_sp h₁, allocated_sp h₂, hB]) (by agree_tac [])
    ⟨_, by taint_decide⟩) (WP.dit (by decide) (entered_wp h₁)) (WP.dit (by decide) (entered_wp h₂))
    fun e₁ e₂ ⟨he₁, ed₁⟩ ⟨he₂, ed₂⟩ => ?_
  -- The gathering.
  have g₁ := gatherPre_of h₁ he₁
  have g₂ := gatherPre_of h₂ he₂
  simp only [Src, Dst, Cnt, L, ← q6, ← q7, ← a0, ← a1] at g₂
  have hd : ∀ j < Cnt σ₁ * 16, e₁.mem (Src σ₁ + BitVec.ofNat 64 j) = e₂.mem (Src σ₁ + BitVec.ofNat 64 j) := by
    intro j hj
    have hx : (dsR σ₁).Contains (Src σ₁ + BitVec.ofNat 64 j) 1 :=
      Offset.contains_base _ hj (by have := h₁.ods; omega_using [hj, this])
    have hx₂ : (dsR σ₂).Contains (Src σ₁ + BitVec.ofNat 64 j) 1 := by
      simp only [dsR, Src, Cnt, ← q6, ← q7]; exact hx
    rw [he₁.mem, he₂.mem, Lay.keepE h₁.bds.symm hx, Lay.keepE h₂.bds.symm hx₂]
    exact hdesc j hj
  refine rel_seq (gather_rel hd g₁ g₂ (by rw [he₁.sp, he₂.sp, hB])) (WP.dit (by lit_decide) (gathered_wp h₁ he₁))
    (WP.dit (by lit_decide) (gathered_wp h₂ he₂)) fun u₁ u₂ ⟨hg₁, gd₁⟩ ⟨hg₂, gd₂⟩ => ?_
  -- The call's arguments.
  refine rel_seq (rel_taint [] (by rw [hg₁.sp, hg₂.sp, hB]) (by agree_tac []) ⟨_, by taint_decide⟩)
    (WP.dit (by decide) (ready_wp h₁ hg₁)) (WP.dit (by decide) (ready_wp h₂ hg₂))
    fun c₁ c₂ ⟨hc₁, cd₁⟩ ⟨hc₂, cd₂⟩ => ?_
  -- The call, by its callee's contract.
  have hrd : rdC σ₂ = rdC σ₁ := by simp only [rdC, kR, Gather.nR, Gather.aR, K, Nn, NL, Ad, AL, q0, q2, q3, q4, q5, hB]
  have hwr : wrC σ₂ = wrC σ₁ := by simp only [wrC, Gather.dR, Gather.tgR, Dst, L, Tg, a0, a1, a2]
  obtain ⟨cp₁, cv₁, cw₁⟩ := hc₁.call h₁
  obtain ⟨cp₂, cv₂, cw₂⟩ := hc₂.call h₂
  rw [hrd, hwr] at cp₂ cv₂
  rw [hwr] at cw₂
  obtain ⟨r0₁, r1₁, r2₁, r3₁, r4₁, r5₁, r6₁, r7₁⟩ := hc₁.callGpr
  obtain ⟨r0₂, r1₂, r2₂, r3₂, r4₂, r5₂, r6₂, r7₂⟩ := hc₂.callGpr
  obtain ⟨s0₁, s1₁⟩ := hc₁.stackArgs h₁ (rdC σ₁) (wrC σ₁)
  obtain ⟨s0₂, s1₂⟩ := hc₂.stackArgs h₂ (rdC σ₁) (wrC σ₁)
  have n₁ := cp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 8 rfl
  have n₂ := cp₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 8 rfl
  refine rel_seq (RelCT.call hv.1 hv.2.1 (rdC σ₁) (wrC σ₁) fun a b ⟨ha, hb⟩ => by
      subst ha hb
      refine ⟨call_pre cp₁, call_pre cp₂, call_pub ?_ (n₁.trans n₂.symm), cv₁, cw₁, cv₂, cw₂⟩
      simp only [State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp, r0₁, r1₁, r2₁, r3₁, r4₁, r5₁,
        r6₁, r7₁, r0₂, r1₂, r2₂, r3₂, r4₂, r5₂, r6₂, r7₂, hc₁.sp, hc₂.sp, hB, s0₁, s1₁, s0₂, s1₂,
        q0, q1, q2, q3, q4, q5, Dst, Tg, a0, a1, a2, State.withRegions_dit, State.callEntry_dit,
        cd₁, cd₂, gd₁, gd₂, ed₁, ed₂, allocated_dit, qdit, and_self])
    (called_wp f hv hdep h₁ hc₁) (called_wp f hv hdep h₂ hc₂) fun z₁ z₂ hz₁ hz₂ => ?_
  -- The return address.
  exact rel_taint [] (by rw [hz₁.sp, hz₂.sp, hB]) (by agree_tac []) ⟨_, by taint_decide⟩

end

section

/-! ## `vg_aes_gcm_seal_gather_prepared`'s copy, AArch64: `Verified`

Untrusted: everything here is checked by Lean. The contract of
`vg_aes_gcm_seal_gather_prepared`, with the 2704 bytes of stack below the
stack pointer that the copy's frame and its call use, implies the one the
proof is written against (`copyAArch64`, `copy_implies`), and so the copy,
calling an implementation of `vg_aes_gcm_seal_contiguous_prepared` by its
contract, is `Verified` against it (`copySeal_verified`).
-/
set_option linter.unusedSimpArgs false


open VG VG.AArch64 VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.GatherCopy
open VG.Proof.AesGcm.AArch64.Gather (stackArgs_three filter_true' filter_false' filterMap_some' filterMap_none'
  pairFacts_ro gatherPub)

/-- The contract the copy is proven against. -/
abbrev specContract : Contract isa := Spec.Gcm.sealGatherPreparedContract AArch64.abi 2704 .narrow

set_option linter.unusedSimpArgs false in
theorem copyPre_of_spec {s : State} (h : specContract.pre s) : copyPre s := by
  sig_pre [specContract, Spec.Gcm.sealGatherPreparedContract, Spec.Gcm.sealGatherPreparedSig,
    Spec.Gcm.sealGatherPreparedPre, Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow,
    AArch64.abi, AArch64.argRegs, stackArgs_three, List.append_eq] at h
  rw [Sig.pairFacts, Sig.pairFacts, Sig.pairFacts, pairFacts_ro _ (by simp)] at h
  simp only [List.map_append, List.filter_append, List.filter_map, List.map_map, List.filterMap_append,
    List.filterMap_map, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Function.comp_def,
    Bool.not_false, Bool.false_eq_true, ite_true, ite_false, filter_true', filter_false', filterMap_some',
    filterMap_none', List.map_id', Sig.conj_cons, Sig.conj_append, Sig.conj_map, Bool.cond_false, Bool.cond_true,
    List.filterMap_cons, List.filterMap_nil, List.append_nil, List.nil_append, Sig.conj, Bool.true_or, Bool.or_true,
    Bool.false_or, Bool.or_false, List.cons_append, List.singleton_append, Sig.descRegion] at h
  obtain ⟨w₁, w₂, rd, wr, ⟨kd, kt, nd, nt, ad, at_, dt, dds, ⟨dl, da⟩, tds, tl, ta⟩,
    bk, bn, ba, bd, bt, ⟨bds, bl, barg⟩, ok, on, oa, od, ot, ⟨ods, ol⟩, hr, hg, prep⟩ := h
  exact ⟨rd, wr, kd, kt, nd, nt, ad, at_, dds.symm, tds.symm, fun r hr' => ⟨(dl r hr').symm, (tl r hr').symm⟩,
    dt, da, ta, bk, bn, ba, bds, bl, barg, bd, bt, ok, on, oa, ods, ol, od, ot, w₁, w₂, hr, hg, prep⟩

theorem copyPost_of {s s' : State} (h : copyPost s s') : specContract.post s s' := by
  sig_post [specContract, Spec.Gcm.sealGatherPreparedContract, Spec.Gcm.sealGatherPreparedSig,
    Spec.Gcm.sealGatherPost, Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow,
    AArch64.abi, AArch64.argRegs, stackArgs_three, List.append_eq]
  exact fun key hk _ => h key hk

theorem gatherPub_of {s₁ s₂ : State} (hp : specContract.pub s₁ s₂) : gatherPub s₁ s₂ := by
  sig_pub_keep [specContract, Spec.Gcm.sealGatherPreparedContract, Spec.Gcm.sealGatherPreparedSig,
    Spec.Gcm.sealGatherPreparedPre, Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow,
    AArch64.abi, AArch64.argRegs, stackArgs_three, List.append_eq] at hp
  simp only [List.getD_cons_succ, List.getD_cons_zero, Sig.descRegion] at hp
  obtain ⟨qsp, qd, -, q0, q1, q2, q3, q4, q5, q6, q7, a0, a1, a2, hd⟩ := hp
  exact ⟨q0, q1, q2, q3, q4, q5, q6, q7, qsp, qd, a0, a1, a2, hd⟩


end

end VG.Proof.AesGcm.AArch64.GatherCopy
