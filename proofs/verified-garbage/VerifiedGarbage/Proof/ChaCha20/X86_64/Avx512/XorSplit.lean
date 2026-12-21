module

public import VerifiedGarbage.Proof.ChaCha20.X86_64.Avx2.Xor
public import VerifiedGarbage.Proof.ChaCha20.X86_64.Avx2Tail.Out
import VerifiedGarbage.Proof.ChaCha20.X86_64.Avx512.Xor
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.ChaCha20.X86_64.Avx512.Sym
public import VerifiedGarbage.Impl.ChaCha20.X86_64.Avx512Split

/-! ### `ChaCha20.X86_64.Avx512.FinishSel`, which this module and modules that import it used -/

section

/-! ### `ChaCha20.X86_64.Avx512.SymSel`, which this module and modules that import it used -/

section

/-!
# ChaCha20 on x86-64 with AVX-512: blocks of the input from either buffer

`vg_chacha20_xor_split`'s pass loads each block of its input from `src` or
from the data (`selXor`), by a comparison of `r10` with the block's end: a
branch on lengths. `Sym.sel` runs both branches at once, loading the block
as the terms `T.inp`, which stand for the doublewords the branch taken
loads (`inpW`), and `sel_ok` proves either branch agrees: from the data, a
block not yet written (so still that of the pass's start); from `src`, the
first `r10` bytes (at most 1024) at `r8`, which are readable and apart from
what the pass writes (`SelOk`). `Sym.runPieces` runs `pieces`.
-/

@[expose] public section

namespace VG.Proof.ChaCha20.X86_64.Avx512

open VG VG.X86_64 VG.Impl.ChaCha20.X86_64.Avx512
open VG.Impl.ChaCha20.X86_64 (at_ tenTimes)
open VG.Spec.ChaCha20 (Word)

/-- `XOR` of the keystream in `x` into the input's block at offset `off`
(loaded as `T.inp`, through `t`), stored to the data: if the block is in the
pass, and the data's block not yet written. -/
def Sym.sel (σ : Sym) (x t : XReg) (off : Nat) : Option Sym :=
  if off % 64 = 0 ∧ off + 64 ≤ 1024 ∧
      (List.range 16).all (fun p => σ.mem 2 (off / 4 + p) == .mem 2 (off / 4 + p)) then
    (σ.setReg (xidx t) fun p => .inp (off / 4 + p)).run [z .vpxord t t x, .vmovdqu32Store (at_ .rsi off) t]
  else none

def Sym.runPieces (σ : Sym) : List Piece → Option Sym
  | [] => some σ
  | .ins is :: ps => (σ.run is).bind fun σ' => σ'.runPieces ps
  | .sel x t off :: ps => (σ.sel x t off).bind fun σ' => σ'.runPieces ps

/-- The bytes of `src` the pass may load: the first `r10` at `r8`, at most
1024. -/
def srcR (s₀ : State) : Region := ⟨s₀.gpr .r8, min (s₀.gpr .r10).toNat 1024⟩

/-- They may be read, and the pass does not write them. -/
structure SelOk (s₀ : State) : Prop where
  r : ∀ a n, 0 < n → (srcR s₀).Contains a n → InRegions (s₀.rd ++ s₀.wr) a n
  d : ∀ r ∈ wregs s₀, (srcR s₀).Disjoint r

theorem SRel.congr {σ : Sym} {s₀ s s' : State} (h : SRel σ s₀ s) (hz : ∀ r p, zw s' r p = zw s r p)
    (hm : s'.mem = s.mem) (hg : s'.gpr = s.gpr) (hr : s'.rd = s.rd) (hw : s'.wr = s.wr) : SRel σ s₀ s' :=
  SRel.mk' (fun r p hp => (hz r p).trans (h.reg r p hp)) (fun b i hb hi => by rw [hm]; exact h.mem b i hb hi)
    (hg.trans h.gpr) (hr.trans h.rd) (hw.trans h.wr) (hm ▸ h.frame) fun hd => hm.trans (h.clean hd)

/-- A load of 64 bytes whose doublewords are given terms. -/
theorem SRel.load {σ : Sym} {s₀ s : State} (h : SRel σ s₀ s) (d : XReg) (m : MemOp) {f : Nat → T}
    (hin : InRegions (s.rd ++ s.wr) (s.ea m) 64)
    (hv : ∀ p < 16, s.mem.readW (s.ea m + BitVec.ofNat 64 (4 * p)) 32 = (f p).eval s₀) :
    ∃ s', exec (.vmovdqu32Load d m) s = some s' ∧ SRel (σ.setReg (xidx d) f) s₀ s' := by
  refine ⟨s.setZ d ((s.mem.readW (s.ea m) 512).extractLsb' 0 128)
    ((s.mem.readW (s.ea m) 512).extractLsb' 128 128)
    ((s.mem.readW (s.ea m) 512).extractLsb' 256 128)
    ((s.mem.readW (s.ea m) 512).extractLsb' 384 128), by simp only [exec, State.load512, hin, ite_true, Option.map_some],
    h.setReg (fun r p hp => ?_) (by simp) (by simp) (by simp) (by simp)⟩
  rw [zw_split, State.zlane_setZ _ _ _ _ _ _ _ (div4_lt hp)]
  split
  · rw [pick4_ext _ (div4_lt hp), dword_read512 _ _ hp]
    exact hv p hp
  · rfl

theorem signExtend_ofNat {c : Nat} (hc : c < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 c) = BitVec.ofNat 64 c := by
  have hm : (BitVec.ofNat 32 c).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hc])]; simp; omega_using [hc]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega_using [hc]), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega_using [hc])]

set_option simprocs false in
/-- `cmp r10, c`. -/
theorem cmpR10_ok (s : State) {c : Nat} (hc : c < 2 ^ 31) :
    WP isa (.block [.alu .cmp .r10 (.imm (BitVec.ofNat 32 c))]) s fun s' =>
      s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ (∀ r p, zw s' r p = zw s r p) ∧
      s'.cf = some (decide ((s.gpr .r10).toNat < c)) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, arithFlags,
    State.setFlags, Option.bind_some, Option.some.injEq, exists_eq_left', signExtend_ofNat hc]
  refine ⟨trivial, trivial, trivial, trivial, fun _ _ => rfl, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hc])]

theorem inp_block {off p : Nat} (hoff : off % 64 = 0) (hp : p < 16) : (off / 4 + p) / 16 = off / 64 := by
  omega_using [hoff, hp]

theorem sel_ok {s₀ : State} (hc : Ctx s₀) (hs : SelOk s₀) {σ σ' : Sym} {s : State} (h : SRel σ s₀ s)
    {x t : XReg} {off : Nat} (e : σ.sel x t off = some σ') :
    WP isa (selXor x t off) s (SRel σ' s₀) := by
  unfold Sym.sel at e
  split at e
  case isFalse => cases e
  rename_i hcond
  obtain ⟨hoff, hlim, hcl⟩ := hcond
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hcl
  refine WP.seq (WP.mono (cmpR10_ok s (c := off + 64) (by omega_using [hlim])) fun s₁ ⟨g₁, m₁, rd₁, wr₁, z₁, c₁⟩ => ?_)
  have h₁ : SRel σ s₀ s₁ := h.congr z₁ m₁ g₁ rd₁ wr₁
  have r10 : s₁.gpr .r10 = s₀.gpr .r10 := by rw [g₁, h.gpr]
  have ea : ∀ r, s₁.ea (at_ r off) = s₀.gpr r + BitVec.ofNat 64 off := fun r => by
    simp only [State.ea, at_, g₁, h.gpr]
    exact congrArg _ (ofInt_ofNat off)
  -- The rest of the block, from the loaded block on.
  have rest : ∀ s₂ : State, SRel (σ.setReg (xidx t) fun p => .inp (off / 4 + p)) s₀ s₂ →
      WP isa (.block [z .vpxord t t x, .vmovdqu32Store (at_ .rsi off) t]) s₂ (SRel σ' s₀) :=
    fun s₂ h₂ => srun_ok hc _ h₂ e
  refine WP.ite (decide ((s₀.gpr .r10).toNat < off + 64)) (by simp [eval, c₁, h.gpr]) (fun hb => ?_) (fun hb => ?_)
  · -- From the data.
    simp only [decide_eq_true_eq] at hb
    have i2 : InRegions (s₁.rd ++ s₁.wr) ((regn s₀ 2).base + BitVec.ofNat 64 (4 * (off / 4))) (4 * 16) :=
      in_regn' hc (b := 2) (by decide) (wr₁.trans h.wr) (by simp only [bsize]; omega_using [hlim])
    have ea2 : s₁.ea (at_ .rsi off) = (regn s₀ 2).base + BitVec.ofNat 64 (4 * (off / 4)) := by
      rw [ea]; simp only [regn, baseR]; congr 2; omega_using [hoff]
    obtain ⟨s₂, hx, h₂⟩ := h₁.load t (at_ .rsi off) (f := fun p => .inp (off / 4 + p)) (by rw [ea2]; exact i2)
      (fun p hp => by
        rw [ea2, add_ofNat', ← Nat.mul_add, h₁.mem 2 _ (by decide) (by simp only [bsize]; omega_using [hlim, hp]), hcl p hp]
        simp only [T.eval, inpW, inp_block hoff hp, memBase_2]
        rw [ite_eq_right (by omega_using [hoff, hb])])
    exact WP.block_cons_iff.2 ⟨s₂, hx, rest s₂ h₂⟩
  · -- From `src`.
    simp only [decide_eq_false_iff_not, Nat.not_lt] at hb
    have cs : (srcR s₀).Contains (s₀.gpr .r8 + BitVec.ofNat 64 off) 64 := by
      simp only [srcR, Region.Contains]
      rw [show s₀.gpr .r8 + BitVec.ofNat 64 off - s₀.gpr .r8 = BitVec.ofNat 64 off by bv_omega_arith,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hlim])]
      omega_using [hlim, hb]
    obtain ⟨s₂, hx, h₂⟩ := h₁.load t (at_ .r8 off) (f := fun p => .inp (off / 4 + p))
      (by rw [ea, rd₁, wr₁, h.rd, h.wr]; exact hs.r _ _ (by decide) cs)
      (fun p hp => by
        have cp : (srcR s₀).Contains (s₀.gpr .r8 + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * p)) (32 / 8) := by
          simp only [srcR, Region.Contains] at cs ⊢
          rw [show s₀.gpr .r8 + BitVec.ofNat 64 off + BitVec.ofNat 64 (4 * p) - s₀.gpr .r8 =
            BitVec.ofNat 64 (off + 4 * p) by rw [add_ofNat']; bv_omega_arith,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hlim, hp])]
          rw [show s₀.gpr .r8 + BitVec.ofNat 64 off - s₀.gpr .r8 = BitVec.ofNat 64 off by bv_omega_arith,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hlim])] at cs
          omega_using [hlim, hb, hp]
        rw [ea, m₁, h.frame.readW cp hs.d (by decide)]
        simp only [T.eval, inpW, inp_block hoff hp]
        rw [ite_eq_left (by omega_using [hb]), add_ofNat', show off + 4 * p = 4 * (off / 4 + p) by omega_using [hoff]])
    exact WP.block_cons_iff.2 ⟨s₂, hx, rest s₂ h₂⟩

/-- `pieces`. -/
theorem runPieces_ok {s₀ : State} (hc : Ctx s₀) (hs : SelOk s₀) :
    ∀ (ps : List Piece) {σ σ' : Sym} {s : State}, SRel σ s₀ s → σ.runPieces ps = some σ' →
      WP isa (pieces ps) s (SRel σ' s₀)
  | [], _, _, _, h, e => by cases e; exact WP.block_nil h
  | .ins is :: ps, _, _, _, h, e => by
    simp only [Sym.runPieces, Option.bind_eq_some_iff] at e
    obtain ⟨σ₁, e₁, e₂⟩ := e
    show WP isa (.seq (.block is) (pieces ps)) _ _
    exact WP.seq (WP.mono (srun_ok hc is h e₁) fun s₁ h₁ => runPieces_ok hc hs ps h₁ e₂)
  | .sel x t off :: ps, _, _, _, h, e => by
    simp only [Sym.runPieces, Option.bind_eq_some_iff] at e
    obtain ⟨σ₁, e₁, e₂⟩ := e
    show WP isa (.seq (selXor x t off) (pieces ps)) _ _
    exact WP.seq (WP.mono (sel_ok hc hs h e₁) fun s₁ h₁ => runPieces_ok hc hs ps h₁ e₂)

end VG.Proof.ChaCha20.X86_64.Avx512

end

end

/-!
# ChaCha20 on x86-64 with AVX-512: the sixteen blocks, from either buffer

`finishSel` is `finish` with each block of the input loaded by `selXor`:
each doubleword of the output is the input's (`T.inp`) XORed with the
keystream's (`finishSel_ok`).
-/

@[expose] public section

namespace VG.Proof.ChaCha20.X86_64.Avx512

open VG VG.X86_64 VG.Impl.ChaCha20.X86_64.Avx512
open VG.Spec.ChaCha20 (Word stateAt serialize)
open VG.Proof.ChaCha20
open VG.Proof.ChaCha20.X86_64.Avx2 (plus)

def finishSelCheck : Bool :=
  match Sym.init.runPieces finishSel with
  | some σ => (List.range 256).all fun i => σ.mem 2 i == .xor (.inp i) (outT (i % 16) (i / 16))
  | none => false

theorem finishSelCheck_eq : finishSelCheck = true := by decide +kernel

theorem finishSel_run : ∃ σ, Sym.init.runPieces finishSel = some σ ∧
    ∀ i < 256, σ.mem 2 i = .xor (.inp i) (outT (i % 16) (i / 16)) := by
  have e := finishSelCheck_eq
  unfold finishSelCheck at e
  split at e
  · rename_i σ h
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at e
    exact ⟨σ, h, e⟩
  · cases e

/-- Byte `k` of the pass's input. -/
theorem inpW_byte (s : State) (k : Nat) :
    (inpW s (k / 4)).extractLsb' (8 * (k % 4)) 8 =
      if 64 * (k / 64) + 64 ≤ (s.gpr .r10).toNat then s.mem (s.gpr .r8 + BitVec.ofNat 64 k)
      else s.mem (s.gpr .rsi + BitVec.ofNat 64 k) := by
  simp only [inpW, show k / 4 / 16 = k / 64 by omega_using []]
  split
  · rw [byte_dword s.mem (s.gpr .r8)]
  · rw [byte_dword s.mem (s.gpr .rsi)]

theorem finishSel_ok {s : State} (hc : Ctx s) (hs : SelOk s) (hi : Incs s.mem (s.gpr .rcx))
    {vs : Nat → CState} (hz : ZH vs s) :
    WP isa (pieces finishSel) s fun s' =>
      (∀ k < 1024, s'.mem (s.gpr .rsi + BitVec.ofNat 64 k) =
        (if 64 * (k / 64) + 64 ≤ (s.gpr .r10).toNat then s.mem (s.gpr .r8 + BitVec.ofNat 64 k)
          else s.mem (s.gpr .rsi + BitVec.ofNat 64 k)) ^^^
        (serialize (plus vs (stateAt s.mem (s.gpr .rdi)) (k / 64))).getD (k % 64) 0) ∧
      Frame (wregs s) s.mem s'.mem ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  obtain ⟨σ, hr, hm⟩ := finishSel_run
  refine WP.mono (runPieces_ok hc hs finishSel (SRel.init s) hr) fun s' h => ⟨fun k hk => ?_, h.frame, h.gpr,
    h.rd, h.wr⟩
  have d := h.mem 2 (k / 4) (by decide) (by simp only [bsize]; omega_using [hk])
  rw [hm _ (by omega_using [hk])] at d
  simp only [T.eval, regn, baseR] at d
  rw [show k / 4 % 16 = k % 64 / 4 by omega_using [], show k / 4 / 16 = k / 64 by omega_using []] at d
  rw [byte_dword s'.mem, d, BitVec.extractLsb'_xor, inpW_byte,
    serialize_getD _ (Nat.mod_lt _ (by decide)), outT_eval hz hi (by omega_using []) (by omega_using [hk]),
    show k % 64 % 4 = k % 4 by omega_using []]

end VG.Proof.ChaCha20.X86_64.Avx512

end

end

/-!
# ChaCha20 keystream XOR with the data's first bytes from another buffer on x86-64 with AVX-512: the loop

The contract the proof of `vg_chacha20_xor_split_avx512` is written against
(`xorSplitX86_64`), and its loop over 1024-byte chunks (`bodySel_ok`).

The proof runs against the state `V s₀`, in which `vg_chacha20_xor_avx512`
would XOR in place what this function XORs: its source and its destination
are `dst`, holding the input `I s₀` (the `src_len` bytes at `src`, then the
bytes of `dst` after them), and the rest is as on entry. The proofs about it
(`Avx2.TPre (V s₀)`, `Avx512.ctx_of`, `Avx512.next_ok`, …) then serve here
too. The loop's invariant (`SInv`) holds the output for the chunks done,
and for the rest the bytes of `dst` from `C` on, which are the input's;
before `C`, the input is in `src`, which is never written.
-/

@[expose] public section

namespace VG.Proof.ChaCha20

open Spec.ChaCha20 VG.X86_64

/-- X86-64 contract for `vg_chacha20_xor_split(state: *mut [u32; 16],
src: *const u8, src_len: usize, dst: *mut u8, len: usize,
buf: *mut [u32; 80])` (`state = rdi, src = rsi, src_len = rdx, dst = rcx,
len = r8, buf = r9`): if `src_len ≤ len`, writes to the `len` bytes at
`dst` the `src_len` bytes at `src` and then the bytes at `dst` after them,
XORed with the first `len` bytes of the keystream of the state at `state`.

The code may read `src` and read and write `state` (64 bytes; its contents
on exit are unspecified), `dst` and `buf` (320 bytes of working space). The
writable ones may not overlap each other, `src`, the return address on the
stack, or the 24 bytes below it, which its call uses; `src` and `dst` do not
wrap around the end of the address space. The pointers and the lengths are
public; the state and the data are secret. -/
def xorSplitX86_64 : Contract X86_64.isa where
  pre s :=
    let state : Region := ⟨s.gpr .rdi, 64⟩
    let src : Region := ⟨s.gpr .rsi, (s.gpr .rdx).toNat⟩
    let dst : Region := ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩
    let buf : Region := ⟨s.gpr .r9, 320⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    let stack : Region := ⟨s.gpr .rsp - 24, 24⟩
    s.rd = [src] ∧ s.wr = [state, dst, buf] ∧ (s.gpr .rdx).toNat ≤ (s.gpr .r8).toNat ∧
    state.Disjoint dst ∧ state.Disjoint buf ∧ dst.Disjoint buf ∧
    src.Disjoint state ∧ src.Disjoint dst ∧ src.Disjoint buf ∧
    ret.Disjoint state ∧ ret.Disjoint dst ∧ ret.Disjoint buf ∧
    stack.Disjoint state ∧ stack.Disjoint dst ∧ stack.Disjoint buf ∧ src.Disjoint stack ∧
    (s.gpr .rsi).toNat + (s.gpr .rdx).toNat ≤ 2 ^ 64 ∧ (s.gpr .rcx).toNat + (s.gpr .r8).toNat ≤ 2 ^ 64
  post s s' :=
    bytesAt s'.mem (s.gpr .rcx) (s.gpr .r8).toNat =
      List.zipWith (· ^^^ ·)
        (bytesAt s.mem (s.gpr .rsi) (s.gpr .rdx).toNat ++
          (bytesAt s.mem (s.gpr .rcx) (s.gpr .r8).toNat).drop (s.gpr .rdx).toNat)
        (keystream (stateAt s.mem (s.gpr .rdi)) (s.gpr .r8).toNat)
  pub s₁ s₂ :=
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧
    s₁.gpr .rsp = s₂.gpr .rsp

end VG.Proof.ChaCha20

namespace VG.Proof.ChaCha20.X86_64.Avx512Split

open VG VG.X86_64 VG.Impl.ChaCha20.X86_64.Avx512
open VG.Impl.ChaCha20.X86_64 (at_ tenTimes)
open VG.Spec.ChaCha20 (Word stateAt keystream serialize bytesAt)
open VG.Proof.ChaCha20
open VG.Proof.ChaCha20.X86_64.Avx512 (Ctx SelOk srcR Incs ZH setup_ok rounds_ok finishSel_ok regn baseR bsize
  wregs incs_mem consts_eq cmp_ok saveR incR save_sub inc_sub inc_save win_sub out_win ks_shift)
open VG.Proof.ChaCha20.X86_64.Avx2 (add_ofNat)

/-! ## The entry state -/

section
variable (s₀ : State)
abbrev sst : Addr := s₀.gpr .rdi
abbrev ssp : Addr := s₀.gpr .rsi
abbrev sS : Nat := (s₀.gpr .rdx).toNat
abbrev sdp : Addr := s₀.gpr .rcx
abbrev sL : Nat := (s₀.gpr .r8).toNat
abbrev sbp : Addr := s₀.gpr .r9
abbrev stR : Region := ⟨sst s₀, 64⟩
abbrev srR : Region := ⟨ssp s₀, sS s₀⟩
abbrev sdR : Region := ⟨sdp s₀, sL s₀⟩
abbrev bufR : Region := ⟨sbp s₀, 320⟩
abbrev sret : Region := ⟨s₀.gpr .rsp, 8⟩
abbrev sstk : Region := below (s₀.gpr .rsp) 24
/-- Byte `k` of the input: of `src`, then of `dst`. -/
def I (k : Nat) : Byte := if k < sS s₀ then s₀.mem (ssp s₀ + BitVec.ofNat 64 k) else s₀.mem (sdp s₀ + BitVec.ofNat 64 k)
end

theorem sL_lt (s₀ : State) : sL s₀ < 2 ^ 64 := (s₀.gpr .r8).isLt
theorem sS_lt (s₀ : State) : sS s₀ < 2 ^ 64 := (s₀.gpr .rdx).isLt

/-- What the proof uses of the precondition. -/
structure APre (s₀ : State) : Prop where
  rd : s₀.rd = [srR s₀]
  wr : s₀.wr = [stR s₀, sdR s₀, bufR s₀]
  le : sS s₀ ≤ sL s₀
  st_d : (stR s₀).Disjoint (sdR s₀)
  st_b : (stR s₀).Disjoint (bufR s₀)
  d_b : (sdR s₀).Disjoint (bufR s₀)
  s_st : (srR s₀).Disjoint (stR s₀)
  s_d : (srR s₀).Disjoint (sdR s₀)
  s_b : (srR s₀).Disjoint (bufR s₀)
  ret_st : (sret s₀).Disjoint (stR s₀)
  ret_d : (sret s₀).Disjoint (sdR s₀)
  ret_b : (sret s₀).Disjoint (bufR s₀)
  stk_st : (sstk s₀).Disjoint (stR s₀)
  stk_d : (sstk s₀).Disjoint (sdR s₀)
  stk_b : (sstk s₀).Disjoint (bufR s₀)
  wrap_s : (ssp s₀).toNat + sS s₀ ≤ 2 ^ 64
  wrap_d : (sdp s₀).toNat + sL s₀ ≤ 2 ^ 64

theorem APre.of (s₀ : State) (h : xorSplitX86_64.pre s₀) : APre s₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -, h16, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

/-! ## The state in which the data is XORed in place -/

/-- `dst` holding the input. -/
def vmem (s₀ : State) : Mem := fun a =>
  if (a - sdp s₀).toNat < sL s₀ then I s₀ (a - sdp s₀).toNat else s₀.mem a

/-- The arguments of `vg_chacha20_xor_avx512` for `dst`, in place. -/
def vgpr (s₀ : State) : Reg → BitVec 64
  | .rsi => sdp s₀
  | .rdx => s₀.gpr .r8
  | .rcx => sbp s₀
  | .r8 => sdp s₀
  | r => s₀.gpr r

/-- `vg_chacha20_xor_avx512`'s entry state, XORing the input into `dst`. -/
def V (s₀ : State) : State := { s₀ with gpr := vgpr s₀, mem := vmem s₀ }

@[simp] theorem V_rdi (s₀ : State) : (V s₀).gpr .rdi = sst s₀ := rfl
@[simp] theorem V_rsi (s₀ : State) : (V s₀).gpr .rsi = sdp s₀ := rfl
@[simp] theorem V_rdx (s₀ : State) : (V s₀).gpr .rdx = s₀.gpr .r8 := rfl
@[simp] theorem V_rcx (s₀ : State) : (V s₀).gpr .rcx = sbp s₀ := rfl
@[simp] theorem V_r8 (s₀ : State) : (V s₀).gpr .r8 = sdp s₀ := rfl
@[simp] theorem V_rsp (s₀ : State) : (V s₀).gpr .rsp = s₀.gpr .rsp := rfl
@[simp] theorem V_rd (s₀ : State) : (V s₀).rd = s₀.rd := rfl
@[simp] theorem V_wr (s₀ : State) : (V s₀).wr = s₀.wr := rfl
@[simp] theorem V_mem (s₀ : State) : (V s₀).mem = vmem s₀ := rfl

theorem V_keep (s₀ : State) {r : Reg} (hr : r ∈ calleeSaved) : (V s₀).gpr r = s₀.gpr r := by
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem vmem_dst (s₀ : State) {k : Nat} (hk : k < sL s₀) :
    vmem s₀ (sdp s₀ + BitVec.ofNat 64 k) = I s₀ k := by
  obtain h := sL_lt s₀
  obtain e : (sdp s₀ + BitVec.ofNat 64 k - sdp s₀).toNat = k := by
    rw [show sdp s₀ + BitVec.ofNat 64 k - sdp s₀ = BitVec.ofNat 64 k by bv_omega, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega_arith)]
  simp only [vmem, e, hk, ite_true]

theorem vmem_out (s₀ : State) {a : Addr} (ha : ¬ (sdR s₀).Contains a 1) : vmem s₀ a = s₀.mem a := by
  simp only [Region.Contains] at ha
  simp only [vmem, ite_eq_right_iff]
  intro h; exact absurd (by omega_arith) ha

/-- `vmem` is the memory on entry outside `dst`. -/
theorem vmem_frame (s₀ : State) : Frame [sdR s₀] (vmem s₀) s₀.mem := fun _ hx =>
  (vmem_out s₀ (hx _ (List.mem_singleton_self _))).symm

theorem V_TPre {s₀ : State} (hp : APre s₀) : Avx2.TPre (V s₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, .inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Avx2.frT, Avx2.stR, Avx2.est, Avx2.edR, Avx2.eqR, Avx2.edp, Avx2.edq, Avx2.eL, Avx2.bufR,
      Avx2.ebp, Avx2.eret, Avx2.estk, V_rdi, V_rsi, V_rdx, V_rcx, V_r8, V_rsp, V_wr, V_rd]
  · rw [hp.wr]; exact List.mem_append_right _ (by simp)
  · exact hp.wr
  · exact hp.st_d
  · exact hp.st_d
  · exact hp.st_b
  · exact hp.d_b
  · exact hp.d_b
  · exact hp.ret_st
  · exact hp.ret_d
  · exact hp.ret_b
  · exact hp.stk_st.sub_left (below_sub (by decide) (by decide))
  · exact hp.stk_d.sub_left (below_sub (by decide) (by decide))
  · exact hp.stk_d.sub_left (below_sub (by decide) (by decide))
  · exact hp.stk_b.sub_left (below_sub (by decide) (by decide))
  · exact hp.wrap_d
  · exact hp.wrap_d

theorem V_S0 {s₀ : State} (hp : APre s₀) : Avx2.S0 (V s₀) = stateAt s₀.mem (sst s₀) := by
  show stateAt (vmem s₀) (sst s₀) = _
  exact (Xor.stateAt_frame (vmem_frame s₀) (p := sst s₀) (by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hp.st_d)).symm

theorem V_D0 (s₀ : State) {k : Nat} (hk : k < sL s₀) : Avx2.D0 (V s₀) k = I s₀ k := vmem_dst s₀ hk

/-- The frame of the proofs about `V s₀`, from that of this function. -/
theorem V_frame {s₀ : State} {m : Mem} (hf : Frame [stR s₀, sdR s₀, bufR s₀] s₀.mem m) :
    Frame (Avx2.frT (V s₀)) (V s₀).mem m := fun x hx => by
  obtain h₂ : ¬ (sdR s₀).Contains x 1 := hx _ (by simp [Avx2.frT, Avx2.eqR, Avx2.edq, Avx2.eL])
  rw [hf x (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hx _ (by simp [Avx2.frT, Avx2.stR, Avx2.est])
    · exact h₂
    · exact hx _ (by simp [Avx2.frT, Avx2.bufR, Avx2.ebp])), V_mem, vmem_out s₀ h₂]

/-- The input, outside the regions written. -/
theorem src_frame {s₀ : State} (hp : APre s₀) {m : Mem} (hf : Frame [stR s₀, sdR s₀, bufR s₀] s₀.mem m) {k : Nat}
    (hk : k < sS s₀) : m (ssp s₀ + BitVec.ofNat 64 k) = s₀.mem (ssp s₀ + BitVec.ofNat 64 k) := by
  obtain c : (srR s₀).Contains (ssp s₀ + BitVec.ofNat 64 k) 1 :=
    Offset.contains_base _ (by omega_arith) (by have := hp.wrap_s; omega_arith)
  refine hf _ fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact fun hc => hp.s_st _ c hc
  · exact fun hc => hp.s_d _ c hc
  · exact fun hc => hp.s_b _ c hc

/-! ## The loop invariant -/

/-- Before chunk `t`: the first `1024 t` bytes of the output written; from
`C` on, `dst` holds the input. -/
structure SInv (s₀ : State) (C t : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = sst s₀
  rcx : s.gpr .rcx = sbp s₀
  rsi : s.gpr .rsi = sdp s₀ + BitVec.ofNat 64 (1024 * t)
  rdx : s.gpr .rdx = BitVec.ofNat 64 (sL s₀ - 1024 * t)
  r8 : s.gpr .r8 = ssp s₀ + BitVec.ofNat 64 (1024 * t)
  r10 : s.gpr .r10 = BitVec.ofNat 64 (C - 1024 * t)
  le : 1024 * t ≤ sL s₀
  keep : ∀ r ∈ calleeSaved, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  cnt : stateAt s.mem (sst s₀) = ctr (stateAt s₀.mem (sst s₀)) (16 * t)
  done : ∀ k < 1024 * t, s.mem (sdp s₀ + BitVec.ofNat 64 k) =
    I s₀ k ^^^ (keystream (stateAt s₀.mem (sst s₀)) (sL s₀)).getD k 0
  todo : ∀ k < sL s₀, 1024 * t ≤ k → C ≤ k → s.mem (sdp s₀ + BitVec.ofNat 64 k) = I s₀ k
  incs : Incs s.mem (sbp s₀)
  tincs : Avx512Tail.Incs s.mem (sbp s₀)
  frame : Frame [stR s₀, sdR s₀, bufR s₀] s₀.mem s.mem

/-- The invariant does not say what is in `rax`. -/
theorem SInv.rax {s₀ : State} {C t : Nat} {s : State} (h : SInv s₀ C t s) (x : BitVec 64) :
    SInv s₀ C t (s.setReg .rax x) :=
  have g : ∀ r, r ≠ .rax → (s.setReg .rax x).gpr r = s.gpr r := fun _ hr => RegUpd.gpr_setReg_of_ne _ _ hr
  ⟨by rw [g _ (by decide), h.rdi], by rw [g _ (by decide), h.rcx], by rw [g _ (by decide), h.rsi],
    by rw [g _ (by decide), h.rdx], by rw [g _ (by decide), h.r8], by rw [g _ (by decide), h.r10], h.le,
    fun r hr => by rw [g r (by rintro rfl; revert hr; decide), h.keep r hr],
    h.rd, h.wr, h.cnt, h.done, h.todo, h.incs, h.tincs, h.frame⟩

/-- What `C` is: a multiple of 64 within `src`. -/
structure COk (s₀ : State) (C : Nat) : Prop where
  dvd : C % 64 = 0
  le : C ≤ sS s₀

/-! ## The end of a chunk -/

theorem subSat_ok (s : State) {n c : Nat} (hn : n < 2 ^ 31) (hc : c < 2 ^ 64)
    (hr : s.gpr .r10 = BitVec.ofNat 64 c) :
    WP isa (.block (subSat n)) s fun s' =>
      s'.gpr .r10 = BitVec.ofNat 64 (c - n) ∧ (∀ r, r ≠ .rax → r ≠ .r10 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ (∀ r p, Avx512.zw s' r p = Avx512.zw s r p) := by
  apply WP.of_runBlock
  simp only [subSat, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, readSrc32, execAlu,
    execCmov, eval, arithFlags, State.setReg, State.setReg32, State.setFlags, Option.bind_some,
    Option.map_some, Option.some.injEq, exists_eq_left', Avx512.signExtend_ofNat hn, reduceCtorEq,
    ↓reduceIte, hr]
  obtain ec : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  obtain en : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]
  simp only [ec, en]
  by_cases hcn : c < n
  · simp only [hcn, decide_true, ↓reduceIte]
    refine ⟨?_, fun r h₁ h₂ => by simp [h₁, h₂], trivial, trivial, trivial, fun _ _ => rfl⟩
    rw [Nat.sub_eq_zero_of_le (by omega_arith)]; rfl
  · simp only [hcn, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by bv_omega, fun r h₁ h₂ => by simp [h₁, h₂], trivial, trivial, trivial, fun _ _ => rfl⟩

set_option simprocs false in
theorem addR8_ok (s : State) {n : Nat} (hn : n < 2 ^ 31) :
    WP isa (.block [.alu .add .r8 (.imm (BitVec.ofNat 32 n))]) s fun s' =>
      s'.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 n ∧ (∀ r, r ≠ .r8 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ (∀ r p, Avx512.zw s' r p = Avx512.zw s r p) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, arithFlags,
    State.setReg, State.setFlags, Option.bind_some, Option.some.injEq, exists_eq_left',
    Avx512.signExtend_ofNat hn]
  exact ⟨by simp, fun r h => by simp [h], trivial, trivial, trivial, fun _ _ => rfl⟩

/-- `src` and `r10` on, before `next`. -/
theorem advSel_ok (s : State) {n c : Nat} (hn : n < 2 ^ 31) (hc : c < 2 ^ 64) (hr : s.gpr .r10 = BitVec.ofNat 64 c) :
    WP isa (.block (([.alu .add .r8 (.imm (BitVec.ofNat 32 n))] : List Instr) ++ subSat n)) s fun s' =>
      s'.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 n ∧ s'.gpr .r10 = BitVec.ofNat 64 (c - n) ∧
      (∀ r, r ≠ .rax → r ≠ .r8 → r ≠ .r10 → s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ (∀ r p, Avx512.zw s' r p = Avx512.zw s r p) :=
  WP.block_append (WP.mono (addR8_ok s hn) fun s₁ ⟨r8₁, g₁, m₁, rd₁, wr₁, z₁⟩ =>
    WP.mono (subSat_ok s₁ hn hc (by rw [g₁ _ (by decide)]; exact hr)) fun s₂ ⟨r10₂, g₂, m₂, rd₂, wr₂, z₂⟩ =>
      ⟨by rw [g₂ _ (by decide) (by decide), r8₁], r10₂, fun r a b c => by rw [g₂ r a c, g₁ r b],
        m₂.trans m₁, rd₂.trans rd₁, wr₂.trans wr₁, fun r p => (z₂ r p).trans (z₁ r p)⟩)

/-! ## The chunk -/

/-- The bytes of `src` a chunk may load are in `src`. -/
theorem src_contains {s₀ : State} (hp : APre s₀) {C : Nat} (hC : COk s₀ C) {t : Nat} {a : Addr} {n : Nat}
    (hn : 0 < n)
    (h : (⟨ssp s₀ + BitVec.ofNat 64 (1024 * t), min (C - 1024 * t) 1024⟩ : Region).Contains a n) :
    (srR s₀).Contains a n := by
  have hw := hp.wrap_s
  have hc := hC.le
  obtain hS := sS_lt s₀
  simp only [Region.Contains] at h ⊢
  obtain e : (a - ssp s₀).toNat = (a - (ssp s₀ + BitVec.ofNat 64 (1024 * t))).toNat + 1024 * t := by
    have : 1024 * t < 2 ^ 64 := by omega_arith
    bv_omega
  omega_arith

theorem selOk_of {s₀ : State} (hp : APre s₀) {C : Nat} (hC : COk s₀ C) {t : Nat} (hw : 1024 * t + 1024 ≤ sL s₀)
    {s : State} (hrcx : s.gpr .rcx = sbp s₀) (hrsi : s.gpr .rsi = sdp s₀ + BitVec.ofNat 64 (1024 * t))
    (hr8 : s.gpr .r8 = ssp s₀ + BitVec.ofNat 64 (1024 * t)) (hr10 : s.gpr .r10 = BitVec.ofNat 64 (C - 1024 * t))
    (hrd : s.rd = s₀.rd) : SelOk s := by
  obtain hS := sS_lt s₀
  obtain e10 : (s.gpr .r10).toNat = C - 1024 * t := by
    rw [hr10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hC.le; omega_arith)]
  obtain sr : srcR s = ⟨ssp s₀ + BitVec.ofNat 64 (1024 * t), min (C - 1024 * t) 1024⟩ := by
    simp only [srcR, hr8, e10]
  obtain sub : Region.Sub (srcR s) (srR s₀) := fun a ha => by
    rw [sr] at ha; exact src_contains hp hC (by decide) ha
  refine ⟨fun a n hn ha => ?_, fun r hr => ?_⟩
  · rw [hrd, hp.rd]; rw [sr] at ha
    exact ⟨srR s₀, by simp, src_contains hp hC hn ha⟩
  · simp only [wregs, hrcx, hrsi, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hp.s_b.sub_left sub).sub_right (Region.sub_prefix (by omega_arith))
    · exact (hp.s_d.sub_left sub).sub_right (win_sub (s₀ := V s₀) hw)

theorem bodySel_eq : bodySel = .seq (.block setup) (.seq (tenTimes (.block doubleRound)) (.seq (pieces finishSel)
    (.block (([.alu .add .r8 (.imm (BitVec.ofNat 32 1024))] : List Instr) ++ subSat 1024 ++ next)))) := rfl

theorem calleeSaved_ne {r : Reg} (hr : r ∈ calleeSaved) :
    r ≠ .rax ∧ r ≠ .rsi ∧ r ≠ .rdx ∧ r ≠ .r8 ∧ r ≠ .r10 := by
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Byte `k` of a chunk's input, as the chunk loads it. -/
theorem sel_byte {s₀ : State} (hp : APre s₀) {C : Nat} (hC : COk s₀ C) {t : Nat} {s : State} (h : SInv s₀ C t s)
    {k : Nat} (hk : k < 1024) (hkL : 1024 * t + k < sL s₀) :
    (if 64 * (k / 64) + 64 ≤ (BitVec.ofNat 64 (C - 1024 * t)).toNat then
        s.mem (ssp s₀ + BitVec.ofNat 64 (1024 * t) + BitVec.ofNat 64 k)
      else s.mem (sdp s₀ + BitVec.ofNat 64 (1024 * t) + BitVec.ofNat 64 k)) = I s₀ (1024 * t + k) := by
  obtain hS := sS_lt s₀
  have hCS := hC.le
  have hC64 := hC.dvd
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith), add_ofNat, add_ofNat]
  split
  · rename_i hb
    rw [src_frame hp h.frame (by omega_arith)]
    simp only [I, show 1024 * t + k < sS s₀ by omega_arith, ite_true]
  · rename_i hb
    exact h.todo _ hkL (by omega_arith) (by omega_arith)

theorem bodySel_ok {s₀ : State} (hp : APre s₀) {C : Nat} (hC : COk s₀ C) {t : Nat}
    (hge : 1024 ≤ sL s₀ - 1024 * t) {s : State} (h : SInv s₀ C t s) :
    WP isa bodySel s fun s' =>
      SInv s₀ C (t + 1) s' ∧ s'.cf = some (decide (sL s₀ - 1024 * (t + 1) < 1024)) := by
  obtain hV := V_TPre hp
  obtain hL := sL_lt s₀
  obtain hS := sS_lt s₀
  have hCS := hC.le
  obtain hw : 1024 * t + 1024 ≤ sL s₀ := by omega_arith
  obtain sw := win_sub (s₀ := V s₀) hw
  obtain dsd := hV.st_d.sub_right sw
  obtain dbd := hV.d_b.symm.sub_right sw
  obtain hc : Ctx s := Avx512.ctx_of hV rfl hw h.rdi h.rcx h.rsi h.wr
  obtain hi : Incs s.mem (s.gpr .rcx) := by rw [h.rcx]; exact h.incs
  rw [bodySel_eq]
  refine WP.seq (WP.mono (setup_ok (to := false) hc hi) fun s₁ ⟨hz₁, m₁, g₁, rd₁, wr₁⟩ => ?_)
  refine WP.seq (WP.mono (VG.Proof.ChaCha20.X86_64.Avx512.rounds_ok hz₁) fun s₂ ⟨hz₂, x, sm₂⟩ => ?_)
  have h' := h.rax x
  obtain g₂ : s₂.gpr = (s.setReg .rax x).gpr := sm₂.gpr.trans (gprRax' g₁ x)
  obtain m₂ : s₂.mem = s.mem := sm₂.mem.trans m₁
  obtain rd₂ : s₂.rd = s.rd := sm₂.rd.trans rd₁
  obtain wr₂ : s₂.wr = s.wr := sm₂.wr.trans wr₁
  obtain hc₂ : Ctx s₂ := Avx512.ctx_of hV rfl hw (by rw [g₂]; exact h'.rdi) (by rw [g₂]; exact h'.rcx)
    (by rw [g₂]; exact h'.rsi) (by rw [wr₂]; exact h.wr)
  obtain hs₂ : SelOk s₂ := selOk_of hp hC hw (by rw [g₂]; exact h'.rcx) (by rw [g₂]; exact h'.rsi)
    (by rw [g₂]; exact h'.r8) (by rw [g₂]; exact h'.r10) (by rw [rd₂]; exact h.rd)
  obtain hi₂ : Incs s₂.mem (s₂.gpr .rcx) := by rw [m₂, g₂]; exact hi
  refine WP.seq (WP.mono (finishSel_ok hc₂ hs₂ hi₂ hz₂) fun s₃ ⟨d₃, f₃, g₃, rd₃, wr₃⟩ => ?_)
  obtain ws : wregs s₂ = [saveR (V s₀), Avx512.wR (V s₀) t] := by simp only [wregs, g₂, h'.rcx, h'.rsi]; rfl
  rw [ws, m₂] at f₃
  simp only [g₂, m₂, h'.rsi, h'.rdi, h.rdi, h'.r8, h'.r10] at d₃
  obtain g₃' : s₃.gpr = (s.setReg .rax x).gpr := g₃.trans g₂
  refine WP.block_append (WP.mono (advSel_ok s₃ (n := 1024) (c := C - 1024 * t) (by decide) (by omega_arith)
    (by rw [g₃']; exact h'.r10)) fun s₄ ⟨r8₄, r10₄, g₄, m₄, rd₄, wr₄, _⟩ => ?_)
  obtain gk₄ : ∀ r, r ≠ .rax → r ≠ .r8 → r ≠ .r10 → s₄.gpr r = (s.setReg .rax x).gpr r := fun r a b c => by
    rw [g₄ r a b c, g₃']
  refine WP.mono (Avx512.next_ok hV.w_st hge (by rw [gk₄ _ (by decide) (by decide) (by decide)]; exact h'.rdi)
    (by rw [gk₄ _ (by decide) (by decide) (by decide)]; exact h'.rsi)
    (by rw [gk₄ _ (by decide) (by decide) (by decide)]; exact h'.rdx) (by rw [rd₄, rd₃, rd₂, h.rd]; rfl)
    (by rw [wr₄, wr₃, wr₂, h.wr]; rfl))
    fun s₅ ⟨e₁, e₂, e₃, e₄, f₅, rd₅, wr₅, cf₅⟩ => ⟨?_, cf₅⟩
  obtain dss : (Avx2.stR (sst s₀)).Disjoint (saveR (V s₀)) := hV.st_b.sub_right (save_sub _)
  rw [m₄] at f₅ e₄
  obtain FA : Frame [saveR (V s₀), Avx512.wR (V s₀) t, Avx2.stR (sst s₀)] s.mem s₅.mem :=
    (f₃.mono (by simp)).trans (f₅.mono (by simp))
  obtain hS₃ : stateAt s₃.mem (sst s₀) = stateAt s.mem (sst s₀) :=
    Xor.stateAt_frame f₃ (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact dss
      · exact dsd)
  obtain gk : ∀ r, r ≠ .rax → r ≠ .rsi → r ≠ .rdx → r ≠ .r8 → r ≠ .r10 → s₅.gpr r = (s.setReg .rax x).gpr r :=
    fun r a b c d e => by rw [e₃ r a b c, gk₄ r a d e]
  obtain n_st : ∀ k < sL s₀, ¬ (Avx2.stR (sst s₀)).Contains (sdp s₀ + BitVec.ofNat 64 k) 1 := fun k hk hc =>
    hp.st_d _ hc (Avx2.in_dR (s₀ := V s₀) hk)
  obtain n_sv : ∀ k < sL s₀, ¬ (saveR (V s₀)).Contains (sdp s₀ + BitVec.ofNat 64 k) 1 := fun k hk hc =>
    hp.d_b _ (Avx2.in_dR (s₀ := V s₀) hk) (save_sub (V s₀) _ hc)
  obtain keep₅ : ∀ k < sL s₀, (k < 1024 * t ∨ 1024 * t + 1024 ≤ k) →
      s₅.mem (sdp s₀ + BitVec.ofNat 64 k) = s.mem (sdp s₀ + BitVec.ofNat 64 k) := fun k hk ho =>
    FA _ (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact n_sv k hk
      · exact out_win (s₀ := V s₀) hw hk ho
      · exact n_st k hk)
  refine ⟨by rw [gk _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h'.rdi,
    by rw [gk _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h'.rcx, e₁, e₂,
    by rw [e₃ _ (by decide) (by decide) (by decide), r8₄, g₃', h'.r8, add_ofNat, Nat.mul_succ],
    by rw [e₃ _ (by decide) (by decide) (by decide), r10₄, Nat.sub_sub, Nat.mul_succ], by omega_arith,
    fun r hr => ?_, by rw [rd₅, rd₄, rd₃, rd₂, h.rd], by rw [wr₅, wr₄, wr₃, wr₂, h.wr], ?_,
    fun k hk => ?_, fun k hk h₁ h₂ => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b, c, d, e⟩ := calleeSaved_ne hr
    rw [gk r a b c d e]; exact h'.keep r hr
  · have e₄' : stateAt s₅.mem (sst s₀) = (stateAt s₃.mem (sst s₀)).set 12 ((stateAt s₃.mem (sst s₀))[12] + 16) := e₄
    rw [e₄', hS₃, h.cnt, show 16 * (t + 1) = 16 * t + 16 by omega_arith]
    exact Avx2.ctr_add _ _ 16
  · by_cases hin : 1024 * t ≤ k
    · have ea : sdp s₀ + BitVec.ofNat 64 k =
          sdp s₀ + BitVec.ofNat 64 (1024 * t) + BitVec.ofNat 64 (k - 1024 * t) := by
        rw [add_ofNat, Nat.add_sub_cancel' hin]
      obtain x₃ := d₃ (k - 1024 * t) (by omega_arith)
      rw [sel_byte hp hC h (k := k - 1024 * t) (by omega_arith) (by omega_arith), ← ea, Nat.add_sub_cancel' hin] at x₃
      rw [f₅ _ (by simpa using n_st k (by omega_arith)), x₃, Avx2.plus_block, h.cnt,
        ks_shift _ (by omega_arith) hin]
    · rw [keep₅ k (by omega_arith) (.inl (by omega_arith)), h.done k (by omega_arith)]
  · rw [keep₅ k hk (.inr (by omega_arith)), h.todo k hk (by omega_arith) h₂]
  · refine Avx512.incs_frame (s₀ := V s₀) h.incs FA ?_
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact inc_save _
    · exact dbd.sub_left (inc_sub _)
    · exact (hV.st_b.sub_right (inc_sub _)).symm
  · refine Avx512Tail.incs_frame (s₀ := V s₀) h.tincs FA ?_
    obtain ti : Region.Sub ⟨sbp s₀ + BitVec.ofNat 64 192, 128⟩ (Avx2.bufR (sbp s₀)) := Offset.sub_base _ (by omega_arith)
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact Offset.base_disjoint _ (by omega_arith) (by omega_arith) |>.symm
    · exact dbd.sub_left ti
    · exact (hV.st_b.sub_right ti).symm
  · refine h.frame.trans (FA.sub fun r hr' => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact ⟨bufR s₀, by simp, save_sub _⟩
    · exact ⟨sdR s₀, by simp, sw⟩
    · exact ⟨stR s₀, by simp, fun _ h => h⟩

/-! ## The loop -/

/-- The chunks, while at least 1024 bytes are left. -/
theorem loop_ok {s₀ : State} (hp : APre s₀) {C : Nat} (hC : COk s₀ C) {s₁ : State} (h₁ : SInv s₀ C 0 s₁)
    (hc : s₁.cf = some (decide (sL s₀ < 1024))) :
    WP isa (.ite .b (.block []) (.loop bodySel .ae)) s₁ fun s =>
      ∃ t, sL s₀ - 1024 * t < 1024 ∧ SInv s₀ C t s := by
  refine WP.ite (decide (sL s₀ < 1024)) (by simp [eval, hc]) (fun h => ?_) (fun h => ?_)
  · simp only [decide_eq_true_eq] at h
    exact WP.block_nil (M := isa) ⟨0, by omega_arith, h₁⟩
  · simp only [decide_eq_false_iff_not] at h
    let Inv : Nat → State → Prop := fun n s =>
      ∃ t, n = sL s₀ - 1024 * t ∧ 1024 ≤ sL s₀ - 1024 * t ∧ SInv s₀ C t s
    obtain hstep : ∀ n s, Inv n s → WP isa bodySel s (fun s' =>
        (eval .ae s' = some false ∧ ∃ t, sL s₀ - 1024 * t < 1024 ∧ SInv s₀ C t s') ∨
        (eval .ae s' = some true ∧ ∃ n' < n, Inv n' s')) := by
      rintro n s ⟨t, rfl, ht, hI⟩
      refine WP.mono (bodySel_ok hp hC ht hI) fun s' ⟨h', hc'⟩ => ?_
      by_cases hl : sL s₀ - 1024 * (t + 1) < 1024
      · exact .inl ⟨by simp [eval, hc', hl], t + 1, hl, h'⟩
      · exact .inr ⟨by simp [eval, hc', hl], sL s₀ - 1024 * (t + 1), by omega_arith, t + 1, rfl, by omega_arith, h'⟩
    exact WP.loop (M := isa) Inv hstep (sL s₀ - 1024 * 0) s₁ ⟨0, rfl, by omega_arith, h₁⟩

end VG.Proof.ChaCha20.X86_64.Avx512Split
