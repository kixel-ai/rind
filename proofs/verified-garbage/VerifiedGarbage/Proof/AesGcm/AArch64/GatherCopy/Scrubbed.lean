module

public import VerifiedGarbage.Proof.AesGcm.AArch64.GatherCopy.Fn
public import VerifiedGarbage.Proof.Framework.AArch64.Unreached
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubAll
import VerifiedGarbage.Proof.Framework.AArch64.ResidueTaint
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.AesGcm.AArch64.GhashImpls
public import VerifiedGarbage.Proof.Framework.AArch64.PtrArg
import VerifiedGarbage.Proof.AesGcm.Rounds
import VerifiedGarbage.Proof.AesGcm.ScratchGather
public import VerifiedGarbage.Proof.AesGcm.AArch64.PreparedPw
import VerifiedGarbage.Proof.Framework.EntryBranch
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract

/-!
# `vg_aes_gcm_seal_gather_prepared` on AArch64, cleanup included

The copy returns without secret residue (`copySeal_noResidue`); records of
1024 bytes or more take `vg_aes_gcm_seal_gather`'s general path on the
prepared context (`long_verified`, `long_noResidue`); and the guard that
chooses between them (`sealGatherPrepared_scrubbed`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.AArch64.GatherCopy

section

open VG VG.AArch64 VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.GatherCopy

/-- A state satisfying the precondition of `vg_aes_gcm_seal_gather_prepared`:
no slices, no nonce, additional data or text; the prepared key context at
`0x1000`, of zeros but its count, 8; the tag at `0x5000`. -/
def copySat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 10 | .x2 => 0x2000 | .x4 => 0x3000 | .x6 => 0x4000 | _ => 0
  sp := 0x9000
  mem a := if a = 0x9011 then 0x50 else if a = 0x1180 then 8 else 0
  rd := [⟨0x1000, 392⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0x9000, 24⟩]
  wr := [⟨0, 0⟩, ⟨0x5000, 16⟩]

theorem copySat_ctx : Spec.Gcm.PreparedRepr copySat.mem 0x1000 .narrow := by
  have e : ∀ i < 392, copySat.mem (0x1000 + BitVec.ofNat 64 i) = PreparedPw.sealPSat.mem (0x1000 + BitVec.ofNat 64 i) := by
    intro i hi
    show (if (0x1000 : Addr) + BitVec.ofNat 64 i = 0x9011 then 0x50
      else if (0x1000 : Addr) + BitVec.ofNat 64 i = 0x1180 then 8 else 0) =
      (if (0x1000 : Addr) + BitVec.ofNat 64 i = 0x9000 then 16 else if (0x1000 : Addr) + BitVec.ofNat 64 i = 0x9009 then 0x60
        else if (0x1000 : Addr) + BitVec.ofNat 64 i = 0x1180 then 8 else 0)
    have ne : ∀ c : Addr, 0x1000 + 392 ≤ c.toNat → ¬ (0x1000 : Addr) + BitVec.ofNat 64 i = c := fun c hc h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega)] at this
      simp at this; omega
    simp only [ne 0x9011 (by decide), ne 0x9000 (by decide), ne 0x9009 (by decide), ↓reduceIte]
  have hc : Spec.Gcm.powerCount copySat.mem 0x1000 .narrow = 8 := by
    rw [PreparedPw.powerCount_congr (m₁ := PreparedPw.sealPSat.mem) (fun a ha => ?_)]
    · exact PreparedPw.sealPSat_ctx.2.2.2 8 rfl
    · obtain ⟨i, hi, rfl⟩ : ∃ i < 392, a = 0x1000 + BitVec.ofNat 64 i :=
        ⟨(a - 0x1000).toNat, ha, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
      exact (e i hi).symm
  exact preparedRepr_local (fun a ha => by
    obtain ⟨i, hi, rfl⟩ : ∃ i < 392, a = 0x1000 + BitVec.ofNat 64 i :=
      ⟨(a - 0x1000).toNat, ha, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
    exact (e i hi).symm) PreparedPw.sealPSat_ctx

theorem copySat_pre : ∃ s, specContract.pre s := by
  refine ⟨copySat, ?_⟩
  sig_pre [specContract, Spec.Gcm.sealGatherPreparedContract, Spec.Gcm.sealGatherPreparedSig,
    Spec.Gcm.sealGatherPreparedPre, Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow,
    AArch64.abi, AArch64.argRegs, stackArgs_three, List.append_eq, stackArg, stackArgAddr, Mem.readW, Mem.read, copySat]
  all_goals
    repeat' apply And.intro
    all_goals first
      | exact copySat_ctx
      | exact copySat_ctx.1
      | exact copySat_ctx.2.1
      | exact copySat_ctx.2.2.1
      | exact copySat_ctx.2.2.2
      | exact Region.disjoint_of_sep (by decide)
      | decide
      | trivial

theorem copy_implies : copyAArch64.Implies specContract :=
  ⟨fun _ h => copyPre_of_spec h, fun _ _ _ h => copyPost_of h, fun _ _ _ _ h => gatherPub_of h, copySat_pre⟩

theorem copySeal_verified (f : Fn) (hv : Verified target f.code calleeContract)
    (hd : 16 * f.code.aarch64Depth ≤ 2672) : Verified target (copySeal f) specContract :=
  Verified.of_correct (k := copyAArch64)
    (fun _ hs => let ⟨t, s', e, p⟩ := copySeal_wp f hv hd hs; ⟨t, s', e, p⟩)
    (copySeal_ct f hv hd) copy_implies


end

section

/-! ## `vg_aes_gcm_seal_gather_prepared`'s copy, AArch64: no secret residue

Untrusted: everything here is checked by Lean. At the call, every register
holds what the caller left there, an argument of the call or zero
(`AtCall`): the copy's registers are cleared (`wipe`). So two runs that agree
outside the buffers (`Outside`) and on what is public call
`vg_aes_gcm_seal_contiguous_prepared` from states that agree but on bytes of
the slices, which are not its buffers and which its frames do not reach;
`NoResidue.unreached` then applies its `NoResidue` to them. What the return
and the frame's release add depends on the frame's bytes, which agree
(`copySeal_noResidue`).
-/
set_option linter.unusedSimpArgs false


open VG VG.AArch64 VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.GatherCopy
open VG.Proof.AesGcm.AArch64.Gather (K Nn NL Ad AL Src Cnt Dst L Tg nR aR dsR lsR dR tgR argR gl pt gatherPub
  gatherRegs)

/-! ## What each phase keeps -/

/-- Code without flag-setting instructions and calls keeps the flags. -/
theorem Exec.flags {c : Prog isa} (hc : ∀ i ∈ instrs c, RTaint.setsFlags i = false) (hn : c.noCalls = true)
    {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.c = s.c ∧ s'.nf = s.nf ∧ s'.zf = s.zf ∧ s'.vf = s.vf := by
  have := Exec.keep (M := isa) (fun s : State => (s.c, s.nf, s.zf, s.vf)) (ok := fun i => RTaint.setsFlags i = false)
    (fun hi he => by obtain ⟨a, b, c, d⟩ := RTaint.exec_flags hi he; simp only [a, b, c, d])
    (fun {i j s s₁ s₂ s'} _ hp hq hb => by
      have e₁ : (s₁.c, s₁.nf, s₁.zf, s₁.vf) = (s.c, s.nf, s.zf, s.vf) := by
        cases i <;> simp only [isa, push, reduceCtorEq] at hp <;> split at hp <;> cases hp <;> rfl
      have e₂ : (s'.c, s'.nf, s'.zf, s'.vf) = (s₂.c, s₂.nf, s₂.zf, s₂.vf) := by
        cases j <;> simp only [isa, pop, reduceCtorEq] at hq <;> split at hq <;> cases hq <;> rfl
      exact e₂.trans (hb.trans e₁))
    hc (.inl hn) h
  simp only [Prod.mk.injEq] at this
  exact this

/-- Whether an instruction is not a frame's release. -/
def notPop : Instr → Bool
  | .free _ | .pop _ => false
  | _ => true

/-- Code without frames' releases or calls keeps the unknowns. -/
theorem Exec.unknowns {c : Prog isa} (hc : ∀ i ∈ instrs c, notPop i = true)
    (hn : c.noCalls = true) {s s' : State} {t : List Leak} (h : Exec isa c s t s') : s'.unknowns = s.unknowns :=
  Exec.keep (M := isa) (fun s : State => s.unknowns) (ok := fun i => notPop i = true)
    (fun _ he => (RTaint.exec_ud he).1)
    (fun {_ j _ _ _ _} hj _ hq _ => by
      cases j <;> simp only [notPop, Bool.false_eq_true] at hj <;> simp only [isa, pop, reduceCtorEq] at hq)
    hc (.inl hn) h

/-- The entry writes no vector register, no flag, no DIT and no unknown. -/
theorem entry_keeps {a e : State} {t : List Leak} (h : Exec isa (.block GatherCopy.entry) a t e) :
    e.v = a.v ∧ (e.c = a.c ∧ e.nf = a.nf ∧ e.zf = a.zf ∧ e.vf = a.vf) ∧ e.dit = a.dit ∧
      e.unknowns = a.unknowns := by
  refine ⟨funext fun r => Exec.vec (fun i hi => ?_) h, Exec.flags (by decide) (by decide) h,
    Exec.dit (by decide) h, Exec.unknowns (by decide) (by decide) h⟩
  simp only [instrs, GatherCopy.entry, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The gathering writes no vector register but `v0`, no flag, no DIT and no
unknown. -/
theorem gather_keeps {e g : State} {t : List Leak} (h : Exec isa Impl.AesGcm.AArch64.SealGather.gather e t g) :
    (∀ r, r ≠ .v0 → g.v r = e.v r) ∧ (g.c = e.c ∧ g.nf = e.nf ∧ g.zf = e.zf ∧ g.vf = e.vf) ∧ g.dit = e.dit ∧
      g.unknowns = e.unknowns := by
  have hv : ∀ i ∈ instrs Impl.AesGcm.AArch64.SealGather.gather, ∀ n < 32, VReg.ofNat n ≠ .v0 →
      vclobbers i (VReg.ofNat n) = false := by decide
  refine ⟨fun r hr => Exec.vec (fun i hi => ?_) h, Exec.flags (by decide) (by decide) h,
    Exec.dit (by decide) h, Exec.unknowns (by decide) (by decide) h⟩
  rw [← VReg.ofNat_ctorIdx r] at hr ⊢
  exact hv i hi _ (by cases r <;> decide) hr

/-! ## One run, by its phases -/

/-- The registers at the call: the caller's, but `dst` in `x6` and `x7` and
`x11` … `x17` cleared. -/
def callGpr (s : State) : Reg → BitVec 64 := fun r =>
  if r = .x6 ∨ r = .x7 then Dst s
  else if r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17 then 0
  else s.gpr r

/-- The state at the call. -/
structure AtCall (s c : State) : Prop where
  ready : Ready s c
  gpr : c.gpr = callGpr s
  v : c.v = fun r => if r = .v0 then 0 else s.v r
  flags : c.c = s.c ∧ c.nf = s.nf ∧ c.zf = s.zf ∧ c.vf = s.vf
  dit : c.dit = s.dit
  unk : c.unknowns = s.unknowns

/-- The return address back in `x30`. -/
theorem ret_run (w : State) (h : InRegions (w.rd ++ w.wr) (w.sp + BitVec.ofNat 64 16) 8) :
    execBlock isa [.ldrSp .x30 16] w =
      some (w.write .x .x30 (w.mem.read (w.sp + BitVec.ofNat 64 16) 8), [.addr (w.sp + BitVec.ofNat 64 16)]) := by
  simp only [execBlock, isa, exec, State.load, h, ↓reduceIte, Nat.reduceMod, Nat.reduceLT, and_self,
    Option.map_some, addrs, List.map_cons, List.map_nil, List.nil_append, List.append_nil, BitVec.setWidth_eq]

/-- The state once the frame of 32 bytes is released. -/
def released (y : State) : State :=
  { y with
    sp := y.sp + BitVec.ofNat 64 32
    wr := y.wr.tail
    mem := VG.AArch64.lose y.mem y.sp 32 y.unknowns
    unknowns := fun n => y.unknowns (n + 32 / 4) }

/-- A run of the copy, by its phases: the state at the call (`AtCall`), the
callee's run from it, with the call's regions, the return address back, and
the frame released. -/
theorem run_parts (f : Fn) (hv : Verified target f.code calleeContract)
    {s s' : State} {t : List Leak} (hs : copyPre s) (e : Exec isa (copySeal f) s t s') :
    ∃ c z tz y, AtCall s c ∧ Exec isa f.code (c.callEntry.withRegions (rdC s) (wrC s)) tz z ∧
      y = (z.withRegions c.rd c.wr).write .x .x30 (z.mem.read (Bs s + BitVec.ofNat 64 2688) 8) ∧
      y.sp = Bs s + BitVec.ofNat 64 2672 ∧ y.rd = s.rd ∧ y.wr = FR s :: s.wr ∧
      s' = released y := by
  have h := lay hs
  cases e with
  | frame hp hb hq =>
  simp only [isa, push] at hp
  split at hp <;> [skip; cases hp]
  cases hp
  cases hb with
  | seq ee rest =>
  cases rest with
  | seq eg rest =>
  cases rest with
  | seq ep rest =>
  cases rest with
  | seq ec er =>
  -- The entry.
  change Exec isa _ (allocated 32 s) _ _ at ee
  obtain ⟨_, u, ex, hu⟩ := entered_wp h
  obtain ⟨-, he⟩ := Exec.det ex ee; subst he
  obtain ⟨ev, ef, ed, euk⟩ := entry_keeps ee
  -- The gathering.
  obtain ⟨_, g, gx, hg⟩ := gathered_wp h hu
  obtain ⟨-, he⟩ := Exec.det gx eg; subst he
  obtain ⟨gv, gf, gd, guk⟩ := gather_keeps eg
  -- The call's arguments.
  obtain ⟨_, c, cx, hc⟩ := ready_wp h hg
  obtain ⟨-, he⟩ := Exec.det cx ep; subst he
  obtain ⟨_, c', cx', x6c, x7c, gc, z11, z12, z13, z14, z15, z16, z17, mc, spc, rdc, wrc, vc, fc1, fc2, fc3, fc4,
    dc, uc⟩ := prep_ok g (by
      rw [hg.sp, Offset.add_ofNat_add_ofNat, hg.rd, hg.wr]; exact h.inArg 2704 (by decide) (by decide) _)
  obtain ⟨-, he⟩ := Exec.det cx cx'; subst he
  have at_call : AtCall s c := by
    refine ⟨hc, funext fun r => ?_, ?_, ?_, ?_, ?_⟩
    · unfold callGpr
      by_cases h67 : r = .x6 ∨ r = .x7
      · rcases h67 with rfl | rfl
        · simp only [true_or, ↓reduceIte]; exact hc.x6
        · simp only [or_true, ↓reduceIte]; exact hc.x7
      · simp only [h67, ↓reduceIte]
        by_cases hz : r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17
        · simp only [hz, ↓reduceIte]
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption
        · simp only [hz, ↓reduceIte]
          simp only [not_or] at h67 hz
          exact hc.gpr r h67.1 h67.2 (by simp [gatherRegs, h67.1, h67.2, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1,
            hz.2.2.2.2.1]) hz.1 hz.2.2.2.2.2.1 hz.2.2.2.2.2.2
    · rw [vc]; funext r
      by_cases h0 : r = .v0
      · simp [h0]
      · simp only [h0, ↓reduceIte]; rw [gv r h0, ev]; rfl
    · rw [fc1, fc2, fc3, fc4, gf.1, gf.2.1, gf.2.2.1, gf.2.2.2, ef.1, ef.2.1, ef.2.2.1, ef.2.2.2]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [dc, gd, ed]; rfl
    · rw [uc, guk, euk]; rfl
  -- The call.
  cases ec with
  | call hcall hbody hret =>
  rw [call_callEntry, Option.some.injEq] at hcall
  subst hcall
  obtain ⟨hcp, hcov, hw⟩ := hc.call h
  obtain ⟨tz, z, ez, -⟩ := hv.1 _ (call_pre hcp)
  have ez' := Exec.widen ez (rd := c.rd) (wr := c.wr) (by simpa using hcov) (by simpa using hw)
  have e₀ : (c.callEntry.withRegions (rdC s) (wrC s)).withRegions c.rd c.wr = c.callEntry := rfl
  rw [e₀] at ez'
  obtain ⟨-, he⟩ := Exec.det ez' hbody; subst he
  obtain ⟨hr, hwr, hsp⟩ := Exec.rdwr ez
  simp only [isa, ret] at hret
  obtain ⟨-, hret⟩ := Option.ite_none_right_eq_some.mp hret
  cases hret
  -- The return address.
  have hzsp : (z.withRegions c.rd c.wr).sp = Bs s + BitVec.ofNat 64 2672 := by
    simp only [State.withRegions_sp, hsp, State.withRegions_sp, State.callEntry_sp, hc.sp]
  cases er with
  | block hb' =>
  rw [ret_run _ (by rw [hzsp, Offset.add_ofNat_add_ofNat]; simp only [State.withRegions_rd, State.withRegions_wr,
      hc.rd, hc.wr]; exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..),
        Gather.contains_off _ (by decide) (by decide) (by decide)⟩), Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  refine ⟨c, z, tz, (z.withRegions c.rd c.wr).write .x .x30
    ((z.withRegions c.rd c.wr).mem.read ((z.withRegions c.rd c.wr).sp + BitVec.ofNat 64 16) 8), at_call, ez,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hzsp, Offset.add_ofNat_add_ofNat]; rfl
  · simp only [State.write, hzsp]
  · simp only [State.write, State.withRegions_rd, hc.rd]
  · simp only [State.write, State.withRegions_wr, hc.wr]
  · simp only [isa, pop] at hq
    split at hq <;> [skip; cases hq]
    cases hq
    rfl

/-! ## Two runs -/

theorem write_congr_pt {m₁ m₂ : Mem} {a x : Addr} {n : Nat} (v : BitVec (8 * n))
    (h : (x - a).toNat < n ∨ m₁ x = m₂ x) : (m₁.write a n v) x = (m₂.write a n v) x := by
  simp only [Mem.write]; split
  · rfl
  · rename_i hx; exact h.resolve_left hx

theorem lose_congr_pt {m₁ m₂ : Mem} {a x : Addr} {n : Nat} (u : Nat → BitVec 64) (h : m₁ x = m₂ x) :
    VG.AArch64.lose m₁ a n u x = VG.AArch64.lose m₂ a n u x := by
  simp only [VG.AArch64.lose]; split
  · split
    · exact h
    · rfl
  · exact h

/-- A call's precondition, of a state whose memory is another in the call's regions. -/
theorem callPre_withMem {s : State} {m : Mem} (h : callPre s)
    (hm : ∀ x, (∃ r ∈ s.rd ++ s.wr, r.Contains x 1) → m x = s.mem x) : callPre (s.withMem m) := by
  obtain ⟨e₇, hrd, hwr, d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀, d₁₁, d₁₂, d₁₃, d₁₄, d₁₅, b₁, b₂, b₃, b₄, b₅,
    b₆, b₇, hR, prep⟩ := h
  have hk : (⟨s.gpr .x0, 392⟩ : Region) ∈ s.rd := by rw [hrd]; simp
  have ha : (⟨stackArgAddr s 0, 16⟩ : Region) ∈ s.rd := by rw [hrd]; simp
  have sa : ∀ i < 2, stackArg (s.withMem m) i = stackArg s i := by
    intro i hi
    simp only [stackArg, State.withMem_mem]
    refine Mem.readW_congr fun j hj => hm _ ⟨_, List.mem_append_left _ ha, ?_⟩
    simp only [stackArgAddr, State.withMem_sp, Offset.add_ofNat_add_ofNat, Nat.mul_zero]
    have hj' : j < 8 := by simpa using hj
    exact Gather.contains_off (p := s.sp) (d := 8 * i + j) (n := 1) (e := 0) (k := 16) (by omega) (by omega)
      (by omega)
  have hp : Spec.Gcm.PreparedRepr m (s.gpr .x0) .narrow :=
    preparedRepr_local (fun a ha' => (hm a ⟨_, List.mem_append_left _ hk, ha'⟩).symm) prep
  have e₀ : stackArgAddr (s.withMem m) 0 = stackArgAddr s 0 := rfl
  simp only [callPre, State.withMem_gpr, State.withMem_rd, State.withMem_wr, State.withMem_sp, State.withMem_mem,
    e₀, sa 0 (by decide), sa 1 (by decide)]
  exact ⟨e₇, hrd, hwr, d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀, d₁₁, d₁₂, d₁₃, d₁₄, d₁₅, b₁, b₂, b₃, b₄, b₅,
    b₆, b₇, hR, hp⟩

/-- A byte of a region, at its offset from the base. -/
theorem contains_off_eq {r : Region} {x : Addr} (h : r.Contains x 1) :
    x = r.base + BitVec.ofNat 64 (x - r.base).toNat ∧ (x - r.base).toNat < r.len := by
  refine ⟨by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel], ?_⟩
  simp only [Region.Contains] at h; omega

/-- Two states whose stack arguments agree agree on their bytes. -/
theorem arg_byte {s₁ s₂ : State} (hsp : s₁.sp = s₂.sp) (ha : ∀ i < 3, stackArg s₁ i = stackArg s₂ i) {x : Addr}
    (hx : (argR s₁).Contains x 1) : s₁.mem x = s₂.mem x := by
  obtain ⟨e, hj⟩ := contains_off_eq hx
  generalize (x - (argR s₁).base).toNat = j at e hj
  subst e
  simp only [argR, stackArgAddr, Nat.mul_zero] at hj ⊢
  have hk : j / 8 < 3 := by omega
  have hr : j % 8 < 8 := Nat.mod_lt _ (by decide)
  have e : s₁.sp + BitVec.ofNat 64 0 + BitVec.ofNat 64 j =
      (s₁.sp + BitVec.ofNat 64 (8 * (j / 8))) + BitVec.ofNat 64 (j % 8) := by
    rw [Offset.add_ofNat_add_ofNat, Offset.add_ofNat_add_ofNat]; congr 2; omega
  rw [e]
  refine mem_eq_of_readW (a := s₁.sp + BitVec.ofNat 64 (8 * (j / 8))) ?_ (by
    rw [BitVec.add_comm (s₁.sp + _), BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hr)
  have := ha _ hk
  simp only [stackArg, stackArgAddr, hsp] at this ⊢
  exact this

/-- At the call, the two runs' memories agree outside the call's regions and
the slices. -/
theorem gMem_agree {s₁ s₂ : State} (l₁ : Lay s₁) (l₂ : Lay s₂) (ho : Outside 0 s₁ s₂) (pub : gatherPub s₁ s₂)
    {x : Addr} (hx : ∀ r ∈ rdC s₁ ++ wrC s₁, ¬ r.Contains x 1) (hs : ∀ r ∈ lsR s₁, ¬ r.Contains x 1) :
    gMem s₁ x = gMem s₂ x := by
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, qsp, qdit, a0, a1, a2, hdesc⟩ := pub
  obtain ⟨hrd, hwr, hg, hx0, hsp, -, -, -, -, -, -, hm⟩ := ho
  have hB : Bs s₁ = Bs s₂ := by simp only [Bs, qsp]
  have hD : dR s₁ = dR s₂ := by simp only [Gather.dR, Dst, L, a0, a1]
  have nd : ¬ (dR s₁).Contains x 1 := hx _ (by simp)
  -- `dst`'s bytes are the call's; outside it the memory is the entry's.
  have g₁ : gMem s₁ x = eMem s₁ x := l₁.frame_gMem x fun r hr hc => by
    simp only [List.mem_singleton] at hr; subst hr; exact nd hc
  have g₂ : gMem s₂ x = eMem s₂ x := l₂.frame_gMem x fun r hr hc => by
    simp only [List.mem_singleton] at hr; subst hr; rw [← hD] at hc; exact nd hc
  rw [g₁, g₂]
  have h30 : s₁.gpr .x30 = s₂.gpr .x30 := hg _ (by decide)
  simp only [eMem, hB, h30, a1, Tg, a2]
  -- The memory before the entry.
  have base : s₁.mem x = s₂.mem x := by
    by_cases hin : ∃ r ∈ s₁.rd ++ s₁.wr, r.Contains x 1
    · obtain ⟨r, hr, hc⟩ := hin
      obtain ⟨rd, wr, -⟩ := l₁.pre
      rw [rd, wr] at hr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
        List.singleton_append, false_or] at hr
      rcases hr with rfl | rfl | rfl | rfl | (hl | rfl) | rfl | rfl
      · exact absurd hc (hx _ (by simp))
      · exact absurd hc (hx _ (by simp))
      · exact absurd hc (hx _ (by simp))
      · obtain ⟨e, hj⟩ := contains_off_eq hc
        rw [e]; exact hdesc _ hj
      · exact absurd hc (hs _ hl)
      · exact arg_byte qsp (fun i hi => by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · exact a0
          · exact a1
          · exact a2) hc
      · exact absurd hc (hx _ (by simp))
      · exact absurd hc (hx _ (by simp))
    · exact hm x fun r hr hc => hin ⟨r, hr, hc⟩
  exact write_congr_pt _ (.inr (write_congr_pt _ (.inr (write_congr_pt _ (.inr base)))))

/-- A stack argument, of a state whose memory is another in its bytes. -/
theorem stackArg_withMem {s : State} {m : Mem} {i : Nat} (hi : i < 2)
    (hm : ∀ x, (⟨stackArgAddr s 0, 16⟩ : Region).Contains x 1 → m x = s.mem x) :
    stackArg (s.withMem m) i = stackArg s i := by
  simp only [stackArg, State.withMem_mem]
  refine Mem.readW_congr fun j hj => hm _ ?_
  simp only [stackArgAddr, State.withMem_sp, Offset.add_ofNat_add_ofNat, Nat.mul_zero]
  have hj' : j < 8 := by simpa using hj
  exact Gather.contains_off (p := s.sp) (d := 8 * i + j) (n := 1) (e := 0) (k := 16) (by omega) (by omega)
    (by omega)

/-- The bytes of the frame, once the entry has written them, agree in two runs. -/
theorem eMem_frame {s₁ s₂ : State} (ho : Outside 0 s₁ s₂) (pub : gatherPub s₁ s₂) {x : Addr}
    (hx : ∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) : eMem s₁ x = eMem s₂ x := by
  obtain ⟨-, -, -, -, -, -, -, -, qsp, -, -, a1, a2, -⟩ := pub
  obtain ⟨-, -, hg, -, -, -, -, -, -, -, -, hm⟩ := ho
  have hB : Bs s₁ = Bs s₂ := by simp only [Bs, qsp]
  have h30 : s₁.gpr .x30 = s₂.gpr .x30 := hg _ (by decide)
  simp only [eMem, hB, h30, a1, Tg, a2]
  exact write_congr_pt _ (.inr (write_congr_pt _ (.inr (write_congr_pt _ (.inr (hm x hx))))))

/-- The frame's bytes are outside the buffers. -/
theorem fr_out {s : State} (l : Lay s) {x : Addr} (hx : (FR s).Contains x 1) :
    ∀ r ∈ s.rd ++ s.wr, ¬ r.Contains x 1 := by
  have hs : (⟨Bs s, 2704⟩ : Region).Contains x 1 := stk_sub s 2672 32 (by decide) x hx
  obtain ⟨rd, wr, kd, kt, nd, nt, ad, at_, dsd, dst, lsdt, dt, darg, targ, bk, bn, ba, bds, bl, barg, bd, bt, -⟩ :=
    l.pre
  have sb : (stkR s) = ⟨Bs s, 2704⟩ := rfl
  intro r hr hc
  rw [rd, wr] at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
    List.singleton_append, false_or] at hr
  rcases hr with rfl | rfl | rfl | rfl | (hl | rfl) | rfl | rfl
  · exact bk x hs hc
  · exact bn x hs hc
  · exact ba x hs hc
  · exact bds x hs hc
  · exact bl r hl x hs hc
  · exact barg x hs hc
  · exact bd x hs hc
  · exact bt x hs hc

/-- What the callee leaves of the frame: what the entry wrote. -/
theorem frame_kept {s c z : State} {tz : List Leak} {f : Fn} (l : Lay s) (hc : Ready s c)
    (hd : 16 * f.code.aarch64Depth ≤ 2672) (ez : Exec isa f.code (c.callEntry.withRegions (rdC s) (wrC s)) tz z)
    {x : Addr} (hx : (FR s).Contains x 1) : z.mem x = eMem s x := by
  have fr := Exec.frameSp ez (by omega)
  simp only [State.withRegions_wr, State.withRegions_sp, State.withRegions_mem, State.callEntry_sp,
    State.callEntry_mem, hc.sp, hc.mem] at fr
  have hd' : ¬ (dR s).Contains x 1 := fun h => l.bd x (stk_sub s 2672 32 (by decide) x hx) h
  rw [fr x fun r hr hc' => ?_]
  · exact l.frame_gMem x fun r hr hc' => by simp only [List.mem_singleton] at hr; subst hr; exact hd' hc'
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | rfl
  · exact hd' hc'
  · exact l.bt x (stk_sub s 2672 32 (by decide) x hx) hc'
  · simp only [below, Gather.add_ofNat_sub_ofNat _ (show 16 * f.code.aarch64Depth ≤ 2672 from hd)] at hc'
    have dj : Region.Disjoint ⟨Bs s + BitVec.ofNat 64 (2672 - 16 * f.code.aarch64Depth), 16 * f.code.aarch64Depth⟩
        (FR s) :=
      Offset.disjoint (Bs s) (d := 2672 - 16 * f.code.aarch64Depth) (n := 16 * f.code.aarch64Depth) (e := 2672)
        (k := 32) (.inl (by omega)) (by omega) (by omega)
    exact dj x hc' hx

theorem callEntry_gpr_eq {c₁ c₂ : State} (hg : c₁.gpr = c₂.gpr) (hu : c₁.unknowns = c₂.unknowns) :
    c₁.callEntry.gpr = c₂.callEntry.gpr := by
  simp only [State.callEntry, hg, hu]

/-- `vg_aes_gcm_seal_gather_prepared`'s copy returns without secret residue. -/
theorem copySeal_noResidue (f : Fn) (hv : Verified target f.code calleeContract) (hr : NoResidue f.code calleeContract 0)
    (hd : 16 * f.code.aarch64Depth ≤ 2672) (hi : VG.AArch64.Scrub.inames f.code = []) :
    NoResidue (copySeal f) specContract 0 := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp ho hu e₁ e₂
  have q₁ := copyPre_of_spec p₁
  have q₂ := copyPre_of_spec p₂
  have pub := gatherPub_of hp
  have l₁ := lay q₁
  have l₂ := lay q₂
  obtain ⟨c₁, z₁, tz₁, y₁, A₁, ez₁, hy₁, ysp₁, yrd₁, ywr₁, rfl⟩ := run_parts f hv q₁ e₁
  obtain ⟨c₂, z₂, tz₂, y₂, A₂, ez₂, hy₂, ysp₂, yrd₂, ywr₂, rfl⟩ := run_parts f hv q₂ e₂
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, qsp, qdit, a0, a1, a2, hdesc⟩ := pub
  obtain ⟨hrd, hwr, hg, hx0, hsp, hcc, hnf, hzf, hvf, hdit, hvv, hm⟩ := ho
  have hB : Bs s₁ = Bs s₂ := by simp only [Bs, qsp]
  have hgpr : ∀ r, s₁.gpr r = s₂.gpr r := fun r => by
    by_cases h0 : r = .x0
    · subst h0; simpa using hx0
    · exact hg r h0
  have hrdC : rdC s₂ = rdC s₁ := by simp only [rdC, kR, Gather.nR, Gather.aR, K, Nn, NL, Ad, AL, q0, q2, q3, q4, q5, hB]
  have hwrC : wrC s₂ = wrC s₁ := by simp only [wrC, Gather.dR, Gather.tgR, Dst, L, Tg, a0, a1, a2]
  rw [hrdC, hwrC] at ez₂
  -- The states at the call.
  have cg : c₁.gpr = c₂.gpr := by
    rw [A₁.gpr, A₂.gpr]; funext r; simp only [callGpr, Dst, a0, hgpr r]
  have cu : c₁.unknowns = c₂.unknowns := by rw [A₁.unk, A₂.unk, hu]
  have ceg := callEntry_gpr_eq cg cu
  have cp₁ := (A₁.ready.call l₁).1
  have cp₂ := (A₂.ready.call l₂).1
  rw [hrdC, hwrC] at cp₂
  obtain ⟨n₁, hn₁⟩ : ∃ n, n = c₁.callEntry.withRegions (rdC s₁) (wrC s₁) := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n, n = c₂.callEntry.withRegions (rdC s₁) (wrC s₁) := ⟨_, rfl⟩
  rw [← hn₁] at ez₁ cp₁
  rw [← hn₂] at ez₂ cp₂
  -- The bytes the two runs may differ in that are not the call's: the slices'.
  let X : Addr → Prop := fun x => (∃ r ∈ lsR s₁, r.Contains x 1) ∧ ∀ r ∈ rdC s₁ ++ wrC s₁, ¬ r.Contains x 1
  have nX : ∀ x, (∃ r ∈ rdC s₁ ++ wrC s₁, r.Contains x 1) → ¬ X x :=
    fun x ⟨r, hr, hc⟩ hx => hx.2 r hr hc
  have mout : ∀ x, (∀ r ∈ rdC s₁ ++ wrC s₁, ¬ r.Contains x 1) → ¬ X x → n₁.mem x = n₂.mem x := by
    intro x hx hX
    simp only [hn₁, hn₂, State.withRegions_mem, State.callEntry_mem, A₁.ready.mem, A₂.ready.mem]
    exact gMem_agree l₁ l₂ ⟨hrd, hwr, hg, hx0, hsp, hcc, hnf, hzf, hvf, hdit, hvv, hm⟩
      ⟨q0, q1, q2, q3, q4, q5, q6, q7, qsp, qdit, a0, a1, a2, hdesc⟩ hx
      fun r hr hc => hX ⟨⟨r, hr, hc⟩, hx⟩
  let m₂ := mergeOn X n₁.mem n₂.mem
  have m₂in : ∀ x, (∃ r ∈ n₂.rd ++ n₂.wr, r.Contains x 1) → m₂ x = n₂.mem x := fun x hx => by
    have hx' : ∃ r ∈ rdC s₁ ++ wrC s₁, r.Contains x 1 := by subst hn₂; simpa using hx
    simp only [m₂, mergeOn, nX x hx', ↓reduceIte]
  have cp₂' : callPre (n₂.withMem m₂) := callPre_withMem cp₂ m₂in
  have argIn : ∀ x, (⟨stackArgAddr n₂ 0, 16⟩ : Region).Contains x 1 → m₂ x = n₂.mem x :=
    fun x hx => m₂in x ⟨_, List.mem_append_left _ (by simp [hn₂, rdC, stackArgAddr, A₂.ready.sp, hB]), hx⟩
  obtain ⟨sa0₁, sa1₁⟩ := A₁.ready.stackArgs l₁ (rdC s₁) (wrC s₁)
  obtain ⟨sa0₂, sa1₂⟩ := A₂.ready.stackArgs l₂ (rdC s₁) (wrC s₁)
  have n8 : ∀ {n : State}, callPre n → Spec.Gcm.powerCount n.mem (n.gpr .x0) .narrow = 8 := fun h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, prep⟩ := h
    exact prep.2.2.2 8 rfl
  have hpubOf : ∀ (m : Mem), stackArg (n₂.withMem m) 0 = stackArg n₂ 0 → stackArg (n₂.withMem m) 1 = stackArg n₂ 1 →
      Spec.Gcm.powerCount (n₂.withMem m).mem ((n₂.withMem m).gpr .x0) .narrow = 8 →
      calleeContract.pub n₁ (n₂.withMem m) := by
    intro m e0 e1 e8
    have gK : n₁.gpr = (n₂.withMem m).gpr := by
      subst hn₁ hn₂; simp only [State.withMem_gpr, State.withRegions_gpr, ceg]
    have spK : n₁.sp = (n₂.withMem m).sp := by
      subst hn₁ hn₂
      simp only [State.withMem_sp, State.withRegions_sp, State.callEntry_sp, A₁.ready.sp, A₂.ready.sp, hB]
    have s0 : stackArg n₁ 0 = stackArg (n₂.withMem m) 0 := by
      rw [e0]; subst hn₁ hn₂; rw [sa0₁, sa0₂, a1]
    have s1 : stackArg n₁ 1 = stackArg (n₂.withMem m) 1 := by
      rw [e1]; subst hn₁ hn₂; rw [sa1₁, sa1₂]; simp only [Tg, a2]
    have dK : n₁.dit = (n₂.withMem m).dit := by
      subst hn₁ hn₂
      simp only [State.withMem, State.withRegions_dit, State.callEntry_dit, A₁.dit, A₂.dit, hdit]
    exact call_pub ⟨congrFun gK _, congrFun gK _, congrFun gK _, congrFun gK _, congrFun gK _, congrFun gK _,
      congrFun gK _, congrFun gK _, spK, s0, s1, dK⟩ ((n8 cp₁).trans e8.symm)
  have hpub' : calleeContract.pub n₁ (n₂.withMem m₂) :=
    hpubOf m₂ (stackArg_withMem (by decide) argIn) (stackArg_withMem (by decide) argIn) (n8 cp₂')
  have hpub₀ : calleeContract.pub n₁ n₂ := by
    have := hpubOf n₂.mem rfl rfl (n8 cp₂)
    simpa using this
  have ho' : Outside 0 n₁ (n₂.withMem m₂) := by
    refine ⟨by subst hn₁ hn₂; rfl, by subst hn₁ hn₂; rfl, fun r _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun x hx => ?_⟩
    · simp only [hn₁, hn₂, State.withMem_gpr, State.withRegions_gpr, ceg]
    · simp only [hn₁, hn₂, State.withMem_gpr, State.withRegions_gpr, ceg]
    · simp only [hn₁, hn₂, State.withMem_sp, State.withRegions_sp, State.callEntry_sp, A₁.ready.sp, A₂.ready.sp, hB]
    · simp only [hn₁, hn₂, State.withMem, State.withRegions, State.callEntry, cu]
    · simp only [hn₁, hn₂, State.withMem, State.withRegions, State.callEntry, cu]
    · simp only [hn₁, hn₂, State.withMem, State.withRegions, State.callEntry, cu]
    · simp only [hn₁, hn₂, State.withMem, State.withRegions, State.callEntry, cu]
    · simp only [hn₁, hn₂, State.withMem, State.withRegions_dit, State.callEntry_dit, A₁.dit, A₂.dit, hdit]
    · simp only [hn₁, hn₂, State.withMem, State.withRegions, State.callEntry, A₁.v, A₂.v, hvv]
    · simp only [State.withMem_mem, m₂, mergeOn]
      split
      · rfl
      · rename_i hX
        exact mout x (fun r hr hc => hx r (by simpa [hn₁] using hr) hc) hX
  have hu' : n₁.unknowns = n₂.unknowns := by
    simp only [hn₁, hn₂, State.withRegions, State.callEntry, cu]
  have hA : Unreached X 2672 n₂ := by
    refine ⟨fun r hr x hc hX => nX x ⟨r, by simpa [hn₂] using hr, hc⟩ hX, ?_, fun x hx hX => ?_⟩
    · simp only [hn₂, State.withRegions_sp, State.callEntry_sp, A₂.ready.sp, ← hB]
      have := l₁.hBn
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · obtain ⟨⟨r, hr, hc⟩, -⟩ := hX
      simp only [hn₂, State.withRegions_sp, State.callEntry_sp, A₂.ready.sp, ← hB, below,
        Gather.add_ofNat_sub_ofNat _ (show 2672 ≤ 2672 by decide), Nat.sub_self, BitVec.add_zero] at hx
      exact l₁.bl r hr x (Region.sub_prefix (by decide) x hx) hc
  obtain ⟨m', am', out⟩ := NoResidue.unreached hr hd (call_pre cp₁) (call_pre cp₂') hpub' ho' hu' hA ez₁ ez₂
  -- The callee's runs leave the same unknowns.
  have htz := hv.2.1 _ _ _ _ _ _ (call_pre cp₁) (call_pre cp₂) hpub₀ ez₁ ez₂
  obtain ⟨-, hz⟩ := Scrub.Exec.unknowns_agreeS ez₁ [] [] ez₂ (by rw [hi]; simp) hu' (by rw [htz])
  -- The frame's bytes.
  have fr : ∀ x, (FR s₁).Contains x 1 → z₁.mem x = z₂.mem x := fun x hx => by
    rw [frame_kept l₁ A₁.ready hd (by rw [← hn₁]; exact ez₁) hx,
      frame_kept l₂ A₂.ready hd (by rw [hrdC, hwrC, ← hn₂]; exact ez₂) (by simp only [FR, ← hB]; exact hx)]
    exact eMem_frame ⟨hrd, hwr, hg, hx0, hsp, hcc, hnf, hzf, hvf, hdit, hvv, hm⟩
      ⟨q0, q1, q2, q3, q4, q5, q6, q7, qsp, qdit, a0, a1, a2, hdesc⟩ (fr_out l₁ hx)
  -- Elsewhere outside the buffers.
  have outB : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → ¬ (FR s₁).Contains x 1 → z₁.mem x = z₂.mem x := by
    intro x hx hf
    have hcx : ∀ r ∈ rdC s₁ ++ wrC s₁, ¬ r.Contains x 1 := by
      obtain ⟨rd, wr, -⟩ := l₁.pre
      intro r hr hc
      simp only [rdC, wrC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl | rfl) | rfl | rfl
      · exact hx _ (by rw [rd]; simp) hc
      · exact hx _ (by rw [rd]; simp) hc
      · exact hx _ (by rw [rd]; simp) hc
      · exact hf (Offset.sub _ (show 2672 ≤ 2672 by decide) (by decide) x hc)
      · exact hx _ (by rw [wr]; simp) hc
      · exact hx _ (by rw [wr]; simp) hc
    have hX : ¬ X x := fun h => by
      obtain ⟨⟨r, hr, hc⟩, -⟩ := h
      obtain ⟨rd, -⟩ := l₁.pre
      exact hx r (by rw [rd]; simp [hr]) hc
    have zr := Exec.rdwr ez₁
    rw [out.2.2.2.2.2.2.2.2.2.2.2 x (fun r hr hc => hcx r (by rw [zr.1, zr.2.1, hn₁] at hr; simpa using hr) hc),
      State.withMem_mem]
    exact (am' x hX).symm
  -- The return address.
  have slot : z₁.mem.read (Bs s₁ + BitVec.ofNat 64 2688) 8 = z₂.mem.read (Bs s₂ + BitVec.ofNat 64 2688) 8 := by
    rw [← hB]
    exact Mem.read_congr fun i hi => fr _ (by
      rw [Offset.add_ofNat_add_ofNat]; exact Gather.contains_off _ (by omega) (by omega) (by omega))
  subst hy₁ hy₂
  refine ⟨?_, ?_, fun r h0 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · simp only [released, State.write, State.withRegions_rd, A₁.ready.rd, A₂.ready.rd, hrd]
  · simp only [released, State.write, State.withRegions_wr, A₁.ready.wr, A₂.ready.wr, hwr, FR, hB, List.tail_cons]
  · simp only [released, State.write, State.withRegions_gpr]
    split
    · exact slot
    · exact out.2.2.1 r h0
  · simp only [released, State.write, State.withRegions_gpr, show (Reg.x0 = Reg.x30) = False by decide, ↓reduceIte]
    exact out.2.2.2.1
  · simp only [released]; rw [ysp₁, ysp₂, hB]
  · exact out.2.2.2.2.2.1
  · exact out.2.2.2.2.2.2.1
  · exact out.2.2.2.2.2.2.2.1
  · exact out.2.2.2.2.2.2.2.2.1
  · exact out.2.2.2.2.2.2.2.2.2.1
  · exact out.2.2.2.2.2.2.2.2.2.2.1
  · have hx' : ∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1 := by
      simpa [released, State.write, A₁.ready.rd, A₁.ready.wr] using hx
    simp only [released, State.write, State.withRegions_mem, State.withRegions_sp, State.withRegions]
    have zsp : z₂.sp = z₁.sp := by
      rw [(Exec.rdwr ez₁).2.2, (Exec.rdwr ez₂).2.2, hn₁, hn₂]
      simp only [State.withRegions_sp, State.callEntry_sp, A₁.ready.sp, A₂.ready.sp, hB]
    rw [show z₂.unknowns = z₁.unknowns from hz.symm, zsp]
    refine lose_congr_pt _ ?_
    by_cases hf : (FR s₁).Contains x 1
    · exact fr x hf
    · exact outB x hx' hf

end

section

/-! ## `vg_aes_gcm_seal_gather_prepared`'s records of 1024 bytes or more, AArch64

Untrusted: everything here is checked by Lean. They are sealed by the code
of `vg_aes_gcm_seal_gather`'s general path (`DirectGather.longSeal`), which
reads only the first 256 bytes of the key context: it runs as it does with
the context's region narrowed to them (`RegionModel.verified_narrowTo`,
`long_verified`), and the rest of the prepared context, which then is in
no region, cannot change what it leaves (`NoResidue.unreached`,
`long_noResidue`).
-/
set_option linter.unusedSimpArgs false


open VG VG.AArch64 VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.DirectGather
open VG.Proof.AesGcm.AArch64.Gather (K Nn NL Ad AL Src Cnt Dst L Tg nR aR dsR lsR dR tgR argR gl pt gatherPub
  gatherAArch64 gatherPre gatherPreFor gatherPost)

/-- The state with its key context's region narrowed to the first 256 bytes. -/
abbrev narrowed (s : State) : State := s.withRegions (narrowHead 256 s.rd) s.wr

theorem narrowed_rd {s : State} (h : copyPre s) :
    (narrowed s).rd = [Gather.kR .plain s, nR s, aR s, dsR s] ++ lsR s ++ [argR s] := by
  simp only [narrowed, State.withRegions_rd, h.1, narrowHead, List.cons_append]
  rfl

/-- The stack of 2592 bytes the general path uses is within the 2704. -/
theorem stk2592_sub (sp : Addr) :
    Region.Sub ⟨sp - BitVec.ofNat 64 2592, 2592⟩ ⟨sp - BitVec.ofNat 64 2704, 2704⟩ := by
  have e : sp - BitVec.ofNat 64 2592 = sp - BitVec.ofNat 64 2704 + BitVec.ofNat 64 112 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; congr 1
  rw [e]; exact Offset.sub_base _ (by decide)

theorem narrowed_pre {s : State} (h : copyPre s) : (gatherAArch64 .plain).pre (narrowed s) := by
  have hk : Region.Sub (Gather.kR .plain s) (kR s) := Region.sub_prefix (by decide)
  have hs := stk2592_sub s.sp
  obtain ⟨rd, wr, kd, kt, nd, nt, ad, at_, dsd, dst, lsdt, dt, darg, targ, bk, bn, ba, bds, bl, barg, bd, bt,
    ok, on, oa, ods, ol, od, ot, w₁, w₂, hR, hgl, prep⟩ := h
  refine ⟨⟨narrowed_rd ⟨rd, wr, kd, kt, nd, nt, ad, at_, dsd, dst, lsdt, dt, darg, targ, bk, bn, ba, bds, bl, barg,
    bd, bt, ok, on, oa, ods, ol, od, ot, w₁, w₂, hR, hgl, prep⟩, wr, kd.sub_left hk, kt.sub_left hk, nd, nt, ad, at_,
    dsd, dst, lsdt, dt, darg, targ, (bk.sub_left hs).sub_right hk, bn.sub_left hs, ba.sub_left hs, bds.sub_left hs,
    fun r hr => (bl r hr).sub_left hs, barg.sub_left hs, bd.sub_left hs, bt.sub_left hs,
    show (K s).toNat + 256 ≤ 2 ^ 64 by omega, on, oa, ods, ol, od, ot, show 2592 ≤ s.sp.toNat by omega, w₂, hR, hgl⟩,
    trivial⟩

theorem long_post {s s' : State} (hq : gatherPost (narrowed s) (s'.withRegions (narrowHead 256 s.rd) s.wr)) :
    specContract.post s s' := by
  refine copyPost_of fun key hk => ?_
  obtain ⟨hc, hh, -⟩ := Proof.AesGcm.keyRounds_ctx hk
  have := hq
  simp only [gatherPost, narrowed, State.withRegions_mem, State.withRegions_gpr, K, Nn, NL, Ad, AL, pt, Dst, L, Tg,
    stackArg, stackArgAddr, State.withRegions_sp, Gather.Src, Gather.Cnt] at this ⊢
  rw [hc, hh, ← Spec.Gcm.encrypt_eq] at this
  exact this

/-- The general path, against the contract of `vg_aes_gcm_seal_gather_prepared`. -/
theorem long_verified (v : GcmImpl) : Verified target (longSeal v.calls) specContract :=
  regionModel.verified_narrowTo (T := target) (fun _ _ _ _ h => h)
    (DirectGather.wrapGeneral v.callsOk (DirectGather.generalGather_verified v)).verified
    (fun s => narrowHead 256 s.rd) (fun s => s.wr) (fun _ hs => narrowed_pre (copyPre_of_spec hs))
    (fun _ _ _ _ hi => InRegions.of_prefix (narrowHead_append_prefix _ _ _) hi) (fun _ _ => Covers.refl _)
    (fun _ _ _ hq => long_post hq)
    (fun _ _ _ _ hp => gatherPub_of hp) copySat_pre

/-- `gatherPre`, of a state whose memory is another in its regions. -/
theorem gatherPre_withMem {s : State} {m : Mem} (h : gatherPre .plain s)
    (hm : ∀ x, (∃ r ∈ s.rd ++ s.wr, r.Contains x 1) → m x = s.mem x) : gatherPre .plain (s.withMem m) := by
  have hrd := h.1
  have hag : ∀ r ∈ Sig.descRegion 64 (Src s) (Cnt s) :: lsR s, ∀ a, r.Contains a 1 → s.mem a = m a := by
    intro r hr a ha
    refine (hm a ⟨r, List.mem_append_left _ ?_, ha⟩).symm
    rw [hrd]
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [Sig.descRegion, dsR]
    · simp [hr]
  obtain ⟨hl, -⟩ := Proof.AesGcm.listed_congr_le (Nat.le_refl _) hag
  have hg := Proof.AesGcm.gatheredLen_congr_le (Nat.le_refl _) hag
  have e₁ : Sig.listed 64 m .u8 (s.gpr .x6) (s.gpr .x7).toNat = Sig.listed 64 s.mem .u8 (s.gpr .x6) (s.gpr .x7).toNat :=
    hl
  have e₂ : Spec.Gcm.gatheredLen 64 m (s.gpr .x6) (s.gpr .x7).toNat = Spec.Gcm.gatheredLen 64 s.mem (s.gpr .x6) (s.gpr .x7).toNat := hg
  have hargIn : argR s ∈ s.rd := by rw [hrd]; simp
  have sa : ∀ i < 3, m.readW (s.sp + BitVec.ofNat 64 (8 * i)) 64 = s.mem.readW (s.sp + BitVec.ofNat 64 (8 * i)) 64 := by
    intro i hi
    refine Mem.readW_congr fun j hj => hm _ ⟨_, List.mem_append_left _ hargIn, ?_⟩
    simp only [argR, stackArgAddr, Offset.add_ofNat_add_ofNat, Nat.mul_zero]
    have hj' : j < 8 := by simpa using hj
    exact Gather.contains_off (p := s.sp) (d := 8 * i + j) (n := 1) (e := 0) (k := 24) (by omega) (by omega)
      (by omega)
  simp only [gatherPre, gatherPreFor, Gather.kR, nR, aR, dsR, dR, tgR, argR, Gather.stkR, K, Nn, NL, Ad,
    AL, Src, Cnt, Dst, L, Tg, stackArg, stackArgAddr, State.withMem_rd, State.withMem_wr, State.withMem_gpr,
    State.withMem_sp, State.withMem_mem, sa 0 (by decide), sa 1 (by decide), sa 2 (by decide), lsR, gl, pt, e₁, e₂] at h ⊢
  exact h

/-- A run of the general path from the prepared context's state is its run
from the narrowed one, with the permissions put back. -/
theorem long_run (v : GcmImpl) {s s' : State} {t : List Leak} (hs : specContract.pre s)
    (e : Exec isa (longSeal v.calls) s t s') :
    ∃ z, Exec isa (longSeal v.calls) (narrowed s) t z ∧ s' = z.withRegions s.rd s.wr := by
  obtain ⟨t', z, ez, -⟩ := (DirectGather.wrapGeneral v.callsOk (DirectGather.generalGather_verified v)).verified.1 _
    (narrowed_pre (copyPre_of_spec hs))
  have hcov : Covers (narrowHead 256 s.rd ++ s.wr) (s.rd ++ s.wr) :=
    fun _ _ hi => InRegions.of_prefix (narrowHead_append_prefix 256 s.rd s.wr) hi
  have ez' := Exec.widen ez (rd := s.rd) (wr := s.wr) (by simpa using hcov) (by simpa using Covers.refl s.wr)
  simp only [narrowed, State.withRegions_withRegions, State.withRegions_self] at ez'
  obtain ⟨rfl, rfl⟩ := Exec.det e ez'
  exact ⟨z, ez, rfl⟩

/-- The general path returns without secret residue on the prepared context:
the bytes of the context past its first 256, which may differ in two runs, are
in none of the narrowed state's regions, and its frames do not reach them. -/
theorem long_noResidue (v : GcmImpl) : NoResidue (longSeal v.calls) specContract 0 := by
  have W := DirectGather.wrapGeneral v.callsOk (DirectGather.generalGather_verified v)
  have hr : NoResidue (longSeal v.calls) (gatherAArch64 .plain) 0 := W.noResidue
  obtain ⟨-, hd⟩ := PreparedPw.of_scrubSide (DirectGather.generalSide v.callsOk) (by omega)
  have hd' : 16 * (longSeal v.calls).aarch64Depth ≤ 2592 := by
    have := DirectGather.generalSize v.callsOk
    have h2 : 16 * (longSeal v.calls).aarch64Depth ≤ v.calls.pwWn + 32 := hd
    omega
  intro s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp ho hu e₁ e₂
  have q₁ := copyPre_of_spec p₁
  have q₂ := copyPre_of_spec p₂
  have L₁ := lay q₁
  have L₂ := lay q₂
  obtain ⟨z₁, ez₁, rfl⟩ := long_run v p₁ e₁
  obtain ⟨z₂, ez₂, rfl⟩ := long_run v p₂ e₂
  obtain ⟨hrd, hwr, hg, hx0, hsp, hc, hnf, hzf, hvf, hdit, hvv, hm⟩ := ho
  have pub := gatherPub_of hp
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, qsp, qdit, a0, a1, a2, hdesc⟩ := pub
  -- The bytes of the prepared context that are in no narrowed region.
  let X : Addr → Prop := fun x => (kR s₁).Contains x 1 ∧ ∀ r ∈ (narrowed s₁).rd ++ (narrowed s₁).wr, ¬ r.Contains x 1
  have nrd : (narrowed s₂).rd = (narrowed s₁).rd := by simp only [narrowed, State.withRegions_rd, hrd]
  have nwr : (narrowed s₂).wr = (narrowed s₁).wr := by simp only [narrowed, State.withRegions_wr, hwr]
  let m₂ := mergeOn X (narrowed s₁).mem (narrowed s₂).mem
  have m₂in : ∀ x, (∃ r ∈ (narrowed s₂).rd ++ (narrowed s₂).wr, r.Contains x 1) → m₂ x = (narrowed s₂).mem x :=
    fun x ⟨r, hr, hc⟩ => by
      have hX : ¬ X x := fun h => h.2 r (by rw [← nrd, ← nwr]; exact hr) hc
      simp only [m₂, mergeOn, hX, ↓reduceIte]
  have pre₂ := narrowed_pre q₂
  have h₂ : (gatherAArch64 .plain).pre ((narrowed s₂).withMem m₂) := ⟨gatherPre_withMem pre₂.1 m₂in, trivial⟩
  -- The narrowed regions hold the descriptors and the stack arguments.
  have inN : ∀ x r, r ∈ (narrowed s₂).rd → r.Contains x 1 → m₂ x = s₂.mem x :=
    fun x r hr hc => m₂in x ⟨r, List.mem_append_left _ hr, hc⟩
  have hp' : gatherPub (narrowed s₁) ((narrowed s₂).withMem m₂) := by
    have argIn : argR s₂ ∈ (narrowed s₂).rd := by rw [narrowed_rd q₂]; simp
    have dsIn : dsR s₂ ∈ (narrowed s₂).rd := by rw [narrowed_rd q₂]; simp
    have sa : ∀ i < 3, stackArg ((narrowed s₂).withMem m₂) i = stackArg s₂ i := by
      intro i hi
      simp only [stackArg, State.withMem_mem, stackArgAddr, State.withMem_sp, narrowed, State.withRegions_sp]
      refine Mem.readW_congr fun j hj => inN _ _ argIn ?_
      simp only [argR, stackArgAddr, Offset.add_ofNat_add_ofNat, Nat.mul_zero]
      have hj' : j < 8 := by simpa using hj
      exact Gather.contains_off (p := s₂.sp) (d := 8 * i + j) (n := 1) (e := 0) (k := 24) (by omega) (by omega)
        (by omega)
    refine ⟨q0, q1, q2, q3, q4, q5, q6, q7, qsp, qdit, by rw [sa 0 (by decide)]; exact a0,
      by rw [sa 1 (by decide)]; exact a1, by rw [sa 2 (by decide)]; exact a2, fun j hj => ?_⟩
    simp only [State.withMem_mem, narrowed, State.withRegions_mem]
    change s₁.mem (Src s₁ + BitVec.ofNat 64 j) = m₂ (Src s₁ + BitVec.ofNat 64 j)
    rw [hdesc j hj]
    refine (inN _ _ dsIn ?_).symm
    simp only [dsR, Src, Cnt, ← q6, ← q7]
    have hj' : j < Cnt s₁ * 16 := hj
    exact Offset.contains_base _ hj' (by have := L₁.ods; omega)
  have ho' : Outside 0 (narrowed s₁) ((narrowed s₂).withMem m₂) := by
    refine ⟨nrd.symm, nwr.symm, hg, hx0, hsp, hc, hnf, hzf, hvf, hdit, hvv, fun x hx => ?_⟩
    simp only [State.withMem_mem, m₂, mergeOn]
    split
    · rfl
    · rename_i hX
      -- Outside the narrowed regions and not in the context: outside every region.
      have hk : ¬ (kR s₁).Contains x 1 := fun hk => hX ⟨hk, hx⟩
      refine hm x fun r hr hc => ?_
      rw [q₁.1, q₁.2.1] at hr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
        List.singleton_append, false_or] at hr
      rcases hr with rfl | hr'
      · exact hk hc
      · refine hx r ?_ hc
        rw [narrowed_rd q₁]
        simp only [narrowed, State.withRegions_wr, q₁.2.1, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.cons_append, List.singleton_append, false_or]
        rcases hr' with h | h | h | (h | h) | h | h <;> simp [h]
  have hA : Unreached X 2592 (narrowed s₂) := by
    refine ⟨fun r hr x hc hX => hX.2 r (by rw [← nrd, ← nwr]; exact hr) hc, ?_, fun x hx hX => ?_⟩
    · have := L₂.w₁
      simp only [narrowed, State.withRegions_sp]; omega
    · have hs := stk2592_sub s₂.sp x (by simpa [narrowed, below] using hx)
      have bk : (stkR s₂).Disjoint (kR s₂) := L₂.bk
      refine bk x hs ?_
      simp only [kR, K, ← q0]; exact hX.1
  obtain ⟨m', am', out⟩ := NoResidue.unreached hr hd' ⟨narrowed_pre q₁ |>.1, trivial⟩ h₂ hp' ho' hu hA ez₁ ez₂
  have zr₁ := Exec.rdwr ez₁
  refine ⟨by simp only [State.withRegions_rd, hrd], by simp only [State.withRegions_wr, hwr],
    out.2.2.1, out.2.2.2.1, out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1, out.2.2.2.2.2.2.2.1,
    out.2.2.2.2.2.2.2.2.1, out.2.2.2.2.2.2.2.2.2.1, out.2.2.2.2.2.2.2.2.2.2.1, fun x hx => ?_⟩
  simp only [State.withRegions_mem, State.withRegions_rd, State.withRegions_wr] at hx ⊢
  have hX : ¬ X x := fun h => hx _ (by rw [q₁.1]; simp) h.1
  have hn : ∀ r ∈ z₁.rd ++ z₁.wr, ¬ r.Contains x 1 := by
    rw [zr₁.1, zr₁.2.1, narrowed_rd q₁]
    intro r hr hc
    simp only [narrowed, State.withRegions_wr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.cons_append, List.singleton_append, false_or] at hr
    rcases hr with (rfl | h) | h
    · exact hx _ (by rw [q₁.1]; simp) (Region.sub_prefix (show Gather.CtxSpec.plain.len ≤ 392 by decide) x hc)
    · refine hx r ?_ hc
      rw [q₁.1]
      simp only [List.mem_append, List.mem_cons, List.cons_append, List.singleton_append]
      rcases h with h | h | h | (h | h) <;> simp [h]
  rw [out.2.2.2.2.2.2.2.2.2.2.2 x hn, State.withMem_mem]
  exact (am' x hX).symm

end

section

/-! ## `vg_aes_gcm_seal_gather_prepared` on AArch64, as emitted

Untrusted: everything here is checked by Lean. The guard (`GatherCopy.guard`)
loads `len` and shifts it: a record of 1024 bytes or more goes to the general
path (`long_verified`, `long_noResidue`), a shorter one to the copy
(`copySeal_verified`, `copySeal_noResidue`). The guard writes only `x9`, from
the public length, so both runs take the same path, from states that still
agree (`Verified.entryBranch`, `Scrub.noResidue_entryBranch`).
-/
set_option linter.unusedSimpArgs false


open VG VG.AArch64 VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.GatherCopy
open VG.Proof.AesGcm.AArch64.Gather (stackArgs_three)

/-- The guard's state: `x9` holds `len / 1024`. -/
abbrev guarded (s : State) : State :=
  (s.write .x .x9 (s.mem.read (s.sp + BitVec.ofNat 64 8) 8)).write .x .x9
    ((s.mem.read (s.sp + BitVec.ofNat 64 8) 8) >>> 10)

theorem guard_run (s : State) (h : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 8) 8) :
    execBlock isa guard s = some (guarded s, [.addr (s.sp + BitVec.ofNat 64 8)]) := by
  simp only [GatherCopy.guard, execBlock, isa, exec, State.load, h, ↓reduceIte, Nat.reduceMod, Nat.reduceLT, and_self,
    Option.map_some, addrs, List.map_cons, List.map_nil, List.nil_append, List.append_nil, BitVec.setWidth_eq,
    Size.bits, State.read, State.write]

theorem guarded_gpr (s : State) {r : Reg} (h : r ≠ .x9) : (guarded s).gpr r = s.gpr r := by
  simp [guarded, State.write, h]

@[simp] theorem guarded_mem (s : State) : (guarded s).mem = s.mem := rfl
@[simp] theorem guarded_sp (s : State) : (guarded s).sp = s.sp := rfl
@[simp] theorem guarded_rd (s : State) : (guarded s).rd = s.rd := rfl
@[simp] theorem guarded_wr (s : State) : (guarded s).wr = s.wr := rfl
@[simp] theorem guarded_dit (s : State) : (guarded s).dit = s.dit := rfl
theorem guarded_stackArg (s : State) (i : Nat) : stackArg (guarded s) i = stackArg s i := rfl
theorem guarded_stackArgAddr (s : State) (i : Nat) : stackArgAddr (guarded s) i = stackArgAddr s i := rfl

theorem not9 : ∀ r ∈ argRegs, r ≠ .x9 := by decide
theorem not9p : ∀ r ∈ preserved, r ≠ .x9 := by decide

/-- Whether the record goes to the general path. -/
abbrev isLong (s : State) : Bool := (stackArg s 1 >>> 10) != 0

theorem guard_eval (s : State) : eval (.nonzero .x .x9) (guarded s) = some (isLong s) := by
  simp [guarded, eval, State.write, State.read, isLong, stackArg, stackArgAddr, Mem.readW]

theorem arg1_in {s : State} (h : specContract.pre s) : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 8) 8 := by
  have q := copyPre_of_spec h
  refine ⟨Gather.argR s, List.mem_append_left _ (by rw [q.1]; simp), ?_⟩
  simp only [Gather.argR, stackArgAddr, Nat.mul_zero]
  exact Gather.contains_off (p := s.sp) (d := 8) (n := 8) (e := 0) (k := 24) (by omega) (by omega) (by omega)

/-- The guard keeps what the contract reads. -/
theorem guard_pre {s : State} (h : specContract.pre s) : specContract.pre (guarded s) := by
  have g : ∀ r ∈ argRegs, (guarded s).gpr r = s.gpr r := fun r hr => guarded_gpr s (not9 r hr)
  sig_pre [specContract, Spec.Gcm.sealGatherPreparedContract, Spec.Gcm.sealGatherPreparedSig,
    Spec.Gcm.sealGatherPreparedPre, Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow,
    AArch64.abi, AArch64.argRegs, stackArgs_three, List.append_eq] at h ⊢
  have e : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7], (guarded s).gpr r = s.gpr r := g
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := e
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, guarded_stackArg, guarded_stackArgAddr, guarded_mem, guarded_sp,
    guarded_rd, guarded_wr] at h ⊢
  exact h

theorem guard_post {s s' : State} (h : specContract.post (guarded s) s') : specContract.post s s' := by
  have e : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7], (guarded s).gpr r = s.gpr r :=
    fun r hr => guarded_gpr s (not9 r hr)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := e
  sig_post [specContract, Spec.Gcm.sealGatherPreparedContract, Spec.Gcm.sealGatherPreparedSig,
    Spec.Gcm.sealGatherPost, Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow,
    AArch64.abi, AArch64.argRegs, stackArgs_three, List.append_eq] at h ⊢
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, guarded_stackArg, guarded_stackArgAddr, guarded_mem, guarded_sp] at h ⊢
  exact h

theorem guard_abi {s s' : State} (h : AArch64.target.abiPreserved (guarded s) s') :
    AArch64.target.abiPreserved s s' :=
  ⟨fun r hr => by rw [h.1 r hr, guarded_gpr s (not9p r hr)], h.2.1, h.2.2⟩

theorem guard_pub {s₁ s₂ : State} (h : specContract.pub s₁ s₂) : specContract.pub (guarded s₁) (guarded s₂) := by
  have e₁ : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7], (guarded s₁).gpr r = s₁.gpr r :=
    fun r hr => guarded_gpr s₁ (not9 r hr)
  have e₂ : ∀ r ∈ [Reg.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7], (guarded s₂).gpr r = s₂.gpr r :=
    fun r hr => guarded_gpr s₂ (not9 r hr)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e₁ e₂
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := e₁
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := e₂
  sig_pub_keep [specContract, Spec.Gcm.sealGatherPreparedContract, Spec.Gcm.sealGatherPreparedSig,
    Spec.Gcm.sealGatherPreparedPre, Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow,
    AArch64.abi, AArch64.argRegs, stackArgs_three, List.append_eq] at h
  sig_pub [specContract, Spec.Gcm.sealGatherPreparedContract, Spec.Gcm.sealGatherPreparedSig,
    Spec.Gcm.sealGatherPreparedPre, Spec.Gcm.Layout.words, Spec.Gcm.Layout.narrow,
    AArch64.abi, AArch64.argRegs, stackArgs_three, List.append_eq]
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, g0, g1, g2, g3, g4, g5, g6, g7, guarded_stackArg, guarded_stackArgAddr,
    guarded_mem, guarded_sp, guarded_dit] at h ⊢
  exact h

theorem guarded_outside {s₁ s₂ : State} (ho : Outside 0 s₁ s₂) (ha : stackArg s₁ 1 = stackArg s₂ 1) :
    Outside 0 (guarded s₁) (guarded s₂) := by
  obtain ⟨hrd, hwr, hg, hx0, hsp, hc, hnf, hzf, hvf, hdit, hvv, hm⟩ := ho
  have h9 : s₁.mem.read (s₁.sp + BitVec.ofNat 64 8) 8 = s₂.mem.read (s₂.sp + BitVec.ofNat 64 8) 8 := by
    simpa [stackArg, stackArgAddr, Mem.readW] using ha
  refine ⟨hrd, hwr, fun r hr => ?_, ?_, hsp, hc, hnf, hzf, hvf, hdit, hvv, hm⟩
  · by_cases h : r = .x9
    · subst h; simp [guarded, State.write, h9]
    · rw [guarded_gpr _ h, guarded_gpr _ h]; exact hg r hr
  · rw [guarded_gpr _ (by decide), guarded_gpr _ (by decide)]; exact hx0

theorem guard_hb {k₁ k₂ : Contract isa} (h₁ : ∀ s, specContract.pre s → k₁.pre s)
    (h₂ : ∀ s, specContract.pre s → k₂.pre s)
    (q₁ : ∀ s s', k₁.post s s' → specContract.post s s') (q₂ : ∀ s s', k₂.post s s' → specContract.post s s') :
    ∀ s, specContract.pre s → ∃ u, execBlock isa GatherCopy.guard s = some (u, [.addr (s.sp + BitVec.ofNat 64 8)]) ∧
      isa.eval (.nonzero .x .x9) u = some (isLong s) ∧
      (isLong s = true → k₁.pre u ∧
        ∀ s', AArch64.target.abiPreserved u s' → k₁.post u s' → AArch64.target.abiPreserved s s' ∧ specContract.post s s') ∧
      (isLong s = false → k₂.pre u ∧
        ∀ s', AArch64.target.abiPreserved u s' → k₂.post u s' → AArch64.target.abiPreserved s s' ∧ specContract.post s s') :=
  fun s hs => ⟨guarded s, guard_run s (arg1_in hs), guard_eval s,
    fun _ => ⟨h₁ _ (guard_pre hs), fun _ a q => ⟨guard_abi a, guard_post (q₁ _ _ q)⟩⟩,
    fun _ => ⟨h₂ _ (guard_pre hs), fun _ a q => ⟨guard_abi a, guard_post (q₂ _ _ q)⟩⟩⟩

/-- The depth and indirect calls of the callee, `vg_aes_gcm_seal_contiguous_prepared`. -/
theorem contiguous_facts (g : GcmVariant) :
    16 * (contiguous g.calls GhashWithImpl.aes.fn).code.aarch64Depth ≤ 2672 ∧
      Scrub.inames (contiguous g.calls GhashWithImpl.aes.fn).code = [] := by
  obtain ⟨hic, hd⟩ := PreparedPw.select_facts (Contiguous.backendFacts g.impl GhashWithImpl.aes)
  rw [show g.calls = g.impl.calls from rfl]
  simp only [contiguous, Prepare.sealContiguousPrepared, Impl.StackScratch.AArch64.withPtrArg, Code.aarch64Depth,
    AArch64.Instr.frameUnits, Scrub.inames, Impl.StackScratch.AArch64.setPtrArgs, ← Nat.mul_max_mul_left,
    Nat.max_le] at hd hic ⊢
  exact ⟨by omega, by simpa using hic⟩

open VG.Proof.AesGcm.AArch64 in
/-- `vg_aes_gcm_seal_gather_prepared`, as emitted, cleanup included. -/
theorem sealGatherPrepared_scrubbed (g : GcmVariant) :
    VerifiedScrubbed AArch64.target (sealGatherPrepared g.calls GhashWithImpl.aes.fn)
      (Spec.Gcm.sealGatherPreparedContract AArch64.abi 2704 .narrow) 0 := by
  have hS := PreparedPw.sealContiguousPrepared_scrubbed g
  obtain ⟨hd, hi⟩ := contiguous_facts g
  have hv : Verified target (contiguous g.calls GhashWithImpl.aes.fn).code calleeContract := hS.verified
  have hr : NoResidue (contiguous g.calls GhashWithImpl.aes.fn).code calleeContract 0 := hS.noResidue
  have cV := copySeal_verified _ hv hd
  have cR := copySeal_noResidue _ hv hr hd hi
  have lV := long_verified g.impl
  have lR := long_noResidue g.impl
  refine ⟨Verified.entryBranch (p := isLong) (fun s => [.addr (s.sp + BitVec.ofNat 64 8)]) lV cV
      (guard_hb (fun _ h => h) (fun _ h => h) (fun _ _ q => q) (fun _ _ q => q))
      (fun s s' u u' hs hs' hq e e' => ?_) copySat_pre,
    Scrub.noResidue_entryBranch (p := isLong) lR cR (fun s u t hs e => ?_)
      (fun s s' u u' t t' hs hs' hq ho e e' => ?_), fun ty _ h => by cases ty <;> cases h⟩
  · rw [guard_run s (arg1_in hs)] at e
    rw [guard_run s' (arg1_in hs')] at e'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e')
    obtain ⟨-, -, -, -, -, -, -, -, qsp, -, -, a1, -, -⟩ := gatherPub_of hq
    exact ⟨by rw [qsp], by simp only [isLong, a1], fun _ => guard_pub hq, fun _ => guard_pub hq⟩
  · rw [guard_run s (arg1_in hs)] at e
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨guard_eval s, fun _ => guard_pre hs, fun _ => guard_pre hs⟩
  · rw [guard_run s (arg1_in hs)] at e
    rw [guard_run s' (arg1_in hs')] at e'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e')
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, a1, -, -⟩ := gatherPub_of hq
    exact ⟨by simp only [isLong, a1], guarded_outside ho a1, fun _ => guard_pub hq, fun _ => guard_pub hq⟩

end

end VG.Proof.AesGcm.AArch64.GatherCopy
