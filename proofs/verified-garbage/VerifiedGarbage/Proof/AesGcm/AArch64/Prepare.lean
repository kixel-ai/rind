module

public import VerifiedGarbage.Impl.AesGcm.AArch64.Prepare
public import VerifiedGarbage.Spec.Gcm.Prepared
public import VerifiedGarbage.Proof.Gcm.Powers8
public import VerifiedGarbage.TCB.AArch64.Target
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.TCB.AArch64.Residue
import VerifiedGarbage.Proof.Framework.AArch64.ResidueTaint
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.AesGcm.AArch64.GhashImpls
meta import VerifiedGarbage.Impl.AesGcm.AArch64.Prepare
meta import VerifiedGarbage.Impl.AesGcm.AArch64.Fn
meta import VerifiedGarbage.Impl.Gcm.AArch64.Fn
meta import VerifiedGarbage.Proof.Framework.AArch64.ResidueTaint
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# AES-GCM on AArch64: `vg_aes_gcm_prepare`

`Impl.AesGcm.AArch64.Prepare.prepare kp`: `head` stores the count 8 at byte
384 of the 392-byte context in `x0` (AArch64's layout, `Layout.narrow`) and
points `x1` at its byte 256, then
`kp`, code of `vg_aes_gcm_store_powers` (`storePowersContract`), runs as that
function on the first 256 bytes and the 128 after them (`WP.inline`), which
it reads and writes: it writes the first 8 prepared powers there and nothing
else, so the context is prepared with the count 8 (`prepareContract`).

The count stored in `head` is the one access before `kp`'s, at an address of
the public pointer, so two runs from the same pointer leak the same, and `kp`
runs from the narrowed states as it does from the whole one (`Exec.det`), so
its trace is that of its own constant-time proof.
-/

@[expose] public section

namespace VG.Proof.AesGcm.AArch64.Prepare

open VG VG.AArch64
open VG.Impl.AesGcm.AArch64.Prepare (head prepare)

/-- `vg_aes_gcm_prepare`'s contract on the registers. -/
def prepareAArch64 : Contract isa where
  pre s := s.rd = [] ∧ s.wr = [⟨s.gpr .x0, 392⟩] ∧ (s.gpr .x0).toNat + 392 ≤ 2 ^ 64
  post s s' :=
    Spec.Aes.bytesAt s'.mem (s.gpr .x0) 256 = Spec.Aes.bytesAt s.mem (s.gpr .x0) 256 ∧
      Spec.Gcm.PreparedRepr s'.mem (s.gpr .x0) .narrow ∧
      (Spec.Gcm.powerCount s'.mem (s.gpr .x0) .narrow = 0 ∨ Spec.Gcm.powerCount s'.mem (s.gpr .x0) .narrow = 8 ∨
        Spec.Gcm.powerCount s'.mem (s.gpr .x0) .narrow = 16 ∨
        Spec.Gcm.powerCount s'.mem (s.gpr .x0) .narrow = 48) ∧
      Spec.Gcm.powerCount s'.mem (s.gpr .x0) .narrow ≤ 8 ∧
      Spec.Aes.bytesAt s'.mem (s.gpr .x0 + BitVec.ofNat 64 (Spec.Gcm.wipePreparedLen s'.mem (s.gpr .x0) .narrow))
          (384 - Spec.Gcm.wipePreparedLen s'.mem (s.gpr .x0) .narrow) =
        Spec.Aes.bytesAt s.mem (s.gpr .x0 + BitVec.ofNat 64 (Spec.Gcm.wipePreparedLen s'.mem (s.gpr .x0) .narrow))
          (384 - Spec.Gcm.wipePreparedLen s'.mem (s.gpr .x0) .narrow)
  pub s₁ s₂ := s₁.sp = s₂.sp ∧ s₁.dit = s₂.dit ∧ s₁.gpr .x0 = s₂.gpr .x0

/-- The regions `kp` runs in: the key context it reads and the powers it
writes, the first 256 bytes of the context and the 128 after them. -/
def ctxR (s : State) : List Region := [⟨s.gpr .x0, 256⟩]
def pwR (s : State) : List Region := [⟨s.gpr .x0 + 256, 128⟩]

/-- What `head` leaves: the count stored, `x1` at the powers, `x9` the count,
and nothing else changed. -/
structure HeadRan (s u : State) : Prop where
  g : ∀ r, r ≠ .x1 → r ≠ .x9 → u.gpr r = s.gpr r
  x1 : u.gpr .x1 = s.gpr .x0 + 256
  mem : u.mem = s.mem.writeW (s.gpr .x0 + BitVec.ofNat 64 384) (8 : BitVec 64)
  sp : u.sp = s.sp
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  v : u.v = s.v

/-- The state `head` leaves. -/
def headState (s : State) : State :=
  ({ s.write .x .x9 8 with mem := s.mem.writeW (s.gpr .x0 + BitVec.ofNat 64 384) (8 : BitVec 64) } : State).write
    .x .x1 (s.gpr .x0 + 256)

theorem head_run (s : State) (h : InRegions s.wr (s.gpr .x0 + BitVec.ofNat 64 384) 8) :
    execBlock isa head s = some (headState s, [.addr (s.gpr .x0 + BitVec.ofNat 64 384)]) := by
  have e1 : exec (.movz .x .x9 8 0) s = some (s.write .x .x9 8) := by simp [reduceExec]; rfl
  have e2 : exec (.str .x .x9 .x0 384) (s.write .x .x9 8) =
      some { s.write .x .x9 8 with mem := s.mem.writeW (s.gpr .x0 + BitVec.ofNat 64 384) (8 : BitVec 64) } := by
    rw [exec_str_x (by decide) (by simpa [State.write] using h)]
    simp [State.write]
  have e3 : exec (.addImm .x .x1 .x0 256)
      { s.write .x .x9 8 with mem := s.mem.writeW (s.gpr .x0 + BitVec.ofNat 64 384) (8 : BitVec 64) } =
      some (headState s) := by
    simp only [reduceExec, ↓reduceIte, Nat.reduceLT, headState]
    simp [State.write, State.read, Size.bits]
  simp only [head, execBlock, e1, e2, e3, Option.map_some]
  simp [addrs, State.write]

theorem head_ran (s : State) : HeadRan s (headState s) :=
  ⟨fun r h1 h9 => by simp [headState, State.write, h1, h9], by simp [headState, State.write],
    by simp [headState, State.write], rfl, rfl, rfl, rfl⟩

theorem bytesAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, (⟨p, n⟩ : Region).Disjoint r) (hn : n ≤ 2 ^ 64) :
    Spec.Aes.bytesAt m' p n = Spec.Aes.bytesAt m p n := by
  simp only [Spec.Aes.bytesAt]
  apply List.map_congr_left
  intro i hi
  exact hf.bytes (R := ⟨p, n⟩) hd hn (List.mem_range.mp hi)

/-- `p + 256`, the place of the powers, at an offset of the context. -/
theorem pw_eq (p : Addr) : p + 256 = p + BitVec.ofNat 64 256 := rfl

theorem add_off (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem pw_toNat {p : Addr} (h : p.toNat + 392 ≤ 2 ^ 64) : (p + 256).toNat = p.toNat + 256 := by
  have e : (256 : BitVec 64).toNat = 256 := rfl
  rw [BitVec.toNat_add, e, Nat.mod_eq_of_lt (by omega_using [h])]

/-- What `prepare kp` leaves, from what `kp` leaves after `head`. -/
theorem post_of {s s' : State} (hu : HeadRan s (headState s)) (ha : abiPreserved (headState s) s')
    (hf : Frame (pwR s) (headState s).mem s'.mem)
    (hp : (Proof.Gcm.storePowersContract abi).post ((headState s).withRegions (ctxR s) (pwR s))
        (s'.withRegions (ctxR s) (pwR s))) :
    abiPreserved s s' ∧ prepareAArch64.post s s' := by
  sig_post [Proof.Gcm.storePowersContract, Proof.Gcm.storePowersSig, Proof.Gcm.storePowersParam,
    Proof.Gcm.storePowersPost, AArch64.abi, AArch64.argRegs] at hp
  rw [← hu.mem] at hp
  have fr₀ : Frame [⟨s.gpr .x0 + BitVec.ofNat 64 384, 8⟩] s.mem (headState s).mem := by
    rw [hu.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have dj (d n : Nat) (h : d + n ≤ 256 ∨ 384 ≤ d) (hn : d + n ≤ 392) :
      ∀ r ∈ pwR s, (⟨s.gpr .x0 + BitVec.ofNat 64 d, n⟩ : Region).Disjoint r := fun r hr => by
    simp only [pwR, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; rw [pw_eq]
    exact Offset.disjoint _ (e := 256) (k := 128) h (by omega_using [hn]) (by omega_using [])
  have dj₀ (d n : Nat) (h : d + n ≤ 384) :
      ∀ r ∈ [(⟨s.gpr .x0 + BitVec.ofNat 64 384, 8⟩ : Region)], (⟨s.gpr .x0 + BitVec.ofNat 64 d, n⟩ : Region).Disjoint r :=
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      exact Offset.disjoint _ (e := 384) (k := 8) (.inl h) (by omega_using [h]) (by decide)
  have hc8 : Spec.Gcm.powerCount s'.mem (s.gpr .x0) .narrow = 8 := by
    have r₁ := hf.readW (r := ⟨s.gpr .x0 + BitVec.ofNat 64 384, 8⟩) (a := s.gpr .x0 + BitVec.ofNat 64 384)
      (w := 64) (Region.contains_self _ _) (dj 384 8 (.inr (by decide)) (by decide)) (by decide)
    show (s'.mem.readW (s.gpr .x0 + BitVec.ofNat 64 384) 64).toNat = 8
    rw [r₁, hu.mem, Mem.readW_writeW_self64]
    rfl
  have hH : Spec.Gcm.ctxH s'.mem (s.gpr .x0) = Spec.Gcm.ctxH (headState s).mem (s.gpr .x0) := by
    simp only [Spec.Gcm.ctxH, Spec.Gcm.blockAt]
    rw [show (s.gpr .x0 + 240 : Addr) = s.gpr .x0 + BitVec.ofNat 64 240 from rfl,
      bytesAt_frame hf (dj 240 16 (.inl (by decide)) (by decide)) (by decide)]
  refine ⟨⟨fun r hr => ?_, by rw [ha.2.1, hu.sp], fun r hr => by rw [ha.2.2 r hr, hu.v]⟩, ?_, ?_, .inr (.inl hc8),
    by rw [hc8], ?_⟩
  · rw [ha.1 r hr, hu.g r (by rintro rfl; simp [preserved] at hr) (by rintro rfl; simp [preserved] at hr)]
  · have e := bytesAt_frame hf (p := s.gpr .x0 + BitVec.ofNat 64 0) (dj 0 256 (.inl (by decide)) (by decide)) (by decide)
    have e₀ := bytesAt_frame fr₀ (p := s.gpr .x0 + BitVec.ofNat 64 0) (dj₀ 0 256 (by decide)) (by decide)
    rw [show s.gpr .x0 + BitVec.ofNat 64 0 = s.gpr .x0 from BitVec.add_zero _] at e e₀
    exact e.trans e₀
  · refine ⟨fun _ k hk => ?_, fun h => absurd (hc8 ▸ h) (by decide), fun h => absurd (hc8 ▸ h) (by decide),
      fun c hcn => ?_⟩
    swap
    · obtain rfl : 8 = c := Option.some.inj hcn
      exact hc8
    obtain ⟨p0, p1⟩ := hp k hk
    rw [pw_eq, add_off] at p0 p1
    rw [show 256 + (16 + 32 * k) = 272 + 32 * k by omega_using []] at p1
    rw [hH]
    exact ⟨p0, p1⟩
  · have hl : Spec.Gcm.wipePreparedLen s'.mem (s.gpr .x0) .narrow = 384 := by
      simp only [Spec.Gcm.wipePreparedLen, hc8]; rfl
    rw [hl]
    rfl

theorem head_in {s : State} (hs : prepareAArch64.pre s) :
    InRegions s.wr (s.gpr .x0 + BitVec.ofNat 64 384) 8 := by
  rw [hs.2.1]; exact ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by decide) (by decide)⟩

/-- After `head`, narrowed to the key context and the powers' place, a state
of `vg_aes_gcm_store_powers`'s contract. -/
theorem narrow_pre {s : State} (hs : prepareAArch64.pre s) :
    (Proof.Gcm.storePowersContract abi).pre ((headState s).withRegions (ctxR s) (pwR s)) := by
  have hpw := pw_toNat hs.2.2
  sig_pre [Proof.Gcm.storePowersContract, Proof.Gcm.storePowersSig, Proof.Gcm.storePowersParam,
    Proof.Gcm.storePowersPost, AArch64.abi, AArch64.argRegs]
  refine ⟨rfl, rfl, ?_, by omega_using [hs.2.2], by omega_using [hs.2.2, hpw]⟩
  rw [pw_eq]; exact Offset.base_disjoint _ (by decide) (by omega_using [])

theorem narrow_covers {s : State} (hs : prepareAArch64.pre s) :
    Covers (ctxR s ++ pwR s) ((headState s).rd ++ (headState s).wr) := by
  have hu := head_ran s
  rw [hu.rd, hu.wr, hs.1, hs.2.1]
  refine Covers.of_sub fun r hr => ?_
  simp only [ctxR, pwR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨_, List.mem_singleton_self _, 0, by simp, by dsimp only; decide⟩
  · exact ⟨_, List.mem_singleton_self _, 256, by rw [pw_eq], by dsimp only; decide⟩

theorem narrow_covers_w {s : State} (hs : prepareAArch64.pre s) : Covers (pwR s) (headState s).wr := by
  rw [(head_ran s).wr, hs.2.1]
  refine Covers.of_sub fun r hr => ?_
  simp only [pwR, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  exact ⟨_, List.mem_singleton_self _, 256, by rw [pw_eq], by dsimp only; decide⟩

/-- `prepare kp`, for `kp` code of `vg_aes_gcm_store_powers` without calls,
prepares the context with the count 8. -/
theorem prepare_correct {kp : Prog isa} (hv : Verified target kp (Proof.Gcm.storePowersContract abi))
    (hnc : kp.noCalls = true) (s : State) (hs : prepareAArch64.pre s) :
    ∃ t s', Exec isa (prepare kp) s t s' ∧ abiPreserved s s' ∧ prepareAArch64.post s s' := by
  have hu := head_ran s
  obtain ⟨t, s', he, hq⟩ := WP.inline (Q := fun s' => abiPreserved s s' ∧ prepareAArch64.post s s') hv.1
    (narrow_pre hs) (narrow_covers hs) (narrow_covers_w hs)
    (fun s' _ _ ha hf _ hp => post_of hu ha hf hp) hnc
  exact ⟨_, s', .seq (.block (head_run s (head_in hs))) he, hq⟩

/-- `kp` from the state `head` leaves runs as from it narrowed: with the
trace of the narrowed run. -/
theorem kp_trace {kp : Prog isa} (hv : Verified target kp (Proof.Gcm.storePowersContract abi))
    {s s₁ : State} {t : List Leak} (hs : prepareAArch64.pre s) (he : Exec isa kp (headState s) t s₁) :
    ∃ s₂, Exec isa kp ((headState s).withRegions (ctxR s) (pwR s)) t s₂ := by
  obtain ⟨t', s₂, he', -⟩ := hv.1 _ (narrow_pre hs)
  have hw := Exec.widen he' (rd := (headState s).rd) (wr := (headState s).wr)
    (by simpa using narrow_covers hs) (by simpa using narrow_covers_w hs)
  simp only [State.withRegions_withRegions, State.withRegions_self] at hw
  obtain ⟨rfl, -⟩ := Exec.det he hw
  exact ⟨s₂, he'⟩

/-- Two runs of `prepare kp` with the same pointer leak the same. -/
theorem prepare_ct {kp : Prog isa} (hv : Verified target kp (Proof.Gcm.storePowersContract abi)) :
    ConstantTime isa prepareAArch64.pre prepareAArch64.pub (prepare kp) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hq e₁ e₂
  cases e₁ with
  | seq b₁ k₁ =>
    cases e₂ with
    | seq b₂ k₂ =>
      cases b₁ with
      | block r₁ =>
        cases b₂ with
        | block r₂ =>
          rw [head_run s₁ (head_in h₁)] at r₁
          rw [head_run s₂ (head_in h₂)] at r₂
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj r₁)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj r₂)
          obtain ⟨_, n₁⟩ := kp_trace hv h₁ k₁
          obtain ⟨_, n₂⟩ := kp_trace hv h₂ k₂
          have hp : (Proof.Gcm.storePowersContract abi).pub ((headState s₁).withRegions (ctxR s₁) (pwR s₁))
              ((headState s₂).withRegions (ctxR s₂) (pwR s₂)) := by
            sig_pub [Proof.Gcm.storePowersContract, Proof.Gcm.storePowersSig, Proof.Gcm.storePowersParam,
              Proof.Gcm.storePowersPost, AArch64.abi, AArch64.argRegs]
            exact ⟨hq.1, hq.2.1, hq.2.2, by rw [hq.2.2]⟩
          rw [hv.2.1 _ _ _ _ _ _ (narrow_pre h₁) (narrow_pre h₂) hp n₁ n₂, hq.2.2]

/-- A state meeting `prepareAArch64`'s precondition. -/
def satP : State where
  gpr r := if r = .x0 then 0x1000 else 0
  sp := 0x5000
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 392⟩]

theorem prepare_verified {kp : Prog isa} (hv : Verified target kp (Proof.Gcm.storePowersContract abi))
    (hnc : kp.noCalls = true) : Verified target (prepare kp) (Spec.Gcm.prepareContract abi 0 .narrow) :=
  Verified.of_correct (prepare_correct hv hnc) (prepare_ct hv) (by
    sig_implies [Spec.Gcm.prepareContract, Spec.Gcm.prepareSig, Spec.Gcm.preparePost, prepareAArch64,
      Spec.Gcm.Layout.words, Spec.Gcm.Layout.countAt, Spec.Gcm.Layout.room, Spec.Gcm.Layout.narrow,
      AArch64.abi, AArch64.argRegs] [satP] using satP)

/-- `vg_aes_gcm_prepare` in the baseline ISA, as emitted. -/
theorem prepareBase_scrubbed :
    VerifiedScrubbed AArch64.target Impl.AesGcm.AArch64.Prepare.prepareBase
      (Spec.Gcm.prepareContract AArch64.abi 0 .narrow) 0 :=
  ⟨prepare_verified Proof.AesGcm.AArch64.storePowers_scrubbed.verified (by decide +kernel),
    VG.AArch64.RTaint.noResidue_of_check ⟨_, by taint_decide⟩ _, fun ty _ h => by cases ty <;> cases h⟩

/-- `vg_aes_gcm_prepare_aes`, with PMULL, as emitted. -/
theorem prepareAes_scrubbed :
    VerifiedScrubbed AArch64.target Impl.AesGcm.AArch64.Prepare.prepareAes
      (Spec.Gcm.prepareContract AArch64.abi 0 .narrow) 0 :=
  ⟨prepare_verified Proof.AesGcm.AArch64.storePowersAes_scrubbed.verified (by decide +kernel),
    VG.AArch64.RTaint.noResidue_of_check ⟨_, by taint_decide⟩ _, fun ty _ h => by cases ty <;> cases h⟩

end VG.Proof.AesGcm.AArch64.Prepare
