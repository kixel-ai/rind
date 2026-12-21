module
import all ArmPilot.Scope
import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import Rind.Aarch64.RindRoutines
public import Rind.Aarch64.AesBlock
public import Rind.Aarch64.SailRun

/-! # AES single-block kernels through RET -/

@[expose] public section
namespace ArmPilot.Routine
open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 Rind.AArch64.AesBlock rind.aarch64.asm rind.aarch64.aesBlock rind.aarch64.taint

variable {im : Image} {p : Addr}

def AesBlockPre (dec : Bool) (n : Nat) (s : S) : Prop :=
  ∃ x rk, rk.length = n + 1 ∧ Keys s rk ∧
    s.vg.load (s.vg.gpr .x0) 16 = some x ∧
    InRegions s.vg.wr (s.vg.gpr (dest dec)) 16

private def aesBlockProven (dec : Bool) (n : Nat) : Proven :=
  match dec, n with
  | false, 10 => proven[3]
  | true, 10 => proven[4]
  | false, 12 => proven[5]
  | true, 12 => proven[6]
  | false, 14 => proven[7]
  | true, 14 => proven[8]
  | _, _ => proven[0]

private theorem aesBlock_proven (dec : Bool) (n : Nat)
    (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    aesBlockProven dec n ∈ proven ∧ (aesBlockProven dec n).prog = AesBlock.prog dec n ∧
      callFree (aesBlockProven dec n).prog ∧ (aesBlockProven dec n).path ∉ pending ∧
      placed (aesBlockProven dec n).prog := by
  rcases hn with rfl | rfl | rfl <;> cases dec <;>
    exact ⟨List.getElem_mem _, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem aesBlock_run (dec : Bool) (n : Nat)
    (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    ∀ {s : S}, AesBlockPre dec n s →
      ∃ t tr, Exec rind.aarch64.asm.I (AesBlock.prog dec n) s tr t := by
  intro s ⟨x, rk, hl, hk, hx, hw⟩
  obtain ⟨t, tr, e, _⟩ := correct dec n hn s x rk hl hx hk hw
  exact ⟨t, tr, e⟩

private theorem ins_x30 {i : Ins} (hi : ∃ r p off, i = .vg (.ldrq r p off) ∨ ∃ r k, i = .vg (.vop (.aese r k)) ∨ i = .vg (.vop (.aesd r k)) ∨ i = .vg (.vop (.aesmc r r)) ∨ i = .vg (.vop (.aesimc r r)) ∨ i = .vg (.vop (.logic .eor r r k)) ∨ ∃ p, i = .vg (.strq r p 0)) {s t : S}
    (hx : Rind.AArch64.exec i s = some t) : t.vg.gpr .x30 = s.vg.gpr .x30 := by
  obtain ⟨r,p,off, eq | ⟨r,k,eq | eq | eq | eq | eq | ⟨p,eq⟩⟩⟩ := hi
  · subst i; simp [Rind.AArch64.exec, VG.AArch64.exec] at hx ⊢
    cases e : addr s.vg 16 p off <;> simp [e] at hx
    · obtain ⟨a, _, rfl⟩ := hx; rfl
  · subst i; simp [Rind.AArch64.exec, VG.AArch64.exec, VOp.eval] at hx ⊢; cases hx; rfl
  · subst i; simp [Rind.AArch64.exec, VG.AArch64.exec, VOp.eval] at hx ⊢; cases hx; rfl
  · subst i; simp [Rind.AArch64.exec, VG.AArch64.exec, VOp.eval] at hx ⊢; cases hx; rfl
  · subst i; simp [Rind.AArch64.exec, VG.AArch64.exec, VOp.eval] at hx ⊢; cases hx; rfl
  · subst i; simp [Rind.AArch64.exec, VG.AArch64.exec, VOp.eval] at hx ⊢; cases hx; rfl
  · subst i; simp [Rind.AArch64.exec, VG.AArch64.exec] at hx ⊢
    cases e : addr s.vg 16 p 0 <;> simp [e] at hx
    · obtain ⟨a, hs, rfl⟩ := hx
      simp [VG.AArch64.State.store] at hs
      rw [← hs.2]
private theorem block_x30 {is : List Ins} (hm : ∀ i ∈ is, ∃ r p off, i = .vg (.ldrq r p off) ∨ ∃ r k, i = .vg (.vop (.aese r k)) ∨ i = .vg (.vop (.aesd r k)) ∨ i = .vg (.vop (.aesmc r r)) ∨ i = .vg (.vop (.aesimc r r)) ∨ i = .vg (.vop (.logic .eor r r k)) ∨ ∃ p, i = .vg (.strq r p 0)) {s t : S} (h : ∃ tr, execBlock I is s = some (t,tr)) : t.vg.gpr .x30 = s.vg.gpr .x30 := by
  induction is generalizing s with
  | nil => obtain ⟨tr, h⟩ := h; simp [execBlock] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | cons i is ih =>
    obtain ⟨tr, h⟩ := h
    simp only [execBlock] at h
    cases e : Rind.AArch64.exec i s with
    | none => simp [e] at h
    | some u =>
      simp only [e, Option.map_eq_some_iff] at h
      obtain ⟨⟨z, trz⟩, h2, he⟩ := h
      have hz : z = t := congrArg Prod.fst he
      subst t
      have h1 : Rind.AArch64.exec i s = some u := e
      have hi := ins_x30 (hm i (by simp)) h1
      have hr := ih (fun j hj => hm j (by simp [hj])) ⟨trz, h2⟩
      exact hr.trans hi

private theorem vg_x30 {v : VG.AArch64.Instr} {s t : S} (hc : VG.AArch64.clobbers v .x30 = false)
    (h : Rind.AArch64.exec (.vg v) s = some t) : t.vg.gpr .x30 = s.vg.gpr .x30 := by
  simp only [Rind.AArch64.exec] at h
  cases e : VG.AArch64.exec v s.vg with
  | none => simp [e] at h
  | some g =>
    simp [e] at h
    obtain ⟨rfl, rfl⟩ := h
    exact VG.AArch64.exec_gpr hc e
private theorem stp_x30 {s t : S} (v w : VReg) (r : Reg) (o : Fin 64)
    (h : Rind.AArch64.exec (.stpQ v w r o) s = some t) : t.vg.gpr .x30 = s.vg.gpr .x30 := by
  simp only [Rind.AArch64.exec, stQ, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨g, ⟨a,h1,h2⟩, rfl⟩ := h
  simp [VG.AArch64.State.store] at h1 h2
  rw [← h2.2, ← h1.2]

def vgSafe (i : Ins) : Bool :=
  match i with
  | .vg v => VG.AArch64.clobbers v .x30 == false
  | .stpQ .. => true
  | _ => false

theorem block_vg_x30 {is : List Ins} (hc : ∀ i ∈ is, vgSafe i = true) {s t : S}
    (h : ∃ tr, execBlock I is s = some (t,tr)) : t.vg.gpr .x30 = s.vg.gpr .x30 := by
  induction is generalizing s with
  | nil => obtain ⟨tr,h⟩ := h; simp [execBlock] at h; obtain ⟨rfl,rfl⟩ := h; rfl
  | cons i is ih =>
    obtain ⟨tr,h⟩ := h
    simp only [execBlock] at h
    cases e : Rind.AArch64.exec i s with
    | none => simp [e] at h
    | some u =>
      simp only [e, Option.map_eq_some_iff] at h
      obtain ⟨⟨z,trz⟩, h2, he⟩ := h
      have hz : z = t := congrArg Prod.fst he
      subst t
      have hi : u.vg.gpr .x30 = s.vg.gpr .x30 := by
        cases i with
        | vg v =>
          have hc' := hc (.vg v) (by simp)
          exact vg_x30 (by simpa [vgSafe] using hc') e
        | stpQ v w r o =>
          have hc' := hc (.stpQ v w r o) (by simp)
          exact stp_x30 v w r o e
        | _ => simp [vgSafe] at hc
      have hr := ih (fun j hj => hc j (by simp [hj])) ⟨trz,h2⟩
      exact hr.trans hi

private theorem aesBlock_preservesX30 (dec : Bool) (n : Nat)
    (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    PreservesX30 (AesBlock.prog dec n) (AesBlockPre dec n) := by
  intro s t u pre run
  obtain ⟨x, rk, hl, hk, hx, hw⟩ := pre
  obtain ⟨_, _, canonical, _⟩ := correct dec n hn s x rk hl hx hk hw
  rw [(run.det canonical).2]
  cases canonical with
  | block h =>
    cases dec <;> rcases hn with rfl | rfl | rfl <;>
      exact block_x30 (by simp [AesBlock.prog, AesBlock.middle, AesBlock.key,
        AesBlock.roundOp, AesBlock.mix]) ⟨_, h⟩

private theorem aesBlock_ct (dec : Bool) (n : Nat)
    (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    ConstantTime I (AesBlockPre dec n) (Agree [] ⟨if dec then 3 else 7, false⟩)
      (AesBlock.prog dec n) := by
  intro s u t t' s' u' pre pre' pub run run'
  exact constant_time dec n hn s u t t' s' u' trivial trivial pub run run'

theorem aesBlock_returned (dec : Bool) (n : Nat)
    (hn : n = 10 ∨ n = 12 ∨ n = 14)
    (h : LoadedCode im (AesBlock.prog dec n) p) :
    Returned im (AesBlock.prog dec n) p (AesBlockPre dec n) := by
  obtain ⟨mem, prog, flat, ready, fits⟩ := aesBlock_proven dec n hn
  have := proven_loaded (Pre := AesBlockPre dec n) mem flat ready fits (prog ▸ h)
    (prog ▸ aesBlock_preservesX30 dec n hn)
  rwa [prog] at this

theorem aesBlock (dec : Bool) (n : Nat)
    (hn : n = 10 ∨ n = 12 ∨ n = 14)
    (h : LoadedCode im (AesBlock.prog dec n) p) :
    ReturnedConstant im (AesBlock.prog dec n) p (AesBlockPre dec n)
      (Agree [] ⟨if dec then 3 else 7, false⟩) :=
  (aesBlock_returned dec n hn h).constant (aesBlock_ct dec n hn)

theorem aesBlockSail {a b : Machine} {s u : S} (dec : Bool) (n : Nat)
    (hn : n = 10 ∨ n = 12 ∨ n = 14)
    (h : LoadedCode im (AesBlock.prog dec n) a.pc) (pc : b.pc = a.pc)
    (pre : AesBlockPre dec n s) (other : AesBlockPre dec n u)
    (pub : Agree [] ⟨if dec then 3 else 7, false⟩ s u)
    (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired im.Runs a b (fun _ => True) (fun _ => True) := by
  obtain ⟨v, tr, run⟩ := aesBlock_run dec n hn pre
  obtain ⟨w, tr', run'⟩ := aesBlock_run dec n hn other
  obtain ⟨pcs, data, x, y, path, path', rv, rw, lr, lr', log, log'⟩ :=
    aesBlock dec n hn (im := im.direct) ⟨h.plain, h.address⟩ pre other pub run run' rel rel' sym sym' rfl pc
  exact ⟨pcs, data, x, y, v, w, path.run, path'.run, rv, rw, trivial, trivial, lr, lr', log, log'⟩

end ArmPilot.Routine

@[expose] public section
namespace ArmPilot.Routine
open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 Rind.AArch64.AesBlock
  rind.aarch64.asm rind.aarch64.aesBlock rind.aarch64.taint
open rind.vale

/-- The three forward AES key-schedule entry contracts. -/
def AesSchedulePre (alg : Algorithm) (s : S) : Prop :=
  match alg with
  | .AES_128 => ∃ key, key.length = 16 ∧
      s.vg.load (s.vg.gpr .x0) 16 = some (leBytesToQuad32 key) ∧
      ∀ i ≤ 10, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16
  | .AES_192 => ∃ key, key.length = 24 ∧
      s.vg.load (s.vg.gpr .x0) 16 = some (leBytesToQuad32 key) ∧
      s.vg.load (s.vg.gpr .x0 + 16#64) 8 =
        some ((seqNat8ToSeqNat32LE key)[5]! ++ (seqNat8ToSeqNat32LE key)[4]!) ∧
      ∀ i ≤ 12, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16
  | .AES_256 => ∃ key, key.length = 32 ∧
      s.vg.load (s.vg.gpr .x0) 16 = some (leBytesToQuad32 key) ∧
      s.vg.load (s.vg.gpr .x0 + 16#64) 16 = some (leBytesToQuad32 (key.drop 16)) ∧
      ∀ i ≤ 14, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16

def aesScheduleProg : Algorithm → Prog Rind.AArch64.isa
  | .AES_128 => AesBlock.schedule128
  | .AES_192 => AesBlock.schedule192
  | .AES_256 => AesBlock.schedule256

def aesScheduleProven : Algorithm → Proven
  | .AES_128 => proven[9]
  | .AES_192 => proven[10]
  | .AES_256 => proven[11]

private theorem aesSchedule_proven (alg : Algorithm) :
    aesScheduleProven alg ∈ proven ∧ (aesScheduleProven alg).prog = aesScheduleProg alg ∧
      callFree (aesScheduleProg alg) ∧ (aesScheduleProven alg).path ∉ pending ∧
      placed (aesScheduleProg alg) := by
  cases alg <;> exact ⟨List.getElem_mem _, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem aesSchedule_run (alg : Algorithm) {s : S} : AesSchedulePre alg s →
    ∃ t tr, Exec I (aesScheduleProg alg) s tr t := by
  cases alg with
  | AES_128 =>
    rintro ⟨key, hl, hx, hw⟩
    obtain ⟨t, tr, e, _⟩ := expand_correct s key hl hx hw
    exact ⟨t, tr, e⟩
  | AES_192 =>
    rintro ⟨key, hl, ha, hb, hw⟩
    obtain ⟨t, tr, e, _⟩ := expand192_correct s key hl ha hb hw
    exact ⟨t, tr, e⟩
  | AES_256 =>
    rintro ⟨key, hl, ha, hb, hw⟩
    obtain ⟨t, tr, e, _⟩ := expand256_correct s key hl ha hb hw
    exact ⟨t, tr, e⟩

private theorem aesSchedule_ct (alg : Algorithm) :
    ConstantTime I (AesSchedulePre alg) (Agree [] ⟨3, false⟩) (aesScheduleProg alg) := by
  intro s u t t' s' u' _ _ pub e e'
  cases alg
  · exact expand_constant_time s u t t' s' u' trivial trivial pub e e'
  · exact expand192_constant_time s u t t' s' u' trivial trivial pub e e'
  · exact expand256_constant_time s u t t' s' u' trivial trivial pub e e'

private theorem aesSchedule_preservesX30 (alg : Algorithm) :
    PreservesX30 (aesScheduleProg alg) (AesSchedulePre alg) := by
  intro s t u pre run
  cases alg with
  | AES_128 =>
    cases run with
    | block h =>
      have all : ((expand128 10)).all vgSafe = true := by decide
      exact block_vg_x30 (fun i hi => List.all_eq_true.mp all i hi) ⟨_, h⟩
  | AES_192 =>
    cases run with
    | block h =>
      have all : ((expand192 3 ++ group192 3)).all vgSafe = true := by decide
      exact block_vg_x30 (fun i hi => List.all_eq_true.mp all i hi) ⟨_, h⟩
  | AES_256 =>
    cases run with
    | block h =>
      have all : ((expand256 6 ++ firstFour .v6 6 ++ emitKey 14)).all vgSafe = true := by decide
      exact block_vg_x30 (fun i hi => List.all_eq_true.mp all i hi) ⟨_, h⟩

private theorem aesSchedule_returned (alg : Algorithm) (h : LoadedCode im (aesScheduleProg alg) p) :
    Returned im (aesScheduleProg alg) p (AesSchedulePre alg) := by
  obtain ⟨mem, prog, flat, ready, fits⟩ := aesSchedule_proven alg
  have := proven_loaded (Pre := AesSchedulePre alg) mem (prog ▸ flat) ready (prog ▸ fits) (prog ▸ h)
    (prog ▸ aesSchedule_preservesX30 alg)
  rwa [prog] at this

theorem aesSchedule (alg : Algorithm) (h : LoadedCode im (aesScheduleProg alg) p) :
    ReturnedConstant im (aesScheduleProg alg) p (AesSchedulePre alg) (Agree [] ⟨3, false⟩) :=
  (aesSchedule_returned alg h).constant fun s₁ s₂ t₁ t₂ s₁' s₂' pre pre' pub e e' =>
    aesSchedule_ct alg s₁ s₂ t₁ t₂ s₁' s₂' pre pre' pub e e'

theorem aesScheduleSail (alg : Algorithm) {a b : Machine} {s u : S}
    (h : LoadedCode im (aesScheduleProg alg) a.pc) (pc : b.pc = a.pc)
    (pre : AesSchedulePre alg s) (other : AesSchedulePre alg u)
    (pub : Agree [] ⟨3, false⟩ s u) (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired im.Runs a b (fun _ => True) (fun _ => True) := by
  obtain ⟨v, tr, run⟩ := aesSchedule_run alg pre
  obtain ⟨w, tr', run'⟩ := aesSchedule_run alg other
  obtain ⟨pcs, data, x, y, path, path', rv, rw, lr, lr', log, log'⟩ :=
    aesSchedule alg (im := im.direct) ⟨h.plain, h.address⟩ pre other pub run run' rel rel' sym sym' rfl pc
  exact ⟨pcs, data, x, y, v, w, path.run, path'.run, rv, rw, trivial, trivial, lr, lr', log, log'⟩

/-- The three inverse key-schedule entry contracts. -/
def AesInvertPre (alg : Algorithm) (s : S) : Prop :=
  ∃ (rk : List (BitVec 128)), (∀ i ≤ nr alg, s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]!) ∧
    (∀ i ≤ nr alg, InRegions s.vg.wr (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16)

def aesInvertProg (alg : Algorithm) : Prog Rind.AArch64.isa := AesBlock.invert (nr alg)

def aesInvertProven : Algorithm → Proven
  | .AES_128 => proven[12]
  | .AES_192 => proven[13]
  | .AES_256 => proven[14]

private theorem aesInvert_proven (alg : Algorithm) :
    aesInvertProven alg ∈ proven ∧ (aesInvertProven alg).prog = aesInvertProg alg ∧
      callFree (aesInvertProg alg) ∧ (aesInvertProven alg).path ∉ pending ∧ placed (aesInvertProg alg) := by
  cases alg <;> exact ⟨List.getElem_mem _, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem aesInvert_run (alg : Algorithm) {s : S} : AesInvertPre alg s →
    ∃ t tr, Exec I (aesInvertProg alg) s tr t := by
  intro ⟨rk, hk, hw⟩
  obtain ⟨t, tr, e, _, _⟩ := invert_correct alg s rk hk hw
  exact ⟨t, tr, e⟩

private theorem aesInvert_ct (alg : Algorithm) :
    ConstantTime I (AesInvertPre alg) (Agree [] ⟨1, false⟩) (aesInvertProg alg) := by
  intro s u t t' s' u' _ _ pub e e'
  exact invert_constant_time alg s u t t' s' u' trivial trivial pub e e'

private theorem aesInvert_preservesX30 (alg : Algorithm) :
    PreservesX30 (aesInvertProg alg) (AesInvertPre alg) := by
  intro s t u pre run
  cases alg with
  | AES_128 =>
    cases run with
    | block h =>
      have all : ((prepare 10 11 ++ save 11)).all vgSafe = true := by decide
      exact block_vg_x30 (fun i hi => List.all_eq_true.mp all i hi) ⟨_, h⟩
  | AES_192 =>
    cases run with
    | block h =>
      have all : ((prepare 12 13 ++ save 13)).all vgSafe = true := by decide
      exact block_vg_x30 (fun i hi => List.all_eq_true.mp all i hi) ⟨_, h⟩
  | AES_256 =>
    cases run with
    | block h =>
      have all : ((prepare 14 15 ++ save 15)).all vgSafe = true := by decide
      exact block_vg_x30 (fun i hi => List.all_eq_true.mp all i hi) ⟨_, h⟩

private theorem aesInvert_returned (alg : Algorithm) (h : LoadedCode im (aesInvertProg alg) p) :
    Returned im (aesInvertProg alg) p (AesInvertPre alg) := by
  obtain ⟨mem, prog, flat, ready, fits⟩ := aesInvert_proven alg
  have := proven_loaded (Pre := AesInvertPre alg) mem (prog ▸ flat) ready (prog ▸ fits) (prog ▸ h)
    (prog ▸ aesInvert_preservesX30 alg)
  rwa [prog] at this

theorem aesInvert (alg : Algorithm) (h : LoadedCode im (aesInvertProg alg) p) :
    ReturnedConstant im (aesInvertProg alg) p (AesInvertPre alg) (Agree [] ⟨1, false⟩) :=
  (aesInvert_returned alg h).constant fun s₁ s₂ t₁ t₂ s₁' s₂' pre pre' pub e e' =>
    aesInvert_ct alg s₁ s₂ t₁ t₂ s₁' s₂' pre pre' pub e e'

theorem aesInvertSail (alg : Algorithm) {a b : Machine} {s u : S}
    (h : LoadedCode im (aesInvertProg alg) a.pc) (pc : b.pc = a.pc)
    (pre : AesInvertPre alg s) (other : AesInvertPre alg u)
    (pub : Agree [] ⟨1, false⟩ s u) (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired im.Runs a b (fun _ => True) (fun _ => True) := by
  obtain ⟨v, tr, run⟩ := aesInvert_run alg pre
  obtain ⟨w, tr', run'⟩ := aesInvert_run alg other
  obtain ⟨pcs, data, x, y, path, path', rv, rw, lr, lr', log, log'⟩ :=
    aesInvert alg (im := im.direct) ⟨h.plain, h.address⟩ pre other pub run run' rel rel' sym sym' rfl pc
  exact ⟨pcs, data, x, y, v, w, path.run, path'.run, rv, rw, trivial, trivial, lr, lr', log, log'⟩

end ArmPilot.Routine
