module
public import Rind.X86_64.Taint
public import RindIsa.X86_64.MixAdd
public import VerifiedGarbage.Proof.Framework.Offset
@[expose] public section

/-!
# Leakage of the four x86_64 mixed additions

P-384 borrows RSI and RCX for arithmetic. Between the two initial spills and
the last reload, stores only touch the six temporary field elements. Thus
the pointer slots remain public even with arbitrary initial memory, including
overlap of the output with the inputs.
-/

namespace rind.x86_64.mixAdd

open VG VG.X86_64 Rind.X86_64.MixAdd taint

private abbrev S := Rind.X86_64.State
private abbrev Ins := Rind.X86_64.Instr
private abbrev I := Rind.X86_64.isa

def publicRegs := entry [.rdi, .rsi, .rdx, .rsp]

private def saved (s : S) (d : Nat) :=
  s.vg.mem.readW (s.vg.gpr .rsp + BitVec.ofNat 64 d) 64

private def Keeps (s u : S) : Prop :=
  ∀ d, d = 288 ∨ d = 296 → saved u d = saved s d

private def scratch (p : MemOp) : Bool :=
  decide (p.base = .rsp ∧ p.index = none ∧ 0 ≤ p.disp ∧ p.disp ≤ 280)

private theorem store_keeps {s u : S} {p : MemOp} {r : Reg} (hp : scratch p)
    (he : Rind.X86_64.exec (.vg (.store p r)) s = some u) : Keeps s u := by
  simp only [Rind.X86_64.exec, VG.X86_64.exec, State.store64, Option.map_eq_some_iff] at he
  obtain ⟨_, hs, rfl⟩ := he
  obtain ⟨-, rfl⟩ := ite_some hs
  obtain ⟨hb, hi, hlo, hhi⟩ := of_decide_eq_true hp
  have ea : s.vg.ea p = s.vg.gpr .rsp + BitVec.ofNat 64 p.disp.toNat := by
    rw [State.ea, hi, hb]
    conv => lhs; rw [← Int.toNat_of_nonneg hlo]
    rfl
  intro d hd
  simp only [saved, ea]
  exact Mem.readW_writeW_sep (w := 64) (w' := 64)
    (Offset.sep _ (d := d) (e := p.disp.toNat) (n := 8) (k := 8) (by omega) (by omega) (by omega))
    (by decide)

private def preserves : Ins → Bool
  | .vg (.store p _) => scratch p
  | .vg (.mov d _) | .vg (.mov32 d _) | .vg (.movImm64 d _) | .vg (.alu _ d _)
  | .vg (.alu32 _ d _) | .vg (.adcx d _) | .vg (.adox d _) | .vg (.cmov _ d _)
  | .vg (.shift .shl d _) | .notReg d | .lea d _ | .neg d | .dec d => decide (d ≠ .rsp)
  | .vg (.mulx h l _) => decide (h ≠ .rsp ∧ l ≠ .rsp)
  | .vg (.mul _) | .mulMem _ => true
  | _ => false

private theorem reg_keeps {s : S} {g : VG.X86_64.State} {d : Reg} {v : Addr}
    (hd : decide (d ≠ .rsp) = true) (hr : g.gpr = s.vg.gpr) (hm : g.mem = s.vg.mem) :
    Keeps s { s with vg := g.setReg d v } := by
  simp [Keeps, saved, State.setReg, hr, hm, Ne.symm (of_decide_eq_true hd)]

set_option maxHeartbeats 1200000 in
private theorem preserves_sound {i : Ins} {s u : S} (hp : preserves i)
    (he : Rind.X86_64.exec i s = some u) : Keeps s u := by
  unfold preserves at hp
  split at hp
  · exact store_keeps hp he
  · simp only [Rind.X86_64.exec, VG.X86_64.exec, Option.map_eq_some_iff] at he
    obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := he
    exact reg_keeps hp rfl rfl
  · simp only [Rind.X86_64.exec, VG.X86_64.exec, Option.map_eq_some_iff] at he
    obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := he
    exact reg_keeps hp rfl rfl
  · simp only [Rind.X86_64.exec, VG.X86_64.exec, Option.map_some, Option.some.injEq] at he
    subst u
    exact reg_keeps hp rfl rfl
  · rename_i op d src
    simp only [Rind.X86_64.exec, VG.X86_64.exec, Option.map_eq_some_iff, execAlu,
      Option.bind_eq_some_iff] at he
    obtain ⟨_, ⟨_, -, h⟩, rfl⟩ := he
    cases op <;> simp only [Option.some.injEq, Option.map_eq_some_iff] at h
    all_goals first | subst h | obtain ⟨_, -, rfl⟩ := h
    case cmp | test => exact fun _ _ => rfl
    all_goals exact reg_keeps hp rfl rfl
  · rename_i op d src
    simp only [Rind.X86_64.exec, VG.X86_64.exec, Option.map_eq_some_iff, execAlu32,
      Option.bind_eq_some_iff] at he
    obtain ⟨_, ⟨_, -, h⟩, rfl⟩ := he
    cases op <;> simp only [Option.some.injEq, Option.map_eq_some_iff] at h
    all_goals first | subst h | obtain ⟨_, -, rfl⟩ := h
    case cmp | test => exact fun _ _ => rfl
    all_goals exact reg_keeps hp rfl rfl
  · rename_i d src
    cases src <;> try contradiction
    all_goals simp only [Rind.X86_64.exec, VG.X86_64.exec, execAdcx, Option.map_eq_some_iff,
      Option.bind_eq_some_iff] at he
    all_goals obtain ⟨_, ⟨_, -, _, -, rfl⟩, rfl⟩ := he; exact reg_keeps hp rfl rfl
  · rename_i d src
    cases src <;> try contradiction
    all_goals simp only [Rind.X86_64.exec, VG.X86_64.exec, execAdox, Option.map_eq_some_iff,
      Option.bind_eq_some_iff] at he
    all_goals obtain ⟨_, ⟨_, -, _, -, rfl⟩, rfl⟩ := he; exact reg_keeps hp rfl rfl
  · rename_i c d src
    cases src <;> try contradiction
    all_goals simp only [Rind.X86_64.exec, VG.X86_64.exec, execCmov, Option.map_eq_some_iff,
      Option.bind_eq_some_iff] at he
    all_goals
      obtain ⟨_, ⟨_, -, _, -, rfl⟩, rfl⟩ := he
      rw [AgreeV.setReg_ite]
      exact reg_keeps hp rfl rfl
  · simp only [Rind.X86_64.exec, VG.X86_64.exec, Option.map_eq_some_iff, execShift] at he
    obtain ⟨_, h, rfl⟩ := he
    obtain ⟨-, rfl⟩ := ite_some h
    exact reg_keeps hp rfl rfl
  · simp only [Rind.X86_64.exec] at he
    obtain ⟨-, rfl⟩ := ite_some he
    exact reg_keeps hp rfl rfl
  · simp only [Rind.X86_64.exec] at he
    split at he
    · contradiction
    exact Option.some.inj he ▸ reg_keeps hp rfl rfl
  · simp only [Rind.X86_64.exec, Option.some.injEq] at he
    subst u; exact reg_keeps hp rfl rfl
  · simp only [Rind.X86_64.exec, Option.some.injEq] at he
    subst u; exact reg_keeps hp rfl rfl
  · rename_i h l src
    obtain ⟨hh, hl⟩ := of_decide_eq_true hp
    cases src <;> try contradiction
    all_goals simp only [Rind.X86_64.exec, VG.X86_64.exec, execMulx,
      Option.map_eq_some_iff] at he
    all_goals
      obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := he
      simp [Keeps, saved, State.setReg, Ne.symm hh, Ne.symm hl]
  · simp only [Rind.X86_64.exec, VG.X86_64.exec, Option.map_some, Option.some.injEq] at he
    subst u; exact fun _ _ => rfl
  · simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at he
    obtain ⟨_, -, rfl⟩ := he
    exact fun _ _ => rfl
  · contradiction

private def Shared (s v : S) : Prop :=
  ∀ d, d = 288 ∨ d = 296 → saved s d = saved v d

private def recover (i : Ins) (a : Taint) : Taint :=
  match i with
  | .vg (.mov d (.mem p)) =>
    if p = m .rsp 288 ∨ p = m .rsp 296 then a.set d true else a
  | _ => a

private theorem recover_sound {i : Ins} {s v u w : S} {a : Taint}
    (h : Shared s v) (ha : Agree [] a u w)
    (he : Rind.X86_64.exec i s = some u) (hf : Rind.X86_64.exec i v = some w) :
    Agree [] (recover i a) u w := by
  unfold recover
  split
  · rename_i d p
    split
    · rename_i hp
      have eq : u.vg.gpr d = w.vg.gpr d := by
        simp only [Rind.X86_64.exec, VG.X86_64.exec, readSrc, State.load64,
          Option.map_eq_some_iff] at he hf
        obtain ⟨_, ⟨_, hs, rfl⟩, rfl⟩ := he; obtain ⟨-, rfl⟩ := ite_some hs
        obtain ⟨_, ⟨_, hv, rfl⟩, rfl⟩ := hf; obtain ⟨-, rfl⟩ := ite_some hv
        simp only [State.setReg, ↓reduceIte]
        rcases hp with rfl | rfl
        · exact h 288 (.inl rfl)
        · exact h 296 (.inr rfl)
      refine ⟨⟨fun r hr => ?_, fun hc => ha.1.cf (by simpa using hc),
        fun hz => ha.1.zso (by simpa using hz), ha.1.2.2.2⟩, fun k hk => ha.2 k ?_⟩
      · rw [Taint.pub_set] at hr
        split at hr
        · subst r; exact eq
        · exact ha.1.gpr hr
      · simpa [Taint.kpub] using hk
    · exact ha
  · exact ha

private def walk (is : List Ins) (a : Taint) : Option Taint :=
  is.foldlM (fun b i => if preserves i then (step [] i b).map (recover i) else none) a

private theorem walk_sound {is : List Ins} {a b : Taint} {s v u w : S} {t t' : List Leak}
    (hc : walk is a = some b) (hs : Shared s v) (ha : Agree [] a s v)
    (he : execBlock I is s = some (u, t)) (hf : execBlock I is v = some (w, t')) :
    t = t' ∧ Agree [] b u w := by
  induction is generalizing a s v t t' with
  | nil =>
    simp only [walk, List.foldlM, pure, Option.some.injEq] at hc
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at he hf
    obtain ⟨rfl, rfl⟩ := he; obtain ⟨rfl, rfl⟩ := hf; subst b
    exact ⟨rfl, ha⟩
  | cons i is ih =>
    simp only [walk, List.foldlM, bind, Option.bind_eq_some_iff] at hc
    obtain ⟨_, hp, hc⟩ := hc
    obtain ⟨hk, hm⟩ := ite_none hp
    obtain ⟨_, hstep, rfl⟩ := Option.map_eq_some_iff.mp hm
    simp only [execBlock] at he hf
    split at he
    · contradiction
    rename_i s' he'
    split at hf
    · contradiction
    rename_i v' hf'
    obtain ⟨⟨_, _⟩, ht, e⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨⟨_, _⟩, ht', f⟩ := Option.map_eq_some_iff.mp hf
    simp only [Prod.mk.injEq] at e f
    obtain ⟨rfl, rfl⟩ := e; obtain ⟨rfl, rfl⟩ := f
    obtain ⟨had, hb⟩ := step_sound hstep ha he' hf'
    have hs' : Shared s' v' := fun d hd =>
      (preserves_sound hk he' d hd).trans ((hs d hd).trans (preserves_sound hk hf' d hd).symm)
    obtain ⟨hl, hu⟩ := ih hc hs' (recover_sound hs hb he' hf') ht ht'
    exact ⟨by rw [hl]; exact congrArg (fun l => List.map Leak.addr l ++ _) had, hu⟩

private theorem spill_values {s u : S} {t : List Leak} (he : Exec I (.block spill) s t u) :
    saved u 288 = s.vg.gpr .rsi ∧ saved u 296 = s.vg.gpr .rdx := by
  cases he with | block he =>
  simp only [spill, execBlock, I, Rind.X86_64.isa, Rind.X86_64.exec, VG.X86_64.exec,
    State.store64] at he
  split at he
  · contradiction
  rename_i g hg
  obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨-, rfl⟩ := ite_some h
  split at he
  · contradiction
  rename_i g hg
  obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨-, rfl⟩ := ite_some h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
  subst_vars
  rw [← he.1]
  exact ⟨(Mem.readW_writeW_sep (w := 64) (w' := 64)
    (Offset.sep (s.vg.gpr .rsp) (d := 288) (n := 8) (e := 296) (k := 8)
      (by decide) (by decide) (by decide)) (by decide)).trans (Mem.readW_writeW_self64 _ _ _),
    Mem.readW_writeW_self64 _ _ _⟩

private def afterSave := publicRegs.flags true true
private def afterBody := entry [.rdi, .rsi, .rcx, .rsp]

private theorem ct384 (is : List Ins) (hc : walk is afterSave = some afterBody) :
    ConstantTime I (fun _ => True) (Agree [] publicRegs)
      (.seq (.block (save 304)) (.seq (.seq (.block spill)
        (.seq (.block is) (.block (finish true)))) (.block (restore 304)))) := by
  intro s v t t' u w _ _ ha he hf
  cases he with | seq se rest =>
  cases hf with | seq sf rest' =>
  cases rest with | seq ce re =>
  cases rest' with | seq cf rf =>
  cases ce with | @seq _ _ _ sp _ _ _ pe tailE =>
  cases cf with | @seq _ _ _ vp _ _ _ pf tailF =>
  cases tailE with | seq be fe =>
  cases tailF with | seq bf ff =>
  cases be with | block be =>
  cases bf with | block bf =>
  have hsave : check [] (.block (save 304)) publicRegs = some afterSave := by decide +kernel
  obtain ⟨h₁, hb⟩ := check_sound hsave ha se sf
  have hspill : check [] (.block spill) afterSave = some afterSave := by decide +kernel
  obtain ⟨h₂, hp⟩ := check_sound hspill hb pe pf
  have hs : Shared sp vp := by
    intro d hd
    rcases hd with rfl | rfl
    · rw [(spill_values pe).1, (spill_values pf).1, hb.1.gpr (r := .rsi) (by decide)]
    · rw [(spill_values pe).2, (spill_values pf).2, hb.1.gpr (r := .rdx) (by decide)]
  obtain ⟨h₃, hq⟩ := walk_sound hc hs hp be bf
  have hfinish : (check [] (.seq (.block (finish true)) (.block (restore 304))) afterBody).isSome := by
    decide +kernel
  obtain ⟨_, hfinish⟩ := Option.isSome_iff_exists.mp hfinish
  obtain ⟨h₄, _⟩ := check_sound hfinish hq (.seq fe re) (.seq ff rf)
  rw [h₁, h₂, h₃]
  simp only [List.append_assoc] at h₄ ⊢
  rw [h₄]

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem p256_ct : ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] publicRegs) (block256 p256) :=
  constantTime_of_regs (rs := [.rdi, .rsi, .rdx, .rsp]) (by decide +kernel)

theorem p256_alt_ct : ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] publicRegs) (block256 p256Alt) :=
  constantTime_of_regs (rs := [.rdi, .rsi, .rdx, .rsp]) (by decide +kernel)

theorem p384_ct : ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] publicRegs) (block384 p384) :=
  ct384 (body p384 true) (by decide +kernel)

theorem p384_alt_ct : ConstantTime Rind.X86_64.isa (fun _ => True) (Agree [] publicRegs) (block384 p384Alt) :=
  ct384 (body p384Alt true) (by decide +kernel)

end rind.x86_64.mixAdd
