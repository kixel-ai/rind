module
public import Rind.X86_64.MixAddSchedule
public import Rind.X86_64.Taint
@[expose] public section

/-!
# Agreement of the data in two executions

Reuse the register taint proof for arithmetic. A load can read the same
word at different addresses, so the memory cases take the equality of
the operands from the caller. XOR and SBB of a register with itself also
produce matching results, even if its previous values differed.
-/

namespace rind.x86_64.mixAdd

open VG VG.X86_64 taint

def operand : Ins → Option MemOp
  | .vg (.mov _ (.mem p)) | .vg (.alu _ _ (.mem p)) | .vg (.mulx _ _ (.mem p)) | .mulMem p => some p
  | _ => none

def values (a : Taint) (same : Bool) : Ins → Option Taint
  | .vg (.mov d (.mem _)) => some (a.set d same)
  | .vg (.alu op d (.mem _)) =>
    let p := a.pub d && same && (if op = .adc ∨ op = .sbb then a.cf else true)
    some (if op = .cmp ∨ op = .test then a.flags p p else (a.flags p p).set d p)
  | .vg (.mulx hi lo (.mem _)) =>
    let p := a.pub .rdx && same
    some ((a.set lo p).set hi p)
  | .mulMem _ =>
    let p := a.pub .rax && same
    some (((a.flags p p).set .rax p).set .rdx p)
  | .vg (.alu .xor d (.reg r)) =>
    if d = r then some ((a.flags true true).set d true) else step [] (.vg (.alu .xor d (.reg r))) a
  | .vg (.alu .sbb d (.reg r)) =>
    if d = r then some ((a.flags a.cf a.cf).set d a.cf) else step [] (.vg (.alu .sbb d (.reg r))) a
  | i => step [] i a

private theorem mul_eq {a b x y : Nat} (h : a = b) (e : x = y) : a * x = b * y := by rw [h, e]

private theorem loaded {g : State} {p : MemOp} {v : Addr} (h : g.load64 (g.ea p) = some v) :
    g.mem.readW (g.ea p) 64 = v := by
  unfold State.load64 at h
  exact (ite_some h).2

private theorem alu_mem {a : Taint} {op : AluOp} {d : Reg} {p : MemOp} {same : Bool}
    {g₁ g₂ g₁' g₂' : State} (ha : AgreeV [] a g₁ g₂)
    (hm : same → g₁.mem.readW (g₁.ea p) 64 = g₂.mem.readW (g₂.ea p) 64)
    (h₁ : execAlu op d (.mem p) g₁ = some g₁') (h₂ : execAlu op d (.mem p) g₂ = some g₂') :
    let b := a.pub d && same && (if op = .adc ∨ op = .sbb then a.cf else true)
    AgreeV [] (if op = .cmp ∨ op = .test then a.flags b b else (a.flags b b).set d b) g₁' g₂' := by
  simp only [execAlu, readSrc, Option.bind_eq_some_iff] at h₁ h₂
  obtain ⟨x, hx, h₁⟩ := h₁
  obtain ⟨y, hy, h₂⟩ := h₂
  have hv (hp : (a.pub d && same) = true) : g₁.gpr d = g₂.gpr d ∧ x = y :=
    ⟨ha.gpr (and_pub hp).1, (loaded hx).symm.trans ((hm (and_pub hp).2).trans (loaded hy))⟩
  cases op <;> simp only [Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq, or_false,
    or_self, ite_true, ite_false, Bool.and_true] at h₁ h₂ ⊢
  case adc | sbb =>
    obtain ⟨c₁, hc₁, rfl⟩ := h₁; obtain ⟨c₂, hc₂, rfl⟩ := h₂
    exact ha.arith d fun hp => by
      obtain ⟨hp, hc⟩ := and_pub hp
      obtain ⟨e, f⟩ := hv hp
      have h := ha.cf hc
      rw [hc₁, hc₂] at h
      rw [e, f, Option.some.inj h]; exact ⟨rfl, rfl, rfl⟩
  case cmp | test =>
    subst h₁ h₂
    exact ha.arithFlags fun hp => by
      obtain ⟨e, f⟩ := hv hp; rw [e, f]; exact ⟨rfl, rfl, rfl⟩
  all_goals
    subst h₁ h₂
    exact ha.arith d fun hp => by
      obtain ⟨e, f⟩ := hv hp; rw [e, f]; exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 1400000 in
theorem values_sound {a b : Taint} {i : Ins} {same : Bool} {s t u v : S}
    (hc : values a same i = some b) (ha : Agree [] a s t)
    (hm : ∀ p, operand i = some p → same →
      s.vg.mem.readW (s.vg.ea p) 64 = t.vg.mem.readW (t.vg.ea p) 64)
    (hs : Rind.X86_64.exec i s = some u) (ht : Rind.X86_64.exec i t = some v) :
    Agree [] b u v := by
  unfold values at hc
  split at hc
  · rename_i d p
    cases hc
    simp only [Rind.X86_64.exec, VG.X86_64.exec, readSrc, Option.map_eq_some_iff] at hs ht
    obtain ⟨_, ⟨_, hx, rfl⟩, rfl⟩ := hs; obtain ⟨_, ⟨_, hy, rfl⟩, rfl⟩ := ht
    exact ⟨ha.1.setReg d (fun h => (loaded hx).symm.trans ((hm p rfl h).trans (loaded hy))),
      fun k hk => ha.2 k (by simpa [Taint.kpub] using hk)⟩
  · rename_i op d p
    cases hc
    simp only [Rind.X86_64.exec, VG.X86_64.exec, Option.map_eq_some_iff] at hs ht
    obtain ⟨_, hx, rfl⟩ := hs; obtain ⟨_, hy, rfl⟩ := ht
    refine ⟨alu_mem ha.1 (hm p rfl) hx hy, fun k hk => ha.2 k ?_⟩
    split at hk <;> simpa [Taint.kpub, Taint.flags] using hk
  · rename_i hi lo p
    cases hc
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execMulx, readSrc, Option.map_eq_some_iff] at hs ht
    obtain ⟨_, ⟨_, hx, rfl⟩, rfl⟩ := hs; obtain ⟨_, ⟨_, hy, rfl⟩, rfl⟩ := ht
    have eq (h : (a.pub .rdx && same) = true) :=
      mul_eq (congrArg BitVec.toNat (ha.1.gpr (and_pub h).1))
        (congrArg BitVec.toNat ((loaded hx).symm.trans ((hm p rfl (and_pub h).2).trans (loaded hy))))
    exact ⟨(ha.1.setReg lo (fun h => by rw [eq h])).setReg hi (fun h => by rw [eq h]),
      fun k hk => ha.2 k (by simpa [Taint.kpub] using hk)⟩
  · rename_i p
    cases hc
    simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at hs ht
    obtain ⟨_, hx, rfl⟩ := hs; obtain ⟨_, hy, rfl⟩ := ht
    have eq (h : (a.pub .rax && same) = true) :=
      mul_eq (congrArg BitVec.toNat (ha.1.gpr (and_pub h).1))
        (congrArg BitVec.toNat ((loaded hx).symm.trans ((hm p rfl (and_pub h).2).trans (loaded hy))))
    refine ⟨?_, fun k hk => ha.2 k (by simpa [Taint.kpub, Taint.flags] using hk)⟩
    simp only [execMul, State.setReg, reduceCtorEq, ite_false, ite_true, State.setFlags,
      AgreeV, Taint.pub_set, Taint.cf_set, Taint.zso_set, Taint.flags]
    refine ⟨fun r hr => ?_, fun h => by rw [eq h], fun h => by rw [eq h]; exact ⟨trivial, trivial, rfl⟩, by simp⟩
    split at hr
    · subst r; simp [eq hr]
    split at hr
    · subst r; simp [eq hr]
    simp_all only [ite_false, ha.1.gpr hr]
  · rename_i d r
    split at hc
    · rename_i e; subst r; cases hc
      simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu, readSrc, Option.bind_some,
        Option.map_some, Option.some.injEq] at hs ht
      subst u v
      exact ⟨ha.1.arith d (fun _ => by simp),
        fun k hk => ha.2 k (by simpa [Taint.kpub, Taint.flags] using hk)⟩
    · exact (step_sound hc ha hs ht).2
  · rename_i d r
    split at hc
    · rename_i e; subst r; cases hc
      simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu, readSrc, Option.bind_some,
        Option.map_eq_some_iff] at hs ht
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hs; obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := ht
      refine ⟨ha.1.arith d (fun h => ?_), fun k hk => ha.2 k (by simpa [Taint.kpub, Taint.flags] using hk)⟩
      have e := ha.1.cf h
      rw [hx, hy] at e
      cases Option.some.inj e
      simp [subOverflow]
    · exact (step_sound hc ha hs ht).2
  · exact (step_sound hc ha hs ht).2

end rind.x86_64.mixAdd
