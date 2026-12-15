module
public import Rind.X86_64.ChaCha20Poly1305Rounds4
public import Rind.X86_64.ChaCha20Poly1305Poly
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm
open Rind.X86_64.ChaCha20Poly1305

/-!
# Interleaved Poly1305 and ChaCha20 instructions

Run the two subsequences independently from the same state. The scalar
instructions own the general-purpose registers and flags, the vector
instructions the vector registers and memory. They share the frame pointer.
A vector spill can change memory between two scalar loads. The scalar
execution's trace gives exactly the addresses that must miss the spill.

The combined execution need only produce the right state. Its trace is
already covered by the four constant-time theorems.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave

/-- Where a vector round may write, relative to the shared frame pointer. -/
inductive Slot | regs | sse | avx2
  deriving DecidableEq

/-- The eight bytes read at `a` miss the spill slot, including across address wrap. -/
def Safe (slot : Slot) (g : VG.X86_64.State) (a : Addr) : Prop :=
  match slot with
  | .regs => True
  | .sse => 16 ≤ (a - spillAt g 80).toNat ∧ 8 ≤ (spillAt g 80 - a).toNat
  | .avx2 => 32 ≤ (a - spillAt g 128).toNat ∧ 8 ≤ (spillAt g 128 - a).toNat

/-- Registers and flags from the hash, vectors and memory from the rounds. -/
def mix (s v : S) : S :=
  { v with vg := { v.vg with gpr := s.vg.gpr, cf := s.vg.cf, of := s.vg.of, zf := s.vg.zf, sf := s.vg.sf } }

private structure Agree (slot : Slot) (s v : S) : Prop where
  bp : s.vg.gpr .rbp = v.vg.gpr .rbp
  load : ∀ a, Safe slot v.vg a → v.vg.load64 a = s.vg.load64 a

private theorem Agree.read {slot : Slot} {s v : S} (h : Agree slot s v) (src : Src)
    (hs : ∀ a ∈ srcAddrs s.vg src, Safe slot v.vg a) :
    readSrc (mix s v).vg src = readSrc s.vg src := by
  cases src with
  | mem o => exact h.load (s.vg.ea o) (hs _ (by simp [srcAddrs]))
  | _ => rfl

/-- Only scalar instructions that leave the frame pointer and memory alone. -/
def scalar : Ins → Bool
  | .vg (.mov d _) | .vg (.alu _ d _) | .vg (.imul d _) | .vg (.shift .shr d 2)
  | .shrd d _ 2 | .dec d | .inc d | .lea d _ => decide (d ≠ .rbp)
  | .vg (.mul _) => true
  | .vg (.mulx hi lo (.reg _)) => decide (hi ≠ .rbp ∧ lo ≠ .rbp)
  | _ => false

private theorem Agree.scalarStep {slot : Slot} {s v s' : S} (h : Agree slot s v)
    (hb : s'.vg.gpr .rbp = s.vg.gpr .rbp) (hl : s'.vg.load64 = s.vg.load64) : Agree slot s' v :=
  ⟨hb.trans h.bp, fun a ha => by rw [hl]; exact h.load a ha⟩

set_option maxHeartbeats 1000000 in
private theorem scalar_step {slot : Slot} {s v s' : S} {i : Ins} (hi : scalar i = true)
    (h : Agree slot s v) (e : Rind.X86_64.exec i s = some s')
    (safe : ∀ a ∈ Rind.X86_64.addrs i s, Safe slot v.vg a) :
    Rind.X86_64.exec i (mix s v) = some (mix s' v) ∧ Agree slot s' v := by
  unfold scalar at hi
  split at hi <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at hi
  · rename_i d src
    simp only [Rind.X86_64.exec, VG.X86_64.exec, h.read src safe] at e ⊢
    cases hr : readSrc s.vg src <;> rw [hr] at e <;> cases e
    exact ⟨rfl, h.scalarStep (by simp [Ne.symm hi]) rfl⟩
  · rename_i op d src
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu, h.read src safe] at e ⊢
    cases hr : readSrc s.vg src <;> rw [hr] at e
    · contradiction
    cases op <;> simp only [Option.bind_some] at e ⊢
    all_goals
      first
      | cases e; exact ⟨rfl, h.scalarStep (by simp [Ne.symm hi]) rfl⟩
      | simp only [mix]
        cases hc : s.vg.cf <;> rw [hc] at e <;> cases e
        exact ⟨rfl, h.scalarStep (by simp [Ne.symm hi]) rfl⟩
  any_goals
    cases e
    refine ⟨rfl, h.scalarStep ?_ rfl⟩
    first
    | rfl
    | obtain ⟨hh, hl⟩ := hi; simp [Ne.symm hh, Ne.symm hl]
    | simp [Ne.symm hi]
  · rename_i d o
    by_cases hd : d = .rsp
    · simp [Rind.X86_64.exec, hd] at e
    simp only [Rind.X86_64.exec, hd, ↓reduceIte] at e ⊢
    cases e
    exact ⟨rfl, h.scalarStep (by simp [Ne.symm hi]) rfl⟩

/-- Register-only vector operations, mask loads and accesses to the one spill slot. -/
def vector (slot : Slot) : Ins → Bool
  | .vg (.xop (.bin ..)) | .vg (.xop (.shift ..)) | .vg (.xop (.palignr ..))
  | .vg (.vop (.vbin ..)) | .vg (.vop (.vshift ..)) | .vg (.vop (.vpalignr ..))
  | .xload _ _ (.sym _) | .vmovdqaLoad .l256 _ (.sym _) | .vbinSym _ .l256 .. => true
  | .movdqaLoad _ o => decide (o = m .rbp 80)
  | .vmovdqaLoad .l256 _ (.op o) | .vg (.vbinLoad _ .l256 _ _ o) => decide (o = m .rbp 128)
  | .movdqaStore o _ => decide (o = m .rbp 80 ∧ slot = .sse)
  | .vmovdqaStore .l256 o _ => decide (o = m .rbp 128 ∧ slot = .avx2)
  | _ => false

private theorem Agree.spill {slot : Slot} {s v : S} (h : Agree slot s v)
    {w : Nat} (a : Addr) (x : BitVec w)
    (sep : ∀ b, Safe slot v.vg b → w / 8 ≤ (b - a).toNat ∧ 8 ≤ (a - b).toNat) :
    Agree slot s { v with vg := v.vg.withMem (v.vg.mem.writeW a x) } := by
  refine ⟨h.bp, fun b hb => ?_⟩
  rw [← h.load b hb]
  simp only [State.load64, State.withMem, readW_writeW_disj _ a b x 64 (sep b hb)]

private theorem map_if {α β : Type} (f : α → β) (p : Prop) [Decidable p] (x : Option α) :
    (if p then x else none).map f = if p then x.map f else none := by
  split <;> rfl

private theorem some_if {α : Type} (p : Prop) [Decidable p] (x : Option α) (y : α) :
    (if p then x else none) = some y ↔ p ∧ x = some y := by
  split <;> simp_all

set_option maxHeartbeats 1000000 in
private theorem vector_step {slot : Slot} {s v v' : S} {i : Ins} (hi : vector slot i = true)
    (h : Agree slot s v) (e : Rind.X86_64.exec i v = some v') :
    Rind.X86_64.exec i (mix s v) = some (mix s v') ∧ Agree slot s v' := by
  unfold vector at hi
  split at hi <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at hi
  any_goals (cases e; exact ⟨rfl, h.bp, h.load⟩)
  all_goals obtain ⟨rfl, rfl⟩ := hi
  all_goals
    simp only [Rind.X86_64.exec, VG.X86_64.exec, State.store128, State.store256,
      State.load128, State.load256, map_if, some_if, Option.map_some, Option.some.injEq] at e ⊢
    simp only [Rind.X86_64.Mem.ea, ea_rbp, mix, h.bp] at e ⊢
    first
    | obtain ⟨ha, hr, rfl⟩ := e
      refine ⟨⟨ha, hr, rfl⟩, ?_⟩
    | obtain ⟨hr, rfl⟩ := e
      refine ⟨⟨hr, rfl⟩, ?_⟩
    first
    | exact ⟨h.bp, h.load⟩
    | exact h.spill _ _ (fun _ hb => hb)

/-- Every scalar read, including each read of the Poly1305 key, misses the slot. -/
def Clear (slot : Slot) (g : VG.X86_64.State) (t : List Leak) : Prop :=
  ∀ a, Leak.addr a ∈ t → Safe slot g a

private theorem cons_inv {i : Ins} {is : List Ins} {s s' : S} {t : List Leak}
    (e : execBlock I (i :: is) s = some (s', t)) :
    ∃ u t', Rind.X86_64.exec i s = some u ∧ execBlock I is u = some (s', t') ∧
      t = (Rind.X86_64.addrs i s).map Leak.addr ++ t' := by
  rw [execBlock] at e
  split at e
  · contradiction
  · obtain ⟨⟨_, t'⟩, he, h⟩ := Option.map_eq_some_iff.mp e
    cases h
    exact ⟨_, t', by assumption, he, rfl⟩

private theorem run {slot : Slot} {is : List Ins} {s v s' v' : S} {t u : List Leak}
    (h : Agree slot s v)
    (hs : execBlock I (is.filter scalar) s = some (s', t))
    (hv : execBlock I (is.filter fun i => !scalar i) v = some (v', u))
    (ok : (is.filter fun i => !scalar i).all (vector slot) = true)
    (clear : Clear slot v.vg t) :
    ∃ w, execBlock I is (mix s v) = some (mix s' v', w) := by
  induction is generalizing s v t u with
  | nil =>
    cases hs; cases hv; exact ⟨[], rfl⟩
  | cons i is ih =>
    rw [execBlock]
    cases hi : scalar i with
    | true =>
      simp only [List.filter_cons, hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs hv ok
      obtain ⟨s₁, t₁, e, rest, rfl⟩ := cons_inv hs
      obtain ⟨step, h₁⟩ := scalar_step hi h e (fun a ha =>
        clear a (List.mem_append_left _ (List.mem_map_of_mem ha)))
      obtain ⟨w, ew⟩ := ih h₁ rest hv ok (fun a ha => clear a (List.mem_append_right _ ha))
      rw [show I.exec i (mix s v) = _ from step]
      simp only [ew]
      exact ⟨_, rfl⟩
    | false =>
      simp only [List.filter_cons, hi, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.all_cons, Bool.and_eq_true] at hs hv ok
      obtain ⟨v₁, u₁, e, rest, rfl⟩ := cons_inv hv
      obtain ⟨step, h₁⟩ := vector_step ok.1 h e
      have bp := h₁.bp.symm.trans h.bp
      have clear₁ : Clear slot v₁.vg t := by
        intro a ha
        simpa only [Safe, spillAt, bp] using clear a ha
      obtain ⟨w, ew⟩ := ih h₁ hs rest ok.2 clear₁
      rw [show I.exec i (mix s v) = _ from step]
      simp only [ew]
      exact ⟨_, rfl⟩

/-- The scalar and vector subsequences of a block, in execution order. -/
structure Split (slot : Slot) (code hash rounds : List Ins) : Prop where
  hash_eq : code.filter scalar = hash
  rounds_eq : (code.filter fun i => !scalar i) = rounds
  checked : rounds.all (vector slot) = true

/-- A successful run of each subsequence gives a successful run of the original block. -/
theorem Split.exec {slot : Slot} {code hash rounds : List Ins} (d : Split slot code hash rounds)
    {s s' v' : S} {t u : List Leak}
    (hs : execBlock I hash s = some (s', t)) (hv : execBlock I rounds s = some (v', u))
    (clear : Clear slot s.vg t) :
    ∃ w, execBlock I code s = some (mix s' v', w) :=
  run (is := code) (s := s) (v := s) ⟨rfl, fun _ _ => rfl⟩
    (d.hash_eq.symm ▸ hs) (d.rounds_eq.symm ▸ hv) (d.rounds_eq.symm ▸ d.checked) clear

end rind.x86_64.chacha20poly1305asm.Interleave

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Split.exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Split.exec
