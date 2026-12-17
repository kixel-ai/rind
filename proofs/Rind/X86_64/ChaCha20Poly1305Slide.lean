module
public import Rind.X86_64.ChaCha20Poly1305SealStep
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open Rind.X86_64.ChaCha20Poly1305

/-!
# Advancing seal's keystream

The short-message path uses eight XMM or ten YMM registers. A smaller
tail needs only their first four. Each move reads the next register
before that register is overwritten by the following move.
-/

namespace rind.x86_64.chacha20poly1305asm.SealHash

open OpenXor (data width)

def rest (p : Bool) : List XReg :=
  [.xmm4, .xmm8, .xmm12, .xmm1, .xmm5, .xmm9, .xmm13] ++ if p then [.xmm2, .xmm6] else []

def copy (p : Bool) (x y : XReg) : Ins :=
  if p then v (.vmovdqa .l256 x y) else Rind.X86_64.ChaCha20Poly1305.x (.bin .movdqa x y)

def slide (p : Bool) (r : XReg) : List XReg → List Ins
  | [] => []
  | x :: xs => copy p r x :: slide p x xs

def mode (p : Bool) : Mode := if p then .pair else .sse

def advance (p : Bool) : List Ins := if p then [.lea .rdi (m .rdi 32)] else []

def body (p : Bool) := if p then SealAvx2.shortLoop_1 else SealSse.upTo128TailXor_1

theorem body_eq (p : Bool) :
    body p = (mode p).body ++ advance p ++ slide p .xmm0 (rest p) := by cases p <;> rfl

def Stream (p : Bool) (b : Buffer) (s : S) : Nat → List XReg → Prop
  | j, [] => b.len ≤ j
  | j, x :: xs => (j < b.len → (data p s.vg x).toLEBytes = (b.ks.drop j).take (width p)) ∧
      Stream p b s (j + width p) xs

variable {p : Bool} {b : Buffer} {s t : S} {j : Nat} {rs : List XReg}

theorem Stream.congr (h : Stream p b s j rs) (same : ∀ x ∈ rs, data p t.vg x = data p s.vg x) :
    Stream p b t j rs := by
  induction rs generalizing j with
  | nil => exact h
  | cons x xs ih =>
    rw [Stream] at h ⊢
    rw [same _ (by simp)]
    exact ⟨h.1, ih h.2 (fun r hr => same r (List.mem_cons_of_mem _ hr))⟩

theorem Stream.past (p : Bool) (s : S) (rs : List XReg) (le : b.len ≤ j) : Stream p b s j rs := by
  induction rs generalizing j with
  | nil => exact le
  | cons r rs ih =>
    rw [Stream]
    exact ⟨fun lt => (Nat.not_lt.mpr le lt).elim, ih (by omega)⟩

structure Shift (p : Bool) (s t : S) (rs : List XReg) : Prop extends Buffer.Control s t where
  gpr : t.vg.gpr = s.vg.gpr
  mem : t.vg.mem = s.vg.mem
  other : ∀ x ∉ rs, data p t.vg x = data p s.vg x

private theorem copy_eq (p : Bool) (s : S) (x y : XReg) :
    ∃ t, execBlock I [copy p x y] s = some (t, []) ∧ Shift p s t [x] ∧ data p t.vg x = data p s.vg y := by
  cases p
  · refine ⟨{s with vg := s.vg.setXmm x (s.vg.xmm y)}, rfl, ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl, rfl, ?_⟩, by simp [data, xmm_setXmm]; rfl⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    simp [data, xmm_setXmm, hr]; rfl
  · refine ⟨{s with vg := s.vg.setV .l256 x (s.vg.xmm y) (s.vg.ymmHi y)}, rfl,
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl, ?_⟩, by simp [data, State.ymm, xmm_setV, ymmHi_setV256]; rfl⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    simp [data, State.ymm, xmm_setV, ymmHi_setV256, hr]; rfl

theorem slide_eq (x : XReg) (uniq : (x :: rs).Nodup) (h : Stream p b s j rs) :
    ∃ t, execBlock I (slide p x rs) s = some (t, []) ∧ Shift p s t (x :: rs) ∧ Stream p b t j (x :: rs) := by
  induction rs generalizing x s j with
  | nil => exact ⟨s, rfl, ⟨.refl _, rfl, rfl, fun _ _ => rfl⟩, Stream.past _ _ _ h⟩
  | cons y ys ih =>
    rw [Stream] at h
    obtain ⟨ne, uniq⟩ := List.nodup_cons.mp uniq
    obtain ⟨u, e, f, move⟩ := copy_eq p s x y
    have tail : Stream p b u (j + width p) ys := by
      apply h.2.congr
      intro r hr
      exact f.other _ (by simp; rintro rfl; exact ne (List.mem_cons_of_mem _ hr))
    obtain ⟨t, run, g, rows⟩ := ih y uniq tail
    refine ⟨t, execBlock_append_of e run, ⟨f.toControl.trans g.toControl, g.gpr.trans f.gpr, g.mem.trans f.mem,
      ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨a,c⟩ := not_or.mp (mt List.mem_cons.mpr hr)
      exact (g.other _ c).trans (f.other _ (by simpa using a))
    · rw [Stream, g.other x ne, move]
      exact ⟨h.1, rows⟩

end rind.x86_64.chacha20poly1305asm.SealHash

/-- info: 'rind.x86_64.chacha20poly1305asm.SealHash.slide_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.SealHash.slide_eq
