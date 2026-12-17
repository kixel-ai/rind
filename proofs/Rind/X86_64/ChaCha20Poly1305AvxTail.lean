module
public import Rind.X86_64.ChaCha20Poly1305AvxLoops
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.PolyHashAd (addAt mul)

/-!
# The AVX2 512-byte tails

All ten double rounds have two interleaved hashes. Before some rounds
a separate block hashes one more, with MUL in open and MULX in seal.
The optional hash and both interleaved hashes advance the same cursor.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.AvxTail

/-- The original ciphertext is readable through the last scheduled hash. -/
structure Setup (d : Bool) (s : S) (r0 r1 : Addr) (total : Nat) : Prop where
  key : Key s (s.vg.gpr .rbp) r0 r1
  hr0 : r0.toNat < 2 ^ 60
  hr1 : r1.toNat < 2 ^ 60
  masks : MasksY s.vg
  spill : SpillY s.vg
  read : ∀ i < total, Input s.vg (s.vg.gpr (cursor d) + BitVec.ofNat 64 (16 * i))

/-- Keep the round number independent of the number of hashes. -/
structure Inv (d : Bool) (s : S) (r0 r1 : Addr) (a j n : Nat) (t : S) : Prop where
  frame : AvxFrame s j t
  keep : ∀ r ∉ Reg.rcx :: .r8 :: cursor d :: hashClobbers, t.vg.gpr r = s.vg.gpr r
  ptr : t.vg.gpr (cursor d) = s.vg.gpr (cursor d) + BitVec.ofNat 64 (16 * n)
  acc : Acc t (hashed s (s.vg.gpr (cursor d)) r0 r1 a n)

variable {d : Bool} {s t : S} {r0 r1 : Addr} {a j n total : Nat}

theorem initial (d : Bool) (r0 r1 : Addr) (ac : Acc s a) : Inv d s r0 r1 a 0 0 s :=
  ⟨⟨rfl, rfl⟩, fun _ _ => rfl, by simp, by simpa [hashed, VG.Spec.Poly1305.bytesAt] using ac⟩

theorem Inv.flags (h : Inv d s r0 r1 a j n t) (u : S) (gpr : u.vg.gpr = t.vg.gpr) :
    Inv d s r0 r1 a j n (mix u t) := by
  have vec : mix u t = mix u (vectors s j) := by rw [h.frame.vec]; rfl
  refine ⟨⟨vec, by change u.vg.gpr .rbp = _; rw [gpr, h.frame.bp]⟩, ?_, ?_, ?_⟩
  · intro r hr; change u.vg.gpr r = _; rw [gpr]; exact h.keep r hr
  · change u.vg.gpr (cursor d) = _; rw [gpr]; exact h.ptr
  · constructor <;> simp only [mix, gpr]
    · exact h.acc.lt
    · exact h.acc.mod

def single (d : Bool) := if d then SealAvx2.tail512RoundsAnd3xhash else OpenAvx2.tail512RoundsAndX2hash

theorem one (k : Setup d s r0 r1 total) (h : Inv d s r0 r1 a j n t) (lt : n < total) :
    ∃ u w, Exec I (.block (single d)) t w u ∧ Inv d s r0 r1 a j (n + 1) u ∧
      u.vg.gpr .rcx = t.vg.gpr .rcx ∧ (d = true → u.vg.gpr .r8 = t.vg.gpr .r8) := by
  let o := m (cursor d) 0
  have addr : t.vg.ea o = t.vg.gpr (cursor d) := by simp [o, m, State.ea]
  have i : Input s.vg (t.vg.gpr (cursor d)) := by rw [h.ptr]; exact k.read _ lt
  obtain ⟨l, r⟩ := (h.frame.input i).loads (Frame.refl t _) addr
  have M : Multiplies (if d then polyMulx else mul) (if d then mulxTrace else mulTrace) := by
    cases d
    · exact mul_multiplies
    · exact polyMulx_multiplies
  obtain ⟨v, e, ac, _, f⟩ := hash_ok M t o (by cases d <;> decide) (by cases d <;> decide)
    l r _ _ _ (h.frame.key k.key) k.hr0 k.hr1 _ h.acc
  rw [addr] at ac
  have acc := ac.mod.trans (h.frame.next i h.ptr (Nat.ModEq.refl _))
  let u : S := { v with vg := v.vg.setReg (cursor d) (v.vg.gpr (cursor d) + 16#64) }
  have lea : execBlock I [.lea (cursor d) (m (cursor d) 16)] v = some (u, []) := by cases d <;> rfl
  have split : Split .regs (single d)
      (addAt o ++ (if d then polyMulx else mul) ++ [.lea (cursor d) (m (cursor d) 16)]) [] := by
    cases d <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨_, run⟩ := split.exec (execBlock_append_of e lea)
    (show execBlock I [] t = some (t, []) from rfl) (fun _ _ => trivial)
  have keep (r : Reg) (hr : r ∉ cursor d :: hashClobbers) : u.vg.gpr r = t.vg.gpr r := by
    rw [List.mem_cons, not_or] at hr
    simp only [u, gpr_setReg, hr.1, ↓reduceIte, f.gpr _ hr.2]
  refine ⟨_, _, Exec.block run, ⟨⟨?_, (keep _ (by cases d <;> decide)).trans h.frame.bp⟩, ?_, ?_, ?_⟩,
    keep .rcx (by cases d <;> decide), by rintro rfl; exact keep .r8 (by decide)⟩
  · change mix u t = mix u (vectors s j)
    rw [h.frame.vec]
    rfl
  · intro r hr
    exact (keep _ (fun e => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)))).trans (h.keep r hr)
  · change u.vg.gpr (cursor d) = _
    simp only [u, gpr_setReg, ↓reduceIte, f.gpr _ (by cases d <;> decide : cursor d ∉ hashClobbers),
      h.ptr, add_ofNat, Nat.mul_succ]
  · cases d <;> exact ⟨ac.lt, acc⟩

/-- Open counts up, seal counts down. -/
def update (d : Bool) (g : State) : State :=
  let g := g.setReg (cursor d) (g.gpr (cursor d) + 32#64)
  if d then decR g .rcx else
    let a := g.gpr .rcx
    ({ arithFlags g (a + 1) false (addOverflow a 1 (a + 1)) with cf := g.cf }).setReg .rcx (a + 1)

def fused (d : Bool) := if d then SealAvx2.tail512RoundsAnd2xhash else OpenAvx2.tail512RoundsAndX1hash

/-- Two consecutive hashes, cursor and count updates, and one double round. -/
theorem pair (k : Setup d s r0 r1 total) (h : Inv d s r0 r1 a j n t) (lt : n + 2 ≤ total) :
    ∃ u w, Exec I (.block (fused d)) t w u ∧ Inv d s r0 r1 a (j + 1) (n + 2) u ∧
      u.vg.gpr .rcx = (if d then t.vg.gpr .rcx - 1 else t.vg.gpr .rcx + 1) ∧
      (d = true → u.vg.gpr .r8 = t.vg.gpr .r8 ∧
        I.eval .g u = some (!(t.vg.gpr .rcx - 1 == 0) && (t.vg.gpr .rcx - 1).msb ==
          subOverflow (t.vg.gpr .rcx) 1 (t.vg.gpr .rcx - 1))) := by
  let p := t.vg.gpr (cursor d)
  have y : p + 16#64 = s.vg.gpr (cursor d) + BitVec.ofNat 64 (16 * (n + 1)) := by
    unfold p; rw [h.ptr, add_ofNat, Nat.mul_succ]
  have i : Input s.vg p := by unfold p; rw [h.ptr]; exact k.read _ (by omega)
  have i' : Input s.vg (p + 16#64) := by rw [y]; exact k.read _ (by omega)
  have it := h.frame.input i
  have it' := h.frame.input i'
  have key := h.frame.key k.key
  have addr : t.vg.ea (m (cursor d) 0) = p := by simp [p, State.ea, m]
  obtain ⟨l, r⟩ := it.loads (Frame.refl t _) addr
  obtain ⟨v, ev, av, mv, fv⟩ := hash_ok polyMulx_multiplies t (m (cursor d) 0)
    (by cases d <;> decide) (by cases d <;> decide) l r _ _ _ key k.hr0 k.hr1 _ h.acc
  have addr' : v.vg.ea (m (cursor d) 16) = p + 16#64 := by
    simp [p, State.ea, m, fv.gpr _ (by cases d <;> decide : cursor d ∉ hashClobbers)]
  obtain ⟨l', r'⟩ := it'.loads fv addr'
  obtain ⟨z, ez, az, _, fz⟩ := hash_ok polyMulx_multiplies v (m (cursor d) 16)
    (by cases d <;> decide) (by cases d <;> decide) l' r' _ _ _ (key.frame fv (by decide) mv) k.hr0 k.hr1 _ av
  rw [addr] at ev
  rw [addr'] at ez
  rw [addr, addr', mv] at az
  have acc := az.mod.trans (h.frame.next i' y (h.frame.next i h.ptr (Nat.ModEq.refl _)))
  have f := fv.trans fz
  let u : S := { z with vg := update d z.vg }
  let endCode : List Ins := [.lea (cursor d) (m (cursor d) 32), if d then .dec .rcx else .inc .rcx]
  have e : execBlock I endCode z = some (u, []) := by cases d <;> rfl
  have split : Split .avx2 (fused d)
      ((addAt (m (cursor d) 0) ++ polyMulx) ++ (addAt (m (cursor d) 16) ++ polyMulx) ++ endCode)
      (col4Avx2 ++ diag4Avx2) := by
    cases d
    · exact openAvx2_tail512
    · exact sealAvx2_tail512
  obtain ⟨masks, spill⟩ := h.frame.masks k.masks k.spill
  have ex := execBlock_append_of (execBlock_append_of ev ez) e
  rw [List.append_nil] at ex
  obtain ⟨_, run⟩ := split.avx2 ex masks spill ((it.clear key.rbp).append (it'.clear key.rbp))
  have keep (r : Reg) (hr : r ∉ Reg.rcx :: cursor d :: hashClobbers) : u.vg.gpr r = t.vg.gpr r := by
    rw [List.mem_cons, List.mem_cons, not_or, not_or] at hr
    unfold u update
    split <;> simp only [gpr_decR, gpr_setReg, arithFlags, gpr_setFlags, hr.1, hr.2.1, ↓reduceIte, f.gpr _ hr.2.2]
  refine ⟨_, _, Exec.block run, ⟨h.frame.advance u (keep _ (by cases d <;> decide)), ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    have ne := hr
    simp only [List.mem_cons, not_or] at ne
    exact (keep _ (by simp only [List.mem_cons, not_or]; exact ⟨ne.1, ne.2.2⟩)).trans (h.keep r hr)
  · have ptr : u.vg.gpr (cursor d) = z.vg.gpr (cursor d) + 32#64 := by cases d <;> rfl
    change u.vg.gpr (cursor d) = _
    rw [ptr, f.gpr _ (by cases d <;> decide), h.ptr, add_ofNat, Nat.mul_add]
  · cases d <;> exact ⟨az.lt, acc⟩
  · rw [← f.gpr .rcx (by decide)]
    cases d <;> rfl
  · rintro rfl
    refine ⟨keep .r8 (by decide), ?_⟩
    rw [← f.gpr .rcx (by decide)]
    rfl

end rind.x86_64.chacha20poly1305asm.Interleave.AvxTail
