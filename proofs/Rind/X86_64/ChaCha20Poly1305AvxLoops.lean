module
public import Rind.X86_64.ChaCha20Poly1305AvxRounds
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)
open Rind.X86_64.ChaCha20Poly1305

/-!
# The AVX2 loop invariant and the open's inner loop

Each of ten double rounds hashes three 16-byte blocks. The two remaining
blocks of the 512-byte input run with feed-forward after the loop.
The vector state is the same as for the seal's init rounds. Mixing in the
scalar state replaces the init rounds' countdown in `r10` with the hash.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave

/-- The accumulator after the first `n` whole blocks in the original memory. -/
def hashed (s : S) (src r0 r1 : Addr) (a n : Nat) : Nat :=
  padBlocks (r0.toNat + 2 ^ 64 * r1.toNat) a (bytesAt s.vg.mem src (16 * n))

theorem hashed_succ (s : S) (src r0 r1 : Addr) (a n : Nat) :
    hashed s src r0 r1 a (n + 1) =
    step s (src + BitVec.ofNat 64 (16 * n)) r0 r1 (hashed s src r0 r1 a n) % p := by
  have ne : bytesAt s.vg.mem (src + BitVec.ofNat 64 (16 * n)) 16 ≠ [] := by
    intro e
    have l := bytesAt_length s.vg.mem (src + BitVec.ofNat 64 (16 * n)) 16
    rw [e] at l
    contradiction
  unfold hashed
  rw [Nat.mul_succ, bytesAt_add, padBlocks_append _ n _ _ _ (bytesAt_length _ _ _),
    padBlocks_block _ _ ne (le_of_eq (bytesAt_length _ _ _))]
  rfl

/-- The vector registers and spill after `j` double rounds on eight blocks. -/
def vectors (s : S) (j : Nat) : S := { s with vg := initRoundsAvx2Out^[j] s.vg }

private theorem vec_bp (s : S) (j : Nat) : (vectors s j).vg.gpr .rbp = s.vg.gpr .rbp :=
  (frame_initRoundsAvx2Out_iter j s.vg .rbp (by decide)).1

private theorem vec_read (s : S) (j : Nat) (b : Addr) (h : Safe .avx2 s.vg b) :
    (vectors s j).vg.mem.readW b 64 = s.vg.mem.readW b 64 := by
  cases j with
  | zero => rfl
  | succ j =>
    obtain ⟨v, hv⟩ := (frame_initRoundsAvx2Out_iter j s.vg .rbp (by decide)).2.2.2.2
    simp only [vectors, hv, readW_writeW_disj _ _ _ v 64 h]

private theorem vec_masks (s : S) (j : Nat) (hm : MasksY s.vg) (hs : SpillY s.vg) :
    MasksY (vectors s j).vg ∧ SpillY (vectors s j).vg := by
  induction j with
  | zero => exact ⟨hm, hs⟩
  | succ j ih =>
    have sp := spillY_half4OutY colV _ ih.2
    have ms := masksY_half4OutY colV _ ih.1 ih.2
    simp only [vectors, Function.iterate_succ_apply', initRoundsAvx2Out, masksY_decR]
    exact ⟨masksY_half4OutY _ _ ms sp, spillY_decR _ (spillY_half4OutY _ _ sp)⟩

private theorem mix_round (t v u : S) (hb : t.vg.gpr .rbp = v.vg.gpr .rbp) :
    mix u { (mix t v) with vg := half4OutY diagV (half4OutY colV (mix t v).vg) } =
      mix u { v with vg := initRoundsAvx2Out v.vg } := by
  simp only [mix, half4OutY, spillAt, initRoundsAvx2Out, decR, State.setReg, State.setFlags, arithFlags, hb]

/-- The machine at the end of a complete double round. The scalar
registers may have changed, but the frame pointer still names the slot. -/
structure AvxFrame (s : S) (j : Nat) (t : S) : Prop where
  vec : t = mix t (vectors s j)
  bp : t.vg.gpr .rbp = s.vg.gpr .rbp

namespace AvxFrame
variable {s t : S} {j : Nat} (h : AvxFrame s j t)
include h

private theorem read (b : Addr) (hb : Safe .avx2 s.vg b) : t.vg.mem.readW b 64 = s.vg.mem.readW b 64 := by
  rw [h.vec]
  exact vec_read s j b hb

theorem key {kp r0 r1 : Addr} (k : Key s kp r0 r1) : Key t kp r0 r1 := by
  obtain ⟨_, _, rd, wr, _⟩ := frame_initRoundsAvx2Out_iter j s.vg .rbp (by decide)
  have reg : t.vg.rd ++ t.vg.wr = s.vg.rd ++ s.vg.wr := by
    rw [h.vec]; simp only [mix, vectors, rd, wr]
  refine ⟨h.bp.trans k.rbp, reg.symm ▸ k.rd0, reg.symm ▸ k.rd1,
    (h.read kp ?_).trans k.m0, (h.read _ ?_).trans k.m1⟩
  all_goals simp only [Safe, spillAt, k.rbp, show BitVec.ofInt 64 128 = 128#64 from rfl]; bv_omega

theorem input {b : Addr} (i : Input s.vg b) : Input t.vg b := by
  obtain ⟨_, _, rd, wr, _⟩ := frame_initRoundsAvx2Out_iter j s.vg .rbp (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [h.vec]; simpa only [mix, vectors, rd, wr] using i.rd
  · simpa only [Safe, spillAt, h.bp] using i.lo
  · simpa only [Safe, spillAt, h.bp] using i.hi

theorem masks (hm : MasksY s.vg) (hs : SpillY s.vg) : MasksY t.vg ∧ SpillY t.vg := by
  obtain ⟨m, z⟩ := vec_masks s j hm hs
  have bp := (h.bp).trans (vec_bp s j).symm
  rw [h.vec]
  refine ⟨⟨m.ld8, m.ld16⟩, ?_⟩
  have slot : spillAt (mix t (vectors s j)).vg 128 = spillAt (vectors s j).vg 128 :=
    congrArg (· + BitVec.ofInt 64 128) bp
  exact ⟨by rw [slot]; exact z.al, by rw [slot]; exact z.wr, by rw [slot]; exact z.rd,
    by rw [slot]; exact z.sep8, by rw [slot]; exact z.sep16, z.al8, z.al16⟩

theorem next {b src r0 r1 : Addr} {a n x : Nat} (i : Input s.vg b)
    (e : b = src + BitVec.ofNat 64 (16 * n))
    (hx : x ≡ hashed s src r0 r1 a n [MOD p]) :
    step t b r0 r1 x ≡ hashed s src r0 r1 a (n + 1) [MOD p] := by
  rw [hashed_succ, ← e]
  unfold step
  rw [← block16_val, h.read _ i.lo, h.read _ i.hi, block16_val]
  exact (((hx.add_right _).add_right _).mul_right _).trans (Nat.mod_modEq _ _).symm

theorem advance (u : S) (bp : u.vg.gpr .rbp = t.vg.gpr .rbp) :
    AvxFrame s (j + 1) (mix u { t with vg := half4OutY diagV (half4OutY colV t.vg) }) := by
  refine ⟨?_, bp.trans h.bp⟩
  change mix u { t with vg := half4OutY diagV (half4OutY colV t.vg) } = mix u (vectors s (j + 1))
  rw [h.vec, mix_round t (vectors s j) _ (h.bp.trans (vec_bp s j).symm)]
  simp only [vectors, Function.iterate_succ_apply']

/-- Advancing an ordinary round hashes the next three blocks of the original input. -/
theorem triple (isSeal : Bool) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (hm : MasksY s.vg) (hs : SpillY s.vg)
    (src : Addr) (a n : Nat) (ac : Acc t (hashed s src r0 r1 a n))
    (x : start isSeal t.vg = src + BitVec.ofNat 64 (16 * n))
    (read : ∀ i, n ≤ i → i < n + 3 → Input s.vg (src + BitVec.ofNat 64 (16 * i))) :
    ∃ v tr, execBlock I (mainCode isSeal) t =
        some (mix { v with vg := control isSeal v.vg } { t with vg := half4OutY diagV (half4OutY colV t.vg) }, tr) ∧
      Acc v (hashed s src r0 r1 a (n + 3)) ∧ v.vg.gpr (index isSeal) = t.vg.gpr (index isSeal) + 48#64 ∧
      Frame t v (index isSeal :: hashClobbers) := by
  have y : start isSeal t.vg + 16#64 = src + BitVec.ofNat 64 (16 * (n + 1)) := by
    rw [x, add_ofNat, Nat.mul_succ]
  have z : start isSeal t.vg + 32#64 = src + BitVec.ofNat 64 (16 * (n + 1 + 1)) := by
    rw [x, add_ofNat, Nat.mul_succ, Nat.mul_succ, Nat.add_assoc]
  have i₀ : Input s.vg (start isSeal t.vg) := by rw [x]; exact read _ (by omega) (by omega)
  have i₁ : Input s.vg (start isSeal t.vg + 16#64) := by rw [y]; exact read _ (by omega) (by omega)
  have i₂ : Input s.vg (start isSeal t.vg + 32#64) := by rw [z]; exact read _ (by omega) (by omega)
  obtain ⟨mt, st⟩ := h.masks hm hs
  obtain ⟨v, tr, ev, av, ptr, fv⟩ := avx2_main_round isSeal t kp r0 r1 (h.key k) hr0 hr1 _ ac mt st
    (h.input i₀) (h.input i₁) (h.input i₂)
  refine ⟨v, tr, ev, ⟨av.lt, ?_⟩, ptr, fv⟩
  exact av.mod.trans (h.next i₂ z (h.next i₁ y (h.next i₀ x (Nat.ModEq.refl _))))

end AvxFrame

private structure OpenInv (s : S) (r0 r1 : Addr) (a j : Nat) (t : S) : Prop where
  frame : AvxFrame s j t
  keep : ∀ r ∉ Reg.rcx :: hashClobbers, t.vg.gpr r = s.vg.gpr r
  idx : t.vg.gpr .rcx = BitVec.ofNat 64 (48 * j)
  acc : Acc t (hashed s (s.vg.gpr .rsi) r0 r1 a (3 * j))

private theorem open_step (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (hm : MasksY s.vg) (hs : SpillY s.vg)
    (read : ∀ n < 30, Input s.vg (s.vg.gpr .rsi + BitVec.ofNat 64 (16 * n)))
    (a j : Nat) (t : S) (h : OpenInv s r0 r1 a j t) (hj : j < 10) :
    ∃ u tr, Exec I (.block OpenAvx2.mainLoopRounds) t tr u ∧
      I.eval (.vg .ne) u = some (decide (j + 1 < 10)) ∧ OpenInv s r0 r1 a (j + 1) u := by
  have x : start false t.vg = s.vg.gpr .rsi + BitVec.ofNat 64 (16 * (3 * j)) := by
    simp only [start, Bool.false_eq_true, ↓reduceIte, h.keep .rsi (by decide), h.idx, ← Nat.mul_assoc]
  obtain ⟨v, tr, ev, ac, ptr, fv⟩ := h.frame.triple false kp r0 r1 k hr0 hr1 hm hs _ _ _ h.acc x
    (fun i _ hi => read i (by omega))
  let u := mix { v with vg := control false v.vg } { t with vg := half4OutY diagV (half4OutY colV t.vg) }
  have idx : v.vg.gpr .rcx = BitVec.ofNat 64 (48 * (j + 1)) := by
    change v.vg.gpr .rcx = t.vg.gpr .rcx + 48#64 at ptr
    rw [ptr, h.idx, Nat.mul_succ, BitVec.ofNat_add]
  refine ⟨u, tr, Exec.block ev, ?_, ?_, ?_, idx, ?_⟩
  · rw [eval_ne]
    change (some (v.vg.gpr .rcx - 480#64 == 0)).map (!·) = _
    rw [idx, sub_beq_zero]
    simp only [Option.map_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * (j + 1) < 2 ^ 64)]
    congr 1
    by_cases e : j + 1 < 10 <;> simp [e] <;> omega
  · exact h.frame.advance { v with vg := control false v.vg } (fv.gpr .rbp (by decide))
  · exact fun r hr => (fv.gpr r hr).trans (h.keep r hr)
  · rw [Nat.mul_succ]
    exact ⟨ac.lt, ac.mod⟩

/-- Loops immediately nested in an outer loop, in program order. -/
def innerLoops (inside : Bool) : Prog I → List (Prog I)
  | .seq a b | .ite _ a b => innerLoops inside a ++ innerLoops inside b
  | .loop body c => if inside then [.loop body c] else innerLoops true body
  | _ => []

/-- Run a positive number of iterations when the functional proof need
not prescribe the trace. The separate leakage theorem covers the trace. -/
theorem loop_exists {body : Prog I} {c : Rind.X86_64.Cond} (Inv : Nat → S → Prop) (n : Nat)
    (run : ∀ j t, Inv j t → j < n → ∃ u tr, Exec I body t tr u ∧
      I.eval c u = some (decide (j + 1 < n)) ∧ Inv (j + 1) u)
    (m j : Nat) (s : S) (len : j + m + 1 = n) (init : Inv j s) :
    ∃ t tr, Exec I (.loop body c) s tr t ∧ Inv n t := by
  induction m generalizing j s with
  | zero =>
    obtain ⟨t, _, et, flag, ht⟩ := run j s init (by omega)
    rw [show j + 1 = n by omega] at ht flag
    exact ⟨t, _, Exec.loopExit et (by simpa using flag), ht⟩
  | succ m ih =>
    obtain ⟨u, _, eu, flag, hu⟩ := run j s init (by omega)
    obtain ⟨t, _, et, ht⟩ := ih (j + 1) u (by omega) hu
    exact ⟨t, _, Exec.loopNext eu (by simpa [show j + 1 < n by omega] using flag) et, ht⟩

/-- Ten double rounds on eight blocks, hashing 480 bytes of ciphertext
from the original input before feed-forward and the last two hashes. -/
theorem openAvx2_main_loop (s : S) (kp r0 r1 : Addr) (k : Key s kp r0 r1)
    (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) (a : Nat) (acc : Acc s a)
    (hm : MasksY s.vg) (hs : SpillY s.vg) (zero : s.vg.gpr .rcx = 0)
    (read : ∀ n < 30, Input s.vg (s.vg.gpr .rsi + BitVec.ofNat 64 (16 * n))) :
    ∃ t tr, Exec I (.loop (.block OpenAvx2.mainLoopRounds) (.vg .ne)) s tr t ∧
      t = mix t (vectors s 10) ∧ (∀ r ∉ Reg.rcx :: hashClobbers, t.vg.gpr r = s.vg.gpr r) ∧
      t.vg.gpr .rcx = 480 ∧ Acc t (padBlocks (r0.toNat + 2 ^ 64 * r1.toNat) a
        (bytesAt s.vg.mem (s.vg.gpr .rsi) 480)) := by
  have init : OpenInv s r0 r1 a 0 s :=
    ⟨⟨rfl, rfl⟩, fun _ _ => rfl, zero, by simpa [hashed, bytesAt] using acc⟩
  obtain ⟨t, tr, et, h⟩ := loop_exists (OpenInv s r0 r1 a) 10 (open_step s kp r0 r1 k hr0 hr1 hm hs read a)
    9 0 s rfl init
  exact ⟨t, tr, et, h.frame.vec, h.keep, h.idx, h.acc⟩

end rind.x86_64.chacha20poly1305asm.Interleave

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.openAvx2_main_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.openAvx2_main_loop
