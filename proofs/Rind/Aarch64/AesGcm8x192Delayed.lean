module
public import Rind.Aarch64.AesGcm8x192First
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

namespace rind.aarch64.gcm8x192

/-!
# The full groups before the tail

The first group seeds a one-group delay: each iteration hashes the previous
group while producing the next one. The prepretail drains the delay even if
the main loop did not run. In both directions GHASH sees ciphertext.
-/

def ciphertext (enc : Bool) (s : S) (nonce : BitVec 96) (c : Nat) (k : Nat → BitVec 128) :=
  if enc then outs s nonce c k else ins s

def hashBlock (enc : Bool) (s : S) (nonce : BitVec 96) (c : Nat) (k : Nat → BitVec 128) (i : Nat) :=
  reverseBytesQuad32 (if enc then block s.vg.mem (s.vg.gpr .x0) i ^^^ keystream nonce c k i
    else block s.vg.mem (s.vg.gpr .x0) i)

private theorem offset (a : Addr) (j : Nat) :
    a + 128#64 + BitVec.ofNat 64 (128 * j) = a + BitVec.ofNat 64 (128 * (j + 1)) := by
  rw [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, add_ofNat, show 128 + 128 * j = 128 * (j + 1) by ring]

section
variable {s s₁ : S} {enc : Bool} {nonce : BitVec 96} {c : Nat} {k : Nat → BitVec 128}
  {H : BitVec 128} {N : Nat}

/-- The first stores preserve the table, keys and reduction constant. -/
theorem First.static (h : First enc s s₁ nonce c k) (hs : LoopStatic s k H (N + 1)) :
    LoopStatic s₁ k H N := by
  have g11 := h.frame.gpr .x11 (by decide)
  have g6 := h.frame.gpr .x6 (by decide)
  have g10 := h.frame.gpr .x10 (by decide)
  have hr := h.frame.rd
  have hw := h.frame.wr
  have hb := hs.bound
  have far (a : Addr) (n : Nat) (ha : ∀ q < n, 128 * (N + 1) ≤ (a + BitVec.ofNat 64 q - s.vg.gpr .x0).toNat)
      (i l : Nat) (hi : i + l ≤ n) : s₁.vg.mem.read (a + BitVec.ofNat 64 i) l =
        s.vg.mem.read (a + BitVec.ofNat 64 i) l := by
    rw [h.mem]
    apply read_congr; intro q hq
    rw [add_ofNat]
    exact write8_other _ _ _ _ (by have := ha (i + q) (by omega); omega)
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_,
    fun i hi => ?_, h.x2.trans h.x0.symm, by omega, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [g11, far _ _ hs.dkeys _ _ (by omega), hs.keys i hi]
  · rw [g6, far _ _ hs.dtable _ _ (by omega), hs.table i hi]
  · rw [g10]
    simpa using (far _ _ hs.dmod 0 8 (by decide)).trans (by simpa using hs.modc)
  · rw [hr, hw, g11]; exact hs.rkeys i hi
  · rw [hr, hw, g6]; exact hs.rtable i hi
  · rw [hr, hw, g10]; exact hs.rmod
  · rw [hw, h.x0, show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, add_ofNat,
      show 128 + 16 * i = 16 * (8 + i) by omega]
    exact hs.rbuf _ (by omega)
  · rw [g11, h.x0]; have := hs.dkeys q hq; bv_omega
  · rw [g6, h.x0]; have := hs.dtable q hq; bv_omega
  · rw [g10, h.x0]; have := hs.dmod q hq; bv_omega

theorem First.inputs (h : First enc s s₁ nonce c k) (hb : 128 * (N + 1) < 2 ^ 64)
    (j : Nat) (hj : j < N) (i : Nat) (hi : i < 8) : ins s₁ j i = ins s (j + 1) i := by
  rw [ins, ins, h.x0, offset, block, block, h.mem]
  apply read_congr; intro q hq
  apply write8_other
  rw [add_128, add_ofNat, add_sub_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem First.outputs (h : First enc s s₁ nonce c k) (hb : 128 * (N + 1) < 2 ^ 64)
    (j : Nat) (hj : j < N) (i : Nat) (hi : i < 8) :
    outs s₁ nonce (c + 8) k j i = outs s nonce c k (j + 1) i := by
  unfold outs
  rw [← ins, ← ins, h.inputs hb j hj i hi, show c + 8 + 8 * j = c + 8 * (j + 1) by omega]

theorem First.memory (h : First enc s s₁ nonce c k) (hb : 128 * (N + 1) < 2 ^ 64) (j : Nat) (hj : j ≤ N) :
    memAfter s₁.vg.mem (s₁.vg.gpr .x0) (outs s₁ nonce (c + 8) k) j =
      memAfter s.vg.mem (s.vg.gpr .x0) (outs s nonce c k) (j + 1) := by
  induction j with
  | zero => simpa [memAfter] using h.mem
  | succ j ih =>
    conv => rhs; rw [memAfter]
    rw [memAfter, ih (by omega), h.x0, offset]
    exact write8_congr _ _ (h.outputs hb j hj)

theorem First.pending (h : First enc s s₁ nonce c k) (hb : 128 * (N + 1) < 2 ^ 64)
    (j : Nat) (hj : j ≤ N) (i : Nat) (hi : i < 8) :
    reverseBytesQuad32 (hashed (fun i => s₁.vg.v (blockReg i)) (ciphertext enc s₁ nonce (c + 8) k) j i) =
      hashBlock enc s nonce c k (8 * j + i) := by
  have he : hashed (fun i => s₁.vg.v (blockReg i)) (ciphertext enc s₁ nonce (c + 8) k) j i =
      ciphertext enc s nonce c k j i := by
    cases j with
    | zero => rw [hashed, h.blocks i hi]; cases enc <;> rfl
    | succ j =>
      rw [hashed, ciphertext, ciphertext]
      split
      · exact h.outputs hb j hj i hi
      · exact h.inputs hb j hj i hi
  rw [he]
  cases enc <;> simp only [ciphertext, hashBlock, Bool.false_eq_true, ↓reduceIte, outs, ins, block,
    add_128, keystream, Nat.add_assoc]

theorem hash_append (H acc : BitVec 128) (xs ys : List (BitVec 128)) :
    nistGhash H acc (xs ++ ys) = nistGhash H (nistGhash H acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (nistDot (acc ^^^ x) H)

theorem First.acc (h : First enc s s₁ nonce c k) (hb : 128 * (N + 1) < 2 ^ 64) (j : Nat) (hj : j ≤ N + 1) :
    accAfter H (s₁.vg.v .v19) (hashed (fun i => s₁.vg.v (blockReg i)) (ciphertext enc s₁ nonce (c + 8) k)) j =
      nistGhash H (s.vg.v .v19) (listOfSeq (hashBlock enc s nonce c k) (8 * j)) := by
  induction j with
  | zero => simpa [accAfter, listOfSeq, nistGhash] using h.frame.v .v19 (by decide)
  | succ j ih =>
    rw [accAfter, ih (by omega), listOfSeq, listOfSeq, Nat.mul_succ, List.range_add, List.map_append,
      List.map_map, hash_append]
    exact congrArg _ (List.map_congr_left fun i hi => h.pending hb j (by omega) i (List.mem_range.1 hi))

/-- The loop runs exactly the number of groups following the first one. -/
theorem First.run (h : First enc s s₁ nonce c k) (inc : s.vg.v .v31 = ctrInc) (hs : LoopStatic s k H (N + 1))
    (hx : s.vg.gpr .x5 = s.vg.gpr .x0 + BitVec.ofNat 64 (128 * (N + 1)))
    (hfit : (s.vg.gpr .x0).toNat + 128 * (N + 1) < 2 ^ 64) :
    ∃ s' t, Exec I (.ite (.flags .hs) (.block []) (if enc then AesGcm8x192.encMainLoop
      else AesGcm8x192.decMainLoop)) s₁ t s' ∧
      LoopInv s₁ s' nonce (c + 8) k H (ciphertext enc s₁ nonce (c + 8) k) N := by
  have st := h.static hs
  have h0 : LoopInv s₁ s₁ nonce (c + 8) k H (ciphertext enc s₁ nonce (c + 8) k) 0 :=
    loopInv_zero st.inPlace h.ctr h.ctr30 (h.frame.v .v31 (by decide) |>.trans inc)
  have bound : s₁.vg.gpr .x5 = s₁.vg.gpr .x0 + BitVec.ofNat 64 (128 * N) := by
    rw [h.frame.gpr .x5 (by decide), hx, h.x0, offset]
  have fit : (s₁.vg.gpr .x0).toNat + 128 * N < 2 ^ 64 := by rw [h.x0]; bv_omega
  have test : I.eval (.flags .hs) s₁ = some (decide (N = 0)) := by
    change some s₁.vg.c = _
    rw [h.cond, bound]
    simp only [Option.some.injEq, decide_eq_decide, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  cases N with
  | zero => exact ⟨_, _, Exec.iteT test (Exec.block rfl), h0⟩
  | succ m =>
    have go : ∀ i < m, goOn s₁ i = true := fun i hi => by
      rw [goOn_eq bound fit i (by omega), decide_eq_true (by omega)]
    have stop : goOn s₁ m = false := by rw [goOn_eq bound fit m (by omega), decide_eq_false (by omega)]
    cases enc
    · obtain ⟨s', t, hx', hI⟩ := decMainLoop_ok st h0 m (by omega) go stop
      exact ⟨s', _, Exec.iteF (by simpa using test) hx', hI⟩
    · obtain ⟨s', t, hx', hI⟩ := encMainLoop_ok st h0 m (by omega) go stop
      exact ⟨s', _, Exec.iteF (by simpa using test) hx', hI⟩
end

end rind.aarch64.gcm8x192

/-- info: 'rind.aarch64.gcm8x192.First.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.First.run

/-- info: 'rind.aarch64.gcm8x192.First.acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.First.acc
