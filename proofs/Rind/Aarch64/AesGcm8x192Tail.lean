module
public import Rind.Aarch64.AesGcm8x192Last
public import Rind.Aarch64.AesGcm8x192Route
public import Rind.Aarch64.AesGcm8x192Memory
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n
open rind.aarch64.chacha20poly1305asm (read_write_far)

namespace rind.aarch64.gcm8x192

/-!
# The tail's invariant

The one to eight blocks after the full groups run one step each. Step `K`
leaves `K` more: it stores block `j = m - 1 - K`, hashes it with the
`(K + 1)`th power of the key, and loads and encrypts block `j + 1` with
the stream `v_{8 - K}` holds. `TailInv` is the state before step `K`,
the last block's state once `K = 0`.
-/

/-- What the tail works on: `m` blocks in place at `x2` of `s0`, the state
the chain starts from, the keystream from counter `c`, and `acc`, the
hash of the blocks before them. -/
structure Tail where
  enc : Bool
  m : Nat
  s0 : S
  nonce : BitVec 96
  c : Nat
  k : Nat → BitVec 128
  acc : BitVec 128
  H : BitVec 128

namespace Tail
variable (T : Tail)

def q : Addr := T.s0.vg.gpr .x2
def inp (i : Nat) : BitVec 128 := block T.s0.vg.mem T.q i
def out (i : Nat) : BitVec 128 := T.inp i ^^^ keystream T.nonce T.c T.k i
/-- The ciphertext GHASH reads. -/
def ct (i : Nat) : BitVec 128 := if T.enc then T.out i else T.inp i
/-- The earlier hash, folded into the first block. -/
def pend (i : Nat) : BitVec 128 := if i = 0 then T.acc else 0
/-- The first `j` blocks' GHASH inputs, each with its power of the key. -/
def pairs (j : Nat) : List (BitVec 128 × BitVec 128) :=
  (List.range j).map fun i => (reverseBytesQuad32 (T.ct i) ^^^ T.pend i, hPower (ghashTwist T.H) (T.m - 1 - i))

/-- Block `i`'s stream before the last round key. -/
def lane (i : Nat) : BitVec 128 := aesRounds192 (ctrLane T.nonce (T.c + i)) T.k

theorem pairs_succ (j : Nat) :
    T.pairs (j + 1) = T.pairs j ++ [(reverseBytesQuad32 (T.ct j) ^^^ T.pend j, hPower (ghashTwist T.H) (T.m - 1 - j))] := by
  simp only [pairs, List.range_succ, List.map_append, List.map_cons, List.map_nil]

end Tail

/-- The table's entry `i`. -/
def tab (H : BitVec 128) (i : Nat) : BitVec 128 := (htable8 (ghashTwist H))[i]!

/-- The table registers the steps leaving four to seven blocks read. -/
def tableReg (i : Nat) : VReg := [.v20, .v21, .v22, .v23, .v24, .v25][i]!

/-- What the tail relies on at the chain's start. -/
structure TailPre (T : Tail) : Prop where
  pos : 0 < T.m
  le : T.m ≤ 8
  table : ∀ i < 12, T.s0.vg.mem.read (T.s0.vg.gpr .x6 + BitVec.ofNat 64 (16 * i)) 16 = tab T.H i
  rtable : ∀ i < 12, InRegions (T.s0.vg.rd ++ T.s0.vg.wr) (T.s0.vg.gpr .x6 + BitVec.ofNat 64 (16 * i)) 16
  dtable : ∀ b < 192, 16 * T.m ≤ (T.s0.vg.gpr .x6 + BitVec.ofNat 64 b - T.q).toNat
  rbuf : ∀ i < T.m, InRegions T.s0.vg.wr (T.q + BitVec.ofNat 64 (16 * i)) 16
  x0 : T.s0.vg.gpr .x0 = T.q + 16#64
  x5 : T.s0.vg.gpr .x5 = BitVec.ofNat 64 (16 * T.m)
  ct : T.s0.vg.v .v9 = T.ct 0
  out : T.enc = false → T.s0.vg.v .v12 = T.out 0
  pend : T.s0.vg.v .v16 = swap T.acc
  key : T.s0.vg.v .v29 = T.k 12
  lanes : ∀ i < 8, T.s0.vg.v (ctrReg i) = T.lane i
  ctr : T.s0.vg.v .v30 = VRevOp.rev32b.eval (ctrLane T.nonce (T.c + 8))
  inc : T.s0.vg.v .v31 = ctrInc
  high : ∀ i < 6, T.s0.vg.v (tableReg i) = tab T.H (6 + i)
  gt : CondCode.gt.holds T.s0.vg = decide (7 < T.m)

/-- The state before block `j` is stored. -/
structure TailInv (T : Tail) (j : Nat) (s : S) : Prop where
  lt : j < T.m
  x0 : s.vg.gpr .x0 = T.q + BitVec.ofNat 64 (16 * (j + 1))
  x2 : s.vg.gpr .x2 = T.q + BitVec.ofNat 64 (16 * j)
  mem : s.vg.mem = storeBlocks T.s0.vg.mem T.q T.out j
  ct : s.vg.v .v9 = T.ct j
  out : T.enc = false → s.vg.v .v12 = T.out j
  pend : s.vg.v .v16 = swap (T.pend j)
  sums : T.m < 8 ∨ 0 < j → (s.vg.v .v17, s.vg.v .v18, s.vg.v .v19) = accum (0, 0, 0) (T.pairs j)
  lanes : ∀ i, j < i → i < T.m → s.vg.v (ctrReg (8 - T.m + i)) = T.lane i
  key : s.vg.v .v29 = T.k 12
  ctr : s.vg.v .v30 = VRevOp.rev32b.eval (ctrLane T.nonce (T.c + T.m))
  high : 4 ≤ T.m - 1 - j → ∀ i < 6, s.vg.v (tableReg i) = tab T.H (6 + i)
  t2 : T.m - 1 - j = 2 → s.vg.v .v24 = tab T.H 4
  t0 : T.m - 1 - j = 0 → s.vg.v .v21 = tab T.H 1
  frame : Frame T.s0 s vectors [.x0, .x2]

theorem tab_eq (H : BitVec 128) :
    tab H 0 = swap (hPower (ghashTwist H) 0) ∧
    tab H 1 = karatsubaMid (hPower (ghashTwist H) 1) ++ karatsubaMid (hPower (ghashTwist H) 0) ∧
    tab H 2 = swap (hPower (ghashTwist H) 1) ∧ tab H 3 = swap (hPower (ghashTwist H) 2) ∧
    tab H 4 = karatsubaMid (hPower (ghashTwist H) 3) ++ karatsubaMid (hPower (ghashTwist H) 2) ∧
    tab H 5 = swap (hPower (ghashTwist H) 3) ∧ tab H 6 = swap (hPower (ghashTwist H) 4) ∧
    tab H 7 = karatsubaMid (hPower (ghashTwist H) 5) ++ karatsubaMid (hPower (ghashTwist H) 4) ∧
    tab H 8 = swap (hPower (ghashTwist H) 5) ∧ tab H 9 = swap (hPower (ghashTwist H) 6) ∧
    tab H 10 = karatsubaMid (hPower (ghashTwist H) 7) ++ karatsubaMid (hPower (ghashTwist H) 6) ∧
    tab H 11 = swap (hPower (ghashTwist H) 7) := by
  simp only [tab, htable8, htable4, List.cons_append, List.nil_append, List.getElem!_cons_zero,
    List.getElem!_cons_succ, byteswap128_eq, and_self]

theorem offset_sub (a : Addr) (x y : Nat) (hy : y ≤ x) (hx : x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x - (a + BitVec.ofNat 64 y)).toNat = x - y := by
  bv_omega

theorem read_storeBlocks_far (m : Mem) (a : Addr) (o : Nat → BitVec 128) (n : Nat) (hn : 16 * n < 2 ^ 64)
    (a' : Addr) (l : Nat) (h : ∀ b < l, 16 * n ≤ (a' + BitVec.ofNat 64 b - a).toNat) :
    (storeBlocks m a o n).read a' l = m.read a' l :=
  read_congr _ _ _ _ fun b hb => storeBlocks_other _ _ _ _ _ hn (h b hb)

/-- The registers the shifts write. `v1` keeps block 1's stream. -/
def shiftRegs : List VReg := [.v2, .v3, .v4, .v5, .v6, .v7, .v17, .v18, .v19, .v21, .v24, .v30]

/-- After the shifts for at most `l` blocks: the streams of blocks `1` to
`l - 1` end at `v7`, and the counter is backed up to `c + l`. -/
structure ShiftInv (T : Tail) (l : Nat) (s : S) : Prop where
  le : T.m ≤ l
  le8 : l ≤ 8
  frame : Frame T.s0 s shiftRegs []
  mem : s.vg.mem = T.s0.vg.mem
  lanes : ∀ i, 0 < i → i < l → s.vg.v (ctrReg (8 - l + i)) = T.lane i
  ctr : s.vg.v .v30 = VRevOp.rev32b.eval (ctrLane T.nonce (T.c + l))
  zero : l < 8 → (s.vg.v .v17, s.vg.v .v18, s.vg.v .v19) = (0, 0, 0)
  t24 : l ≤ 3 → s.vg.v .v24 = tab T.H 4
  t21 : l ≤ 1 → s.vg.v .v21 = tab T.H 1
  high : 5 ≤ l → ∀ i < 6, s.vg.v (tableReg i) = tab T.H (6 + i)
  gt : 1 < l → CondCode.gt.holds s.vg = decide (l - 1 < T.m)

namespace ShiftInv
variable {T : Tail} {l : Nat} {s : S}

theorem start (pre : TailPre T) : ShiftInv T 8 T.s0 :=
  ⟨pre.le, le_rfl, Frame.refl _ _ _, rfl, fun i _ hi => by rw [Nat.sub_self, Nat.zero_add]; exact pre.lanes i hi,
    pre.ctr, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => pre.high, fun _ => pre.gt⟩

/-- A shift for at most `l` blocks keeps the invariant, given what it computes. -/
theorem shift (pre : TailPre T) (h : ShiftInv T (l + 1) s) (hl : 1 ≤ l) (hm : T.m ≤ l) {s' : S}
    (fr : Frame s s' shiftRegs []) (mem : s'.vg.mem = s.vg.mem)
    (lanes : ∀ i, 0 < i → i < l →
      s'.vg.v (ctrReg (8 - l + i)) = if i = 1 then s.vg.v .v1 else s.vg.v (ctrReg (7 - l + i)))
    (ctr : s'.vg.v .v30 = VArr.s4.map2 (fun _ x y => x - y) (s.vg.v .v30) (s.vg.v .v31))
    (zero : (s'.vg.v .v17, s'.vg.v .v18, s'.vg.v .v19) =
      if l = 7 then (0, 0, 0) else (s.vg.v .v17, s.vg.v .v18, s.vg.v .v19))
    (t24 : s'.vg.v .v24 = if l = 3 then tab T.H 4 else s.vg.v .v24)
    (t21 : s'.vg.v .v21 = if l = 1 then tab T.H 1 else s.vg.v .v21)
    (gt : 1 < l → CondCode.gt.holds s'.vg = decide (l - 1 < T.m)) :
    ShiftInv T l s' := by
  have h8 := h.le8
  have hv1 : s.vg.v .v1 = T.lane 1 := by
    rw [h.frame.v .v1 (by decide)]; simpa [ctrReg] using pre.lanes 1 (by decide)
  have hinc : s.vg.v .v31 = ctrInc := by rw [h.frame.v .v31 (by decide)]; exact pre.inc
  refine ⟨hm, by omega, h.frame.trans fr, mem.trans h.mem, fun i h0 hi => ?_, ?_, fun hl7 => ?_,
    fun hl3 => ?_, fun hl1 => ?_, fun hl5 i hi => ?_, gt⟩
  · rw [lanes i h0 hi]
    split
    · rename_i hi1; subst hi1; exact hv1
    · rw [show 7 - l + i = 8 - (l + 1) + i by omega]; exact h.lanes i h0 (by omega)
  · rw [ctr, h.ctr, hinc, show T.c + (l + 1) = T.c + l + 1 by omega, sub_ctr]
  · rw [zero]; split
    · rfl
    · exact h.zero (by omega)
  · rw [t24]; split
    · rfl
    · exact h.t24 (by omega)
  · rw [t21]; split
    · rfl
    · exact h.t21 (by omega)
  · have e := h.high (by omega) i hi
    interval_cases i <;> simp only [tableReg, List.getElem!_cons_zero, List.getElem!_cons_succ] at e ⊢
    · rw [fr.v .v20 (by decide)]; exact e
    · rw [t21]; simp only [show ¬ l = 1 by omega, ↓reduceIte]; exact e
    · rw [fr.v .v22 (by decide)]; exact e
    · rw [fr.v .v23 (by decide)]; exact e
    · rw [t24]; simp only [show ¬ l = 3 by omega, ↓reduceIte]; exact e
    · rw [fr.v .v25 (by decide)]; exact e

end ShiftInv

namespace TailInv
variable {T : Tail} {j : Nat} {s : S}

/-- The next block's input, read before or after this block's store. -/
theorem next (pre : TailPre T) (h : TailInv T j s) (hj : j + 1 < T.m) (v : BitVec 128) :
    (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x0) 16 = T.inp (j + 1) ∧
      s.vg.mem.read (s.vg.gpr .x0) 16 = T.inp (j + 1) := by
  have hm := pre.le
  have e : s.vg.mem.read (s.vg.gpr .x0) 16 = T.inp (j + 1) := by
    rw [h.mem, h.x0, Tail.inp, block]
    apply read_storeBlocks_far _ _ _ _ (by omega)
    intro b hb
    rw [add_ofNat, add_sub_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, e⟩
  rw [read_write_far _ _ _ _ _ _ fun b hb => ?_, e]
  rw [h.x0, h.x2, add_ofNat, offset_sub _ _ _ (by omega) (by omega)]
  omega

/-- Table entries, read before or after this block's store. -/
theorem table (pre : TailPre T) (h : TailInv T j s) (i : Nat) (hi : i < 12) (v : BitVec 128) :
    (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x6 + BitVec.ofNat 64 (16 * i)) 16 = tab T.H i ∧
      s.vg.mem.read (s.vg.gpr .x6 + BitVec.ofNat 64 (16 * i)) 16 = tab T.H i := by
  have hm := pre.le
  have hl := h.lt
  have g6 : s.vg.gpr .x6 = T.s0.vg.gpr .x6 := h.frame.gpr .x6 (by decide)
  have far (b : Nat) (hb : b < 16) : 16 * T.m ≤ (T.s0.vg.gpr .x6 + BitVec.ofNat 64 (16 * i) +
      BitVec.ofNat 64 b - T.q).toNat := by
    rw [add_ofNat]; exact pre.dtable _ (by omega)
  have e : s.vg.mem.read (s.vg.gpr .x6 + BitVec.ofNat 64 (16 * i)) 16 = tab T.H i := by
    rw [h.mem, g6, read_storeBlocks_far _ _ _ _ (by omega) _ _ fun b hb => le_trans (by omega) (far b hb)]
    exact pre.table i hi
  refine ⟨?_, e⟩
  rw [read_write_far _ _ _ _ _ _ fun b hb => ?_, e]
  have := far b hb
  rw [g6, h.x2]
  generalize T.s0.vg.gpr .x6 + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 b = x at *
  generalize T.q = q at *
  bv_omega

theorem regions (pre : TailPre T) (h : TailInv T j s) :
    InRegions s.vg.wr (s.vg.gpr .x2) 16 ∧
      (j + 1 < T.m → InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x0) 16) ∧
      ∀ i < 12, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x6 + BitVec.ofNat 64 (16 * i)) 16 := by
  rw [h.frame.rd, h.frame.wr, h.x0, h.x2, h.frame.gpr .x6 (by decide)]
  exact ⟨pre.rbuf j h.lt, fun hj => inRegions_append (pre.rbuf (j + 1) hj), pre.rtable⟩

/-- The streams' registers. -/
def laneRegs8 : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7]

theorem ctrReg_not_mem {vs : List VReg} (h : ∀ r ∈ laneRegs8, r ∉ vs) {i : Nat} (hi : i < 8) :
    ctrReg i ∉ vs := by
  apply h; interval_cases i <;> simp [ctrReg, laneRegs8]

theorem mem_vectors (r : VReg) : r ∈ vectors := by
  cases r <;> decide

/-- A step leaving `K` more blocks keeps the invariant, given what it
computes from the state before it. -/
theorem step (pre : TailPre T) (h : TailInv T j s) {K : Nat} (hK : T.m - 1 - j = K) (h1 : 1 ≤ K)
    {s' : S} {regs : List VReg} (hregs : ∀ r ∈ .v29 :: .v30 :: laneRegs8, r ∉ regs)
    (fr : Frame s s' regs [.x0, .x2])
    (x0 : s'.vg.gpr .x0 = s.vg.gpr .x0 + 16#64) (x2 : s'.vg.gpr .x2 = s.vg.gpr .x2 + 16#64)
    (mem : s'.vg.mem = s.vg.mem.write (s.vg.gpr .x2) 16 (s.vg.v (if T.enc then .v9 else .v12)))
    (ct : s'.vg.v .v9 =
      if T.enc then T.inp (j + 1) ^^^ s.vg.v (ctrReg (8 - K)) ^^^ s.vg.v .v29 else T.inp (j + 1))
    (out : T.enc = false → s'.vg.v .v12 = T.inp (j + 1) ^^^ s.vg.v (ctrReg (8 - K)) ^^^ s.vg.v .v29)
    (v16 : s'.vg.v .v16 = 0)
    (sums : (s'.vg.v .v17, s'.vg.v .v18, s'.vg.v .v19) =
      accum (if K = 7 then (0, 0, 0) else (s.vg.v .v17, s.vg.v .v18, s.vg.v .v19))
        [(reverseBytesQuad32 (s.vg.v .v9) ^^^ swap (s.vg.v .v16), hPower (ghashTwist T.H) K)])
    (high : 5 ≤ K → ∀ i < 6, s'.vg.v (tableReg i) = s.vg.v (tableReg i))
    (t2 : K = 3 → s'.vg.v .v24 = tab T.H 4)
    (t0 : K = 1 → s'.vg.v .v21 = tab T.H 1) :
    TailInv T (j + 1) s' := by
  have hm := pre.le
  have hl := h.lt
  have lane : s.vg.v (ctrReg (8 - K)) = T.lane (j + 1) := by
    rw [← h.lanes (j + 1) (by omega) (by omega), show 8 - T.m + (j + 1) = 8 - K by omega]
  have nxt (b : Bool) : (T.inp (j + 1) ^^^ s.vg.v (ctrReg (8 - K)) ^^^ s.vg.v .v29) = T.out (j + 1) := by
    rw [lane, h.key, Tail.out, Tail.lane, keystream, ← aesRounds192_eq, BitVec.xor_assoc]
  refine ⟨by omega, ?_, ?_, ?_, ?_, fun he => ?_, ?_, fun _ => ?_, fun i hi hi' => ?_, ?_, ?_,
    fun hk i hi => ?_, fun hk => t2 (by omega), fun hk => t0 (by omega), ?_⟩
  · rw [x0, h.x0, add_ofNat, show 16 * (j + 1) + 16 = 16 * (j + 1 + 1) by omega]
  · rw [x2, h.x2, add_ofNat, show 16 * j + 16 = 16 * (j + 1) by omega]
  · rw [mem, h.mem, h.x2]
    cases he : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [h.out he]; rfl
    · rw [h.ct, Tail.ct, he]; rfl
  · rw [ct, nxt true, Tail.ct]
  · rw [out he, nxt false]
  · simp only [v16, Tail.pend, show j + 1 ≠ 0 by omega, ↓reduceIte, swap_zero]
  · rw [T.pairs_succ, accum_append, hK, sums, h.ct, h.pend, swap_swap]
    congr 1
    by_cases h7 : K = 7
    · simp only [h7, ↓reduceIte, show j = 0 by omega]; rfl
    · simp only [h7, ↓reduceIte]; exact h.sums (by omega)
  · rw [fr.v _ (ctrReg_not_mem (fun r hr => hregs r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      (by omega))]
    exact h.lanes i (by omega) hi'
  · rw [fr.v _ (hregs _ (by simp))]; exact h.key
  · rw [fr.v _ (hregs _ (by simp))]; exact h.ctr
  · rw [high (by omega) i hi]; exact h.high (by omega) i hi
  · exact h.frame.trans (fr.mono (fun r _ => mem_vectors r) fun r hr => hr)

/-- After the shifts for exactly `m` blocks, the first step's state. -/
theorem start (pre : TailPre T) (h : ShiftInv T T.m s) : TailInv T 0 s := by
  have hp := pre.pos
  have fv (r : VReg) (hr : r ∉ shiftRegs) : s.vg.v r = T.s0.vg.v r := h.frame.v r hr
  refine ⟨hp, ?_, ?_, h.mem, ?_, fun he => ?_, ?_, fun hk => ?_, fun i hi hi' => h.lanes i hi hi', ?_, h.ctr,
    fun hk => h.high (by omega), fun hk => h.t24 (by omega), fun hk => h.t21 (by omega),
    h.frame.mono (fun r _ => mem_vectors r) fun r hr => by simp at hr⟩
  · rw [h.frame.gpr .x0 (by simp), pre.x0]
  · rw [h.frame.gpr .x2 (by simp), Nat.mul_zero, add_zero64]; rfl
  · rw [fv .v9 (by decide), pre.ct]
  · rw [fv .v12 (by decide), pre.out he]
  · rw [fv .v16 (by decide), pre.pend]; rfl
  · rw [h.zero (by omega)]; rfl
  · rw [fv .v29 (by decide), pre.key]

end TailInv

end rind.aarch64.gcm8x192
