module
public import Rind.Aarch64.AesGcm8x192Entry
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

namespace rind.aarch64.gcm8x192

/-!
# The tail's last block

After the chain, `TailInv` at `m - 1` and what `LastStatic` adds of the
tail's start give `LastPre`. The last block then stores block `m - 1`, the
next counter block and the tag, which is SP 800-38D's GHASH of the tail's
blocks from the hash before them (`Tail.hash`).
-/

/-- What the last block needs of the tail's start beyond `TailPre`: a
whole number of blocks in bits in `x1`, the reduction constant at `x10`,
the tag at `x3` and the counter block at `x16` writable, and the counter
block, the constant and the table apart from each other and the blocks. -/
structure LastStatic (T : Tail) : Prop where
  whole : T.s0.vg.gpr .x1 &&& bitMask 7 0 = 0#64
  modc : T.s0.vg.mem.read (T.s0.vg.gpr .x10) 8 = 0xc200000000000000#64
  rmod : InRegions (T.s0.vg.rd ++ T.s0.vg.wr) (T.s0.vg.gpr .x10) 8
  xi : InRegions T.s0.vg.wr (T.s0.vg.gpr .x3) 16
  ctr : InRegions T.s0.vg.wr (T.s0.vg.gpr .x16) 16
  dctr : ∀ i < 16, 16 * T.m ≤ (T.s0.vg.gpr .x16 + BitVec.ofNat 64 i - T.q).toNat
  dmod : ∀ i < 8, 16 * T.m ≤ (T.s0.vg.gpr .x10 + BitVec.ofNat 64 i - T.q).toNat
  dtable : ∀ i < 16, 16 ≤ (T.s0.vg.gpr .x6 + BitVec.ofNat 64 i - T.s0.vg.gpr .x16).toNat
  dmodctr : ∀ i < 8, 16 ≤ (T.s0.vg.gpr .x10 + BitVec.ofNat 64 i - T.s0.vg.gpr .x16).toNat

theorem pows_range (H : BitVec 128) (f : Nat → BitVec 128) : ∀ n,
    pows H ((List.range n).map f) = (List.range n).map fun i => (f i, hPower (ghashTwist H) (n - 1 - i))
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, pows, List.length_map, List.length_range,
      pows_range H (f ∘ Nat.succ) n, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.add_sub_cancel, Nat.sub_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i hi
    rw [show n - (i + 1) = n - 1 - i by omega]

/-- The tail's blocks hash, from the hash before them, as `reduceAll` of
`pairs`, the blocks paired with the powers the steps multiply them by. -/
theorem Tail.hash (T : Tail) (hm : 0 < T.m) :
    nistGhash T.H T.acc ((List.range T.m).map fun i => reverseBytesQuad32 (T.ct i)) = reduceAll (T.pairs T.m) := by
  have hp : T.pairs T.m = pows T.H ((List.range T.m).map fun i => reverseBytesQuad32 (T.ct i) ^^^ T.pend i) := by
    rw [pows_range]; rfl
  obtain ⟨n, hn⟩ : ∃ n, T.m = n + 1 := ⟨T.m - 1, by omega⟩
  rw [hp, hn, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map,
    nistGhash_reduceAll]
  have hz : ∀ x : BitVec 128, x ^^^ (0 : BitVec 128) = x := fun x => by
    rw [show (0 : BitVec 128) = 0#128 from rfl]; exact BitVec.xor_zero ..
  simp only [Tail.pend, Function.comp_def, ↓reduceIte, Nat.add_one_ne_zero, hz]

theorem lastPre_of {T : Tail} {s : S} (pre : TailPre T) (st : LastStatic T) (h : TailInv T (T.m - 1) s) :
    LastPre s T.H := by
  have hm := pre.le
  have hp := pre.pos
  have hrd := h.frame.rd
  have hwr := h.frame.wr
  have g1 := h.frame.gpr .x1 (by decide)
  have g3 := h.frame.gpr .x3 (by decide)
  have g6 := h.frame.gpr .x6 (by decide)
  have g10 := h.frame.gpr .x10 (by decide)
  have g16 := h.frame.gpr .x16 (by decide)
  have hb : 16 * (T.m - 1) < 2 ^ 64 := by omega
  have far (a : Addr) (n : Nat) (hd : ∀ b < n, 16 * T.m ≤ (a + BitVec.ofNat 64 b - T.q).toNat) (b : Nat) (hb' : b < n) :
      16 ≤ (a + BitVec.ofNat 64 b - (T.q + BitVec.ofNat 64 (16 * (T.m - 1)))).toNat := by
    have := hd b hb'
    rw [show a + BitVec.ofNat 64 b - (T.q + BitVec.ofNat 64 (16 * (T.m - 1))) =
      (a + BitVec.ofNat 64 b - T.q) - BitVec.ofNat 64 (16 * (T.m - 1)) by bv_omega]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨E0, E1, -⟩ := tab_eq T.H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [g1]; exact st.whole
  · rw [h.mem, g6, read_storeBlocks_far _ _ _ _ hb _ _ fun b hb' => ?_]
    · have := pre.table 0 (by decide)
      rw [Nat.mul_zero, add_zero64] at this
      rw [this, E0]; rfl
    · have := pre.dtable b (by omega); omega
  · rw [h.t0 (by omega), E1, lo_append]; rfl
  · rw [h.mem, g10, read_storeBlocks_far _ _ _ _ hb _ _ fun b hb' => by have := st.dmod b hb'; omega]
    exact st.modc
  · have := pre.rtable 0 (by decide)
    rw [Nat.mul_zero, add_zero64] at this
    rw [hrd, hwr, g6]; exact this
  · rw [hrd, hwr, g10]; exact st.rmod
  · rw [hwr, h.x2]; exact pre.rbuf _ (by omega)
  · rw [hwr, g3]; exact st.xi
  · rw [hwr, g16]; exact st.ctr
  · rw [g16, h.x2]; exact far _ 16 st.dctr i hi
  · rw [g6, g16]; exact st.dtable i hi
  · rw [g10, h.x2]; exact far _ 8 st.dmod i hi
  · rw [g10, g16]; exact st.dmodctr i hi

/-- The last block stores the tail's last output, the next counter block,
and the tag, the hash of the tail's blocks from `acc`. -/
theorem tailEnd_ok {T : Tail} {s : S} (pre : TailPre T) (st : LastStatic T) (h : TailInv T (T.m - 1) s) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encLast else AesGcm8x192.decLast) s = some (s', t) ∧
      s'.vg.mem = ((storeBlocks T.s0.vg.mem T.q T.out T.m).write (T.s0.vg.gpr .x16) 16
          (ctrLane T.nonce (T.c + T.m))).write (T.s0.vg.gpr .x3) 16
          (reverseBytesQuad32 (nistGhash T.H T.acc ((List.range T.m).map fun i => reverseBytesQuad32 (T.ct i)))) ∧
      Frame T.s0 s' vectors [.x0, .x2, .x1, .x7, .x8, .x13, .x14] := by
  have hp := pre.pos
  obtain ⟨s', t, e, hm, fr⟩ := last_ok T.enc (lastPre_of pre st h)
  refine ⟨s', t, e, ?_, (h.frame.mono (fun _ m => m) (by simp)).trans (fr.mono (fun _ m => m) (by simp))⟩
  have e1 : T.m - 1 + 1 = T.m := by omega
  have hsum : (s.vg.v .v17, s.vg.v .v18, s.vg.v .v19) = accum (0, 0, 0) (T.pairs (T.m - 1)) :=
    h.sums (by have := pre.le; omega)
  have hpairs := T.pairs_succ (T.m - 1)
  rw [e1, Nat.sub_self] at hpairs
  have hash : lastHash s T.H =
      nistGhash T.H T.acc ((List.range T.m).map fun i => reverseBytesQuad32 (T.ct i)) := by
    rw [T.hash hp, hpairs, lastHash, reduceAll, accum_append, ← hsum, h.ct, h.pend, swap_swap]
    rfl
  have hstore : storeBlocks T.s0.vg.mem T.q T.out T.m =
      (storeBlocks T.s0.vg.mem T.q T.out (T.m - 1)).write (T.q + BitVec.ofNat 64 (16 * (T.m - 1))) 16
        (T.out (T.m - 1)) := by
    conv => lhs; rw [← e1]
    rfl
  have hv : s.vg.v (if T.enc then .v9 else .v12) = T.out (T.m - 1) := by
    cases he : T.enc
    · exact h.out he
    · simp only [↓reduceIte, h.ct, Tail.ct, he]
  rw [hm, hv, h.mem, h.x2, h.ctr, rev32b_rev32b, hash, hstore, h.frame.gpr .x16 (by decide),
    h.frame.gpr .x3 (by decide)]

/-- info: 'rind.aarch64.gcm8x192.tailEnd_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tailEnd_ok

end rind.aarch64.gcm8x192
