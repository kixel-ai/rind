module
public import Rind.Aarch64.AesGcm8x192Delayed
public import Rind.Aarch64.AesGcm8x192PrepretailEnc
public import Rind.Aarch64.AesGcm8x192PrepretailDec
public import Rind.Aarch64.AesGcm8x192Tail
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

namespace rind.aarch64.gcm8x192

/-!
# The full groups

From where the prologue ends, the program skips to the tail when the
buffer has no full group before it, and otherwise runs the first group
(`first_ok`), the main loop over the rest (`First.run`), and the prepretail,
which hashes the last group and computes the tail's streams. Either way it
leaves `Full`: the groups stored in place, their hash folded into `v19`, and
the streams of the counter past them.
-/

/-- The branch over the full groups. -/
def fullProg (enc : Bool) : Prog I :=
  .ite (.flags .hs) (.block [])
    (.seq (.block (if enc then AesGcm8x192.encFirst else AesGcm8x192.decFirst))
      (.seq (.ite (.flags .hs) (.block []) (if enc then AesGcm8x192.encMainLoop else AesGcm8x192.decMainLoop))
        (.block (if enc then AesGcm8x192.encPrepretail else AesGcm8x192.decPrepretail))))

/-- What the `G` full groups leave from `s1`. -/
structure Full (enc : Bool) (s1 s : S) (nonce : BitVec 96) (c : Nat) (k : Nat → BitVec 128)
    (H tag : BitVec 128) (G : Nat) : Prop where
  streams : Streams s nonce (c + 8 * G) k
  acc : s.vg.v .v19 = nistGhash H tag (listOfSeq (hashBlock enc s1 nonce c k) (8 * G))
  mem : s.vg.mem = storeBlocks s1.vg.mem (s1.vg.gpr .x0)
    (fun i => block s1.vg.mem (s1.vg.gpr .x0) i ^^^ keystream nonce c k i) (8 * G)
  x0 : s.vg.gpr .x0 = s1.vg.gpr .x0 + BitVec.ofNat 64 (128 * G)
  x2 : s.vg.gpr .x2 = s1.vg.gpr .x0 + BitVec.ofNat 64 (128 * G)
  frame : Frame s1 s vectors [.x0, .x2]

theorem prepretail_ok (enc : Bool) {s : S} {nonce : BitVec 96} {c : Nat} {k : Nat → BitVec 128} {H : BitVec 128}
    (pre : RoundPre s nonce c k H) :
    ∃ s' t, execBlock I (if enc then AesGcm8x192.encPrepretail else AesGcm8x192.decPrepretail) s = some (s', t) ∧
      Streams s' nonce c k ∧
      s'.vg.v .v19 = nistGhash H (s.vg.v .v19) ((List.range 8).map fun i => reverseBytesQuad32 (s.vg.v (blockReg i))) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' clobbered [] := by
  cases enc
  · obtain ⟨s', t, e, h1, h2, h3, -, h5⟩ := decPrepretail_ok pre; exact ⟨s', t, e, h1, h2, h3, h5⟩
  · obtain ⟨s', t, e, h1, h2, h3, -, h5⟩ := encPrepretail_ok pre; exact ⟨s', t, e, h1, h2, h3, h5⟩

theorem full_ok (enc : Bool) {s1 : S} {nonce : BitVec 96} {c : Nat} {k : Nat → BitVec 128} {H tag : BitVec 128}
    {G : Nat} (streams : Streams s1 nonce c k) (v19 : s1.vg.v .v19 = tag) (hs : LoopStatic s1 k H G)
    (hx : s1.vg.gpr .x5 = s1.vg.gpr .x0 + BitVec.ofNat 64 (128 * G)) (cond : atTail s1)
    (hfit : (s1.vg.gpr .x0).toNat + 128 * G < 2 ^ 64) :
    ∃ t s, Exec I (fullProg enc) s1 t s ∧ Full enc s1 s nonce c k H tag G := by
  have ev : I.eval (.flags .hs) s1 = some (decide (G = 0)) := by
    change some s1.vg.c = _
    rw [cond, hx]
    simp only [Option.some.injEq, decide_eq_decide, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  cases G with
  | zero =>
    refine ⟨_, s1, Exec.iteT (by rw [ev]; rfl) (Exec.block rfl), ?_⟩
    refine ⟨by simpa using streams, by simp [v19, listOfSeq, nistGhash], rfl, by simp, ?_,
      Frame.refl _ _ _⟩
    simp [hs.inPlace]
  | succ N =>
    have hb := hs.bound
    have hw : ∀ i < 8, InRegions s1.vg.wr (s1.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 :=
      fun i hi => hs.rbuf i (by omega)
    obtain ⟨s2, t2, e2, hF⟩ := first_ok enc streams hs.inPlace hw
    obtain ⟨s3, t3, x3, hI⟩ := hF.run streams.inc hs hx hfit
    have st2 := hF.static hs
    obtain ⟨s4, t4, e4, hS, h19, hmem, fr4⟩ := prepretail_ok enc (roundPre_of_inv st2 hI le_rfl)
    refine ⟨_, s4, Exec.iteF (by rw [ev]; rfl) (Exec.seq (Exec.block e2) (Exec.seq x3 (Exec.block e4))), ?_⟩
    have g0 : s4.vg.gpr .x0 = s3.vg.gpr .x0 := fr4.gpr .x0 (by simp)
    have g2 : s4.vg.gpr .x2 = s3.vg.gpr .x2 := fr4.gpr .x2 (by simp)
    have off : s1.vg.gpr .x0 + 128#64 + BitVec.ofNat 64 (128 * N) = s1.vg.gpr .x0 + BitVec.ofNat 64 (128 * (N + 1)) := by
      rw [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, add_ofNat]; congr 2; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show c + 8 * (N + 1) = c + 8 + 8 * N by ring]; exact hS
    · rw [h19, hI.ghash, hF.acc hb N (by omega), ← v19, ← hash_append, listOfSeq, listOfSeq,
        show 8 * (N + 1) = 8 * N + 8 by ring, List.range_add, List.map_append, List.map_map]
      congr 2
      apply List.map_congr_left
      intro i hi
      rw [Function.comp_apply, hI.blocks i (List.mem_range.1 hi), hF.pending hb N le_rfl i (List.mem_range.1 hi)]
    · rw [hmem, hI.mem, hF.memory hb N le_rfl, memAfter_eq]
    · rw [g0, hI.x0, hF.x0, off]
    · rw [g2, hI.x2, hF.x0, off]
    · refine (hF.frame.mono (fun r _ => TailInv.mem_vectors r) fun _ m => m).trans ?_
      refine Frame.trans ⟨fun r hr => ?_, fun r hr => absurd (TailInv.mem_vectors r) hr, hI.sp, hI.others, hI.x29⟩
        (fr4.mono (fun r _ => TailInv.mem_vectors r) (by simp))
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact hI.gpr r hr.1 hr.2

/-- info: 'rind.aarch64.gcm8x192.full_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full_ok

end rind.aarch64.gcm8x192
