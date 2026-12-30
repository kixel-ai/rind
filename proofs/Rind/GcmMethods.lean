module
public import Rind.GcmStreamProof
public import Rind.GcmCounter
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

namespace rind.gcm

/-- The translated CTR call starts at the requested block of Vale's GCTR. -/
private theorem ctr_output (d : Spec) (m : Nat) (input out : Bytes) (c : U32)
    (hc : c.val = (1 + m) % 2^32)
    (ho : out.map (·.bv) = aesCtr d.alg d.key 32 (d.nonce.val.map (·.bv) ++ be32 c.val)
      (input.map (·.bv))) : Output d (16 * m) input out := by
  have hl : out.length = input.length := by simpa [aesCtr] using congrArg List.length ho
  have hn : (d.nonce.val.map (·.bv)).length = 12 := by simp
  refine ⟨hl, fun i hi => ?_⟩
  rw [← getElem!_bvs _ (by omega : i < out.length), ho, aesCtr,
    getElem!_range_map _ (by simpa using hi : i < (input.map (·.bv)).length), getElem!_bvs _ hi,
    be128_ctrBlock _ hn, hc, Nat.mod_add_mod, aesBlock,
    leQuad32ToBytes_getElem! _ (by omega), ksByte, Spec.j, initial_nonce_counter _ _ hn,
    show (16 * m + i) / 16 = m + i / 16 by omega, show (16 * m + i) % 16 = i % 16 by omega,
    inc32_nonce_counter _ hn, Nat.add_assoc]

/-- The counter block a CTR call's nonce and count make, counted from J₀. -/
theorem counter_block (d : Spec) (m c : Nat) (hc : c = (1 + m) % 2^32) :
    leBytesToQuad32 (d.nonce.val.map (·.bv) ++ be32 c) = reverseBytesQuad32 (inc32 d.j m) := by
  have hn : (d.nonce.val.map (·.bv)).length = 12 := by simp
  rw [Spec.j, initial_nonce_counter _ _ hn, inc32_nonce_counter _ hn, hc]

/-- The two translated methods meet the steps' contract, for every initial accumulator. -/
theorem methods_correct (d : Spec) (ctr : U32 → Slice U8 → Result (Slice U8))
    (ghash : Block → Slice Block → Result Block)
    (hc : ∀ c (input : Slice U8), input.length < 2^63 → ctr c input ⦃ out =>
      out.val.map (·.bv) = aesCtr d.alg d.key 32 (d.nonce.val.map (·.bv) ++ be32 c.val) (input.val.map (·.bv)) ⦄)
    (hg : ∀ xi (blocks : Slice Block), (blocks.val.flatMap (·.val)).length ≤ Usize.max →
      (blocks.val.flatMap (·.val)).length < 2^63 → ghash xi blocks ⦃ out =>
        poly out = hash d (poly xi) (blocks.val.flatMap (·.val)) ⦄) :
    Correct d (2^63) ctr ghash :=
  ⟨by decide, fun m c input hm hi => WP.spec_mono
    (hc c input (hi.trans_lt (by decide))) fun _ ho => ctr_output d m _ _ _ hm ho, hg⟩

/-- The counter block of a nonce and a count, as GCM increments it. -/
def counterQ (nonce : Std.Array U8 12#usize) (c : Nat) : Quad32 :=
  reverseBytesQuad32 (leBytesToQuad32 (nonce.val.map (·.bv) ++ be32 c))

theorem counterQ_add (nonce : Std.Array U8 12#usize) (c i : Nat) :
    counterQ nonce ((c + i) % 2 ^ 32) = inc32 (counterQ nonce c) i := by
  have hn : (nonce.val.map (·.bv)).length = 12 := by simp
  rw [counterQ, ← inc32_nonce_counter _ hn, reverseBytesQuad32_involutive, counterQ]

theorem be32_from_be_bytes (a : Std.Array U8 4#usize) :
    be32 (core.num.U32.from_be_bytes a).val = a.val.map (·.bv) := by
  have ha : (a.val.map (·.bv)).length = 4 := by simp
  have hv : (core.num.U32.from_be_bytes a).val = ofBe (List.replicate 12 0 ++ a.val.map (·.bv)) := by
    unfold core.num.U32.from_be_bytes
    simp only [UScalar.val, BitVec.toNat_cast]
    rw [toNat_fromBEBytes, ofBe_append]
    simp [ofBe]
  rw [hv, be32, be128_ofBe _ (by simp), List.drop_left' (by simp)]

/-- A counter block's first 12 bytes are its nonce, and the last 4 its count. -/
theorem counterQ_split (nonce : Std.Array U8 12#usize) (c : Std.Array U8 4#usize) (y : Bytes)
    (h : nonce.val ++ c.val = y) :
    counterQ nonce (core.num.U32.from_be_bytes c).val = reverseBytesQuad32 (leBytesToQuad32 (y.map (·.bv))) := by
  rw [counterQ, be32_from_be_bytes, ← List.map_append, h]

/-- SP 800-38A's CTR with a 32-bit count is GCTR from the same block. -/
theorem aesCtr_gctr (alg : Algorithm) (key : List (BitVec 8)) (nonce : Std.Array U8 12#usize) (c : Nat)
    (input : List (BitVec 8)) :
    aesCtr alg key 32 (nonce.val.map (·.bv) ++ be32 c) input =
      gctrEncrypt (counterQ nonce c) input alg (seqNat8ToSeqNat32LE key) := by
  have hn : (nonce.val.map (·.bv)).length = 12 := by simp
  apply eq_gctr _ _ _ _ _ (by simp [aesCtr])
  intro i hi
  rw [aesCtr, getElem!_range_map _ hi, be128_ctrBlock _ hn, aesBlock, leQuad32ToBytes_getElem! _ (by omega),
    ksByte, counterQ, inc32_nonce_counter _ hn]

/-- What a whole message needs of the key's two translated methods: the steps'
contract under every nonce, and CTR from any counter over up to `cap` bytes,
by the method for a public counter and the one for a secret counter. -/
structure Whole (alg : Algorithm) (key : List (BitVec 8)) (cap : Nat)
    (ctr secret : Std.Array U8 12#usize → U32 → Slice U8 → Result (Slice U8))
    (ghash : Block → Slice Block → Result Block) : Prop where
  steps : ∀ nonce aad, Correct ⟨alg, key, nonce, aad⟩ cap (ctr nonce) ghash
  ctr : ∀ nonce (c : U32) (input : Slice U8), input.length < cap → ctr nonce c input ⦃ out =>
    out.val.map (·.bv) =
      gctrEncrypt (counterQ nonce c.val) (input.val.map (·.bv)) alg (seqNat8ToSeqNat32LE key) ⦄
  secret : ∀ nonce (c : U32) (input : Slice U8), input.length < cap → secret nonce c input ⦃ out =>
    out.val.map (·.bv) =
      gctrEncrypt (counterQ nonce c.val) (input.val.map (·.bv)) alg (seqNat8ToSeqNat32LE key) ⦄

end rind.gcm
