module
public import Rind.GcmStreamModel
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.gcm

local notation "P" => Polynomial (ZMod 2)

/-- The inputs fixed when a message starts. -/
structure Spec where
  alg : Algorithm
  key : List (BitVec 8)
  nonce : Std.Array U8 12#usize
  aad : Bytes

abbrev Spec.kw (d : Spec) := seqNat8ToSeqNat32LE d.key
abbrev Spec.h (d : Spec) := aesEncrypt d.alg d.kw (mkfour 0 0 0 0)
noncomputable abbrev Spec.j (d : Spec) := computeIvBE d.h (d.nonce.val.map (·.bv))
noncomputable abbrev Spec.H (d : Spec) := polyLE d.h

/-- Offset in bytes relative to J₀. The mask starts at zero, the message at 16. -/
def Output (d : Spec) (off : Nat) (input out : Bytes) : Prop :=
  out.length = input.length ∧ ∀ i < input.length,
    out[i]!.bv = input[i]!.bv ^^^ ksByte d.alg d.kw d.j (off + i)

def Stream (d : Spec) (off : Nat) (stream : Bytes) : Prop :=
  ∀ i < stream.length, stream[i]!.bv = ksByte d.alg d.kw d.j (off + i)

noncomputable def hash (d : Spec) (xi : P) (bytes : Bytes) : P :=
  ghashPoly d.H xi ((padBlocks bytes).map toPoly)

noncomputable def digest (d : Spec) (bytes : Bytes) := hash d (hash d 0 d.aad) bytes

noncomputable abbrev poly (xi : Block) := toPoly (blockBE xi.val)

/-- Only the per-call inputs are slices. Every CTR call is at most one chunk. -/
structure Correct (d : Spec) (k : Methods) : Prop where
  ctr : ∀ m input, input.length ≤ 192 * 16 →
    k.ctr ((1 + m) % 2^32) input ⦃ out => Output d (16 * m) input out ⦄
  ghash : ∀ xi input, input.length % 16 = 0 → input.length ≤ Usize.max → input.length < 2^63 →
    k.ghash xi input ⦃ out => poly out = hash d (poly xi) input ⦄

variable {d : Spec} {k : Methods} {s : Cursor} {c a b x y : Bytes} {off : Nat}

theorem Output.append (hx : Output d off a x) (hy : Output d (off + a.length) b y) :
    Output d off (a ++ b) (x ++ y) := by
  obtain ⟨hl, hx⟩ := hx
  refine ⟨by simp [hl, hy.1], fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases h : i < a.length
  · rw [getElem!_append_of_lt _ _ (by omega), getElem!_append_of_lt _ _ h, hx i h]
  · rw [getElem!_append_of_ge _ _ (by omega), getElem!_append_of_ge _ _ (by omega),
      hl, hy.2 _ (by omega), show off + a.length + (i - a.length) = off + i by omega]

theorem Output.gctr (hx : Output d (16 * off) a x) :
    x.map (·.bv) = gctrEncrypt (inc32 d.j off) (a.map (·.bv)) d.alg d.kw := by
  apply eq_gctr _ _ _ _ _ (by simp [hx.1])
  intro i hi
  rw [List.length_map] at hi
  rw [modes.getElem!_bvs _ (by rwa [hx.1]), modes.getElem!_bvs _ hi, hx.2 i hi, ksByte_inc]

theorem Stream.consume (h : Stream d off b) (ha : a.length ≤ b.length) :
    Output d off a (xorBytes a b) ∧ Stream d (off + a.length) (b.drop a.length) := by
  have hl : (xorBytes a b).length = a.length := by simp [xorBytes, ha]
  refine ⟨⟨hl, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [getElem!_pos (xorBytes a b) i (by omega), getElem!_pos a i hi,
      ← h i (by omega), getElem!_pos b i (by omega)]
    simp only [xorBytes, List.getElem_zipWith]
  · rw [List.length_drop] at hi
    rw [getElem!_pos (b.drop a.length) i (by simpa using hi),
      List.getElem_drop, ← getElem!_pos b _ (by omega), h _ (by omega), Nat.add_assoc]

private theorem hash_append (d : Spec) (z : P) (a b : Bytes) (ha : a.length % 16 = 0) :
    hash d z (a ++ b) = hash d (hash d z a) b := by
  have hj : a.length = 16 * (a.length / 16) := by omega
  have hr : chunksRest 16 a = [] := List.eq_nil_of_length_eq_zero (by rw [chunksRest_length]; omega)
  simp only [hash, padBlocks, chunksOf_append (by omega) _ _ _ hj, chunksRest_append (by omega) _ _ _ hj,
    hr, ite_true, List.append_nil, List.map_append, List.append_assoc, ghashPoly_append]

private theorem pad_one (h : a.length = 16) : padBlocks a = [blockBE a] := by
  have hr : chunksRest 16 a = [] := List.eq_nil_of_length_eq_zero (by rw [chunksRest_length, h])
  rw [padBlocks, chunksOf_16 _ h, ite_eq_left hr, List.append_nil, List.map_singleton]

private theorem pad_short (h : a.length < 16) (hne : a ≠ []) : padBlocks (pad a) = padBlocks a := by
  rw [pad_one (by simp [pad]; omega), padBlocks, chunksOf_of_lt h, chunksRest_of_lt h, ite_eq_right hne]
  rfl

/-- All ciphertext has entered GHASH and no stream bytes are live. -/
structure Boundary (d : Spec) (s : Cursor) (c : Bytes) : Prop where
  aligned : c.length % 16 = 0
  count : s.counter = (2 + c.length / 16) % 2^32
  hashed : poly s.xi = digest d c

/-- A live block holds the ciphertext prefix followed by exactly the unused keystream. -/
inductive Ready (d : Spec) (s : Cursor) : Bytes → Prop
  | whole {c : Bytes} (h : Boundary d s c) : Ready d s c
  | part {full pending unused : Bytes}
      (aligned : full.length % 16 = 0) (pos : 0 < pending.length) (short : pending.length < 16)
      (count : s.counter = (2 + full.length / 16 + 1) % 2^32) (hashed : poly s.xi = digest d full)
      (block : s.block = pending ++ unused) (size : pending.length + unused.length = 16)
      (stream : Stream d (16 + (full ++ pending).length) unused) : Ready d s (full ++ pending)

theorem start_spec (h : Correct d k) (ha : d.aad.length < 2^61) (hu : d.aad.length ≤ Usize.max) :
    start k d.aad ⦃ r => r.aadLen = d.aad.length ∧ r.len = 0 ∧ Ready d r.cursor [] ⦄ := by
  let n := 16 * (d.aad.length / 16)
  have hn : n ≤ d.aad.length := by unfold n; omega
  have hal : (d.aad.take n).length % 16 = 0 := by rw [List.length_take_of_le hn]; unfold n; omega
  have ht : (d.aad.drop n).length < 16 := by rw [List.length_drop]; unfold n; omega
  have hz : poly (Std.Array.repeat 16#usize 0#u8) = 0 := by
    rw [poly, show blockBE (Std.Array.repeat 16#usize 0#u8).val = 0 by decide, toPoly_zero]
  unfold start
  apply WP.spec_bind (h.ghash _ (d.aad.take n) hal (by simp; omega) (by simp; omega))
  intro xi hx
  rw [hz] at hx
  have he : hash d 0 d.aad = hash d (poly xi) (d.aad.drop n) := by
    rw [hx, ← hash_append _ _ _ _ hal, List.take_append_drop]
  have hy : (if d.aad.drop n = [] then ok xi else k.ghash xi (pad (d.aad.drop n))) ⦃ y =>
      poly y = hash d 0 d.aad ⦄ := by
    rw [he]
    split
    · rename_i e; simp [e, hash, padBlocks_nil, ghashPoly_nil, WP.spec_ok]
    · rename_i e
      have hl : (pad (d.aad.drop n)).length = 16 := by simp only [pad, List.length_append, List.length_replicate]; omega
      apply WP.spec_mono (h.ghash xi _ (by rw [hl]) (by rw [hl]; scalar_tac) (by rw [hl]; decide))
      intro y h
      simpa only [hash, pad_short ht e] using h
  apply WP.spec_bind hy
  intro y h
  exact (WP.spec_ok _).2 ⟨rfl, rfl, .whole ⟨rfl, rfl, by simpa [digest, hash, padBlocks_nil, ghashPoly_nil] using h⟩⟩


private theorem Boundary.ctr (hs : Boundary d s c) (h : Correct d k) (input : Bytes)
    (hl : input.length ≤ 192 * 16) :
    k.ctr s.counter input ⦃ out => Output d (16 + c.length) input out ⦄ := by
  have ha := hs.aligned
  have hc := h.ctr (1 + c.length / 16) input hl
  rw [hs.count, show 2 + c.length / 16 = 1 + (1 + c.length / 16) by omega,
    show 16 + c.length = 16 * (1 + c.length / 16) by omega]
  exact hc

private theorem Boundary.extend (hs : Boundary d s c) (out : Bytes) (n : Nat)
    (hl : out.length = 16 * n) (xi : Block) (hx : poly xi = hash d (poly s.xi) out) :
    Boundary d ⟨(s.counter + n) % 2^32, xi, s.block⟩ (c ++ out) := by
  have ha := hs.aligned
  constructor
  · rw [List.length_append]; omega
  · simp only [hs.count, List.length_append, Nat.mod_add_mod]; congr 1; omega
  · simp only [digest, hash_append _ _ _ _ ha, hx, hs.hashed]

private theorem stream_of_zeros (hx : Output d off zeros x) :
    x.length = 16 ∧ Stream d off x := by
  have hl : x.length = 16 := by simpa [zeros] using hx.1
  refine ⟨hl, fun i hi => ?_⟩
  have hz : zeros[i]! = 0#u8 := by
    rw [getElem!_pos zeros i (by simpa [zeros] using show i < 16 by omega)]
    exact List.getElem_replicate ..
  rw [hx.2 i (by rwa [← hx.1]), hz]
  exact BitVec.zero_xor

/-- Whole chunks advance the counter and hash together. A short last piece
reserves one counter but does not enter GHASH yet. -/
theorem groups_spec {s : Cursor} {c : Bytes} (h : Correct d k) (input : Bytes) (hs : Boundary d s c) :
    groups k s input ⦃ r => Output d (16 + c.length) input r.2 ∧ Ready d r.1 (c ++ r.2) ⦄ := by
  rw [groups]
  split
  · rename_i hi
    let n := min 192 (input.length / 16)
    have hn : 16 * n ≤ input.length := by unfold n; omega
    have hmax : n ≤ 192 := Nat.min_le_left ..
    apply WP.spec_bind (hs.ctr h (input.take (16 * n)) (by rw [List.length_take_of_le hn]; omega))
    intro out ho
    have hl : out.length = 16 * n := ho.1.trans (List.length_take_of_le hn)
    have hu : 192 * 16 ≤ Usize.max := by scalar_tac
    apply WP.spec_bind (h.ghash s.xi out (by omega) (by omega) (by omega))
    intro xi hx
    apply WP.spec_bind (groups_spec h (input.drop (16 * n)) (hs.extend out n hl xi hx))
    rintro ⟨next, rest⟩ ⟨hy, hr⟩
    simp only [List.length_append, ← Nat.add_assoc, ho.1] at hy
    have hj := ho.append hy
    rw [List.take_append_drop] at hj
    rw [List.append_assoc] at hr
    exact (WP.spec_ok _).2 ⟨hj, hr⟩
  · rename_i hi
    split
    · rename_i he
      subst input
      exact (WP.spec_ok _).2 ⟨⟨rfl, by simp⟩, by simpa using Ready.whole hs⟩
    · rename_i he
      have hp : 0 < input.length := List.length_pos_of_ne_nil he
      apply WP.spec_bind (hs.ctr h zeros (by simp [zeros]))
      intro stream hstream
      obtain ⟨hl, hks⟩ := stream_of_zeros hstream
      obtain ⟨ho, ht⟩ := hks.consume (a := input) (by omega)
      refine (WP.spec_ok _).2 ⟨ho, .part (unused := stream.drop input.length) hs.aligned
        (by rw [ho.1]; omega) (by rw [ho.1]; omega) ?_ hs.hashed rfl ?_ ?_⟩
      · simp only [hs.count, Nat.mod_add_mod]
      · rw [ho.1, List.length_drop]; omega
      · rw [List.length_append, ho.1, ← Nat.add_assoc]; exact ht
termination_by input.length
decreasing_by simp; omega

/-- A piece either leaves the current block short or completes it exactly
once, before any new blocks are taken from the counter. -/
theorem piece_spec (h : Correct d k) (input : Bytes) (hs : Ready d s c) :
    piece k s (c.length % 16) input ⦃ r => Output d (16 + c.length) input r.2 ∧ Ready d r.1 (c ++ r.2) ⦄ := by
  cases hs with
  | whole hs =>
    simp only [piece, hs.aligned, Nat.sub_zero, Nat.mod_self, Nat.zero_min, List.take_zero, List.drop_zero,
      xorBytes, List.zipWith_nil_left, List.length_nil, ne_eq, not_true_eq_false, false_and, ite_false,
      bind_ok, List.nil_append, Nat.add_zero]
    apply WP.spec_bind (groups_spec h input hs)
    rintro ⟨next, out⟩ hr
    exact (WP.spec_ok _).2 hr
  | @part full p u ha hp hshort hc hx hb hl hu =>
    have hpos : (full ++ p).length % 16 = p.length := by rw [List.length_append]; omega
    have hn : (16 - p.length) % 16 = u.length := by omega
    simp only [piece, hpos, hn, hb, List.take_left, List.drop_left, ← List.drop_drop,
      ne_eq, Nat.ne_of_gt hp, not_false_eq_true, true_and]
    let n := min u.length input.length
    have he : (input.take n).length = n := List.length_take_of_le (Nat.min_le_right ..)
    obtain ⟨ho, hs⟩ := hu.consume (a := input.take n) (by rw [he]; exact Nat.min_le_left ..)
    let o := xorBytes (input.take n) u
    have hol : o.length = n := ho.1.trans he
    by_cases hfull : p.length + (input.take n).length = 16
    · rw [ite_eq_left hfull, List.drop_eq_nil_of_le (show u.length ≤ (input.take n).length by omega),
        List.append_nil]
      have hblock : (p ++ o).length = 16 := by rw [List.length_append]; omega
      apply WP.spec_bind (h.ghash s.xi (p ++ o) (by rw [hblock]) (by rw [hblock]; scalar_tac)
        (by rw [hblock]; decide))
      intro xi hy
      have hnext : Boundary d { s with xi, block := p ++ o } (full ++ p ++ o) := by
        constructor
        · simp only [List.length_append]; omega
        · simp only [List.length_append, hc]; congr 1; omega
        · simp only [digest, List.append_assoc, hash_append _ _ _ _ ha, hy, hx]
      apply WP.spec_bind (groups_spec h (input.drop n) hnext)
      rintro ⟨next, rest⟩ ⟨hr, hready⟩
      rw [List.length_append, ← Nat.add_assoc, show o.length = (input.take n).length from ho.1] at hr
      have hj := ho.append hr
      rw [List.take_append_drop] at hj
      rw [List.append_assoc (full ++ p)] at hready
      exact (WP.spec_ok _).2 ⟨hj, hready⟩
    · have hsmall : input.length < u.length := by unfold n at *; omega
      have hn' : n = input.length := Nat.min_eq_right hsmall.le
      have hout : Output d (16 + (full ++ p).length) input (xorBytes input u) := (hu.consume hsmall.le).1
      have hs' := (hu.consume hsmall.le).2
      have ho' := hout.1
      rw [ite_eq_right hfull, bind_ok, List.drop_eq_nil_of_le (le_of_eq hn'.symm), groups]
      simp only [List.length_nil, show ¬ 16 ≤ 0 by decide, _root_.dite_false, ite_true, bind_ok, uncurry_apply_pair,
        Nat.min_eq_right hsmall.le, List.take_length, List.append_nil]
      refine (WP.spec_ok _).2 ⟨hout, ?_⟩
      dsimp only
      rw [List.append_assoc full]
      refine .part (unused := u.drop input.length) ha ?_ ?_ hc hx rfl ?_ ?_
      · rw [List.length_append]; omega
      · rw [List.length_append]; omega
      · rw [List.length_append, List.length_drop]; omega
      · simpa only [List.length_append, Nat.add_assoc, ho'] using hs'

/-- The pending ciphertext is padded exactly once, and only when nonempty. -/
private theorem flush (h : Correct d k) (hs : Ready d s c) :
    (if c.length % 16 ≠ 0 then k.ghash s.xi (pad (s.block.take (c.length % 16))) else ok s.xi)
      ⦃ xi => poly xi = digest d c ⦄ := by
  cases hs with
  | whole hs => simpa [hs.aligned] using hs.hashed
  | @part full p u ha hp hshort _ hx hb _ _ =>
    have hpos : (full ++ p).length % 16 = p.length := by rw [List.length_append]; omega
    have hl : (pad p).length = 16 := by simp [pad]; omega
    rw [hpos, ite_eq_left (Nat.ne_of_gt hp), hb, List.take_left]
    apply WP.spec_mono (h.ghash _ _ (by rw [hl]) (by rw [hl]; scalar_tac) (by rw [hl]; decide))
    intro xi hy
    rw [digest, hash_append _ _ _ _ ha, hy, hx]
    simp only [digest, hash, pad_short hshort (List.ne_nil_of_length_pos hp)]

private theorem length_block (a m : Nat) (hm : m ≤ limit) :
    padBlocks (lengths a m).val =
      [insertNat64 (insertNat64 (mkfour 0 0 0 0) (8 * a) 1) (8 * m) 0] := by
  rw [pad_one (by simp), lengths, blockBE_to_be, ← lengths_eq _ _ (by unfold limit at hm; omega)]
  have e (n : Nat) : BitVec.ofNat 128 (8 * n) = BitVec.ofNat 128 n <<< 3 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, BitVec.ofNat_mul]; rfl
  rw [e, e, ← BitVec.shiftLeft_add]

/-- At every reachable stop, finishing masks exactly the one-shot GHASH. -/
theorem finish_spec (h : Correct d k) (st : State) (hl : st.len = c.length)
    (ha : st.aadLen = d.aad.length) (hm : c.length ≤ limit) (hs : Ready d st.cursor c) :
    finish k st ⦃ tag => tag.length = 16 ∧ tag.map (·.bv) =
      gctrEncrypt d.j (leQuad32ToBytes (gcmHash d.h (d.aad.map (·.bv)) (c.map (·.bv)))) d.alg d.kw ⦄ := by
  unfold finish
  rw [hl, ha]
  apply WP.spec_bind (flush h hs)
  intro xi hx
  apply WP.spec_bind (h.ghash xi (lengths d.aad.length c.length).val (by simp)
    (by simp; scalar_tac) (by simp))
  intro y hy
  have he : reverseBytesQuad32 (blockBE y.val) = gcmHash d.h (d.aad.map (·.bv)) (c.map (·.bv)) := by
    apply gcmHash_eq
    change poly y = _
    rw [hy, hx]
    simp only [digest, hash, length_block _ _ hm, List.map_singleton, ghashPoly_cons, ghashPoly_nil,
      List.map_append, ghashPoly_append]
  rw [blockBE, reverseBytesQuad32_involutive] at he
  apply WP.spec_mono (h.ctr 0 y.val (by simp))
  intro out ho
  refine ⟨by rw [ho.1]; simp, ?_⟩
  rw [Output.gctr (off := 0) ho, inc32_zero, ← he, loadBytes,
    leQuad32ToBytes_leBytesToQuad32' _ (by simp)]

end rind.gcm
