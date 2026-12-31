module
public import Rind.X86_64.AesModesBlocks
public import Rind.X86_64.AesGcmClmul
import Rind.AesKw
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# Composed x86_64 AES-GCM

`composed` hashes AAD separately, then runs CTR and GHASH in turn over each
3,072-byte group and the remainder, the only part that may require padding.
The hash reads ciphertext in both directions, before decryption or after
encryption.
-/

namespace rind.x86_64
open rind.x86_64.aes
local notation "P" => Polynomial (ZMod 2)

namespace composed

/-- The byte-level contract needed from each call to `aes_ctr::apply`. -/
def Counts (alg : Algorithm) (kw : List (BitVec 32)) (k : low.x86_64.aes.AesKey) : Prop :=
  ∀ n c (input : Slice U8), input.length < 2 ^ 63 → low.x86_64.aes_ctr.apply k n c input ⦃ out =>
    bvs out.val = gctrEncrypt (gcmCounter n c) (bvs input.val) alg kw ⦄

/-- The two schedule/table pairs used by the composed implementation. -/
inductive Backend (alg : Algorithm) (kw : List (BitVec 32)) :
    low.x86_64.aes.AesKey → low.x86_64.ghash.GhashTable → Prop where
  | sse2 {k t} (hk : low.x86_64.aes_nohw.KeyIs alg kw k) : Backend alg kw (.Nohw k) (.Nohw t)
  | ssse3 {k t} (hk : vpaes.KeyIs alg kw k) : Backend alg kw (.Vpaes k) (.Ssse3 t)

private theorem counts_of_ctr {alg : Algorithm} {kw : List (BitVec 32)} {k : low.x86_64.aes.AesKey}
    {T : Type} (inst : low.generic.ctr.Ctr32 T) (key : T)
    (run : low.x86_64.aes_ctr.apply k = low.generic.ctr.blocks inst key)
    (dispatch : Ctr32Is inst key alg (seqNat32ToSeqNat8LE kw)) : Counts alg kw k := by
  intro n c input hobj
  rw [run]
  apply WP.spec_mono (ctr_blocks_spec dispatch n c input hobj)
  rintro out ⟨hl, h⟩
  have hl' : out.val.length = input.val.length := hl
  apply eq_gctr _ _ _ _ _ (by simp [hl'])
  intro j hj
  have hj' : j < input.val.length := by simpa using hj
  rw [getElem!_bvs _ (by omega), getElem!_bvs _ hj', h j hj',
    seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE, leQuad32ToBytes_getElem! _ (by omega),
    ← aesCtr32Block_bytes _ (by simp) _ _ c.hBounds, ksByte, ← low.x86_64.aes_nohw.counter_rev,
    gcmCounter, reverseBytesQuad32_involutive]

variable {alg : Algorithm} {kw : List (BitVec 32)} {k : low.x86_64.aes.AesKey} {H : P}
  {t : low.x86_64.ghash.GhashTable}

theorem Backend.counts (b : Backend alg kw k t) : Counts alg kw k := by
  cases b with
  | sse2 hk =>
    apply counts_of_ctr low.x86_64.aes_nohw.NohwKey.Insts.RindLowGenericCtrCtr32 _ rfl
    intro iv bs _ _
    rw [seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE]
    exact hk.ctr32 iv bs
  | ssse3 hk =>
    apply counts_of_ctr low.x86_64.vpaes_x86_64.VpaesKey.Insts.RindLowGenericCtrCtr32 _ rfl
    intro iv bs _ hb
    rw [seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE]
    exact hk.ctr32 iv bs hb

theorem Backend.encrypt (b : Backend alg kw k t) (y : Std.Array U8 16#usize) :
    low.x86_64.aes.AesKey.encrypt_block k y ⦃ r => r = storeBytes (aesEncrypt alg kw (loadBytes y.val)) ⦄ := by
  cases b with
  | sse2 hk => exact hk.encrypt y
  | ssse3 hk => exact hk.encrypt y

theorem Backend.no_clmul (b : Backend alg kw k t) : low.x86_64.ghash.GhashTable.clmul t = ok none := by cases b <;> rfl

private def Update (enc : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (H : P) (J : Quad32)
    (g : low.x86_64.ghash.Ghash) (input : List U8) (r : low.x86_64.ghash.Ghash × List U8) : Prop :=
  r.1.table = g.table ∧ bvs r.2 = gctrEncrypt J (bvs input) alg kw ∧
    r.1.poly = ghashPoly H g.poly ((padBlocks (if enc then r.2 else input)).map toPoly)

private theorem join {enc : Bool} {g g' g'' : low.x86_64.ghash.Ghash} {J : Quad32}
    {a b x y : List U8} (ha : a.length % 16 = 0)
    (hx : Update enc alg kw H J g a (g', x))
    (hy : Update enc alg kw H (inc32 J (a.length / 16)) g' b (g'', y)) :
    Update enc alg kw H J g (a ++ b) (g'', x ++ y) := by
  obtain ⟨ht, he, hh⟩ := hx
  obtain ⟨ht', he', hh'⟩ := hy
  simp only at ht he hh ht' he' hh'
  have hl : x.length = a.length := by simpa [length_gctrEncrypt] using congrArg List.length he
  refine ⟨ht'.trans ht, ?_, ?_⟩
  · simp only [bvs, List.map_append, gctr_at_block_boundary J alg kw (bvs a) (bvs b) (by simp [ha]), List.length_map]
    exact congrArg₂ (· ++ ·) he he'
  · simp only [hh', hh]
    cases enc <;> simp only [Bool.false_eq_true, ite_false, ite_true, padBlocks_append _ _ ha,
      padBlocks_append x _ (by omega), List.map_append, ghashPoly_append]

/-- The bytes of the groups, in order. -/
private abbrev flat (l : List (Std.Array U8 3072#usize)) : List U8 := l.flatMap (·.val)

private theorem flat_take_succ {l : List (Std.Array U8 3072#usize)} {i : Nat} (hi : i < l.length) :
    flat (l.take (i + 1)) = flat (l.take i) ++ (l[i]).val := by
  rw [flat, List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton]

private theorem length_flat (l : List (Std.Array U8 3072#usize)) : (flat l).length = 3072 * l.length :=
  length_flatMapN l

/-- What holds before group `i`: the groups before it are done, and the rest unread. -/
private def Inv (enc : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (H : P) (n : Std.Array U8 12#usize)
    (J : Quad32) (g : low.x86_64.ghash.Ghash) (input : List (Std.Array U8 3072#usize)) (i : Nat)
    (s : low.x86_64.ghash.GhashTable × Std.Array U8 16#usize × U32 × Slice (Std.Array U8 3072#usize)) : Prop :=
  s.2.2.2.val.length = input.length ∧ (∀ q (h : q < input.length), i ≤ q → s.2.2.2.val[q]! = input[q]) ∧
    gcmCounter n s.2.2.1 = inc32 J (192 * i) ∧
    Update enc alg kw H J g (flat (input.take i)) (⟨s.1, s.2.1⟩, flat (s.2.2.2.val.take i))

/-- One group's CTR and GHASH extend the groups before it. -/
private theorem Inv.next {enc : Bool} {n : Std.Array U8 12#usize} {J : Quad32} {g : low.x86_64.ghash.Ghash}
    {input : List (Std.Array U8 3072#usize)} {i : Nat} {gt gt' : low.x86_64.ghash.GhashTable}
    {a a' : Std.Array U8 16#usize} {c : U32} {groups groups' : Slice (Std.Array U8 3072#usize)}
    {out : Std.Array U8 3072#usize} (h : Inv enc alg kw H n J g input i (gt, a, c, groups))
    (hi : i < input.length) (hs : groups'.val = groups.val.set i out)
    (hu : Update enc alg kw H (gcmCounter n c) ⟨gt, a⟩ (input[i]).val (⟨gt', a'⟩, out.val)) :
    Inv enc alg kw H n J g input (i + 1) (gt', a', core.num.U32.wrapping_add c 192#u32, groups') := by
  obtain ⟨hl, hrest, hc, hd⟩ := h
  simp only at hl hrest hc hd
  refine ⟨by simp only [hs, List.length_set, hl], fun q hq hiq => ?_, ?_, ?_⟩
  · simp only [hs]
    rw [getElem!_set_of_ne _ _ (by omega), hrest q hq (by omega)]
  · simp only
    rw [gcmCounter_add, hc, inc32_inc32]
    rfl
  · have hf : (flat (input.take i)).length = 3072 * i := by
      rw [length_flat, List.length_take, Nat.min_eq_left hi.le]
    have ho : flat (groups'.val.take (i + 1)) = flat (groups.val.take i) ++ out.val := by
      rw [flat_take_succ (by rw [hs, List.length_set, hl]; exact hi)]
      simp only [hs, List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]
    simp only [ho]
    rw [flat_take_succ hi]
    exact join (by omega) hd (by rwa [hf, show 3072 * i / 16 = 192 * i by omega, ← hc])

/-- `Ghash::add` as the translation's branches return it, the table and the state apart. -/
private theorem add_pair (g : low.x86_64.ghash.Ghash) (hg : Hashes H g.table) (bytes : Slice U8)
    (small : bytes.length < 2 ^ 63) :
    (do
      let g' ← low.x86_64.ghash.Ghash.add g bytes
      ok (g'.table, g'.current)) ⦃ r => r.1 = g.table ∧
        low.x86_64.ghash.Ghash.poly ⟨r.1, r.2⟩ = ghashPoly H g.poly ((padBlocks bytes.val).map toPoly) ⦄ := by
  apply WP.spec_bind (hg.add g rfl bytes small)
  exact fun g' h => (WP.spec_ok _).2 h

private theorem loop_spec (enc : Bool) (hk : Counts alg kw k) (n : Std.Array U8 12#usize) (c : U32)
    (g : low.x86_64.ghash.Ghash) (hg : Hashes H g.table) (groups : Slice (Std.Array U8 3072#usize)) :
    low.x86_64.aes_gcm.composed_loop enc { start := 0#usize, «end» := groups.len } k g.table g.current n c groups ⦃ r =>
      Inv enc alg kw H n (gcmCounter n c) g groups.val groups.val.length r ⦄ := by
  unfold low.x86_64.aes_gcm.composed_loop
  refine rind.Loop.range_loop groups.val.length (Inv enc alg kw H n (gcmCounter n c) g groups.val) _ ?_ _
    (g.table, g.current, c, groups) (by simp) (by simp) ?_
  · rintro it ⟨gt, a, ctr, gs⟩ he hs hinv
    obtain ⟨hl, hrest, -, ht, -, -⟩ := id hinv
    simp only at hl hrest ht ⊢
    unfold low.x86_64.aes_gcm.composed_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      have hi : it.start.val < groups.val.length := by omega
      have hgi : ∀ b, b = gs.val[it.start.val]'(by omega) → b = groups.val[it.start.val] := by
        rintro b rfl
        rw [← hrest _ hi (Nat.le_refl _), getElem!_pos]
      have h3072 (b : Std.Array U8 3072#usize) : b.to_slice.length = 3072 := by simp [Slice.length]
      cases enc
      · simp only [Bool.false_eq_true, ite_false]
        have hashed : (do
            let b ← Slice.index_usize gs it.start
            let bytes ← lift (Array.to_slice b)
            let g' ← low.x86_64.ghash.Ghash.add { table := gt, current := a } bytes
            ok (g'.table, g'.current)) ⦃ r => r.1 = gt ∧ low.x86_64.ghash.Ghash.poly ⟨r.1, r.2⟩ =
              ghashPoly H (low.x86_64.ghash.Ghash.poly ⟨gt, a⟩)
                ((padBlocks (groups.val[it.start.val]).val).map toPoly) ⦄ := by
          step as ⟨b, hb⟩
          obtain rfl := hgi b hb
          simp only [lift, bind_ok]
          apply WP.spec_mono (add_pair ⟨gt, a⟩ (ht ▸ hg) _ (by rw [h3072]; norm_num))
          intro r hr
          rwa [Std.Array.val_to_slice] at hr
        apply WP.spec_bind hashed
        rintro ⟨gt1, a1⟩ ⟨ht1, hh⟩
        simp only [uncurry_apply_pair]
        step as ⟨b, back, hb, hback⟩
        obtain rfl := hgi b hb
        simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
        apply WP.spec_bind (hk n ctr _ (by rw [h3072]; norm_num))
        intro s1 hs1
        rw [Std.Array.val_to_slice] at hs1
        have hl1 : s1.val.length = 3072 := by
          simpa [length_gctrEncrypt] using congrArg List.length hs1
        refine (WP.spec_ok _).2 ⟨by rw [hen]; exact he, hst, by omega, ?_⟩
        rw [hst]
        exact hinv.next (out := Std.Array.from_slice groups.val[it.start.val] s1) hi
          (by rw [hback, Slice.set_val_eq])
          ⟨ht1, (congrArg bvs (Std.Array.from_slice_val _ _ hl1)).trans hs1, hh⟩
      · simp only [ite_true, bind_ok, uncurry_apply_pair]
        step as ⟨b, back, hb, hback⟩
        obtain rfl := hgi b hb
        simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
        apply WP.spec_bind (hk n ctr _ (by rw [h3072]; norm_num))
        intro s1 hs1
        rw [Std.Array.val_to_slice] at hs1
        have hl1 : s1.val.length = 3072 := by
          simpa [length_gctrEncrypt] using congrArg List.length hs1
        have hset : (back (Std.Array.from_slice groups.val[it.start.val] s1)).val =
            gs.val.set it.start.val (Std.Array.from_slice groups.val[it.start.val] s1) := by
          rw [hback, Slice.set_val_eq]
        step as ⟨out, hout⟩
        have hout : out = Std.Array.from_slice groups.val[it.start.val] s1 := by
          simp only [hout, hset, List.getElem_set_self]
        apply WP.spec_bind (hg.add ⟨gt, a⟩ ht out.to_slice (by rw [h3072]; norm_num))
        rintro g' ⟨ht', hh⟩
        refine (WP.spec_ok _).2 ⟨by rw [hen]; exact he, hst, by omega, ?_⟩
        rw [hst]
        rw [Std.Array.val_to_slice, hout] at hh
        exact hinv.next (out := Std.Array.from_slice groups.val[it.start.val] s1) hi hset
          ⟨ht'.trans ht.symm, (congrArg bvs (Std.Array.from_slice_val _ _ hl1)).trans hs1, hh⟩
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      rw [show it.start.val = groups.val.length by omega] at hinv
      exact (WP.spec_ok _).2 hinv
  · refine ⟨rfl, fun q hq _ => getElem!_pos _ _ _, by simp [inc32_zero], rfl, ?_, ?_⟩
    · exact (List.eq_nil_of_length_eq_zero (by simp [flat, length_gctrEncrypt])).symm
    · cases enc <;> simp [padBlocks_nil, ghashPoly_nil]

/-- The groups, then the remainder. The last call handles the remainder, even
when empty. Every earlier call consumes whole blocks, so padding is applied once. -/
theorem spec (enc : Bool) (hk : Counts alg kw k) (g : low.x86_64.ghash.Ghash)
    (hg : Hashes H g.table) (J : Quad32) (y : Std.Array U8 16#usize)
    (hy : loadBytes y.val = reverseBytesQuad32 J) (aad input : Slice U8)
    (ha : aad.length < 2 ^ 63) (hi : input.length < 2 ^ 63) :
    low.x86_64.aes_gcm.composed enc k g y aad input ⦃ r =>
      r.1.table = g.table ∧ r.2.length = input.length ∧
      bvs r.2.val = gctrEncrypt (inc32 J 1) (bvs input.val) alg kw ∧
      r.1.poly = ghashPoly H g.poly
        ((padBlocks aad.val ++ padBlocks (if enc then r.2.val else input.val)).map toPoly) ⦄ := by
  unfold low.x86_64.aes_gcm.composed
  apply WP.spec_bind (hg.add g rfl aad ha)
  rintro g' ⟨ht, hh⟩
  simp only [lift, bind_ok]
  have hs : (Array.to_slice y).val = y.val := Std.Array.val_to_slice y
  step as ⟨nonce, ctr, hnl, hcl, hn, hc⟩
  rw [hs] at hn hc
  obtain ⟨n1, en, hn1⟩ := try_from_len 12#usize nonce hnl
  rw [en]
  simp only [core.result.Result.unwrap, bind_ok]
  step with rind.spec.try_from_copy_ok 4#usize core.marker.CopyU8 ctr
    (by change ctr.val.length = 4; rw [hc, List.length_drop]; simp) as ⟨r1, a1, hr1, ha1⟩
  subst hr1
  simp only [bind_ok]
  have hJ : gcmCounter n1 (core.num.U32.wrapping_add (core.num.U32.from_be_bytes a1) 1#u32) = inc32 J 1 := by
    rw [gcmCounter_add, gcmCounter_split y J hy n1 (hn1.trans hn) a1 (ha1.trans hc)]
    rfl
  generalize core.num.U32.wrapping_add (core.num.U32.from_be_bytes a1) 1#u32 = c1 at hJ ⊢
  step with rind.modes.as_chunks_mut_spec 3072#usize (by decide) input
    as ⟨groups, tail, back, hgl, hgi, htl, hback⟩
  -- The groups and the remainder are the message.
  have hin : flat groups.val ++ tail.val = input.val := by
    have hm : groups.val.map (·.val) = chunksOf 3072 input.val := by
      apply List.ext_getElem (by simpa [chunksOf, Slice.length] using hgl)
      intro i h1 h2
      simp only [List.length_map] at h1
      simp [chunksOf, hgi i h1, Nat.mul_comm]
    rw [flat, List.flatMap_def, hm, htl, Nat.mul_comm]
    exact flatten_chunksOf_rest 3072 (by decide) input.val
  have hlen := congrArg List.length hin
  rw [List.length_append, length_flat] at hlen
  have hi' : input.val.length < 2 ^ 63 := hi
  have htail : tail.length < 2 ^ 63 := by change tail.val.length < _; omega
  apply WP.spec_bind (loop_spec enc hk n1 c1 g' (ht ▸ hg) groups)
  rintro ⟨gt, a, c2, groups1⟩ ⟨hl1, -, hc2, hu⟩
  simp only [List.take_length] at hl1 hc2 hu
  rw [← hl1, List.take_length] at hu
  simp only [uncurry_apply_pair]
  have hgt : gt = g.table := hu.1.trans ht
  -- The remainder's step, joined to the groups'.
  have done (out : Slice U8) (g2 : low.x86_64.ghash.Ghash)
      (h : Update enc alg kw H (gcmCounter n1 c2) ⟨gt, a⟩ tail.val (g2, out.val)) :
      g2.table = g.table ∧ (back (groups1, out)).length = input.length ∧
      bvs (back (groups1, out)).val = gctrEncrypt (inc32 J 1) (bvs input.val) alg kw ∧
      g2.poly = ghashPoly H g.poly
        ((padBlocks aad.val ++ padBlocks (if enc then (back (groups1, out)).val else input.val)).map toPoly) := by
    have hol : out.val.length = tail.val.length := by
      simpa [length_gctrEncrypt] using congrArg List.length h.2.1
    have hb : (back (groups1, out)).val = flat groups1.val ++ out.val := by
      apply hback
      have := input.property
      rw [List.length_append, length_flatMapN, hol, hl1]
      change 3072 * _ + _ ≤ _
      omega
    have hj := join (by rw [length_flat]; omega) hu (by
      rwa [length_flat, show 3072 * groups.val.length / 16 = 192 * groups.val.length by omega, ← hc2])
    obtain ⟨h1, h2, h3⟩ := hj
    simp only [hin, hJ] at h1 h2 h3
    refine ⟨h1.trans ht, ?_, by rw [hb]; exact h2, ?_⟩
    · change (back (groups1, out)).val.length = input.val.length
      rw [hb, List.length_append, length_flat, hol, hl1]
      omega
    · rw [h3, hh, hb, List.map_append, ghashPoly_append]
  cases enc
  · simp only [Bool.false_eq_true, ite_false]
    apply WP.spec_bind (add_pair ⟨gt, a⟩ (hgt ▸ hg) tail htail)
    rintro ⟨gt2, a2⟩ ⟨ht2, hh2⟩
    simp only [uncurry_apply_pair]
    apply WP.spec_bind (hk n1 c2 tail htail)
    intro out ho
    exact (WP.spec_ok _).2 (done out ⟨gt2, a2⟩ ⟨ht2, ho, hh2⟩)
  · simp only [ite_true, bind_ok, uncurry_apply_pair]
    apply WP.spec_bind (hk n1 c2 tail htail)
    intro out ho
    have hol : out.val.length = tail.val.length := by
      simpa [length_gctrEncrypt] using congrArg List.length ho
    apply WP.spec_bind (hg.add ⟨gt, a⟩ hgt out (by change out.val.length < _; rw [hol]; exact htail))
    rintro g2 ⟨ht2, hh2⟩
    exact (WP.spec_ok _).2 (done out g2 ⟨ht2.trans hgt.symm, ho, hh2⟩)

end composed

/-- Both software tiers implement GCTR and the SP 800-38D tag from any J₀. -/
theorem composed_tagged_from (enc : Bool) {alg : Algorithm} {kw : List (BitVec 32)}
    {k : low.x86_64.aes.AesKey} {t : low.x86_64.ghash.GhashTable}
    (b : composed.Backend alg kw k t)
    (hg : Hashes (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (J : Quad32) (y : Std.Array U8 16#usize) (hy : loadBytes y.val = reverseBytesQuad32 J)
    (aad input : Slice U8) (ha : aad.length < 2 ^ 61) (hin : input.length < 2 ^ 61) :
    low.x86_64.aes_gcm.tagged_from enc k t y aad input ⦃ r =>
      r.2.length = input.length ∧
      bvs r.2.val = gctrEncrypt (inc32 J 1) (bvs input.val) alg kw ∧
      bvs r.1.val = gctrEncrypt J (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0)) (bvs aad.val)
        (bvs (if enc then r.2.val else input.val)))) alg kw ⦄ := by
  have hc := composed.spec enc b.counts (fresh t) hg J y hy aad input (by omega) (by omega)
  have hm := b.encrypt y
  unfold low.x86_64.aes_gcm.tagged_from
  cases b <;> simp only [low.x86_64.ghash.GhashTable.clmul, bind_ok, div_ceil_eq,
    show ¬ (16#usize : Usize).val = 0 by decide, _root_.dite_false] <;> split
  all_goals try step as ⟨total, htotal⟩
  all_goals
    simp only [one_store_eq, low.x86_64.ghash.Ghash.new, bind_ok, low.x86_64.aes_gcm.cipher]
    apply WP.spec_bind hc
    rintro ⟨g, out⟩ ⟨hgt, hlen, hout, hgh⟩
    simp only [uncurry_apply_pair, poly_zero] at hgt hlen hout hgh ⊢
    apply WP.spec_mono (finish_spec hg _ J y hy hm g hgt aad out (if enc then out else input)
      (by cases enc <;> simp [hlen]) (by omega) (by cases enc <;> exact hgh))
    rintro r ⟨rfl, htag⟩
    exact ⟨hlen, hout, by cases enc <;> exact htag⟩

end rind.x86_64
