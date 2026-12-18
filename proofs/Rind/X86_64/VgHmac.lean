module
public import Rind.X86_64.Generated.VgHmac
public import Rind.X86_64.Hmac
public import Rind.X86_64.Sha512
public import Rind.VgPbkdf2
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/- The Rust dispatch, argument layout and return conversion at the FFI boundary.

```rust
type State = [u8; 192];

type Init = unsafe extern "sysv64" fn(*mut State, *mut State, *const u8, usize);

pub(crate) fn sha384(key: &[u8]) -> Option<([u64; 8], [u64; 8])> {
    let proof = HaveFp16ForVgHmac::check()?;
    Some(run(proof, vg_hmac_sha384_init_avx512, key))
}

pub(crate) fn sha512(key: &[u8]) -> Option<([u64; 8], [u64; 8])> {
    let proof = HaveFp16ForVgHmac::check()?;
    Some(run(proof, vg_hmac_sha512_init_avx512, key))
}

fn run(_: HaveFp16ForVgHmac, init: Init, key: &[u8]) -> ([u64; 8], [u64; 8]) {
    let (mut inner, mut outer) = ([0u8; 192], [0u8; 192]);
    // SAFETY: `inner`, `outer`, and `key` are distinct Rust objects, valid
    // for the sizes given, so none overlaps another, the stack, or the end of
    // the address space. The token proves the CPU has the features of both
    // routines, which have the same ones.
    unsafe { init(&mut inner, &mut outer, key.as_ptr(), key.len()) };
    (hash_value(&inner), hash_value(&outer))
}

fn hash_value(state: &State) -> [u64; 8] {
    let mut h = [0u64; 8];
    let (words, _) = state.as_chunks::<8>();
    for (word, bytes) in h.iter_mut().zip(words) {
        *word = u64::from_le_bytes(*bytes);
    }
    h
}

```
-/

namespace rind.x86_64

/-- The key `K₀` of VG's HMAC over `vgh`, whose blocks have 128 bytes. -/
abbrev vgPad (vgh : List Byte → List Byte) (key : List Byte) (pad : Byte) : List Byte :=
  VG.Spec.Hmac.xorPad (VG.Spec.Hmac.blockKey ⟨128, vgh⟩ key) pad

private theorem hashValue_eq (m : VG.Mem) (p : VG.Addr) :
    (low.x86_64.hmac_vg.hashValue m p).val.map (·.bv) = (VG.Spec.Sha512.stateAt m p).toList := by
  simp [low.x86_64.hmac_vg.hashValue, Std.Array.from_val, VG.Spec.Sha512.stateAt, Vector.ofFn]

theorem vg_hmac_sha384_init_avx512_spec (key : Slice U8) :
    low.x86_64.hmac_vg.sha384 key ⦃ r => ∀ inner outer, r = some (inner, outer) →
      inner.val.map (·.bv) = (VG.Spec.Sha512.compressList VG.Spec.Sha512.H0_384
        (vgPad VG.Spec.Sha512.sha384 (key.val.map (·.bv)) VG.Spec.Hmac.ipad)
        ((vgPad VG.Spec.Sha512.sha384 (key.val.map (·.bv)) VG.Spec.Hmac.ipad).length / 128)).toList ∧
      outer.val.map (·.bv) = (VG.Spec.Sha512.compressList VG.Spec.Sha512.H0_384
        (vgPad VG.Spec.Sha512.sha384 (key.val.map (·.bv)) VG.Spec.Hmac.opad)
        ((vgPad VG.Spec.Sha512.sha384 (key.val.map (·.bv)) VG.Spec.Hmac.opad).length / 128)).toList ⦄ := by
  unfold low.x86_64.hmac_vg.sha384 low.x86_64.hmac_vg.run
  split
  · rename_i cpu
    apply WP.spec_bind (vg_hmac_sha384_init_avx512_ffi key cpu)
    rintro states ⟨k, m, n, hk, post⟩
    simp only [WP.spec_ok, Option.some.injEq, Prod.mk.injEq]
    rintro _ _ ⟨rfl, rfl⟩
    unfold vg_hmac_sha384_init_avx512_post VG.Spec.Hmac.initPost at post
    rw [hk] at post
    rw [hashValue_eq, hashValue_eq, post.1.1, post.2.1]
    exact ⟨rfl, rfl⟩
  · simp [WP.spec_ok]

theorem vg_hmac_sha512_init_avx512_spec (key : Slice U8) :
    low.x86_64.hmac_vg.sha512 key ⦃ r => ∀ inner outer, r = some (inner, outer) →
      inner.val.map (·.bv) = (VG.Spec.Sha512.compressList VG.Spec.Sha512.H0_512
        (vgPad VG.Spec.Sha512.sha512 (key.val.map (·.bv)) VG.Spec.Hmac.ipad)
        ((vgPad VG.Spec.Sha512.sha512 (key.val.map (·.bv)) VG.Spec.Hmac.ipad).length / 128)).toList ∧
      outer.val.map (·.bv) = (VG.Spec.Sha512.compressList VG.Spec.Sha512.H0_512
        (vgPad VG.Spec.Sha512.sha512 (key.val.map (·.bv)) VG.Spec.Hmac.opad)
        ((vgPad VG.Spec.Sha512.sha512 (key.val.map (·.bv)) VG.Spec.Hmac.opad).length / 128)).toList ⦄ := by
  unfold low.x86_64.hmac_vg.sha512 low.x86_64.hmac_vg.run
  split
  · rename_i cpu
    apply WP.spec_bind (vg_hmac_sha512_init_avx512_ffi key cpu)
    rintro states ⟨k, m, n, hk, post⟩
    simp only [WP.spec_ok, Option.some.injEq, Prod.mk.injEq]
    rintro _ _ ⟨rfl, rfl⟩
    unfold vg_hmac_sha512_init_avx512_post VG.Spec.Hmac.initPost at post
    rw [hk] at post
    rw [hashValue_eq, hashValue_eq, post.1.1, post.2.1]
    exact ⟨rfl, rfl⟩
  · simp [WP.spec_ok]

private theorem map_bv_injective : Function.Injective (List.map (fun x : U64 => x.bv)) :=
  List.map_injective_iff.2 fun x y h => by cases x; cases y; simp_all

theorem bv_ofBv (l : List Byte) : bv (ofBv l) = l := by
  simp [bv, ofBv, List.map_map]

/-- VG's `K₀` is rind's `keyBlock`, for hashes that agree on the key. -/
theorem blockKey_eq (vgh H : List Byte → List Byte) (key : List Byte) (h : vgh key = H key) :
    VG.Spec.Hmac.blockKey ⟨128, vgh⟩ key = keyBlock H 128 key := by
  simp only [VG.Spec.Hmac.blockKey, keyBlock]
  by_cases hk : key.length ≤ 128
  · simp [hk, Nat.not_lt.mpr hk]
  · simp [hk, Nat.lt_of_not_le hk, h]

/-- A state holding the hash value of VG's `Repr` of `k0 ⊕ pad`, one block, has
absorbed it. -/
theorem absorbed_of_vg (iv : List U64) (Hv : VG.Spec.Sha512.HashValue)
    (hH : Hv.toList = iv.map (·.bv)) (m : List Byte) (hm : m.length = 128)
    (st : mid.sha2.Sha512State)
    (h1 : st.h.val.map (·.bv) = (VG.Spec.Sha512.compressList Hv m (m.length / 128)).toList)
    (hn : st.nblocks.val = 1) : ∃ P : List U8, Sha512Absorbed iv P st ∧ bv P = m := by
  refine ⟨ofBv m, ⟨?_, ?_⟩, bv_ofBv m⟩
  · apply map_bv_injective
    have := vg.sha512_compressList (ofBv m) iv Hv hH
    have hb : (ofBv m).map (·.bv) = m := bv_ofBv m
    rw [h1, ← this, hb]
    have hl : (ofBv m).length = m.length := by simp [ofBv]
    rw [hl]
  · simp [ofBv, hn, hm]

/-- What `HmacKeyed` needs of a pair of states VG keyed. -/
theorem hmacKeyed_of_vg {Self C : Type} (iv : List U64) (Hv : VG.Spec.Sha512.HashValue)
    (hH : Hv.toList = iv.map (·.bv)) (vgh H : List Byte → List Byte) (key : List Byte)
    (hhash : vgh key = H key) (hlen : (keyBlock H 128 key).length = 128)
    (k : high.hmac.HmacKey Self C mid.sha2.Sha512State) (inner outer : mid.sha2.Sha512State)
    (hki : k.inner = inner) (hko : k.outer = outer)
    (hi : inner.h.val.map (·.bv) = (VG.Spec.Sha512.compressList Hv
      (vgPad vgh key VG.Spec.Hmac.ipad) ((vgPad vgh key VG.Spec.Hmac.ipad).length / 128)).toList)
    (hin : inner.nblocks.val = 1)
    (ho : outer.h.val.map (·.bv) = (VG.Spec.Sha512.compressList Hv
      (vgPad vgh key VG.Spec.Hmac.opad) ((vgPad vgh key VG.Spec.Hmac.opad).length / 128)).toList)
    (hon : outer.nblocks.val = 1) :
    HmacKeyed (Sha512Absorbed iv) H 128 key k := by
  unfold HmacKeyed
  rw [hki, hko]
  have hk := blockKey_eq vgh H key hhash
  have hl : ∀ pad, (vgPad vgh key pad).length = 128 := by
    intro pad
    simp only [vgPad, VG.Spec.Hmac.xorPad, List.length_map, hk, hlen]
  obtain ⟨ki, hki, hbi⟩ := absorbed_of_vg iv Hv hH (vgPad vgh key VG.Spec.Hmac.ipad) (hl _) inner hi hin
  obtain ⟨ko, hko, hbo⟩ := absorbed_of_vg iv Hv hH (vgPad vgh key VG.Spec.Hmac.opad) (hl _) outer ho hon
  refine ⟨ki, ko, hki, hko, ?_, ?_⟩
  · rw [hbi]; simp [vgPad, VG.Spec.Hmac.xorPad, VG.Spec.Hmac.ipad, hk]
  · rw [hbo]; simp [vgPad, VG.Spec.Hmac.xorPad, VG.Spec.Hmac.opad, hk]

/-- VG's hash of `key`, over spec bytes, is rind's. -/
theorem vg_sha512_bytes (key : List Byte) :
    VG.Spec.Sha512.sha512 key = sha512Bytes key := by
  have := vg.sha512_eq (ofBv key)
  have e : (ofBv key).map (fun x => x.bv) = key := bv_ofBv key
  rw [e] at this
  rw [this]
  rfl

theorem vg_sha384_bytes (key : List Byte) :
    VG.Spec.Sha512.sha384 key = sha384Bytes key := by
  have := vg.sha384_eq (ofBv key)
  have e : (ofBv key).map (fun x => x.bv) = key := bv_ofBv key
  rw [e] at this
  rw [this]
  rfl

/-- `HmacKey::with_key` keys HMAC-SHA-384 as `HmacKey::new` does. -/
theorem key_sha384_spec (hc : RunsSha512) (key : Slice U8) (hk : key.length ≤ maxInput) :
    high.hmac.HmacKey.with_key Sha384Hash key ⦃ k =>
      HmacKeyed (Sha512Absorbed sha384Iv) sha384Bytes 128 (bv key.val) k ⦄ := by
  simp only [high.hmac.HmacKey.with_key, Sha384Hash,
    high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State,
    high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.hmac_states,
    mid.sha2.Sha512State.hmac_sha384, hc.held, bind_ok, Std.bind_assoc]
  apply WP.spec_bind (vg_hmac_sha384_init_avx512_spec key)
  rintro (_ | ⟨inner, outer⟩) hr
  · simp only [core.option.Option.map_none, bind_ok]
    exact hmac_key_new_spec (sha384_hashSpec hc) key hk
  · obtain ⟨hi, ho⟩ := hr inner outer rfl
    simp only [core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State,
      P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State.call_once,
      mid.sha2.Sha512State.after_pads]
    simp only [bind_ok, core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [
      high.hash.HashSha384Sha384ContextSha384State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha384StateSha384State,
      high.hash.HashSha384Sha384ContextSha384State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha384StateSha384State.call_once]
    erw [bind_ok, bind_ok, WP.spec_ok]
    exact hmacKeyed_of_vg sha384Iv VG.Spec.Sha512.H0_384 rfl VG.Spec.Sha512.sha384 sha384Bytes
      (bv key.val) (vg_sha384_bytes _) (keyBlock_length (sha384_hashSpec hc) _) _ _ _ rfl rfl
      hi rfl ho rfl

/-- `HmacKey::with_key` keys HMAC-SHA-512 as `HmacKey::new` does. -/
theorem key_sha512_spec (hc : RunsSha512) (key : Slice U8) (hk : key.length ≤ maxInput) :
    high.hmac.HmacKey.with_key Sha512Hash key ⦃ k =>
      HmacKeyed (Sha512Absorbed sha512Iv) sha512Bytes 128 (bv key.val) k ⦄ := by
  simp only [high.hmac.HmacKey.with_key, Sha512Hash,
    high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State,
    high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.hmac_states,
    mid.sha2.Sha512State.hmac_sha512, hc.held, bind_ok, Std.bind_assoc]
  apply WP.spec_bind (vg_hmac_sha512_init_avx512_spec key)
  rintro (_ | ⟨inner, outer⟩) hr
  · simp only [core.option.Option.map_none, bind_ok]
    exact hmac_key_new_spec (sha512_hashSpec hc) key hk
  · obtain ⟨hi, ho⟩ := hr inner outer rfl
    simp only [core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State,
      P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State.call_once,
      mid.sha2.Sha512State.after_pads]
    simp only [bind_ok, core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [
      high.hash.HashSha512Sha512ContextSha512State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha512StateSha512State,
      high.hash.HashSha512Sha512ContextSha512State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha512StateSha512State.call_once]
    erw [bind_ok, bind_ok, WP.spec_ok]
    exact hmacKeyed_of_vg sha512Iv VG.Spec.Sha512.H0_512 rfl VG.Spec.Sha512.sha512 sha512Bytes
      (bv key.val) (vg_sha512_bytes _) (keyBlock_length (sha512_hashSpec hc) _) _ _ _ rfl rfl
      hi rfl ho rfl

end rind.x86_64
