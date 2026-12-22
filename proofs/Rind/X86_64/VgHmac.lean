module
public import Rind.X86_64.Abi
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

/-- Hash values that have absorbed the one block `K₀ ⊕ ipad` and the one block
`K₀ ⊕ opad`, for the block `K₀` of `key` under the hash `H`. -/
def PadValues (iv : List U64) (H : List Byte → List Byte) (key : List Byte)
    (inner outer : Std.Array U64 8#usize) : Prop :=
  ∃ ki ko : List U8, inner.val = compress iv ki ∧ outer.val = compress iv ko ∧
    bv ki = (keyBlock H 128 key).map (· ^^^ 0x36) ∧ bv ko = (keyBlock H 128 key).map (· ^^^ 0x5c)

/-- The Rust-level contract of `low::x86_64::hmac_vg`, independent of VG's
specs: on a CPU that runs the routines, they return both pads' hash values. -/
structure RunsHmacVg : Prop where
  sha384 (key : Slice U8) (hk : key.length < 2 ^ 63) :
    low.x86_64.hmac_vg.sha384 key ⦃ r => ∀ inner outer, r = some (inner, outer) →
      PadValues sha384Iv sha384Bytes (bv key.val) inner outer ⦄
  sha512 (key : Slice U8) (hk : key.length < 2 ^ 63) :
    low.x86_64.hmac_vg.sha512 key ⦃ r => ∀ inner outer, r = some (inner, outer) →
      PadValues sha512Iv sha512Bytes (bv key.val) inner outer ⦄

/-- What HMAC-SHA-384 and HMAC-SHA-512 need on x86_64: SHA-512's dispatch and
the joint key setup. The other targets, which have no joint setup, need only
the first. -/
structure RunsHmac512 : Prop where
  sha512 : RunsSha512
  vg : RunsHmacVg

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

/-- VG's hash value after one block, from an initial value of rind's words, is
rind's `compress`. -/
private theorem value_of_vg (iv : List U64) (Hv : VG.Spec.Sha512.HashValue)
    (hH : Hv.toList = iv.map (·.bv)) (m : List Byte) (h : Std.Array U64 8#usize)
    (hh : h.val.map (·.bv) = (VG.Spec.Sha512.compressList Hv m (m.length / 128)).toList) :
    h.val = compress iv (ofBv m) := by
  apply map_bv_injective
  have := vg.sha512_compressList (ofBv m) iv Hv hH
  rw [show (ofBv m).map (·.bv) = m from bv_ofBv m, show (ofBv m).length = m.length by simp [ofBv]] at this
  rw [hh, this]

private theorem padValues_of_vg (iv : List U64) (Hv : VG.Spec.Sha512.HashValue)
    (hH : Hv.toList = iv.map (·.bv)) (vgh H : List Byte → List Byte) (key : List Byte)
    (hhash : vgh key = H key) (inner outer : Std.Array U64 8#usize)
    (hi : inner.val.map (·.bv) = (VG.Spec.Sha512.compressList Hv
      (vgPad vgh key VG.Spec.Hmac.ipad) ((vgPad vgh key VG.Spec.Hmac.ipad).length / 128)).toList)
    (ho : outer.val.map (·.bv) = (VG.Spec.Sha512.compressList Hv
      (vgPad vgh key VG.Spec.Hmac.opad) ((vgPad vgh key VG.Spec.Hmac.opad).length / 128)).toList) :
    PadValues iv H key inner outer := by
  refine ⟨_, _, value_of_vg iv Hv hH _ _ hi, value_of_vg iv Hv hH _ _ ho, ?_, ?_⟩ <;>
    rw [bv_ofBv, vgPad, blockKey_eq vgh H key hhash] <;> rfl

/-- Both routines meet the Rust-level contract, given VG's checked executions
and the ABI rule for each call. -/
theorem hmac_vg_spec (run384 : vg_hmac_sha384_init_avx512_exec)
    (run512 : vg_hmac_sha512_init_avx512_exec) : RunsHmacVg where
  sha384 key hk := by
    unfold low.x86_64.hmac_vg.sha384 low.x86_64.hmac_vg.run
    split
    · rename_i cpu
      apply WP.spec_bind (vg_hmac_sha384_init_avx512_ffi run384 key
        (sysv_x86_64_call.vghmac (.sha384 cpu key hk)))
      rintro states ⟨k, m, n, hb, post⟩
      simp only [WP.spec_ok, Option.some.injEq, Prod.mk.injEq]
      rintro _ _ ⟨rfl, rfl⟩
      unfold vg_hmac_sha384_init_avx512_post VG.Spec.Hmac.initPost at post
      rw [hb] at post
      exact padValues_of_vg sha384Iv VG.Spec.Sha512.H0_384 rfl VG.Spec.Sha512.sha384 sha384Bytes _
        (vg_sha384_bytes _) _ _ (by rw [hashValue_eq, post.1.1]; rfl) (by rw [hashValue_eq, post.2.1]; rfl)
    · simp [WP.spec_ok]
  sha512 key hk := by
    unfold low.x86_64.hmac_vg.sha512 low.x86_64.hmac_vg.run
    split
    · rename_i cpu
      apply WP.spec_bind (vg_hmac_sha512_init_avx512_ffi run512 key
        (sysv_x86_64_call.vghmac (.sha512 cpu key hk)))
      rintro states ⟨k, m, n, hb, post⟩
      simp only [WP.spec_ok, Option.some.injEq, Prod.mk.injEq]
      rintro _ _ ⟨rfl, rfl⟩
      unfold vg_hmac_sha512_init_avx512_post VG.Spec.Hmac.initPost at post
      rw [hb] at post
      exact padValues_of_vg sha512Iv VG.Spec.Sha512.H0_512 rfl VG.Spec.Sha512.sha512 sha512Bytes _
        (vg_sha512_bytes _) _ _ (by rw [hashValue_eq, post.1.1]; rfl) (by rw [hashValue_eq, post.2.1]; rfl)
    · simp [WP.spec_ok]

/-- States with both pads' hash values, each after one block, key HMAC. -/
theorem hmacKeyed_of_pads {Self C : Type} (iv : List U64) (H : List Byte → List Byte)
    (key : List Byte) (hlen : (keyBlock H 128 key).length = 128)
    (k : high.hmac.HmacKey Self C mid.sha2.Sha512State)
    (hv : PadValues iv H key k.inner.h k.outer.h)
    (hi : k.inner.nblocks.val = 1) (ho : k.outer.nblocks.val = 1) :
    HmacKeyed (Sha512Absorbed iv) H 128 key k := by
  obtain ⟨ki, ko, vi, vo, bi, bo⟩ := hv
  have li := congrArg List.length bi
  have lo := congrArg List.length bo
  simp only [bv, List.length_map, hlen] at li lo
  exact ⟨ki, ko, ⟨vi, by rw [hi, li]⟩, ⟨vo, by rw [ho, lo]⟩, bi, bo⟩

/-- A key the API accepts is a Rust object, shorter than `2^63` bytes. -/
private theorem object_bound (key : Slice U8) (hk : key.length ≤ maxInput) : key.length < 2 ^ 63 := by
  unfold maxInput at hk
  scalar_tac

/-- `HmacKey::with_key` keys HMAC-SHA-384 as `HmacKey::new` does. -/
theorem key_sha384_spec (hc : RunsHmac512) (key : Slice U8) (hk : key.length ≤ maxInput) :
    high.hmac.HmacKey.with_key Sha384Hash key ⦃ k =>
      HmacKeyed (Sha512Absorbed sha384Iv) sha384Bytes 128 (bv key.val) k ⦄ := by
  simp only [high.hmac.HmacKey.with_key, Sha384Hash,
    high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State,
    high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.hmac_states,
    mid.sha2.Sha512State.hmac_sha384, hc.sha512.held, bind_ok, Std.bind_assoc]
  apply WP.spec_bind (hc.vg.sha384 key (object_bound key hk))
  rintro (_ | ⟨inner, outer⟩) hr
  · simp only [core.option.Option.map_none, bind_ok]
    exact hmac_key_new_spec (sha384_hashSpec hc.sha512) key hk
  · simp only [core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State,
      P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State.call_once,
      mid.sha2.Sha512State.after_pads]
    simp only [bind_ok, core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [
      high.hash.HashSha384Sha384ContextSha384State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha384StateSha384State,
      high.hash.HashSha384Sha384ContextSha384State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha384StateSha384State.call_once]
    erw [bind_ok, bind_ok, WP.spec_ok]
    exact hmacKeyed_of_pads sha384Iv sha384Bytes (bv key.val)
      (keyBlock_length (sha384_hashSpec hc.sha512) _) _ (hr inner outer rfl) rfl rfl

/-- `HmacKey::with_key` keys HMAC-SHA-512 as `HmacKey::new` does. -/
theorem key_sha512_spec (hc : RunsHmac512) (key : Slice U8) (hk : key.length ≤ maxInput) :
    high.hmac.HmacKey.with_key Sha512Hash key ⦃ k =>
      HmacKeyed (Sha512Absorbed sha512Iv) sha512Bytes 128 (bv key.val) k ⦄ := by
  simp only [high.hmac.HmacKey.with_key, Sha512Hash,
    high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State,
    high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.hmac_states,
    mid.sha2.Sha512State.hmac_sha512, hc.sha512.held, bind_ok, Std.bind_assoc]
  apply WP.spec_bind (hc.vg.sha512 key (object_bound key hk))
  rintro (_ | ⟨inner, outer⟩) hr
  · simp only [core.option.Option.map_none, bind_ok]
    exact hmac_key_new_spec (sha512_hashSpec hc.sha512) key hk
  · simp only [core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State,
      P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State.call_once,
      mid.sha2.Sha512State.after_pads]
    simp only [bind_ok, core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [
      high.hash.HashSha512Sha512ContextSha512State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha512StateSha512State,
      high.hash.HashSha512Sha512ContextSha512State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha512StateSha512State.call_once]
    erw [bind_ok, bind_ok, WP.spec_ok]
    exact hmacKeyed_of_pads sha512Iv sha512Bytes (bv key.val)
      (keyBlock_length (sha512_hashSpec hc.sha512) _) _ (hr inner outer rfl) rfl rfl

end rind.x86_64
