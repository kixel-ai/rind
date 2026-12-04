import Rind.Spec
import Rind.Armv7.AeadDispatch
open Aeneas Aeneas.Std Result

namespace rind.armv7.chacha20poly1305

private abbrev bytes (s : List U8) := s.map (·.bv)

private def disjoint (base size otherBase otherSize : Nat) : Prop :=
  size = 0 ∨ otherSize = 0 ∨ base + size ≤ otherBase ∨ otherBase + otherSize ≤ base

-- libcrux-poly1305 stores 25 u64 limbs in `state_t.block_state` itself.
private abbrev blockStateBytes : Nat := 25 * 8

/-- The AAD, in-place message and HACL* block state occupy disjoint live ranges
in the same 32-bit address space. Aeneas models the bytes without addresses. -/
def JointInputs (aad message : Slice U8) : Prop :=
  ∃ aadBase messageBase stateBase : Nat,
    aadBase + aad.length ≤ 2 ^ 32 ∧ messageBase + message.length ≤ 2 ^ 32 ∧
    stateBase + blockStateBytes ≤ 2 ^ 32 ∧
    disjoint aadBase aad.length messageBase message.length ∧
    disjoint aadBase aad.length stateBase blockStateBytes ∧
    disjoint messageBase message.length stateBase blockStateBytes

/-- The complete RFC 8439 MAC input fits HACL*'s cumulative length limit. -/
def MacFits (aad ciphertext : Slice U8) : Prop :=
  (rind.spec.chacha20poly1305.macData (bytes aad.val) (bytes ciphertext.val)).length ≤ U32.max

/-- Every update through the end of the RFC 8439 MAC input fits HACL*'s
cumulative length limit, including the two paddings and the length fields. -/
theorem macData_fits (aad ciphertext : Slice U8) (live : JointInputs aad ciphertext) :
    MacFits aad ciphertext := by
  obtain ⟨a, m, s, ha, hm, hs, ham, has, hms⟩ := live
  unfold disjoint at ham has hms
  simp only [blockStateBytes] at hs has hms
  have fit : aad.length + ciphertext.length + 25 * 8 ≤ 2 ^ 32 := by omega
  simp only [MacFits, rind.spec.chacha20poly1305.macData, rind.spec.chacha20poly1305.pad16,
    List.length_append, List.length_replicate, BitVec.toLEBytes_length, List.length_map,
    Slice.length, U32.max_eq] at fit ⊢
  omega

/-- Reserving block zero for Poly1305 leaves room for every message that can
be live on armv7. -/
theorem check_counter_spec (aad message : Slice U8) (live : JointInputs aad message) :
    mid.chacha20.check_counter 1#u32 message.len ⦃ r => r = .Ok () ⦄ := by
  have hfit := macData_fits aad message live
  have hl : message.len.val < 2 ^ 32 := by
    simp only [MacFits, rind.spec.chacha20poly1305.macData, List.length_append,
      List.length_map, U32.max_eq] at hfit
    rw [Slice.len_val, Slice.length]
    omega
  unfold mid.chacha20.check_counter core.num.Usize.div_ceil
  simp only [lift, bind_ok, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte]
  have h1 : (core.convert.num.FromU64U32.from 1#u32 : U64).val = 1 := rfl
  have hm : (message.len.val + 64 - 1) / 64 % 2 ^ UScalarTy.U64.numBits =
      (message.len.val + 63) / 64 := by
    rw [UScalarTy.U64_numBits_eq]
    apply Nat.mod_eq_of_lt
    omega
  step*

/-- The opaque ChaCha20-Poly1305 payload came from the given key bytes. -/
def ChaChaKeyHolds (key : Std.Array U8 32#usize) (k : aead.Key) : Prop :=
  ∃ c, k = .ChaCha20Poly1305 c ∧ mid.chacha20poly1305.ChaCha20Poly1305.new key = ok c

/-- The public separate-tag seal dispatch given the backend's bounded result. -/
theorem seal_separate_tag (key : Std.Array U8 32#usize) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad inout : Slice U8)
    (live : JointInputs aad inout)
    (encrypt : ∀ (c : mid.chacha20poly1305.ChaCha20Poly1305),
      mid.chacha20poly1305.ChaCha20Poly1305.new key = ok c → MacFits aad inout →
      c.encrypt nonce.bytes aad inout (Array.repeat 16#usize 0#u8) ⦃ r =>
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
          (bytes r.2.1.val, bytes r.2.2.val) =
            rind.spec.chacha20poly1305.seal (bytes key.val) (bytes nonce.bytes.val)
              (bytes aad.val) (bytes inout.val) ⦄) :
    k.seal_in_place_separate_tag nonce aad inout ⦃ r =>
      ∃ tag, r.1 = .Ok tag ∧ r.2.length = inout.length ∧
        (bytes r.2.val, bytes tag.bytes.val) =
          rind.spec.chacha20poly1305.seal (bytes key.val) (bytes nonce.bytes.val)
            (bytes aad.val) (bytes inout.val) ⦄ := by
  obtain ⟨c, rfl, hkey⟩ := hk
  unfold aead.Key.seal_in_place_separate_tag aead.Sealer.seal
  simp only [mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.seal]
  apply WP.spec_bind (encrypt c hkey (macData_fits aad inout live))
  rintro ⟨_, out, tag⟩ ⟨rfl, len, value⟩
  exact (WP.spec_ok _).2 ⟨⟨tag⟩, rfl, len, value⟩

/-- The public separate-tag open dispatch given the backend's bounded result. -/
theorem open_separate_tag (key : Std.Array U8 32#usize) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad inout : Slice U8) (tag : aead.Tag)
    (live : JointInputs aad inout)
    (decrypt : ∀ (c : mid.chacha20poly1305.ChaCha20Poly1305),
      mid.chacha20poly1305.ChaCha20Poly1305.new key = ok c → MacFits aad inout →
      c.decrypt nonce.bytes aad inout tag.bytes ⦃ r =>
        let expected := rind.spec.chacha20poly1305.open (bytes key.val) (bytes nonce.bytes.val)
          (bytes aad.val) (bytes inout.val) (bytes tag.bytes.val)
        if expected.2 then r.1 = .Ok () ∧ bytes r.2.val = expected.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄) :
    k.open_in_place_separate_tag nonce aad tag inout ⦃ r =>
      let expected := rind.spec.chacha20poly1305.open (bytes key.val) (bytes nonce.bytes.val)
        (bytes aad.val) (bytes inout.val) (bytes tag.bytes.val)
      if expected.2 then r.1 = .Ok r.2 ∧ bytes r.2.val = expected.1
      else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨c, rfl, hkey⟩ := hk
  unfold aead.Key.open_in_place_separate_tag aead.Sealer.open
  simp only [mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.open]
  apply WP.spec_bind (decrypt c hkey (macData_fits aad inout live))
  rintro ⟨status, out⟩ h
  dsimp only at h ⊢
  split at h <;>
    obtain ⟨rfl, value⟩ := h <;>
    exact (WP.spec_ok _).2 (by simp_all)

end rind.armv7.chacha20poly1305
