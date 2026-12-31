module
public import Rind.Portable.AesKw
public import Rind.Portable.Aes.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-! `Rind.Portable.AesKw`'s contracts at the three `cipher::Algorithm` impls the
crate has, as Aeneas translates them, so none assumes the key length. -/

namespace rind.portable.aes

/-- An array key's bytes are the slice its `AsRef` impl lends. -/
private theorem as_ref_eq {n : Usize} (key : Std.Array U8 n) :
    (Array.Insts.CoreConvertAsRefSlice U8 n).as_ref key = ok key.to_slice := rfl

/-! ## AES-128 -/

/-- `<Aes128 as Algorithm>::KEY_LEN` is FIPS 197's key length. -/
theorem aes128_key_len : cipher.Aes128.Insts.RindCipherAlgorithmArrayU816.KEY_LEN.val = 4 * nk .AES_128 := by
  simp [cipher.Aes128.Insts.RindCipherAlgorithmArrayU816.KEY_LEN, nk]

/-- `AesKek::<Aes128, M>::new` holds the key it is given. `KeyBytes` is spelled
out, here and below, so that this is the assumption the other contracts make
term for term, as `admin/lean_dependencies.py` matches them. -/
theorem kek128_new_spec (h : RunsAes) {M : Type} (mode : mid.aes_kw.Mode M) (key : Std.Array U8 16#usize) :
    mid.aes_kw.AesKek.new cipher.Aes128.Insts.RindCipherAlgorithmArrayU816 mode key
      ⦃ k => KekIs (KeyBytes := Std.Array U8 16#usize) .AES_128 (bvs key.val) k ⦄ := by
  refine WP.spec_mono (kek_new_spec h .AES_128 cipher.Aes128.Insts.RindCipherAlgorithmArrayU816 mode ⟨_, rfl, aes128_key_len⟩
    key ⟨_, as_ref_eq key, by simp [nk]⟩) ?_
  rintro r ⟨s, k, hs, rfl, hk⟩
  have hs : key.to_slice = s := by simpa using (as_ref_eq key).symm.trans hs
  subst hs
  simpa using hk

theorem kek128_wrap_key_spec (h : RunsAes) {kek : List (BitVec 8)}
    {self : mid.aes_kw.AesKek cipher.Aes128 mid.aes_kw.Kw (Std.Array U8 16#usize)}
    (hk : KekIs .AES_128 kek self) (key wrapped : Slice U8) (hroom : key.length + 8 ≤ Usize.max) :
    mid.aes_kw.AesKekAKwClause0_KeyBytes.wrap_key cipher.Aes128.Insts.RindCipherAlgorithmArrayU816 self key wrapped ⦃ res =>
      if 16 ≤ key.length ∧ key.length % 8 = 0 ∧ wrapped.length = key.length + 8 then
        res.1 = .Ok () ∧ bvs res.2.val = kwAE .AES_128 kek (bvs key.val)
      else res = (.Err .WrongLength, wrapped) ⦄ :=
  kek_wrap_key_spec h _ ⟨_, rfl, aes128_key_len⟩ hk key wrapped hroom

theorem kek128_wrap_padded_key_spec (h : RunsAes) {kek : List (BitVec 8)}
    {self : mid.aes_kw.AesKek cipher.Aes128 mid.aes_kw.Kwp (Std.Array U8 16#usize)}
    (hk : KekIs .AES_128 kek self) (key wrapped : Slice U8) (hroom : key.length + 15 ≤ Usize.max) :
    mid.aes_kw.AesKekAKwpClause0_KeyBytes.wrap_key cipher.Aes128.Insts.RindCipherAlgorithmArrayU816 self key wrapped ⦃ res =>
      if 0 < key.length ∧ key.length < 2 ^ 32 ∧ wrapped.length = (key.length + 7) / 8 * 8 + 8 then
        res.1 = .Ok () ∧ bvs res.2.val = kwpAE .AES_128 kek (bvs key.val)
      else res = (.Err .WrongLength, wrapped) ⦄ :=
  kek_wrap_padded_key_spec h _ ⟨_, rfl, aes128_key_len⟩ hk key wrapped hroom

theorem kek128_unwrap_key_spec (h : RunsAes) (hheld : low.entry.Entry.assert_held = ok ())
    {kek : List (BitVec 8)} {self : mid.aes_kw.AesKek cipher.Aes128 mid.aes_kw.Kw (Std.Array U8 16#usize)}
    (hk : KekIs .AES_128 kek self) (wrapped key : Slice U8) :
    mid.aes_kw.AesKekAKwClause0_KeyBytes.unwrap_key cipher.Aes128.Insts.RindCipherAlgorithmArrayU816 self wrapped key ⦃ res =>
      if wrapped.length < 24 ∨ wrapped.length % 8 ≠ 0 then res.1 = .Err .DecryptFailed ∧ res.2 res.1 = key
      else if key.length ≠ wrapped.length - 8 then res.1 = .Err .WrongLength ∧ res.2 res.1 = key
      else match kwAD .AES_128 kek (bvs wrapped.val) with
        | some p => ∃ s, res.1 = .Ok s ∧ bvs s.val = p
        | none => res.1 = .Err .DecryptFailed ∧ (res.2 res.1).val = List.replicate key.length 0#u8 ⦄ :=
  kek_unwrap_key_spec h hheld _ ⟨_, rfl, aes128_key_len⟩ hk wrapped key

theorem kek128_unwrap_padded_key_spec (h : RunsAes) (hheld : low.entry.Entry.assert_held = ok ())
    {kek : List (BitVec 8)} {self : mid.aes_kw.AesKek cipher.Aes128 mid.aes_kw.Kwp (Std.Array U8 16#usize)}
    (hk : KekIs .AES_128 kek self) (wrapped key : Slice U8) :
    mid.aes_kw.AesKekAKwpClause0_KeyBytes.unwrap_key cipher.Aes128.Insts.RindCipherAlgorithmArrayU816 self wrapped key ⦃ res =>
      if wrapped.length < 16 ∨ wrapped.length % 8 ≠ 0 then res.1 = .Err .DecryptFailed ∧ res.2 res.1 = key
      else if key.length ≠ wrapped.length - 8 then res.1 = .Err .WrongLength ∧ res.2 res.1 = key
      else match kwpAD .AES_128 kek (bvs wrapped.val) with
        | some p => ∃ s, res.1 = .Ok s ∧ bvs s.val = p
        | none => res.1 = .Err .DecryptFailed ∧ (res.2 res.1).val = List.replicate key.length 0#u8 ⦄ :=
  kek_unwrap_padded_key_spec h hheld _ ⟨_, rfl, aes128_key_len⟩ hk wrapped key

/-! ## AES-192 -/

/-- `<Aes192 as Algorithm>::KEY_LEN` is FIPS 197's key length. -/
theorem aes192_key_len : cipher.Aes192.Insts.RindCipherAlgorithmArrayU824.KEY_LEN.val = 4 * nk .AES_192 := by
  simp [cipher.Aes192.Insts.RindCipherAlgorithmArrayU824.KEY_LEN, nk]

/-- `AesKek::<Aes192, M>::new` holds the key it is given. -/
theorem kek192_new_spec (h : RunsAes) {M : Type} (mode : mid.aes_kw.Mode M) (key : Std.Array U8 24#usize) :
    mid.aes_kw.AesKek.new cipher.Aes192.Insts.RindCipherAlgorithmArrayU824 mode key
      ⦃ k => KekIs (KeyBytes := Std.Array U8 24#usize) .AES_192 (bvs key.val) k ⦄ := by
  refine WP.spec_mono (kek_new_spec h .AES_192 cipher.Aes192.Insts.RindCipherAlgorithmArrayU824 mode ⟨_, rfl, aes192_key_len⟩
    key ⟨_, as_ref_eq key, by simp [nk]⟩) ?_
  rintro r ⟨s, k, hs, rfl, hk⟩
  have hs : key.to_slice = s := by simpa using (as_ref_eq key).symm.trans hs
  subst hs
  simpa using hk

theorem kek192_wrap_key_spec (h : RunsAes) {kek : List (BitVec 8)}
    {self : mid.aes_kw.AesKek cipher.Aes192 mid.aes_kw.Kw (Std.Array U8 24#usize)}
    (hk : KekIs .AES_192 kek self) (key wrapped : Slice U8) (hroom : key.length + 8 ≤ Usize.max) :
    mid.aes_kw.AesKekAKwClause0_KeyBytes.wrap_key cipher.Aes192.Insts.RindCipherAlgorithmArrayU824 self key wrapped ⦃ res =>
      if 16 ≤ key.length ∧ key.length % 8 = 0 ∧ wrapped.length = key.length + 8 then
        res.1 = .Ok () ∧ bvs res.2.val = kwAE .AES_192 kek (bvs key.val)
      else res = (.Err .WrongLength, wrapped) ⦄ :=
  kek_wrap_key_spec h _ ⟨_, rfl, aes192_key_len⟩ hk key wrapped hroom

theorem kek192_wrap_padded_key_spec (h : RunsAes) {kek : List (BitVec 8)}
    {self : mid.aes_kw.AesKek cipher.Aes192 mid.aes_kw.Kwp (Std.Array U8 24#usize)}
    (hk : KekIs .AES_192 kek self) (key wrapped : Slice U8) (hroom : key.length + 15 ≤ Usize.max) :
    mid.aes_kw.AesKekAKwpClause0_KeyBytes.wrap_key cipher.Aes192.Insts.RindCipherAlgorithmArrayU824 self key wrapped ⦃ res =>
      if 0 < key.length ∧ key.length < 2 ^ 32 ∧ wrapped.length = (key.length + 7) / 8 * 8 + 8 then
        res.1 = .Ok () ∧ bvs res.2.val = kwpAE .AES_192 kek (bvs key.val)
      else res = (.Err .WrongLength, wrapped) ⦄ :=
  kek_wrap_padded_key_spec h _ ⟨_, rfl, aes192_key_len⟩ hk key wrapped hroom

theorem kek192_unwrap_key_spec (h : RunsAes) (hheld : low.entry.Entry.assert_held = ok ())
    {kek : List (BitVec 8)} {self : mid.aes_kw.AesKek cipher.Aes192 mid.aes_kw.Kw (Std.Array U8 24#usize)}
    (hk : KekIs .AES_192 kek self) (wrapped key : Slice U8) :
    mid.aes_kw.AesKekAKwClause0_KeyBytes.unwrap_key cipher.Aes192.Insts.RindCipherAlgorithmArrayU824 self wrapped key ⦃ res =>
      if wrapped.length < 24 ∨ wrapped.length % 8 ≠ 0 then res.1 = .Err .DecryptFailed ∧ res.2 res.1 = key
      else if key.length ≠ wrapped.length - 8 then res.1 = .Err .WrongLength ∧ res.2 res.1 = key
      else match kwAD .AES_192 kek (bvs wrapped.val) with
        | some p => ∃ s, res.1 = .Ok s ∧ bvs s.val = p
        | none => res.1 = .Err .DecryptFailed ∧ (res.2 res.1).val = List.replicate key.length 0#u8 ⦄ :=
  kek_unwrap_key_spec h hheld _ ⟨_, rfl, aes192_key_len⟩ hk wrapped key

theorem kek192_unwrap_padded_key_spec (h : RunsAes) (hheld : low.entry.Entry.assert_held = ok ())
    {kek : List (BitVec 8)} {self : mid.aes_kw.AesKek cipher.Aes192 mid.aes_kw.Kwp (Std.Array U8 24#usize)}
    (hk : KekIs .AES_192 kek self) (wrapped key : Slice U8) :
    mid.aes_kw.AesKekAKwpClause0_KeyBytes.unwrap_key cipher.Aes192.Insts.RindCipherAlgorithmArrayU824 self wrapped key ⦃ res =>
      if wrapped.length < 16 ∨ wrapped.length % 8 ≠ 0 then res.1 = .Err .DecryptFailed ∧ res.2 res.1 = key
      else if key.length ≠ wrapped.length - 8 then res.1 = .Err .WrongLength ∧ res.2 res.1 = key
      else match kwpAD .AES_192 kek (bvs wrapped.val) with
        | some p => ∃ s, res.1 = .Ok s ∧ bvs s.val = p
        | none => res.1 = .Err .DecryptFailed ∧ (res.2 res.1).val = List.replicate key.length 0#u8 ⦄ :=
  kek_unwrap_padded_key_spec h hheld _ ⟨_, rfl, aes192_key_len⟩ hk wrapped key

/-! ## AES-256 -/

/-- `<Aes256 as Algorithm>::KEY_LEN` is FIPS 197's key length. -/
theorem aes256_key_len : cipher.Aes256.Insts.RindCipherAlgorithmArrayU832.KEY_LEN.val = 4 * nk .AES_256 := by
  simp [cipher.Aes256.Insts.RindCipherAlgorithmArrayU832.KEY_LEN, nk]

/-- `AesKek::<Aes256, M>::new` holds the key it is given. -/
theorem kek256_new_spec (h : RunsAes) {M : Type} (mode : mid.aes_kw.Mode M) (key : Std.Array U8 32#usize) :
    mid.aes_kw.AesKek.new cipher.Aes256.Insts.RindCipherAlgorithmArrayU832 mode key
      ⦃ k => KekIs (KeyBytes := Std.Array U8 32#usize) .AES_256 (bvs key.val) k ⦄ := by
  refine WP.spec_mono (kek_new_spec h .AES_256 cipher.Aes256.Insts.RindCipherAlgorithmArrayU832 mode ⟨_, rfl, aes256_key_len⟩
    key ⟨_, as_ref_eq key, by simp [nk]⟩) ?_
  rintro r ⟨s, k, hs, rfl, hk⟩
  have hs : key.to_slice = s := by simpa using (as_ref_eq key).symm.trans hs
  subst hs
  simpa using hk

theorem kek256_wrap_key_spec (h : RunsAes) {kek : List (BitVec 8)}
    {self : mid.aes_kw.AesKek cipher.Aes256 mid.aes_kw.Kw (Std.Array U8 32#usize)}
    (hk : KekIs .AES_256 kek self) (key wrapped : Slice U8) (hroom : key.length + 8 ≤ Usize.max) :
    mid.aes_kw.AesKekAKwClause0_KeyBytes.wrap_key cipher.Aes256.Insts.RindCipherAlgorithmArrayU832 self key wrapped ⦃ res =>
      if 16 ≤ key.length ∧ key.length % 8 = 0 ∧ wrapped.length = key.length + 8 then
        res.1 = .Ok () ∧ bvs res.2.val = kwAE .AES_256 kek (bvs key.val)
      else res = (.Err .WrongLength, wrapped) ⦄ :=
  kek_wrap_key_spec h _ ⟨_, rfl, aes256_key_len⟩ hk key wrapped hroom

theorem kek256_wrap_padded_key_spec (h : RunsAes) {kek : List (BitVec 8)}
    {self : mid.aes_kw.AesKek cipher.Aes256 mid.aes_kw.Kwp (Std.Array U8 32#usize)}
    (hk : KekIs .AES_256 kek self) (key wrapped : Slice U8) (hroom : key.length + 15 ≤ Usize.max) :
    mid.aes_kw.AesKekAKwpClause0_KeyBytes.wrap_key cipher.Aes256.Insts.RindCipherAlgorithmArrayU832 self key wrapped ⦃ res =>
      if 0 < key.length ∧ key.length < 2 ^ 32 ∧ wrapped.length = (key.length + 7) / 8 * 8 + 8 then
        res.1 = .Ok () ∧ bvs res.2.val = kwpAE .AES_256 kek (bvs key.val)
      else res = (.Err .WrongLength, wrapped) ⦄ :=
  kek_wrap_padded_key_spec h _ ⟨_, rfl, aes256_key_len⟩ hk key wrapped hroom

theorem kek256_unwrap_key_spec (h : RunsAes) (hheld : low.entry.Entry.assert_held = ok ())
    {kek : List (BitVec 8)} {self : mid.aes_kw.AesKek cipher.Aes256 mid.aes_kw.Kw (Std.Array U8 32#usize)}
    (hk : KekIs .AES_256 kek self) (wrapped key : Slice U8) :
    mid.aes_kw.AesKekAKwClause0_KeyBytes.unwrap_key cipher.Aes256.Insts.RindCipherAlgorithmArrayU832 self wrapped key ⦃ res =>
      if wrapped.length < 24 ∨ wrapped.length % 8 ≠ 0 then res.1 = .Err .DecryptFailed ∧ res.2 res.1 = key
      else if key.length ≠ wrapped.length - 8 then res.1 = .Err .WrongLength ∧ res.2 res.1 = key
      else match kwAD .AES_256 kek (bvs wrapped.val) with
        | some p => ∃ s, res.1 = .Ok s ∧ bvs s.val = p
        | none => res.1 = .Err .DecryptFailed ∧ (res.2 res.1).val = List.replicate key.length 0#u8 ⦄ :=
  kek_unwrap_key_spec h hheld _ ⟨_, rfl, aes256_key_len⟩ hk wrapped key

theorem kek256_unwrap_padded_key_spec (h : RunsAes) (hheld : low.entry.Entry.assert_held = ok ())
    {kek : List (BitVec 8)} {self : mid.aes_kw.AesKek cipher.Aes256 mid.aes_kw.Kwp (Std.Array U8 32#usize)}
    (hk : KekIs .AES_256 kek self) (wrapped key : Slice U8) :
    mid.aes_kw.AesKekAKwpClause0_KeyBytes.unwrap_key cipher.Aes256.Insts.RindCipherAlgorithmArrayU832 self wrapped key ⦃ res =>
      if wrapped.length < 16 ∨ wrapped.length % 8 ≠ 0 then res.1 = .Err .DecryptFailed ∧ res.2 res.1 = key
      else if key.length ≠ wrapped.length - 8 then res.1 = .Err .WrongLength ∧ res.2 res.1 = key
      else match kwpAD .AES_256 kek (bvs wrapped.val) with
        | some p => ∃ s, res.1 = .Ok s ∧ bvs s.val = p
        | none => res.1 = .Err .DecryptFailed ∧ (res.2 res.1).val = List.replicate key.length 0#u8 ⦄ :=
  kek_unwrap_padded_key_spec h hheld _ ⟨_, rfl, aes256_key_len⟩ hk wrapped key

end rind.portable.aes
