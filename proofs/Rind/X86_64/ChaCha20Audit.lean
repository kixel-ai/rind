module
public import Rind.X86_64.VgStreamAudit
public import Rind.X86_64.VgPoly1305Audit
public import Rind.X86_64.ChaChaSealerApi
public import Rind.X86_64.ChaCha20Poly1305Separate
public import Rind.X86_64.ChaChaApiWitnesses
public import Rind.X86_64.ChaChaApi.ChaChaSealerApi
public import Rind.X86_64.ChaChaApi.ChaChaApiWitnesses
public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64
open rind.x86_64.chacha20 rind.x86_64.symmetric

/-! VgStreamAudit and VgPoly1305Audit supply the executions of VG's ChaCha20
and Poly1305 routines that the ordinary proofs take as `StreamRuns` and
`PolyRuns`. -/

/-- ChaCha20 at every length: RFC 8439's encryption of the buffer under the key,
the block counter, and the nonce, if the counter covers it before it wraps;
otherwise `WrongLength`, with the buffer unchanged. -/
theorem chacha20_apply_keystream (h : RunsCipher) (k : mid.chacha20.ChaCha20)
    (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    k.apply_keystream nonce counter inout ⦃ r inout' =>
      if counter.val + (inout.length + 63) / 64 ≤ 2 ^ 32 then
        r = .Ok () ∧
          bvs inout'.val = chacha20.encrypt (bvs k.key.val) counter.bv (bvs nonce.val) (bvs inout.val)
      else r = .Err .WrongLength ∧ inout' = inout ⦄ :=
  chacha20_apply_keystream_of_runs streamRuns h k nonce counter inout

/-- The public API, from key expansion through any partition and consuming
finish, computes RFC 8439's ciphertext and tag on the accepted pieces. -/
theorem chacha20_poly1305_sealer (runs : RunsCipher) (checks : poly_simd.PolyChecks) (key : Slice U8)
    (nonce : aead.Nonce) (aad : Slice U8) (pieces : List (Slice U8)) :
    aead.Key.new aead.CHACHA20_POLY1305 key ⦃ r =>
      if key.length = 32 then ∃ k, r = .Ok k ∧ aead.Sealer.new k nonce aad ⦃ started =>
        ∃ s, started = .Ok s ∧ ChaChaSeals (spec.bvs key.val) (spec.bvs nonce.bytes.val)
          (spec.bvs aad.val) s [] [] pieces ⦄
      else r = .Err .WrongLength ⦄ :=
  chacha20_poly1305_sealer_of_runs streamRuns ⟨polyRuns, checks⟩ runs key nonce aad pieces

namespace chachaapi

/-- The public API, from key expansion through any partition and consuming
finish, computes RFC 8439's ciphertext and tag on the accepted pieces, over the translation that leaves AES opaque. -/
theorem chacha20_poly1305_sealer (runs : RunsCipher) (checks : poly_simd.PolyChecks) (key : Slice U8)
    (nonce : aead.Nonce) (aad : Slice U8) (pieces : List (Slice U8)) :
    aead.Key.new aead.CHACHA20_POLY1305 key ⦃ r =>
      if key.length = 32 then ∃ k, r = .Ok k ∧ aead.Sealer.new k nonce aad ⦃ started =>
        ∃ s, started = .Ok s ∧ ChaChaSeals (spec.bvs key.val) (spec.bvs nonce.bytes.val)
          (spec.bvs aad.val) s [] [] pieces ⦄
      else r = .Err .WrongLength ⦄ :=
  chacha20_poly1305_sealer_of_runs streamRuns ⟨polyRuns, checks⟩ runs key nonce aad pieces

end chachaapi

/-- `aead::Sealer`'s Poly1305: RFC 8439 for any sequence of updates, including
an incomplete last block. -/
theorem poly_simd.Unbounded.mac_spec (checks : poly_simd.PolyChecks) (k : Std.Array U8 32#usize)
    (xs : List (Slice U8)) :
    (do
      let s ← poly_simd.Unbounded.new k
      let q ← poly_simd.Unbounded.updates s xs
      poly_simd.Unbounded.finish q) ⦃ t =>
      spec.bvs t.val = poly1305.mac (spec.bvs k.val) (spec.bvs (xs.flatMap (·.val))) ⦄ :=
  poly_simd.Unbounded.mac_spec_of_runs ⟨polyRuns, checks⟩ k xs

theorem seals_separate (h : RunsCipher) (len : Nat) (hs : SealsSeparately len) : ∀ aad, Seals aad len :=
  seals_separate_of_runs streamRuns h len hs

theorem opens_separate (h : RunsCipher) (len : Nat) (hs : OpensSeparately len) : ∀ aad, Opens aad len :=
  opens_separate_of_runs streamRuns h len hs

namespace witness

private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice
private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private abbrev nonce : aead.Nonce := ⟨Array.repeat 12#usize 0#u8⟩

theorem sealSeparate (h : RunsCipher) (h4 : low.x86_64.cpu.HaveSse41.check = ok none)
    (hc : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok none) :
    hypotheses_of% seals_separate := by
  refine ⟨h, 0, ⟨h4, ?_⟩, empty, trivial⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using hc

theorem openSeparate (h : RunsCipher) (hh : Held) (h4 : low.x86_64.cpu.HaveSse41.check = ok none)
    (hc : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = ok none) :
    hypotheses_of% opens_separate := by
  refine ⟨h, 0, ⟨hh, h4, ?_⟩, empty, trivial⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using hc

theorem chachaCipher (h : RunsCipher) : hypotheses_of% chacha20_apply_keystream :=
  ⟨h, ⟨Array.repeat 32#usize 0#u8⟩, Array.repeat 12#usize 0#u8, 0#u32, empty, trivial⟩

theorem polyUnbounded (hi : ∃ o, low.x86_64.cpu.HaveIfmaForVgPoly1305.check = ok o)
    (ha : ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o) :
    hypotheses_of% poly_simd.Unbounded.mac_spec :=
  ⟨⟨hi, ha⟩, Array.repeat 32#usize 0#u8, [bytes 1#usize, bytes 1152#usize], trivial⟩

theorem chachaSealer (h : RunsCipher)
    (hi : ∃ o, low.x86_64.cpu.HaveIfmaForVgPoly1305.check = ok o) :
    hypotheses_of% chacha20_poly1305_sealer :=
  ⟨h, ⟨hi, h.2.2.1⟩, bytes 32#usize, nonce, bytes 13#usize,
    [bytes 1#usize, bytes 1152#usize], trivial⟩

theorem chachaApiSealer (h : RunsCipher)
    (hi : ∃ o, low.x86_64.cpu.HaveIfmaForVgPoly1305.check = ok o) :
    hypotheses_of% chachaapi.chacha20_poly1305_sealer :=
  ⟨h, ⟨hi, h.2.2.1⟩, bytes 32#usize, ⟨nonce.bytes⟩, bytes 13#usize,
    [bytes 1#usize, bytes 1152#usize], trivial⟩

end witness

end rind.x86_64
