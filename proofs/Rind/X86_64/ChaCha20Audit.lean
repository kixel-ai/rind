module
public import Rind.X86_64.VgStreamAudit
public import Rind.X86_64.VgPoly1305Audit
public import Rind.X86_64.ChaChaSealerApi
public import Rind.X86_64.ChaCha20Poly1305Separate
public import Rind.X86_64.ChaChaApiWitnesses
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
finish, computes RFC 8439's ciphertext and tag on the accepted pieces. Parts of
associated data whose total length overflows are refused. -/
theorem chacha20_poly1305_sealer (runs : RunsCipher) (checks : poly_simd.PolyChecks) (key : Std.Array U8 32#usize)
    (nonce : aead.Nonce) (aad : Slice (Slice U8)) (pieces : List (Slice U8)) :
    aead.Key.new ChaCha key ⦃ k => aead.Sealer.new ChaCha k nonce aad ⦃ started =>
      if Usize.max < (joined aad).length then started = .Err .WrongLength
      else ∃ s, started = .Ok s ∧
        ChaChaSeals (spec.bvs key.val) (spec.bvs nonce.val) (spec.bvs (joined aad)) s [] [] pieces ⦄ ⦄ :=
  chacha20_poly1305_sealer_of_runs streamRuns ⟨polyRuns, checks⟩ runs key nonce aad pieces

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

/-- What `seal` runs without SSE4.1, for associated data in any number of parts. -/
theorem seals_aad_separate (h : RunsCipher) (checks : poly_simd.PolyChecks) (len : Nat) (hs : SealsSeparately len)
    (aad : Slice (Slice U8)) : SealsAad aad len :=
  seals_aad_of_runs streamRuns ⟨polyRuns, checks⟩ h (seals_separate h len hs) aad

/-- `open`, as `seals_aad_separate`. -/
theorem opens_aad_separate (h : RunsCipher) (checks : poly_simd.PolyChecks) (len : Nat) (hs : OpensSeparately len)
    (aad : Slice (Slice U8)) : OpensAad aad len :=
  opens_aad_of_runs streamRuns ⟨polyRuns, checks⟩ h hs.1 (opens_separate h len hs) aad

namespace witness

private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice
private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private abbrev nonce : aead.Nonce := Array.repeat 12#usize 0#u8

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

private abbrev parts : Slice (Slice U8) := (Array.repeat 2#usize empty).to_slice

theorem sealAadSeparate (h : RunsCipher) (hi : ∃ o, low.x86_64.cpu.HaveIfmaForVgPoly1305.check = ok o)
    (h4 : low.x86_64.cpu.HaveSse41.check = ok none)
    (hc : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok none) :
    hypotheses_of% seals_aad_separate := by
  obtain ⟨_, n, hs, _⟩ := sealSeparate h h4 hc
  exact ⟨h, ⟨hi, h.2.2.1⟩, n, hs, parts, trivial⟩

theorem openAadSeparate (h : RunsCipher) (hi : ∃ o, low.x86_64.cpu.HaveIfmaForVgPoly1305.check = ok o) (hh : Held)
    (h4 : low.x86_64.cpu.HaveSse41.check = ok none)
    (hc : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = ok none) :
    hypotheses_of% opens_aad_separate := by
  obtain ⟨_, n, hs, _⟩ := openSeparate h hh h4 hc
  exact ⟨h, ⟨hi, h.2.2.1⟩, n, hs, parts, trivial⟩

theorem chachaCipher (h : RunsCipher) : hypotheses_of% chacha20_apply_keystream :=
  ⟨h, ⟨Array.repeat 32#usize 0#u8⟩, Array.repeat 12#usize 0#u8, 0#u32, empty, trivial⟩

theorem polyUnbounded (hi : ∃ o, low.x86_64.cpu.HaveIfmaForVgPoly1305.check = ok o)
    (ha : ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o) :
    hypotheses_of% poly_simd.Unbounded.mac_spec :=
  ⟨⟨hi, ha⟩, Array.repeat 32#usize 0#u8, [bytes 1#usize, bytes 1152#usize], trivial⟩

theorem chachaSealer (h : RunsCipher)
    (hi : ∃ o, low.x86_64.cpu.HaveIfmaForVgPoly1305.check = ok o) :
    hypotheses_of% chacha20_poly1305_sealer :=
  ⟨h, ⟨hi, h.2.2.1⟩, Array.repeat 32#usize 0#u8, nonce, (Array.repeat 2#usize (bytes 13#usize)).to_slice,
    [bytes 1#usize, bytes 1152#usize], trivial⟩

end witness

end rind.x86_64
