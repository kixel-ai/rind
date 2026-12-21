module
public import Rind.X86_64.VgStreamAudit
public import Rind.X86_64.VgPoly1305Audit
public import Rind.X86_64.ChaChaSealer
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

open rind.chacha_sealer in
/-- The public API, from key expansion through any partition and consuming
finish, computes RFC 8439's ciphertext and tag on the accepted pieces. -/
theorem chacha20_poly1305_sealer (runs : RunsCipher) (checks : poly_simd.PolyChecks) (key : Slice U8)
    (nonce : aead.Nonce) (aad : Slice U8) (pieces : List (Slice U8)) :
    aead.Key.new aead.CHACHA20_POLY1305 key ⦃ r =>
      if key.length = 32 then ∃ k, r = .Ok k ∧ aead.Sealer.new k nonce (aead.one aad) ⦃ started =>
        ∃ s, started = .Ok s ∧ ChaChaSeals (spec.bvs key.val) (spec.bvs nonce.bytes.val)
          (spec.bvs aad.val) s [] [] pieces ⦄
      else r = .Err .WrongLength ⦄ :=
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

theorem seals_separate (len : Nat) (h : RunsSeparateSeal len) : ∀ aad, Seals aad len :=
  seals_separate_of_runs streamRuns len h

theorem opens_separate (len : Nat) (h : RunsSeparateOpen len) : ∀ aad, Opens aad len :=
  opens_separate_of_runs streamRuns len h

namespace witness

private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice
private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private abbrev nonce : aead.Nonce := ⟨Array.repeat 12#usize 0#u8⟩

theorem sealSeparate (he : Entry) (hs : SeparateChecks)
    (hc : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok none) :
    hypotheses_of% seals_separate := by
  obtain ⟨hu, ⟨a, ha⟩, ⟨b, hb⟩, h3, h4⟩ := hs
  refine ⟨0, ⟨he, hu, a, b, none, ha, hb, h3, by simp, h4, ?_⟩, empty, trivial⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using hc

theorem openSeparate (he : Entry) (hh : Held) (hs : SeparateChecks)
    (hc : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open 0#usize = ok none) :
    hypotheses_of% opens_separate := by
  obtain ⟨hu, ⟨a, ha⟩, ⟨b, hb⟩, h3, h4⟩ := hs
  refine ⟨0, ⟨he, hh, hu, a, b, none, ha, hb, h3, by simp, h4, ?_⟩, empty, trivial⟩
  intro l hl
  simpa [UScalar.val_eq_imp l 0#usize hl] using hc

theorem chachaCipher (he : Entry) (hu : ∃ s, low.x86_64.chacha20.VgState.uninit = ok s)
    (hv : ∃ a, low.x86_64.cpu.HaveAvx512Vl.check = ok a)
    (ha : ∃ b, low.x86_64.cpu.HaveAvx2.check = ok b)
    (hs : low.x86_64.cpu.HaveSsse3.check = ok none) : hypotheses_of% chacha20_apply_keystream := by
  obtain ⟨a, hav⟩ := hv
  obtain ⟨b, hb⟩ := ha
  have h : RunsCipher := ⟨he, hu, a, b, none, hav, hb, hs, by simp⟩
  exact ⟨h, ⟨Array.repeat 32#usize 0#u8⟩, Array.repeat 12#usize 0#u8, 0#u32, empty, trivial⟩

theorem polyUnbounded (hi : ∃ o, low.x86_64.cpu.HaveIfmaForVgPoly1305.check = ok o)
    (ha : ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o) :
    hypotheses_of% poly_simd.Unbounded.mac_spec :=
  ⟨⟨hi, ha⟩, Array.repeat 32#usize 0#u8, [bytes 1#usize, bytes 1152#usize], trivial⟩

theorem chachaSealer (he : Entry) (hu : ∃ s, low.x86_64.chacha20.VgState.uninit = ok s)
    (hv : ∃ a, low.x86_64.cpu.HaveAvx512Vl.check = ok a)
    (ha : ∃ b, low.x86_64.cpu.HaveAvx2.check = ok (some b))
    (hs : ∃ s, low.x86_64.cpu.HaveSsse3.check = ok s)
    (hi : ∃ o, low.x86_64.cpu.HaveIfmaForVgPoly1305.check = ok o) :
    hypotheses_of% chacha20_poly1305_sealer := by
  obtain ⟨a,hv⟩ := hv
  obtain ⟨b,ha⟩ := ha
  obtain ⟨s,hs⟩ := hs
  have h : RunsCipher := ⟨he,hu,a,some b,s,hv,ha,hs,by simp⟩
  exact ⟨h,⟨hi,_,ha⟩,bytes 32#usize,nonce,bytes 13#usize,[bytes 1#usize,bytes 1152#usize],trivial⟩

end witness

end rind.x86_64
