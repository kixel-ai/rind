module
public import Rind.Aarch64.VgStreamAudit
public import Rind.Aarch64.ChaChaSealerApi
public import Rind.Aarch64.ChaChaApiWitnesses
public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.aarch64
open rind.aarch64.chacha20 rind.aarch64.symmetric

/-! VgStreamAudit supplies the executions of VG's ChaCha20 routines that the
ordinary proofs take as `StreamRuns`. -/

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
theorem chacha20_poly1305_sealer (runs : RunsCipher) (key : Std.Array U8 32#usize)
    (nonce : aead.Nonce) (aad : Slice (Slice U8)) (pieces : List (Slice U8)) :
    aead.Key.new ChaCha key ⦃ k => aead.Sealer.new ChaCha k nonce aad ⦃ started =>
      if Usize.max < (joined aad).length then started = .Err .WrongLength
      else ∃ s, started = .Ok s ∧
        ChaChaSeals (spec.bvs key.val) (spec.bvs nonce.val) (spec.bvs (joined aad)) s [] [] pieces ⦄ ⦄ :=
  chacha20_poly1305_sealer_of_runs streamRuns runs key nonce aad pieces

namespace witness

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private abbrev nonce : aead.Nonce := Array.repeat 12#usize 0#u8

theorem chachaCipher (h : RunsCipher) : hypotheses_of% chacha20_apply_keystream :=
  ⟨h, ⟨Array.repeat 32#usize 0#u8⟩, Array.repeat 12#usize 0#u8, 0#u32, bytes 0#usize, trivial⟩

theorem chachaSealer (h : RunsCipher) : hypotheses_of% chacha20_poly1305_sealer :=
  ⟨h, Array.repeat 32#usize 0#u8, nonce, (Array.repeat 2#usize (bytes 13#usize)).to_slice, [bytes 1#usize, bytes 1152#usize], trivial⟩

end witness

end rind.aarch64
