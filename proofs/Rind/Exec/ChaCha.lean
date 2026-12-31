module
public import Rind.Exec.Rfc8439
@[expose] public section

/-! QUIC header protection and XChaCha extend RFC 8439. Keep these
specifications separate from the RFC operations grounded in HACL*. -/
namespace rind.spec

namespace chacha20

/-- RFC 9001 section 5.4.4's header-protection mask: ChaCha20 of five zero bytes
under the header-protection key, with the 16-byte sample's first four bytes as
the little-endian block counter and the rest as the nonce. -/
def headerProtectionMask (key sample : List (BitVec 8)) : List (BitVec 8) :=
  encrypt key (le32 sample[0]! sample[1]! sample[2]! sample[3]!) (sample.drop 4) [0, 0, 0, 0, 0]

/-- draft-irtf-cfrg-xchacha-03 section 2.2's HChaCha20: ChaCha20's initial state,
with the 16-byte nonce's first four bytes as the block counter, after its
rounds, keeping the first four words and the last four. -/
def hchacha20 (key nonce : List (BitVec 8)) : List (BitVec 8) :=
  let s := rounds (init key (le32 nonce[0]! nonce[1]! nonce[2]! nonce[3]!) (nonce.drop 4))
  (s.take 4 ++ s.drop 12).flatMap BitVec.bytesLE

end chacha20

namespace chacha20poly1305

/-- draft-irtf-cfrg-xchacha-03 section 2.3's AEAD_XCHACHA20_POLY1305, where
`aead` is ChaCha20-Poly1305's `seal` or `open`: `aead` under the subkey HChaCha20
derives from the key and the 24-byte nonce's first 16 bytes, with four zero bytes
and the nonce's last 8 as its nonce. -/
def xchacha {α : Type} (aead : List (BitVec 8) → List (BitVec 8) → α) (key nonce : List (BitVec 8)) : α :=
  aead (chacha20.hchacha20 key (nonce.take 16)) ([0, 0, 0, 0] ++ nonce.drop 16)

end chacha20poly1305

end rind.spec
