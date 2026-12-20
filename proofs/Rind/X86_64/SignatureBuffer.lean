module
public import Rind.X86_64.Funs
-- mcu: public import Rind.X86_64.RsaDer
@[expose] public section
open Aeneas Aeneas.Std Result
-- mcu: open rind.x86_64.rsa

/-!
# The signature modules' `Buffer::write`, modelled by hand

`Buffer::write` takes a closure that returns a borrow of its argument, which
Aeneas cannot translate, so this file models it for the ECDSA and RSA models.
`admin/prove` fails unless this quote is still that Rust, so a change to it is
a change to this model:

```rust
impl<const N: usize> Buffer<N> {
    fn new() -> Self {
        Self {
            bytes: [0; N],
            len: 0,
        }
    }

    /// Copies an encoding whose maximum length the caller bounded by N.
    pub(super) fn from_slice(bytes: &[u8]) -> Self {
        let mut buffer = Self::new();
        buffer.bytes[..bytes.len()].copy_from_slice(bytes);
        buffer.len = bytes.len();
        buffer
    }

    /// Runs `write`, which writes to the start of its argument and returns
    /// the written span.
    pub(super) fn write(
        write: impl FnOnce(&mut [u8]) -> Result<&[u8], Error>,
    ) -> Result<Self, Error> {
        let mut buffer = Self::new();
        buffer.len = write(&mut buffer.bytes)?.len();
        Ok(buffer)
    }

    /// Runs `encode` as [`Self::write`] does, for an encoder `N` is sized
    /// for.
    ///
    /// Every `N` holds the encoding of the largest key a loader accepts, so
    /// an encoder that runs out of room is a bug in rind, not bad input.
    pub(super) fn encode(encode: impl FnOnce(&mut [u8]) -> Result<&[u8], Error>) -> Self {
        Self::write(encode).expect("sized for the largest key")
    }
}

```

`write` is a Lean function that returns its result and its argument's final
bytes, as the translation returns those of a function taking `&mut [u8]`.
`Buffer::new` is translated, and `RsaOaepLoad` models `encode` by
checking that `write` succeeds. `?` is a `match`, since the error it
passes on is already an `Error`.
-/

namespace rind.x86_64

/-- `Buffer::write`, with `write` a Lean function. -/
def high.signature.Buffer.write (N : Std.Usize)
    (write : Slice Std.U8 → Result (core.result.Result (Slice Std.U8) error.Error × Slice Std.U8)) :
    Result (core.result.Result (high.signature.Buffer N) error.Error) := do
  let buffer ← high.signature.Buffer.new N
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut buffer.bytes)
  let r ← write s
  match r.1 with
  | .Ok span => ok (.Ok { bytes := to_slice_mut_back r.2, len := span.len })
  | .Err e => ok (.Err e)

/-- `Buffer`'s `AsRef<[u8]>` returns the first `len` bytes. -/
@[step]
theorem buffer_as_ref_spec {M : Usize} (w : high.signature.Buffer M) (h : w.len.val ≤ M.val) :
    high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref w ⦃ s =>
      s.val = w.bytes.val.take w.len.val ⦄ := by
  unfold high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref
  step*
  simp [s_post, List.slice, Array.val_to_slice]

-- mcu: /-- The eager MCU encoder always fits the public-key buffer. -/
-- mcu: theorem pkcs1_der_encodes (h : Runs) {key : high.rsa.VerifyingKey} {N E : Nat}
-- mcu:     (hk : KeyLoaded key N E) (he : E < 2 ^ 33) :
-- mcu:     high.signature.Buffer.write 1088#usize (high.rsa.VerifyingKey.to_pkcs1_der key) ⦃ r =>
-- mcu:       ∃ b, r = .Ok b ⦄ := by
-- mcu:   unfold high.signature.Buffer.write high.signature.Buffer.new
-- mcu:   simp only [lift, bind_ok, Array.to_slice_mut]
-- mcu:   have hz : (Array.repeat 1088#usize 0#u8).to_slice.length = 1088 := by
-- mcu:     simp only [Slice.length, Array.val_to_slice]
-- mcu:     exact (Array.repeat 1088#usize 0#u8).property
-- mcu:   apply WP.spec_bind (rsaDer.to_pkcs1_der_spec h key hk he _ hz)
-- mcu:   rintro ⟨r, out⟩ ⟨s, rfl, -, -, -⟩
-- mcu:   simp only [WP.spec_ok]
-- mcu:   exact ⟨_, rfl⟩

end rind.x86_64
