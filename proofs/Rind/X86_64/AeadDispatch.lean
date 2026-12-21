module
public import Rind.X86_64.Symmetric.Funs
public import Rind.ChaChaSealerModel
public import Rind.X86_64.Poly1305Unbounded
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# The AEAD API's dispatch, modelled by hand

`Key` reaches each cipher's `Cipher` impl through function pointers, which
Aeneas cannot translate: `Algorithm`'s `expand`, and `Expanded`'s `Ops`. The
translation starts below them, at the `Cipher` impls, and this file models
the Rust above them. `admin/prove` fails unless these quotes are still that
Rust, so a change to it is a change to this model:

```rust
pub struct Algorithm {
    id: AlgorithmId,
    // The only path to the cipher's code, so a binary links only the ciphers
    // whose algorithms it names.
    expand: fn(&[u8]) -> Inner,
}

impl Algorithm {
    /// The length of a key, in bytes.
    pub fn key_len(&self) -> usize {
        match self.id {
            AlgorithmId::Aes128Gcm => 16,
            AlgorithmId::Aes192Gcm => 24,
            AlgorithmId::Aes256Gcm | AlgorithmId::ChaCha20Poly1305 => 32,
        }
    }

    /// The length of a tag, in bytes.
    pub fn tag_len(&self) -> usize {
        TAG_LEN
    }

    /// The length of a nonce, in bytes.
    pub fn nonce_len(&self) -> usize {
        NONCE_LEN
    }
}

pub static AES_128_GCM: Algorithm = Algorithm {
    id: AlgorithmId::Aes128Gcm,
    expand: Expanded::<AesGcm>::expand,
};

pub static AES_192_GCM: Algorithm = Algorithm {
    id: AlgorithmId::Aes192Gcm,
    expand: Expanded::<AesGcm>::expand,
};

pub static AES_256_GCM: Algorithm = Algorithm {
    id: AlgorithmId::Aes256Gcm,
    expand: Expanded::<AesGcm>::expand,
};

pub static CHACHA20_POLY1305: Algorithm = Algorithm {
    id: AlgorithmId::ChaCha20Poly1305,
    expand: Expanded::<ChaCha20Poly1305>::expand,
};

impl Key {
    /// Expands `key` for `algorithm`, failing with [`Error::WrongLength`] if
    /// it is not [`Algorithm::key_len`] bytes.
    pub fn new(algorithm: &'static Algorithm, key: &[u8]) -> Result<Self, Error> {
        if key.len() != algorithm.key_len() {
            return Err(Error::WrongLength);
        }

        Ok(Self((algorithm.expand)(key)))
    }

    /// Encrypts `in_out` in place and returns the tag.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged, if
    /// `in_out` or `aad`'s pieces together are past the algorithm's limit:
    /// 2^36 - 32 and 2^61 - 1 bytes for AES-GCM, and 2^38 - 64 and 2^64 - 1
    /// bytes for ChaCha20-Poly1305.
    pub fn seal_in_place_separate_tag(
        &self,
        nonce: Nonce,
        aad: &[&[u8]],
        in_out: &mut [u8],
    ) -> Result<Tag, Error> {
        let mut tag = [0u8; TAG_LEN];
        match &self.0 {
            Inner::AesGcm(key) => key.seal(&nonce.0, aad, in_out, &mut tag),
            Inner::ChaCha20Poly1305(key) => key.seal(&nonce.0, aad, in_out, &mut tag),
        }?;
        Ok(Tag(tag))
    }

    /// Encrypts `in_out` in place and appends the tag to it.
    ///
    /// Fails as [`Self::seal_in_place_separate_tag`] does.
    pub fn seal_in_place_append_tag<InOut>(
        &self,
        nonce: Nonce,
        aad: &[&[u8]],
        in_out: &mut InOut,
    ) -> Result<(), Error>
    where
        InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
    {
        let tag = self.seal_in_place_separate_tag(nonce, aad, in_out.as_mut())?;
        in_out.extend(tag.as_ref());
        Ok(())
    }

    /// Decrypts and verifies `in_out`, the ciphertext followed by its tag, and
    /// returns the plaintext at its front.
    ///
    /// Fails with [`Error::DecryptFailed`] if `in_out` is shorter than a tag or
    /// does not verify, clearing the ciphertext in the latter case, and with
    /// [`Error::WrongLength`] past the sealing limits.
    pub fn open_in_place<'a>(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[&[u8]],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        let (in_out, tag) = in_out.split_last_chunk_mut().ok_or(Error::DecryptFailed)?;
        self.open_in_place_separate_tag(nonce, aad, Tag(*tag), in_out)
    }

    /// Decrypts and verifies `in_out` against the separate `tag`, and returns
    /// the plaintext.
    ///
    /// Fails with [`Error::DecryptFailed`], clearing `in_out`, if it does not
    /// verify, and with [`Error::WrongLength`] past the sealing limits.
    pub fn open_in_place_separate_tag<'a>(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[&[u8]],
        tag: Tag,
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        match &self.0 {
            Inner::AesGcm(key) => key.open(nonce, aad, in_out, &tag.0),
            Inner::ChaCha20Poly1305(key) => key.open(nonce, aad, in_out, &tag.0),
        }?;
        Ok(in_out)
    }
}

struct Expanded<C: Cipher> {
    key: ManuallyDrop<C>,
    ops: ZeroableRef<Ops<C>>,
}

type Seal<C> = fn(&C, &[u8; NONCE_LEN], &[u8], &mut [u8], &mut [u8; TAG_LEN]) -> Result<(), Error>;

type Open<C> = fn(&C, &[u8; NONCE_LEN], &[u8], &mut [u8], &[u8; TAG_LEN]) -> Result<(), Error>;

type SealPieces<C> =
    fn(&C, &[u8; NONCE_LEN], &[&[u8]], &mut [u8], &mut [u8; TAG_LEN]) -> Result<(), Error>;

type OpenPieces<C> =
    fn(&C, &[u8; NONCE_LEN], &[&[u8]], &mut [u8], &[u8; TAG_LEN]) -> Result<(), Error>;

struct Ops<C> {
    seal: Seal<C>,
    open: Open<C>,
    seal_pieces: SealPieces<C>,
    open_pieces: OpenPieces<C>,
}

fn single<'a>(aad: &[&'a [u8]]) -> Option<&'a [u8]> {
    match aad {
        [] => Some(&[]),
        [aad] => Some(aad),
        _ => None,
    }
}

impl<C: Pieces> Expanded<C> {
    /// Expands `key` into an [`Inner`].
    ///
    /// Not inlined, so each function wraps a value in one layer, and LLVM
    /// builds it in the caller's slot: two layers in one function, as
    /// `Ok(Key(Inner::AesGcm(..)))`, copied the whole key twice.
    #[inline(never)]
    fn expand(key: &[u8]) -> Inner {
        C::inner(Self {
            key: ManuallyDrop::new(C::new(key)),
            ops: ZeroableRef::new(
                const {
                    &Ops {
                        seal: C::seal,
                        open: C::open,
                        seal_pieces: C::seal_pieces,
                        open_pieces: C::open_pieces,
                    }
                },
            ),
        })
    }

    fn seal(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[&[u8]],
        in_out: &mut [u8],
        tag: &mut [u8; TAG_LEN],
    ) -> Result<(), Error> {
        let ops = self.ops.get();
        match single(aad) {
            Some(aad) => (ops.seal)(&self.key, nonce, aad, in_out, tag),
            None => (ops.seal_pieces)(&self.key, nonce, aad, in_out, tag),
        }
    }

    fn open(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[&[u8]],
        in_out: &mut [u8],
        tag: &[u8; TAG_LEN],
    ) -> Result<(), Error> {
        let ops = self.ops.get();
        match single(aad) {
            Some(aad) => (ops.open)(&self.key, nonce, aad, in_out, tag),
            None => (ops.open_pieces)(&self.key, nonce, aad, in_out, tag),
        }
    }
}

pub struct Nonce([u8; NONCE_LEN]);

impl Nonce {
    /// Wraps `nonce`, which the caller promises is never reused with the same key.
    pub fn assume_unique_for_key(nonce: [u8; NONCE_LEN]) -> Self {
        Self(nonce)
    }

    /// The nonce for sequence number `seq`: `iv` with `seq`, big-endian,
    /// XORed into its last eight bytes, as TLS 1.3 (RFC 8446 section 5.3),
    /// QUIC (RFC 9001 section 5.3), and HPKE (RFC 9180 section 5.2) build it.
    ///
    /// The caller promises that `seq` is used once under `iv` and the key:
    /// the counter never repeats, wraps, or starts over while the key lives.
    pub fn from_sequence(iv: &[u8; NONCE_LEN], seq: u64) -> Self {
        let mut nonce = *iv;
        for (n, s) in nonce[NONCE_LEN - 8..].iter_mut().zip(seq.to_be_bytes()) {
            *n ^= s;
        }
        Self(nonce)
    }

    /// The nonce's bytes, which opening takes: those of
    /// [`Self::from_sequence`], where the opener counts messages too.
    pub fn as_bytes(&self) -> &[u8; NONCE_LEN] {
        &self.0
    }
}

pub struct Tag([u8; TAG_LEN]);

impl AsRef<[u8]> for Tag {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

pub struct RandomizedNonceKey(XChaCha20Poly1305);

impl RandomizedNonceKey {
    /// Makes a key from 32 bytes of key material.
    pub fn new(key: &[u8; 32]) -> Self {
        Self(XChaCha20Poly1305::new(*key))
    }

    /// Encrypts `in_out` in place under a fresh random nonce, and returns the
    /// nonce, which the opener needs, and the tag.
    ///
    /// Fails with [`Error::RngFailed`] if the system random source does, or
    /// with [`Error::WrongLength`], leaving `in_out` unchanged, if it is longer
    /// than 2^38 - 64 bytes or `aad`'s pieces together than 2^64 - 1.
    pub fn seal_in_place_separate_tag(
        &self,
        aad: &[&[u8]],
        in_out: &mut [u8],
    ) -> Result<(RandomNonce, Tag), Error> {
        let nonce = Self::random_nonce()?;
        let tag = self.seal_under(&nonce, aad, in_out)?;
        Ok((nonce, tag))
    }

    /// Encrypts `in_out` in place under a fresh random nonce, appends the tag,
    /// and returns the nonce, which the opener needs.
    ///
    /// Fails as [`Self::seal_in_place_separate_tag`] does.
    pub fn seal_in_place_append_tag<InOut>(
        &self,
        aad: &[&[u8]],
        in_out: &mut InOut,
    ) -> Result<RandomNonce, Error>
    where
        InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
    {
        // Draw the nonce before taking the mutable view, so a failed draw
        // leaves the caller's buffer untouched.
        let nonce = Self::random_nonce()?;
        let tag = self.seal_under(&nonce, aad, in_out.as_mut())?;
        in_out.extend(tag.as_ref());
        Ok(nonce)
    }

    fn random_nonce() -> Result<RandomNonce, Error> {
        let mut nonce = [0u8; 24];
        SystemRandom.fill(&mut nonce)?;
        Ok(RandomNonce(nonce))
    }

    fn seal_under(
        &self,
        nonce: &RandomNonce,
        aad: &[&[u8]],
        in_out: &mut [u8],
    ) -> Result<Tag, Error> {
        let mut tag = [0u8; TAG_LEN];
        match single(aad) {
            Some(aad) => self.0.encrypt(&nonce.0, aad, in_out, &mut tag),
            None => self.0.encrypt_pieces(&nonce.0, aad, in_out, &mut tag),
        }?;
        Ok(Tag(tag))
    }

    /// Decrypts and verifies `in_out`, the ciphertext followed by its tag,
    /// sealed under `nonce`, and returns the plaintext at its front.
    ///
    /// Fails as [`Key::open_in_place`] does.
    pub fn open_in_place<'a>(
        &self,
        nonce: &[u8; 24],
        aad: &[&[u8]],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        let (in_out, tag) = in_out.split_last_chunk_mut().ok_or(Error::DecryptFailed)?;
        self.open_in_place_separate_tag(nonce, aad, Tag(*tag), in_out)
    }

    /// Decrypts and verifies `in_out`, sealed under `nonce`, against the
    /// separate `tag`, and returns the plaintext.
    ///
    /// Fails as [`Key::open_in_place_separate_tag`] does.
    pub fn open_in_place_separate_tag<'a>(
        &self,
        nonce: &[u8; 24],
        aad: &[&[u8]],
        tag: Tag,
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        match single(aad) {
            Some(aad) => self.0.decrypt(nonce, aad, in_out, &tag.0),
            None => self.0.decrypt_pieces(nonce, aad, in_out, &tag.0),
        }?;
        Ok(in_out)
    }
}

pub struct RandomNonce([u8; 24]);

impl RandomNonce {
    /// The nonce's bytes, which opening takes.
    pub fn as_bytes(&self) -> &[u8; 24] {
        &self.0
    }
}

impl AsRef<[u8]> for RandomNonce {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl From<[u8; 24]> for RandomNonce {
    fn from(nonce: [u8; 24]) -> Self {
        Self(nonce)
    }
}

impl TryFrom<&[u8]> for RandomNonce {
    type Error = Error;

    fn try_from(nonce: &[u8]) -> Result<Self, Error> {
        nonce.try_into().map(Self).map_err(|_| Error::WrongLength)
    }
}

pub struct Sealer<'a>(SealerState<'a>);

enum SealerState<'a> {
    AesGcm(GcmSealer<'a>),
    ChaCha20Poly1305(ChaCha20Poly1305Sealer<'a>),
}

impl<'a> Sealer<'a> {
    /// Starts sealing a message under `key` and `nonce`, authenticating
    /// `aad`'s pieces joined.
    ///
    /// Fails with [`Error::WrongLength`] if they are past the algorithm's
    /// limit: 2^61 - 1 bytes for AES-GCM, and 2^64 - 1 for ChaCha20-Poly1305.
    pub fn new(key: &'a Key, nonce: Nonce, aad: &[&[u8]]) -> Result<Self, Error> {
        Ok(Self(match &key.0 {
            Inner::AesGcm(expanded) => {
                SealerState::AesGcm(GcmSealer::new(&expanded.key, &nonce.0, aad)?)
            }
            Inner::ChaCha20Poly1305(expanded) => SealerState::ChaCha20Poly1305(
                ChaCha20Poly1305Sealer::new(&expanded.key, &nonce.0, aad)?,
            ),
        }))
    }

    /// Encrypts the message's next piece in place, of any length.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged, if the
    /// message would pass the algorithm's limit: 2^36 - 32 bytes for AES-GCM,
    /// and 2^38 - 64 bytes for ChaCha20-Poly1305.
    pub fn update(&mut self, in_out: &mut [u8]) -> Result<(), Error> {
        match &mut self.0 {
            SealerState::AesGcm(sealer) => sealer.update(in_out),
            SealerState::ChaCha20Poly1305(sealer) => sealer.update(in_out),
        }
    }

    /// Returns the message's tag.
    pub fn finish(mut self) -> Tag {
        Tag(match &mut self.0 {
            SealerState::AesGcm(sealer) => sealer.finish(),
            SealerState::ChaCha20Poly1305(sealer) => sealer.finish(),
        })
    }
}

pub(crate) struct GcmSealer<'a> {
    key: ZeroableBorrow<'a, AesGcm>,
    state: State,
}

impl<'a> GcmSealer<'a> {
    /// Starts sealing a message after hashing the joined AAD pieces.
    ///
    /// Fails with [`Error::WrongLength`] if the AAD is 2^61 bytes or longer.
    pub(crate) fn new(key: &'a AesGcm, nonce: &[u8; 12], aad: &[&[u8]]) -> Result<Self, Error> {
        let state = match aad {
            [] => State::new(key, nonce, &[])?,
            [piece] => State::new(key, nonce, piece)?,
            _ => {
                let (xi, aad_len) = hash_aad(key, aad)?;
                State {
                    nonce: *nonce,
                    counter: 2,
                    xi,
                    block: [0; 16],
                    aad_len,
                    len: 0,
                }
            }
        };
        Ok(Self {
            key: ZeroableBorrow::new(key),
            state,
        })
    }

    /// Encrypts the next piece of the message in place.
    ///
    /// Fails with [`Error::WrongLength`], leaving `inout` unchanged, if the
    /// message would pass 2^36 - 32 bytes.
    pub(crate) fn update(&mut self, inout: &mut [u8]) -> Result<(), Error> {
        self.state.update(self.key.get(), inout)
    }

    /// The key's length in bytes, which names its algorithm.
    pub(crate) fn key_len(&self) -> usize {
        self.key.get().key_len()
    }

    /// Hashes the last partial block, padded, and the lengths, and returns
    /// the tag.
    pub(crate) fn finish(&mut self) -> [u8; 16] {
        self.state.finish(self.key.get())
    }
}

pub(crate) struct ZeroableBorrow<'a, T>(Option<&'a T>);

impl<'a, T> ZeroableBorrow<'a, T> {
    pub(crate) fn new(value: &'a T) -> Self {
        Self(Some(value))
    }

    pub(crate) fn get(&self) -> &'a T {
        self.0.expect("wiped only on drop")
    }
}

```

The model departs from the Rust in four ways, and adds no axiom:

- `Expanded<C>` is its key, and `Expanded`'s `seal` and `open` call `C`'s
  directly: `Expanded` and `Ops` are private to `aead`, where only
  `Expanded::expand` builds one, of `C`'s own four functions. `admin/prove`
  checks that the quote holds every mention of `Ops` there, and every
  `Algorithm` it builds.
- `ManuallyDrop<C>`, `ZeroableRef<T>` and `ZeroableBorrow<'a, T>` are their
  `T`: drops are not modelled, as everywhere in the translation, and a
  `ZeroableBorrow` is `Some` until its drop.
- `?` is a `match`, since each error it passes on is already an `Error`.
- `open_in_place` returns the bytes before the tag, which it opens in place,
  and `split_last_chunk_mut` is `take` and `drop`; so does
  `RandomizedNonceKey`'s.

AAD in two or more pieces takes a separate path, which no theorem covers.
For the one-shot calls, `C::seal_pieces` and `C::open_pieces`, and
XChaCha20-Poly1305's, are opaque functions here. The `_of_single` theorems
carry a result about a one-shot call with AAD in one piece, `aead.one`, to
AAD in none.

Both 64-bit targets model incremental sealing. `GcmSealer` is its key
beside the translated `State`, whose steps take the key as an argument.
ChaChaSealerModel tracks the saved keystream and Poly1305Unbounded handles
the MAC. Drops are ignored. The armv7 and MCU copies keep the Rust quote but
omit this model.

The `Sealer` theorems also take AAD in one piece, `aead.one`. AES-GCM's start
on two or more pieces is opaque, and its start on none uses the same
empty slice as Rust. ChaCha20-Poly1305's start
is modelled for any pieces, as the Rust's loop over them, but no theorem
covers it on none or on two or more.

Each `seal_in_place_append_tag` takes `InOut`'s `AsMut<[u8]>` and `Extend<&u8>`
impls as arguments, Aeneas's structures for those traits, as the translation
passes a trait bound; `Extend` receives the shared borrow `&u8` as the `U8`
Aeneas reads it as, and the tag through the slice iterator that `&[u8]`'s
`IntoIterator` impl makes.

`RandomizedNonceKey`'s draws its nonce through `SystemRandom`'s
`RandomSource` impl, which the translation holds. Both of its seals inline
`random_nonce` and `seal_under`.
-/

namespace rind.x86_64.symmetric
open rind.x86_64.aes rind.x86_64.chacha20

/-- `Nonce`. -/
structure aead.Nonce where
  bytes : Std.Array U8 12#usize

/-- `Nonce::assume_unique_for_key`. -/
def aead.Nonce.assume_unique_for_key (nonce : Std.Array U8 12#usize) : aead.Nonce := ⟨nonce⟩

/-- `single`. -/
def aead.single (aad : Slice (Slice U8)) : Option (Slice U8) :=
  match aad.val with
  | [] => some (Slice.from [] (Nat.zero_le _))
  | [aad] => some aad
  | _ => none

/-- `&[aad]`, AAD in one piece. -/
abbrev aead.one (aad : Slice U8) : Slice (Slice U8) := (Std.Array.make 1#usize [aad]).to_slice

theorem aead.single_one (aad : Slice U8) : aead.single (aead.one aad) = some aad := by
  simp [aead.single, aead.one, Std.Array.to_slice, Std.Array.make]

/-- `Tag`. -/
structure aead.Tag where
  bytes : Std.Array U8 16#usize

/-- `Algorithm`. -/
structure aead.Algorithm where
  id : aead.AlgorithmId
  expand : Slice U8 → Result aead.Inner

/-- `Algorithm::key_len`. -/
def aead.Algorithm.key_len (self : aead.Algorithm) : Usize :=
  match self.id with
  | .Aes128Gcm => 16#usize
  | .Aes192Gcm => 24#usize
  | .Aes256Gcm | .ChaCha20Poly1305 => 32#usize

/-- `Expanded::<C>::expand`, whose `ops` are `C`'s `seal`, `open`, `seal_pieces` and `open_pieces`. -/
def aead.Expanded.expand {C : Type} (CipherInst : aead.Cipher C) (key : Slice U8) : Result aead.Inner := do
  let k ← CipherInst.new key
  CipherInst.inner k

/-- `C::seal_pieces`, of AAD in two or more pieces: unproven. -/
opaque aead.Expanded.seal_pieces {C : Type} : aead.Expanded C → Std.Array U8 12#usize → Slice (Slice U8) →
  Slice U8 → Std.Array U8 16#usize →
  Result ((core.result.Result Unit error.Error) × Slice U8 × Std.Array U8 16#usize)

/-- `C::open_pieces`, of AAD in two or more pieces: unproven. -/
opaque aead.Expanded.open_pieces {C : Type} : aead.Expanded C → Std.Array U8 12#usize → Slice (Slice U8) →
  Slice U8 → Std.Array U8 16#usize → Result ((core.result.Result Unit error.Error) × Slice U8)

/-- `Expanded::<C>::seal`, whose `ops.seal` is `C::seal`. -/
def aead.Expanded.seal {C : Type} (CipherInst : aead.Cipher C) (self : aead.Expanded C)
    (nonce : Std.Array U8 12#usize) (aad : Slice (Slice U8)) (in_out : Slice U8) (tag : Std.Array U8 16#usize) :
    Result ((core.result.Result Unit error.Error) × Slice U8 × Std.Array U8 16#usize) :=
  match aead.single aad with
  | some aad => CipherInst.seal self nonce aad in_out tag
  | none => aead.Expanded.seal_pieces self nonce aad in_out tag

/-- `Expanded::<C>::open`, whose `ops.open` is `C::open`. -/
def aead.Expanded.open {C : Type} (CipherInst : aead.Cipher C) (self : aead.Expanded C)
    (nonce : Std.Array U8 12#usize) (aad : Slice (Slice U8)) (in_out : Slice U8) (tag : Std.Array U8 16#usize) :
    Result ((core.result.Result Unit error.Error) × Slice U8) :=
  match aead.single aad with
  | some aad => CipherInst.open self nonce aad in_out tag
  | none => aead.Expanded.open_pieces self nonce aad in_out tag

/-- The `AES_128_GCM` static. -/
def aead.AES_128_GCM : aead.Algorithm where
  id := .Aes128Gcm
  expand := aead.Expanded.expand mid.aes_gcm.AesGcm.Insts.RindAeadCipher

/-- The `AES_192_GCM` static. -/
def aead.AES_192_GCM : aead.Algorithm where
  id := .Aes192Gcm
  expand := aead.Expanded.expand mid.aes_gcm.AesGcm.Insts.RindAeadCipher

/-- The `AES_256_GCM` static. -/
def aead.AES_256_GCM : aead.Algorithm where
  id := .Aes256Gcm
  expand := aead.Expanded.expand mid.aes_gcm.AesGcm.Insts.RindAeadCipher

/-- The `CHACHA20_POLY1305` static. -/
def aead.CHACHA20_POLY1305 : aead.Algorithm where
  id := .ChaCha20Poly1305
  expand := aead.Expanded.expand mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher
/-- `Key::new`. -/
def aead.Key.new (algorithm : aead.Algorithm) (key : Slice U8) :
    Result (core.result.Result aead.Key error.Error) :=
  if key.len ≠ algorithm.key_len then ok (.Err .WrongLength)
  else do
    let inner ← algorithm.expand key
    ok (.Ok inner)

/-- `Key::seal_in_place_separate_tag`. -/
def aead.Key.seal_in_place_separate_tag (self : aead.Key) (nonce : aead.Nonce) (aad : Slice (Slice U8))
    (in_out : Slice U8) : Result ((core.result.Result aead.Tag error.Error) × Slice U8) := do
  let tag := Std.Array.repeat 16#usize 0#u8
  let (r, in_out, tag) ← match self with
    | .AesGcm key => aead.Expanded.seal mid.aes_gcm.AesGcm.Insts.RindAeadCipher key nonce.bytes aad in_out tag
    | .ChaCha20Poly1305 key =>
      aead.Expanded.seal mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher key nonce.bytes aad in_out tag
  match r with
  | .Ok () => ok (.Ok ⟨tag⟩, in_out)
  | .Err e => ok (.Err e, in_out)

/-- `Key::seal_in_place_append_tag`: seals the buffer's `as_mut` view, then
hands the tag to its `extend`. -/
def aead.Key.seal_in_place_append_tag {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (self : aead.Key) (nonce : aead.Nonce)
    (aad : Slice (Slice U8)) (in_out : InOut) : Result ((core.result.Result Unit error.Error) × InOut) := do
  let (view, back) ← AsMutInst.as_mut in_out
  let (r, view) ← aead.Key.seal_in_place_separate_tag self nonce aad view
  let in_out := back view
  match r with
  | .Ok tag =>
    let in_out ← ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) in_out
      tag.bytes.to_slice
    ok (.Ok (), in_out)
  | .Err e => ok (.Err e, in_out)

/-- `Key::open_in_place_separate_tag`. -/
def aead.Key.open_in_place_separate_tag (self : aead.Key) (nonce : Std.Array U8 12#usize)
    (aad : Slice (Slice U8)) (tag : aead.Tag) (in_out : Slice U8) :
    Result ((core.result.Result (Slice U8) error.Error) × Slice U8) := do
  let (r, in_out) ← match self with
    | .AesGcm key => aead.Expanded.open mid.aes_gcm.AesGcm.Insts.RindAeadCipher key nonce aad in_out tag.bytes
    | .ChaCha20Poly1305 key =>
      aead.Expanded.open mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher key nonce aad in_out tag.bytes
  match r with
  | .Ok () => ok (.Ok in_out, in_out)
  | .Err e => ok (.Err e, in_out)

/-- `Key::open_in_place`: the tag is the last 16 bytes of `in_out`, which is
refused if shorter. Returns the result and the bytes before the tag, which
the call decrypts in place. -/
def aead.Key.open_in_place (self : aead.Key) (nonce : Std.Array U8 12#usize) (aad : Slice (Slice U8))
    (in_out : Slice U8) : Result ((core.result.Result (Slice U8) error.Error) × Slice U8) :=
  if in_out.length < 16 then ok (.Err .DecryptFailed, in_out)
  else
    let body := Slice.from (in_out.val.take (in_out.length - 16)) (by
      have := in_out.property; simp only [List.length_take]; omega)
    if h : (in_out.val.drop (in_out.length - 16)).length = 16 then
      aead.Key.open_in_place_separate_tag self nonce aad
        ⟨Std.Array.from (in_out.val.drop (in_out.length - 16)) h⟩ body
    else fail .panic

/-- AAD in no piece seals as one empty piece does. -/
theorem aead.Key.seal_in_place_separate_tag_of_single (self : aead.Key) (nonce : aead.Nonce)
    {pieces : Slice (Slice U8)} {aad : Slice U8} (h : aead.single pieces = some aad) (in_out : Slice U8) :
    self.seal_in_place_separate_tag nonce pieces in_out =
      self.seal_in_place_separate_tag nonce (aead.one aad) in_out := by
  unfold aead.Key.seal_in_place_separate_tag aead.Expanded.seal
  rw [h, aead.single_one]

/-- AAD in no piece opens as one empty piece does. -/
theorem aead.Key.open_in_place_separate_tag_of_single (self : aead.Key) (nonce : Std.Array U8 12#usize)
    {pieces : Slice (Slice U8)} {aad : Slice U8} (h : aead.single pieces = some aad) (tag : aead.Tag)
    (in_out : Slice U8) :
    self.open_in_place_separate_tag nonce pieces tag in_out =
      self.open_in_place_separate_tag nonce (aead.one aad) tag in_out := by
  unfold aead.Key.open_in_place_separate_tag aead.Expanded.open
  rw [h, aead.single_one]

/-- `RandomizedNonceKey`. -/
structure aead.RandomizedNonceKey where
  key : mid.xchacha20poly1305.XChaCha20Poly1305
/-- `RandomNonce`. -/
structure aead.RandomNonce where
  bytes : Std.Array U8 24#usize
/-- `RandomNonce`'s `From<[u8; 24]>`. -/
def aead.RandomNonce.from (nonce : Std.Array U8 24#usize) : aead.RandomNonce := ⟨nonce⟩
/-- `RandomizedNonceKey::new`. -/
def aead.RandomizedNonceKey.new (key : Std.Array U8 32#usize) : Result aead.RandomizedNonceKey := do
  let k ← mid.xchacha20poly1305.XChaCha20Poly1305.new key
  ok ⟨k⟩
/-- `XChaCha20Poly1305::encrypt_pieces`, of AAD in two or more pieces: unproven. -/
opaque aead.RandomizedNonceKey.encrypt_pieces : mid.xchacha20poly1305.XChaCha20Poly1305 →
  Std.Array U8 24#usize → Slice (Slice U8) → Slice U8 → Std.Array U8 16#usize →
  Result ((core.result.Result Unit error.Error) × Slice U8 × Std.Array U8 16#usize)
/-- `XChaCha20Poly1305::decrypt_pieces`, of AAD in two or more pieces: unproven. -/
opaque aead.RandomizedNonceKey.decrypt_pieces : mid.xchacha20poly1305.XChaCha20Poly1305 →
  Std.Array U8 24#usize → Slice (Slice U8) → Slice U8 → Std.Array U8 16#usize →
  Result ((core.result.Result Unit error.Error) × Slice U8)
/-- `RandomizedNonceKey::seal_in_place_separate_tag`: draws the nonce, then
seals. -/
def aead.RandomizedNonceKey.seal_in_place_separate_tag (self : aead.RandomizedNonceKey)
    (aad : Slice (Slice U8)) (in_out : Slice U8) :
    Result ((core.result.Result (aead.RandomNonce × aead.Tag) error.Error) × Slice U8) := do
  let (s, to_slice_mut_back) ← lift (Std.Array.to_slice_mut (Std.Array.repeat 24#usize 0#u8))
  let (r, _, s) ← mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill () s
  match r with
  | .Err e => ok (.Err e, in_out)
  | .Ok () =>
    let nonce := to_slice_mut_back s
    let (r, in_out, tag) ← match aead.single aad with
      | some piece =>
        mid.xchacha20poly1305.XChaCha20Poly1305.encrypt self.key nonce piece in_out (Std.Array.repeat 16#usize 0#u8)
      | none => aead.RandomizedNonceKey.encrypt_pieces self.key nonce aad in_out (Std.Array.repeat 16#usize 0#u8)
    match r with
    | .Err e => ok (.Err e, in_out)
    | .Ok () => ok (.Ok (⟨nonce⟩, ⟨tag⟩), in_out)
/-- `RandomizedNonceKey::seal_in_place_append_tag`: draws the nonce, then
seals the buffer's `as_mut` view and hands the tag to its `extend`. -/
def aead.RandomizedNonceKey.seal_in_place_append_tag {InOut : Type}
    (AsMutInst : core.convert.AsMut InOut (Slice U8)) (ExtendInst : core.iter.traits.collect.Extend InOut U8)
    (self : aead.RandomizedNonceKey) (aad : Slice (Slice U8)) (in_out : InOut) :
    Result ((core.result.Result aead.RandomNonce error.Error) × InOut) := do
  let (s, to_slice_mut_back) ← lift (Std.Array.to_slice_mut (Std.Array.repeat 24#usize 0#u8))
  let (r, _, s) ← mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill () s
  match r with
  | .Err e => ok (.Err e, in_out)
  | .Ok () =>
    let nonce := to_slice_mut_back s
    let (view, back) ← AsMutInst.as_mut in_out
    let (r, view, tag) ← match aead.single aad with
      | some piece =>
        mid.xchacha20poly1305.XChaCha20Poly1305.encrypt self.key nonce piece view (Std.Array.repeat 16#usize 0#u8)
      | none => aead.RandomizedNonceKey.encrypt_pieces self.key nonce aad view (Std.Array.repeat 16#usize 0#u8)
    let in_out := back view
    match r with
    | .Err e => ok (.Err e, in_out)
    | .Ok () =>
      let in_out ← ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) in_out
        tag.to_slice
      ok (.Ok ⟨nonce⟩, in_out)
/-- `RandomizedNonceKey::open_in_place_separate_tag`. -/
def aead.RandomizedNonceKey.open_in_place_separate_tag (self : aead.RandomizedNonceKey)
    (nonce : Std.Array U8 24#usize) (aad : Slice (Slice U8)) (tag : aead.Tag) (in_out : Slice U8) :
    Result ((core.result.Result (Slice U8) error.Error) × Slice U8) := do
  let (r, in_out) ← match aead.single aad with
    | some piece => mid.xchacha20poly1305.XChaCha20Poly1305.decrypt self.key nonce piece in_out tag.bytes
    | none => aead.RandomizedNonceKey.decrypt_pieces self.key nonce aad in_out tag.bytes
  match r with
  | .Ok () => ok (.Ok in_out, in_out)
  | .Err e => ok (.Err e, in_out)
/-- `RandomizedNonceKey::open_in_place`: the tag is the last 16 bytes of
`in_out`, which is refused if shorter. Returns the result and the bytes before
the tag, which the call decrypts in place. -/
def aead.RandomizedNonceKey.open_in_place (self : aead.RandomizedNonceKey) (nonce : Std.Array U8 24#usize)
    (aad : Slice (Slice U8)) (in_out : Slice U8) :
    Result ((core.result.Result (Slice U8) error.Error) × Slice U8) :=
  if in_out.length < 16 then ok (.Err .DecryptFailed, in_out)
  else
    let body := Slice.from (in_out.val.take (in_out.length - 16)) (by
      have := in_out.property; simp only [List.length_take]; omega)
    if h : (in_out.val.drop (in_out.length - 16)).length = 16 then
      aead.RandomizedNonceKey.open_in_place_separate_tag self nonce aad
        ⟨Std.Array.from (in_out.val.drop (in_out.length - 16)) h⟩ body
    else fail .panic

-- BEGIN incremental GCM
open rind.spec.cursor rind.chacha_sealer poly_simd

structure aead.ChaChaState where
  key : mid.chacha20poly1305.ChaCha20Poly1305
  nonce : aead.Nonce
  cur : Cursor
  poly : Unbounded
  aadLen : Nat
  len : Nat

inductive aead.Sealer where
  | AesGcm (key : mid.aes_gcm.AesGcm) (state : mid.gcm_sealer.State)
  | ChaCha20Poly1305 (state : aead.ChaChaState)

namespace aead.ChaChaState

/-- Each input to the translated cipher is a single representable slice.
A counter refusal here would be an internal error. -/
def cipher (g : mid.chacha20poly1305.ChaCha20Poly1305) (nonce : aead.Nonce) :
    rind.chacha_sealer.Cipher := fun counter x => do
  if h : (raw x).length ≤ Usize.max then
    let (r,out) ← mid.chacha20.ChaCha20.apply_keystream ⟨g.key⟩ nonce.bytes ⟨counter⟩
      (Slice.from (raw x) h)
    match r with
    | .Ok () => ok (rind.spec.bvs out.val)
    | .Err _ => fail .panic
  else fail .panic

def feed (p : Unbounded) (x : Bytes) : Result Unbounded :=
  if h : (raw x).length ≤ Usize.max then p.update (Slice.from (raw x) h) else fail .panic

/-- `joined_len` of the AAD, before its check that a `u64` holds the sum. No
partial sum passes the total, so checking the total refuses the same AAD. -/
def joinedLen (aad : Slice (Slice U8)) : Nat := (aad.val.map (·.length)).sum

/-- Poly1305 takes each piece in turn, then the padding of their joined length. -/
def new (g : mid.chacha20poly1305.ChaCha20Poly1305) (nonce : aead.Nonce) (aad : Slice (Slice U8)) :
    Result (core.result.Result aead.ChaChaState error.Error) := do
  if joinedLen aad < 2^64 then
    let _ ← low.entry.Entry.new_secret
    let k ← cipher g nonce 0 (List.replicate 32 0)
    if h : (raw k).length = 32 then
      let p ← Unbounded.new (Std.Array.from (raw k) (n := 32#usize) h)
      let p ← p.updates aad.val
      let p ← feed p (padding (joinedLen aad))
      ok (.Ok ⟨g,nonce,⟨1,[]⟩,p,joinedLen aad,0⟩)
    else fail .panic
  else ok (.Err .WrongLength)

def update (st : aead.ChaChaState) (input : Slice U8) :
    Result (core.result.Result Unit error.Error × aead.ChaChaState × Slice U8) := do
  if accepted st.len input.length then
    let _ ← low.entry.Entry.new_secret
    let (cur,out) ← piece (cipher st.key st.nonce) st.cur (rind.spec.bvs input.val)
    if h : (raw out).length ≤ Usize.max then
      let buf := Slice.from (raw out) h
      let poly ← st.poly.update buf
      let buf ← low.ct.public_slice buf
      ok (.Ok (),{st with cur,poly,len := st.len + input.length},buf)
    else fail .panic
  else ok (.Err .WrongLength,st,input)

def finish (st : aead.ChaChaState) : Result aead.Tag := do
  let _ ← low.entry.Entry.new_secret
  let p ← feed st.poly (padding st.len)
  let p ← feed p (BitVec.ofNat 64 st.aadLen).toLEBytes
  let p ← feed p (BitVec.ofNat 64 st.len).toLEBytes
  let _ ← Unbounded.new (Std.Array.repeat 32#usize 0#u8)
  let tag ← p.finish
  let _ ← low.ct.public_slice tag.to_slice
  ok ⟨tag⟩

end aead.ChaChaState

/-- `GcmSealer::new` of AAD in two or more pieces: unproven. -/
opaque aead.Sealer.new_pieces : mid.aes_gcm.AesGcm → aead.Nonce → Slice (Slice U8) →
  Result (core.result.Result aead.Sealer error.Error)

/-- `Sealer::new` and `GcmSealer::new`, which keeps the key beside the state. -/
def aead.Sealer.new (key : aead.Key) (nonce : aead.Nonce) (aad : Slice (Slice U8)) :
    Result (core.result.Result aead.Sealer error.Error) := do
  match key with
  | .AesGcm g =>
    match aead.single aad with
    | some piece =>
      let r ← mid.gcm_sealer.State.new g nonce.bytes piece
      match r with
      | .Err e => ok (.Err e)
      | .Ok st => ok (.Ok (.AesGcm g st))
    | none => aead.Sealer.new_pieces g nonce aad
  | .ChaCha20Poly1305 g =>
    let r ← aead.ChaChaState.new g nonce aad
    match r with
    | .Ok st => ok (.Ok (.ChaCha20Poly1305 st))
    | .Err e => ok (.Err e)

/-- `Sealer::update`, returning both mutable arguments, including on refusal. -/
def aead.Sealer.update (self : aead.Sealer) (input : Slice U8) :
    Result (core.result.Result Unit error.Error × aead.Sealer × Slice U8) := do
  match self with
  | .AesGcm g st =>
    let (r, st, buf) ← mid.gcm_sealer.State.update st g input
    ok (r, .AesGcm g st, buf)
  | .ChaCha20Poly1305 st =>
    let (r, next, buf) ← aead.ChaChaState.update st input
    ok (r, .ChaCha20Poly1305 next, buf)

/-- `Sealer::finish` consumes the state. Only the tag escapes. -/
def aead.Sealer.finish (self : aead.Sealer) : Result aead.Tag := do
  match self with
  | .AesGcm g st =>
    let (tag, _) ← mid.gcm_sealer.State.finish st g
    ok ⟨tag⟩
  | .ChaCha20Poly1305 st => aead.ChaChaState.finish st
-- END incremental GCM

end rind.x86_64.symmetric
