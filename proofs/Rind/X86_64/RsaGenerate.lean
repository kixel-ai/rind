module
public import Rind.X86_64.RsaPipeline
public import Rind.X86_64.RsaOaepLoad
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# What RSA key generation returns

The two dynamic random sources and the unbounded primality and distance
filters leave us two arbitrary draws of the requested width. Project onto
the last iteration, collapsing retries into an error because only a returned
key is observable here. The translated helpers set bits, order the candidates,
derive all three exponents and call the constructor. The coefficient words
from `mod_inverse` are arbitrary. Its quoted wrapper sets the width and
leaves the high words zero, as modelled in `Rsa/AssemblyExternal`.

The API wrappers are quoted in `RsaDispatch` and `RsaOaepLoad`.
`admin/prove` checks the search and inverse wrapper against this quote.

```rust
    pub(crate) fn generate(size: RsaKeySize) -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        rsa_priv::RsaPrivateKey::generate(size, &mut SystemRandom, &mut SystemRandom)
            .map(SigningKey)
    }

    pub(crate) fn generate(
        size: RsaKeySize,
        candidate_source: &mut dyn RandomSource,
        witness_source: &mut dyn RandomSource,
    ) -> Result<Self, Error> {
        generate::generate_key(size, candidate_source, witness_source)
    }

pub enum RsaKeySize {
    /// A 2048-bit modulus.
    Rsa2048,
    /// A 3072-bit modulus.
    Rsa3072,
    /// A 4096-bit modulus.
    Rsa4096,
    /// A 6144-bit modulus.
    Rsa6144,
    /// An 8192-bit modulus.
    Rsa8192,
}

    pub(crate) fn prime_bits(self) -> usize {
        match self {
            Self::Rsa2048 => 1024,
            Self::Rsa3072 => 1536,
            Self::Rsa4096 => 2048,
            Self::Rsa6144 => 3072,
            Self::Rsa8192 => 4096,
        }
    }

pub(super) fn generate_key(
    size: RsaKeySize,
    candidate_random: &mut dyn RandomSource,
    checks_random: &mut dyn RandomSource,
) -> Result<super::RsaPrivateKey, Error> {
    let len = size.prime_bits() / 64;

    // 2 ^ (nlen / 2 - 100), the closest p and q may be.
    let mut min_distance = [0u64; MAX_PRIVATE_MODULUS_WORDS];
    let bit = size.prime_bits() - 100;
    min_distance[bit / 64] = 1 << (bit % 64);
    let min_distance: super::RsaPosIntModP = PosInt::from_words(&min_distance[..len])?;

    loop {
        let p = random_prime(size, candidate_random, checks_random)?;
        let (p, q) = loop {
            let q = random_prime(size, candidate_random, checks_random)?;

            if public(p.equals(&q)) == 1 {
                // for the set of `RsaSizes` supported here, choosing p == q
                // means `random` is hosed.
                return Err(Error::RngFailed);
            }

            let (hi, lo) = ordered(&p, &q, len)?;

            // A.1.3 step 5.4: draw q again if |p - q| <= 2 ^ (nlen / 2 - 100).
            if public(min_distance.less_than(&hi.sub(&lo))) == 1 {
                break (hi, lo);
            }
        };

        if let Some(key) = finish(p, q, len)? {
            return Ok(key);
        }
        // e divides p - 1 or q - 1, or d is too small. Discard both.
    }
}

fn random_prime(
    size: RsaKeySize,
    candidate_random: &mut dyn RandomSource,
    checks_random: &mut dyn RandomSource,
) -> Result<super::RsaPosIntModP, Error> {
    loop {
        match random_prime_one(size, candidate_random, checks_random) {
            Ok(Some(candidate)) => return Ok(candidate),
            Ok(None) => continue,
            Err(err) => return Err(err),
        }
    }
}

fn random_prime_one(
    size: RsaKeySize,
    candidate_random: &mut dyn RandomSource,
    checks_random: &mut dyn RandomSource,
) -> Result<Option<super::RsaPosIntModP>, Error> {
    let bytes = size.prime_bits() / 8;
    let mut buffer = [0u8; MAX_PRIVATE_MODULUS_BYTES];
    candidate_random.fill(&mut buffer[..bytes])?;

    let mut candidate = candidate(&mut buffer[..bytes])?;
    ct::secret_slice(candidate.as_mut_words());

    if is_prime(&candidate, size, checks_random)? {
        Ok(Some(candidate))
    } else {
        Ok(None)
    }
}

    pub(crate) fn mod_inverse(&self, n: &Self) -> Self {
        let mut r = Self::zero();
        r.used = n.used;
        const { assert!(N <= MAX_SCRATCH_WORDS) };
        // On the stack, as `is_coprime`'s.
        let mut temp = [0u64; 3 * MAX_SCRATCH_WORDS];
        low::bignum_modinv(
            r.as_mut_words(),
            self.as_words_with_len_of(n),
            n.as_words(),
            &mut temp[..N * 3],
        );
        r
    }

```
-/

namespace rind.x86_64
open rind.x86_64.rsa rsaGen

/-- The last search iteration. Earlier retries contribute no key. -/
def high.rsa.SigningKey.generate (s : Size) (t : Trial s) :
    Result (core.result.Result high.rsa.SigningKey error.Error) := do
  let _ ← low.entry.Entry.new_secret
  let (a, _) ← mid.rsa_priv.generate.candidate t.first.to_slice
  let (b, _) ← mid.rsa_priv.generate.candidate t.second.to_slice
  match a, b with
  | .Ok p, .Ok q =>
    let pair ← mid.rsa_priv.generate.ordered p q s.words
    match pair with
    | .Ok (hi, lo) =>
      let r ← mid.rsa_priv.generate.finish hi lo s.words
      match r with
      | .Ok (some key) => ok (.Ok key)
      | .Ok none => ok (.Err .RngFailed)
      | .Err e => ok (.Err e)
    | .Err e => ok (.Err e)
  | _, _ => ok (.Err .RngFailed)

def high.signature.rsa.KeyPair.generate (s : Size) (t : Trial s) :
    Result (core.result.Result high.signature.rsa.KeyPair error.Error) := do
  let r ← high.rsa.SigningKey.generate s t
  match r with
  | .Ok key => high.signature.rsa.KeyPair.new key
  | .Err e => ok (.Err e)

def high.oaep.DecryptingKey.generate (a : high.oaep.OaepAlgorithm) (s : Size) (t : Trial s) :=
  high.oaep.DecryptingKey.load a (high.signature.rsa.KeyPair.generate s t)

/-- Any successful final iteration returns a checked key of the requested width. -/
theorem rsa_generate_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
    (s : Size) (t : Trial s) :
    high.rsa.SigningKey.generate s t ⦃ r => match r with
      | .Ok key => Returned s key
      | .Err _ => True ⦄ := by
  unfold high.rsa.SigningKey.generate
  step with new_secret_spec h
  step with candidate_spec s t.first as ⟨a,_,p,ha,hp⟩
  step with candidate_spec s t.second as ⟨b,_,q,hb,hq⟩
  simp only [ha,hb]
  step with ordered_spec s p q hp hq as ⟨r,u,v,hr,hu,hv⟩
  simp only [hr]
  step with finish_spec h held hi hl s u v hu hv as ⟨res,hres⟩
  rcases res with (_ | key) | err <;> simp_all only [WP.spec_ok]

theorem rsa_key_pair_generate_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
    (s : Size) (t : Trial s) :
    high.signature.rsa.KeyPair.generate s t ⦃ r => match r with
      | .Ok kp => GeneratedPair s kp
      | .Err _ => True ⦄ := by
  unfold high.signature.rsa.KeyPair.generate
  step with rsa_generate_spec h held hi hl s t as ⟨r, hr⟩
  rcases r with key | err
  · unfold high.signature.rsa.KeyPair.new high.rsa.SigningKey.public_key mid.rsa_priv.RsaPrivateKey.public_key
    step with new_public_spec h
    step with rsa_public_key_clone_spec key.public as ⟨pk, hpk⟩
    subst pk
    simp only [high.signature.rsa.PublicKey.from_key, bind_ok, WP.spec_ok]
    exact hr
  · simp [WP.spec_ok]

theorem rsa_oaep_generate_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
    (a : high.oaep.OaepAlgorithm) (s : Size) (t : Trial s) :
    high.oaep.DecryptingKey.generate a s t ⦃ r => match r with
      | .Ok k => GeneratedPair s ⟨k.key, ⟨k.public.key⟩⟩ ∧
          ∃ n, n.size = 2 * s.bits ∧ OaepPublic a n 65537 k.public
      | .Err _ => True ⦄ := by
  unfold high.oaep.DecryptingKey.generate high.oaep.DecryptingKey.load
  step with rsa_key_pair_generate_spec h held hi hl s t as ⟨r, hr⟩
  rcases r with kp | err
  · obtain ⟨n, d, p, q, dp, dq, iq, hk, hn, hbounds⟩ := hr
    step with oaep_checked_spec h a kp.public.key hk.2.2.1 (by decide) as ⟨r, hp⟩
    rw [ite_eq_left (show 2048 ≤ n.size by have := s.bounds.1; omega)] at hp
    obtain ⟨k, rfl, he, ho⟩ := hp
    simp only [WP.spec_ok, he]
    exact ⟨⟨n, d, p, q, dp, dq, iq, hk, hn, hbounds⟩, n, hn, ho⟩
  · simp [WP.spec_ok]

end rind.x86_64
