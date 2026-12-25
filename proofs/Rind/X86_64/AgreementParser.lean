module
public import Rind.X86_64.Dispatch
public import Rind.X86_64.EcdsaDispatch
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.x86_64.curves rind.x86_64.nist

/-!
# The agreement API's public-key parsers, modelled by hand

`PublicKey::new` reaches each curve's parser through a function pointer, and
`sec1::uncompressed` takes the curve's decompression as one, which Aeneas
cannot translate. This models the calls between the translated functions:
`Dispatch` quotes the tables and `EcdsaDispatch` the SEC 1 callback.
`AgreementPublicKey` models `from_spki` over `PublicKey.new`. `admin/prove`
fails unless this quote is still the Rust:

```rust
    pub fn new(algorithm: &'static Algorithm, bytes: &[u8]) -> Result<Self, Error> {
        (algorithm.parse_public)(algorithm, bytes)
    }

    pub fn from_spki(algorithm: &'static Algorithm, der: &[u8]) -> Result<Self, Error> {
        let ec = [&asn1::oid::id_ecPublicKey, &asn1::oid::id_ecDH];
        let curve = |oid: asn1::ObjectId| Some(asn1::Any::ObjectId(oid));
        let key = match algorithm.id {
            AlgorithmId::X25519 => spki::decode(der, &[&asn1::oid::id_X25519], None),
            AlgorithmId::EcdhP256 => spki::decode(der, &ec, curve(curve::P256::oid())),
            AlgorithmId::EcdhP384 => spki::decode(der, &ec, curve(curve::P384::oid())),
            AlgorithmId::EcdhP521 => spki::decode(der, &ec, curve(curve::P521::oid())),
        }?;
        Self::new(algorithm, key)
    }

        fn $public_key(algorithm: &'static Algorithm, bytes: &[u8]) -> Result<PublicKey, Error> {
            let mut decompressed = [0; $curve::PublicKey::BYTES];
            let point =
                sec1::uncompressed(bytes, $curve::PublicKey::decompress, &mut decompressed)?;
            let parsed = $curve::PublicKey::from_x962_uncompressed(point)?;
            Ok(PublicKey::from_encoding(
                algorithm,
                point,
                Point::$variant(parsed),
            ))
        }

nist_curve!(p256, P256, curve::P256, p256_public_key);

nist_curve!(p384, P384, curve::P384, p384_public_key);

nist_curve!(p521, P521, curve::P521, p521_public_key);

```
-/

noncomputable section
namespace rind.x86_64.setup

def parsePoint {P : Type} (a : high.agreement.Algorithm) (variant : P → high.agreement.Point)
    (parse : Slice U8 → Result (core.result.Result P error.Error)) (point : Slice U8) :
    Result (core.result.Result high.agreement.PublicKey error.Error) := do
  let result ← parse point
  match result with
  | .Err e => ok (.Err e)
  | .Ok parsed =>
    let pk ← high.agreement.PublicKey.from_encoding a point (variant parsed)
    ok (.Ok pk)

/-- The NIST parser normalizes SEC 1 before validating both coordinates. -/
def parseNist {P : Type} (a : high.agreement.Algorithm) (variant : P → high.agreement.Point) (n : Usize)
    (decompress : Slice U8 → Slice U8 →
      Result (core.result.Result (Slice U8) error.Error × Slice U8))
    (parse : Slice U8 → Result (core.result.Result P error.Error)) (bytes : Slice U8) :
    Result (core.result.Result high.agreement.PublicKey error.Error) := do
  let (u, _) ← high.sec1.uncompressed bytes decompress (Array.repeat n 0#u8).to_slice
  match u with
  | .Err e => ok (.Err e)
  | .Ok point => parsePoint a variant parse point

def high.agreement.PublicKey.new (a : high.agreement.Algorithm) (b : Slice U8) :
    Result (core.result.Result high.agreement.PublicKey error.Error) :=
  match a with
  | .X25519 => high.agreement.x25519_public_key a b
  | .ECDH_P256 => parseNist a .P256 65#usize mid.p256.PublicKey.decompress mid.p256.PublicKey.from_x962_uncompressed b
  | .ECDH_P384 => parseNist a .P384 97#usize mid.p384.PublicKey.decompress mid.p384.PublicKey.from_x962_uncompressed b
  | .ECDH_P521 => parseNist a .P521 133#usize mid.p521.PublicKey.decompress mid.p521.PublicKey.from_x962_uncompressed b

end rind.x86_64.setup
