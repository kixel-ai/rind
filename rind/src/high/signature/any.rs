// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! A signing key pair of whichever type a PKCS#8 document holds.

use alloc::boxed::Box;
use core::fmt;
use core::ops::Deref;

#[cfg(feature = "ml-dsa")]
use super::ml_dsa;
use super::{ecdsa, ed25519, rsa};
use crate::error::{Error, KeyFormatError};
use crate::high::asn1::{self, oid};
use crate::high::pkcs8;
use crate::low;
#[cfg(feature = "ml-dsa")]
use crate::mid::mldsa::{MlDsa44, MlDsa65, MlDsa87};

/// Declares [`KeyPair`] with one variant per ML-DSA parameter set built
/// in, each named after its Cargo feature and boxed if marked so, and the
/// match that loads each by its OID.
macro_rules! key_pair {
    (@field boxed $key:ty) => { Boxed<$key> };
    (@field $key:ty) => { $key };
    (@new boxed $key:expr) => { Boxed::new($key) };
    (@new $key:expr) => { $key };
    ($($feature:literal $variant:ident($module:ident::<$set:ident>) $($boxed:ident)? = $oid:ident,)*) => {
        /// A signing key pair of whichever type a PKCS#8 document holds, as
        /// [`KeyPair::from_pkcs8`] loads it.
        ///
        /// RSA and ML-DSA key pairs live in a [`Boxed`] to keep the enum
        /// about the size of an ECDSA key pair. Move the wrapper out and
        /// sign through it. Other variants let you move the key pair out
        /// directly. Each key pair wipes itself on drop.
        ///
        /// ```
        /// # fn main() -> Result<(), rind::Error> {
        /// let pkcs8 = rind::ed25519::KeyPair::generate()?.to_pkcs8();
        /// let signature = match rind::KeyPair::from_pkcs8(pkcs8.as_ref())? {
        ///     rind::KeyPair::Ed25519(key) => key.sign(b"hello"),
        ///     _ => return Err(rind::Error::Unsupported),
        /// };
        /// # Ok(())
        /// # }
        /// ```
        #[non_exhaustive]
        #[expect(
            clippy::large_enum_variant,
            reason = "ECDSA keys move out inline, with the enum size checked against P-521 below"
        )]
        pub enum KeyPair {
            /// An ECDSA key on P-256 using SHA-256 and ASN.1 signatures.
            EcdsaP256(ecdsa::KeyPair<ecdsa::P256Sha256Asn1>),
            /// An ECDSA key on P-384 using SHA-384 and ASN.1 signatures.
            EcdsaP384(ecdsa::KeyPair<ecdsa::P384Sha384Asn1>),
            /// An ECDSA key on P-521 using SHA-512 and ASN.1 signatures.
            EcdsaP521(ecdsa::KeyPair<ecdsa::P521Sha512Asn1>),
            /// An Ed25519 key.
            Ed25519(ed25519::KeyPair),
            /// An RSA key.
            Rsa(Boxed<rsa::KeyPair>),
            $(
                #[cfg(feature = $feature)]
                #[doc = concat!("A key of parameter set [`", stringify!($set), "`](crate::", stringify!($module), "::", stringify!($set), ").")]
                $variant(key_pair!(@field $($boxed)? $module::KeyPair<$set>)),
            )*
        }

        /// Every type we recognize, including disabled parameter sets.
        enum KeyType {
            EcdsaP256,
            EcdsaP384,
            EcdsaP521,
            Ed25519,
            Rsa,
            $($variant,)*
        }

        fn post_quantum(id: &asn1::ObjectId) -> Result<KeyType, Error> {
            $(
                if *id == oid::$oid {
                    return Ok(KeyType::$variant);
                }
            )*
            Err(KeyFormatError::UnknownPkcs8Algorithm.into())
        }

        impl KeyPair {
            fn load(key_type: KeyType, der: &[u8]) -> Result<Self, Error> {
                match key_type {
                    KeyType::EcdsaP256 => Ok(Self::EcdsaP256(ecdsa::KeyPair::from_pkcs8(der)?)),
                    KeyType::EcdsaP384 => Ok(Self::EcdsaP384(ecdsa::KeyPair::from_pkcs8(der)?)),
                    KeyType::EcdsaP521 => Ok(Self::EcdsaP521(ecdsa::KeyPair::from_pkcs8(der)?)),
                    KeyType::Ed25519 => Ok(Self::Ed25519(ed25519::KeyPair::from_pkcs8(der)?)),
                    KeyType::Rsa => Ok(Self::Rsa(Boxed::new(rsa::KeyPair::from_pkcs8(der)?))),
                    $(
                        #[cfg(feature = $feature)]
                        KeyType::$variant => {
                            let key = $module::KeyPair::<$set>::from_pkcs8(der)?;
                            Ok(Self::$variant(key_pair!(@new $($boxed)? key)))
                        }
                        #[cfg(not(feature = $feature))]
                        KeyType::$variant => Err(KeyFormatError::MlDsaDisabled.into()),
                    )*
                }
            }
        }

        #[cfg(test)]
        /// The OIDs of the parameter sets this build leaves out, each with
        /// the Cargo feature that builds it in.
        #[cfg(not(feature = "ml-dsa"))]
        static LEFT_OUT: &[(&asn1::ObjectId, &str)] = &[$(
            #[cfg(not(feature = $feature))]
            (&oid::$oid, $feature),
        )*];

        impl fmt::Debug for KeyPair {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                let (variant, key): (_, &dyn fmt::Debug) = match self {
                    Self::EcdsaP256(key) => ("EcdsaP256", key),
                    Self::EcdsaP384(key) => ("EcdsaP384", key),
                    Self::EcdsaP521(key) => ("EcdsaP521", key),
                    Self::Ed25519(key) => ("Ed25519", key),
                    Self::Rsa(key) => ("Rsa", key),
                    $(
                        #[cfg(feature = $feature)]
                        Self::$variant(key) => (stringify!($variant), key),
                    )*
                };
                f.debug_tuple(variant).field(key).finish()
            }
        }
    };
}

key_pair! {
    "ml-dsa" MlDsa44(ml_dsa::<MlDsa44>) boxed = id_ml_dsa_44,
    "ml-dsa" MlDsa65(ml_dsa::<MlDsa65>) boxed = id_ml_dsa_65,
    "ml-dsa" MlDsa87(ml_dsa::<MlDsa87>) boxed = id_ml_dsa_87,
}

// Every variant left inline is no larger than an ECDSA key pair, so the boxed
// ones keep the enum to that size and a tag.
#[cfg(target_pointer_width = "64")]
const _: () =
    assert!(size_of::<KeyPair>() <= size_of::<ecdsa::KeyPair<ecdsa::P521Sha512Asn1>>() + 32);

/// A heap allocation that lets callers borrow the value without moving it out.
///
/// Dropping `Boxed<T>` runs the destructor of `T` in place before freeing the
/// allocation. Only types whose destructor wipes them, such as rind key pairs,
/// get wiped. `Boxed` itself performs no wiping.
///
/// Moving a key out of an ordinary `Box` would leave its old allocation
/// unwiped. You can move the wrapper out of [`KeyPair::Rsa`], but the key
/// stays in place.
///
/// ```compile_fail,E0507
/// fn take_rsa(pair: rind::KeyPair) {
///     if let rind::KeyPair::Rsa(key) = pair {
///         let _rsa: rind::rsa::KeyPair = *key;
///     }
/// }
/// ```
pub struct Boxed<T>(Box<T>);

impl<T> Boxed<T> {
    /// Moves `value` to the heap.
    pub fn new(value: T) -> Self {
        Self(Box::new(value))
    }
}

impl<T> Deref for Boxed<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: fmt::Debug> fmt::Debug for Boxed<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl KeyPair {
    /// Loads a PKCS#8 private key of any type rind signs with, read from its
    /// algorithm identifier.
    ///
    /// Each type accepts what its own `from_pkcs8` does. An ECDSA key's
    /// curve picks its hash, with ASN.1 signatures, since PKCS#8 names no
    /// hash; load it with [`ecdsa::KeyPair::from_pkcs8`] to name another
    /// algorithm. A key of another algorithm, such as X25519, is refused,
    /// naming it if rind knows it, as is an ML-DSA key in a build without the
    /// `ml-dsa` Cargo feature, naming the feature.
    ///
    /// Calling this links every signing algorithm's code, so a program that
    /// loads no ML-DSA keys this way shrinks by leaving out the `ml-dsa`
    /// feature.
    pub fn from_pkcs8(der: &[u8]) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        Self::load(key_type(der)?, der)
    }
}

// Decode the identifier with the other DER readers before invoking any loader.
fn key_type(der: &[u8]) -> Result<KeyType, Error> {
    let algorithm = pkcs8::Key::parse(der)?.algorithm;
    let id = &algorithm.oid;

    if *id == oid::id_ecPublicKey {
        let Some(asn1::Any::ObjectId(curve)) = &algorithm.parameters else {
            return Err(KeyFormatError::MismatchedPkcs8Parameters.into());
        };
        return match curve {
            c if *c == oid::id_prime256v1 => Ok(KeyType::EcdsaP256),
            c if *c == oid::secp384r1 => Ok(KeyType::EcdsaP384),
            c if *c == oid::secp521r1 => Ok(KeyType::EcdsaP521),
            _ => Err(KeyFormatError::UnsupportedCurve.into()),
        };
    }
    if *id == oid::id_ed25519 {
        return Ok(KeyType::Ed25519);
    }
    if id.is_one_of(&crate::high::rsa::key_algorithms!()) {
        return Ok(KeyType::Rsa);
    }
    if *id == oid::id_X25519 {
        return Err(KeyFormatError::X25519CannotSign.into());
    }
    post_quantum(id)
}

// The tests load every key type.
// `cfg(test)` alone, so clippy sees a test module.
#[cfg(test)]
#[cfg(feature = "ml-dsa")]
mod tests {
    use super::*;
    use crate::high::agreement;

    /// The variant's name and its public key's bytes.
    fn describe(key: &KeyPair) -> (&'static str, Vec<u8>) {
        match key {
            KeyPair::EcdsaP256(key) => ("EcdsaP256", key.public_key().as_ref().to_vec()),
            KeyPair::EcdsaP384(key) => ("EcdsaP384", key.public_key().as_ref().to_vec()),
            KeyPair::EcdsaP521(key) => ("EcdsaP521", key.public_key().as_ref().to_vec()),
            KeyPair::Ed25519(key) => ("Ed25519", key.public_key().as_ref().to_vec()),
            KeyPair::Rsa(key) => ("Rsa", key.public_key().as_ref().to_vec()),
            KeyPair::MlDsa44(key) => ("MlDsa44", key.public_key().as_ref().to_vec()),
            KeyPair::MlDsa65(key) => ("MlDsa65", key.public_key().as_ref().to_vec()),
            KeyPair::MlDsa87(key) => ("MlDsa87", key.public_key().as_ref().to_vec()),
        }
    }

    /// One key of each type: its PKCS#8, the variant it loads as, and its
    /// own loader's public key.
    type Own = fn(&[u8]) -> Result<Vec<u8>, Error>;

    fn keys() -> Vec<(Vec<u8>, &'static str, Own)> {
        fn ecdsa<S: ecdsa::Scheme>(der: &[u8]) -> Result<Vec<u8>, Error> {
            ecdsa::KeyPair::<S>::from_pkcs8(der).map(|k| k.public_key().as_ref().to_vec())
        }
        macro_rules! pq {
            ($module:ident, $param:ident) => {
                (
                    $module::KeyPair::<$param>::generate()
                        .unwrap()
                        .to_pkcs8()
                        .as_ref()
                        .to_vec(),
                    stringify!($param),
                    |der| {
                        $module::KeyPair::<$param>::from_pkcs8(der)
                            .map(|k| k.public_key().as_ref().to_vec())
                    },
                )
            };
        }
        vec![
            (
                include_bytes!("../ecdsa/secp256r1.pkcs8.der").to_vec(),
                "EcdsaP256",
                ecdsa::<ecdsa::P256Sha256Asn1>,
            ),
            (
                include_bytes!("../ecdsa/secp384r1.pkcs8.der").to_vec(),
                "EcdsaP384",
                ecdsa::<ecdsa::P384Sha384Asn1>,
            ),
            (
                include_bytes!("../ecdsa/secp521r1.pkcs8.der").to_vec(),
                "EcdsaP521",
                ecdsa::<ecdsa::P521Sha512Asn1>,
            ),
            (
                include_bytes!("../asn1/testdata/ed25519-p8v2.bin").to_vec(),
                "Ed25519",
                |der| ed25519::KeyPair::from_pkcs8(der).map(|k| k.public_key().as_ref().to_vec()),
            ),
            (
                include_bytes!("../rsa/rsa2048.pkcs8.der").to_vec(),
                "Rsa",
                |der| rsa::KeyPair::from_pkcs8(der).map(|k| k.public_key().as_ref().to_vec()),
            ),
            pq!(ml_dsa, MlDsa44),
            pq!(ml_dsa, MlDsa65),
            pq!(ml_dsa, MlDsa87),
        ]
    }

    #[test]
    fn loads_each_type_as_its_own_loader_does() {
        for (der, variant, own) in keys() {
            let key = KeyPair::from_pkcs8(&der).unwrap();
            assert_eq!(describe(&key), (variant, own(&der).unwrap()));
        }
    }

    // Every one-byte change to a key either leaves its algorithm identifier
    // naming the same type, so the result is that type's own loader's, or
    // makes the identifier name no type rind signs with.
    #[test]
    fn accepts_exactly_what_each_type_does() {
        for (der, variant, own) in keys() {
            // Every byte up to the key's first 32 bytes, which cover the
            // algorithm identifier, and a stride past it, so RSA stays
            // quick.
            let positions = (0..der.len()).filter(|&i| i < 48 || i % 7 == 0);
            for i in positions {
                for flip in [0x01, 0x80] {
                    let mut der = der.clone();
                    der[i] ^= flip;
                    let any = KeyPair::from_pkcs8(&der);
                    let own = own(&der);
                    match (&any, &own) {
                        (Ok(key), Ok(public)) => {
                            assert_eq!(describe(key), (variant, public.clone()), "{variant} {i}")
                        }
                        (Err(any), Err(own)) => {
                            let renamed = [
                                KeyFormatError::MismatchedPkcs8Algorithm.into(),
                                KeyFormatError::MismatchedPkcs8Parameters.into(),
                            ];
                            assert!(
                                any == own || renamed.contains(own),
                                "{variant} {i}: {any} {own}"
                            );
                        }
                        // The identifier now names another type, which
                        // took the key.
                        (Ok(key), Err(own)) => assert!(
                            *own == KeyFormatError::MismatchedPkcs8Algorithm.into()
                                && describe(key).0 != variant,
                            "{variant} {i}: {key:?} {own}"
                        ),
                        (Err(any), Ok(_)) => panic!("{variant} {i}: refused {any}"),
                    }
                }
            }
        }
    }

    /// A PKCS#8 v1 document naming `algorithm` and `parameters`.
    fn document(algorithm: &asn1::ObjectId, parameters: Option<asn1::Any<'_>>) -> Vec<u8> {
        let mut out = [0; 128];
        pkcs8::Key::construct(&[0x04, 0x00], None, algorithm.clone(), parameters)
            .encode(&mut out)
            .unwrap()
            .to_vec()
    }

    #[test]
    fn refuses_other_algorithms_saying_why() {
        let x25519 = agreement::PrivateKey::generate(&agreement::X25519).unwrap();
        let p256 = asn1::Any::ObjectId(oid::id_prime256v1.clone());
        for (der, error) in [
            (
                x25519.to_pkcs8().as_ref().to_vec(),
                KeyFormatError::X25519CannotSign,
            ),
            (
                document(&oid::id_X25519, None),
                KeyFormatError::X25519CannotSign,
            ),
            (
                document(&oid::id_ecDH, Some(p256)),
                KeyFormatError::UnknownPkcs8Algorithm,
            ),
            (
                document(&oid::id_sha256, None),
                KeyFormatError::UnknownPkcs8Algorithm,
            ),
            (
                document(
                    &oid::id_ecPublicKey,
                    Some(asn1::Any::ObjectId(oid::id_sha256.clone())),
                ),
                KeyFormatError::UnsupportedCurve,
            ),
            (
                document(&oid::id_ecPublicKey, None),
                KeyFormatError::MismatchedPkcs8Parameters,
            ),
            (
                document(&oid::id_ecPublicKey, Some(asn1::Any::Null)),
                KeyFormatError::MismatchedPkcs8Parameters,
            ),
        ] {
            assert_eq!(KeyPair::from_pkcs8(&der).unwrap_err(), error.into());
        }
    }

    #[test]
    fn keys_stay_secret() {
        // Under `admin/ctgrind`, nothing may branch on or index by a key's
        // scalar or seed while it is told apart and loaded.
        let ml_dsa = ml_dsa::KeyPair::<MlDsa44>::generate().unwrap();
        let ml_dsa_pkcs8 = ml_dsa.to_pkcs8();
        let ml_dsa_seed = ml_dsa.to_seed().unwrap();
        for (der, mut secret) in [
            (
                &include_bytes!("../ecdsa/secp256r1.pkcs8.der")[..],
                hex::decode("c5a5d2ad8c56caf961268432dff55f66e4da0beb4924587870cda834bf6c6456")
                    .unwrap(),
            ),
            (
                &include_bytes!("../asn1/testdata/ed25519-p8v1.bin")[..],
                include_bytes!("../asn1/testdata/ed25519-p8v1.bin")[16..].to_vec(),
            ),
            (ml_dsa_pkcs8.as_ref(), ml_dsa_seed.as_ref().to_vec()),
        ] {
            // ML-DSA's encodings come out secret, so this finds the seed in
            // public copies, then marks it alone.
            let mut der = der.to_vec();
            low::ct::public_slice(&mut der);
            low::ct::public_slice(&mut secret);
            let at = der.windows(secret.len()).position(|w| w == secret).unwrap();
            low::ct::secret_slice(&mut der[at..at + secret.len()]);
            let key = KeyPair::from_pkcs8(&der).unwrap();
            low::ct::public_slice(&mut der);
            drop(key);
        }
    }

    #[test]
    fn refuses_malformed_documents() {
        let ed25519 = include_bytes!("../asn1/testdata/ed25519-p8v2.bin");
        for len in 0..ed25519.len() {
            assert!(KeyPair::from_pkcs8(&ed25519[..len]).is_err(), "{len}");
        }
        for der in [&[0u8; 1024][..], &[0xff; 16], &[0x30, 0x80]] {
            assert!(matches!(
                KeyPair::from_pkcs8(der),
                Err(Error::KeyRejected(_))
            ));
        }
    }
}

#[cfg(test)]
#[cfg(not(feature = "ml-dsa"))]
mod left_out_tests {
    use super::*;
    use crate::high::pkcs8;

    // A key of a parameter set this build leaves out is refused by the name
    // of its feature, and the other types still load.
    #[test]
    fn names_the_feature_of_a_key_left_out() {
        for &(algorithm, feature) in LEFT_OUT {
            let mut out = [0; 128];
            let der = pkcs8::Key::construct(&[0x04, 0x00], None, algorithm.clone(), None)
                .encode(&mut out)
                .unwrap();
            let error = KeyPair::from_pkcs8(der).unwrap_err();
            assert_eq!(error, KeyFormatError::MlDsaDisabled.into());
            assert!(error.to_string().contains(feature));
        }
        assert_eq!(LEFT_OUT.len(), 3);

        let ed25519 = include_bytes!("../asn1/testdata/ed25519-p8v2.bin");
        assert!(matches!(
            KeyPair::from_pkcs8(ed25519),
            Ok(KeyPair::Ed25519(_))
        ));
    }
}
