//! Error reporting.

use core::fmt;
use core::num::TryFromIntError;

/// An error with no details, as aws-lc-rs returns from most calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unspecified;

impl fmt::Display for Unspecified {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Unspecified")
    }
}

// aws-lc-rs overrides the deprecated `description` and `cause`, so a caller
// still on them gets its answers.
impl core::error::Error for Unspecified {
    fn description(&self) -> &str {
        "Unspecified"
    }

    fn cause(&self) -> Option<&dyn core::error::Error> {
        None
    }
}

impl From<core::array::TryFromSliceError> for Unspecified {
    fn from(_: core::array::TryFromSliceError) -> Self {
        Self
    }
}

#[cfg(any(feature = "ring-sig-verify", feature = "ring-io"))]
impl From<untrusted::EndOfInput> for Unspecified {
    fn from(_: untrusted::EndOfInput) -> Self {
        Self
    }
}

impl From<TryFromIntError> for Unspecified {
    fn from(_: TryFromIntError) -> Self {
        Self
    }
}

impl From<KeyRejected> for Unspecified {
    fn from(_: KeyRejected) -> Self {
        Self
    }
}

impl From<()> for Unspecified {
    fn from((): ()) -> Self {
        Self
    }
}

impl From<Unspecified> for () {
    fn from(_: Unspecified) -> Self {}
}

/// A key was refused; its `Display` says why, in words that may change between releases.
#[derive(Clone, Copy, Debug)]
pub struct KeyRejected {
    /// The reason aws-lc-rs gives, by its name.
    name: &'static str,
    /// rind's own reason, unless only aws-lc-rs has the rule.
    rind: Option<rind::KeyRejected>,
}

impl PartialEq for KeyRejected {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}

impl KeyRejected {
    /// The reason's name, as aws-lc-rs gives it.
    ///
    /// For a key rind itself refused, `Display` gives rind's reason.
    pub fn description_(&self) -> &'static str {
        self.name
    }

    const fn named(name: &'static str) -> Self {
        Self { name, rind: None }
    }

    pub(crate) fn invalid_encoding() -> Self {
        Self::named("InvalidEncoding")
    }

    pub(crate) fn inconsistent_components() -> Self {
        Self::named("InconsistentComponents")
    }

    pub(crate) fn too_small() -> Self {
        Self::named("TooSmall")
    }

    pub(crate) fn too_large() -> Self {
        Self::named("TooLarge")
    }

    pub(crate) fn wrong_algorithm() -> Self {
        Self::named("WrongAlgorithm")
    }

    pub(crate) fn unspecified() -> Self {
        Self::named("Unspecified")
    }

    pub(crate) fn unexpected_error() -> Self {
        Self::named("UnexpectedError")
    }

    /// Keeps rind's reason for a key aws-lc-rs refuses for this one.
    pub(crate) fn because(self, error: rind::Error) -> Self {
        match error {
            rind::Error::KeyRejected(reason) => Self {
                rind: Some(reason),
                ..self
            },
            rind::Error::WrongLength => self,
            _ => Self::unexpected_error(),
        }
    }
}

impl fmt::Display for KeyRejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.rind {
            Some(reason) => reason.fmt(f),
            None => f.write_str(self.name),
        }
    }
}

impl core::error::Error for KeyRejected {
    fn description(&self) -> &str {
        self.description_()
    }

    fn cause(&self) -> Option<&dyn core::error::Error> {
        None
    }
}

impl From<()> for KeyRejected {
    fn from((): ()) -> Self {
        Self::unexpected_error()
    }
}

impl From<TryFromIntError> for KeyRejected {
    fn from(_: TryFromIntError) -> Self {
        Self::unexpected_error()
    }
}

impl From<Unspecified> for KeyRejected {
    fn from(_: Unspecified) -> Self {
        Self::unspecified()
    }
}

/// Maps any rind error to [`Unspecified`], as `.map_err(unspecified)`.
pub(crate) fn unspecified<E>(_: E) -> Unspecified {
    Unspecified
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn key_rejected_partial_eq_ignores_rind_reason() {
        let reason = rind::ed25519::KeyPair::from_pkcs8(&[]).unwrap_err();
        let with_rind_reason = KeyRejected::unspecified().because(reason);

        assert_eq!(with_rind_reason, KeyRejected::from(Unspecified));
        assert_ne!(with_rind_reason, KeyRejected::invalid_encoding());
    }
}
