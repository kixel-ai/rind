//! The independent oracles of the curves and Ed25519, which share no code
//! with the path rind runs on this tier: the differential tests' own, from
//! `rind-tests/tests/oracle`, over the textbook reference on the
//! portable backend, which also tells which Ed25519 keys are of small order.

// Each target uses some of these.
#![allow(dead_code)]

#[path = "../../rind-tests/tests/oracle/reference.rs"]
pub(crate) mod reference;

#[path = "../../rind-tests/tests/oracle/ed25519.rs"]
pub(crate) mod ed25519;
#[path = "../../rind-tests/tests/oracle/nist.rs"]
mod nist;

#[allow(unused_imports)]
pub(crate) use nist::*;

/// Whether `key` decodes to an Ed25519 point of small order, under which
/// signatures nobody made verify, and which rind refuses.
pub(crate) fn ed25519_small_order(key: &[u8; 32]) -> bool {
    let curve = reference::edwards25519();
    curve
        .decode(key)
        .is_some_and(|point| curve.mul(&8u32.into(), &point) == reference::Edwards::identity())
}

/// Whether `key` decodes to an Ed25519 point.
pub(crate) fn ed25519_point(key: &[u8; 32]) -> bool {
    reference::edwards25519().decode(key).is_some()
}
