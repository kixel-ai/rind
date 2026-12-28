//! The independent oracles of the curves and Ed25519, which share no code
//! with the path rind runs on this tier: the differential tests' own, from
//! `rind-tests/tests/oracle`, over the textbook reference on armv7 and the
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
