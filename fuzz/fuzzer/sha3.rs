//! SHA-3 against aws-lc-rs's and RustCrypto's, in updates of any length with
//! clones between.

use aws_lc_rs::digest;
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary};
use sha3::Digest;

pub(super) fn check(op: Operation) {
    match op.algorithm {
        Algorithm::Sha3_256 => {
            hash::<rind::digest::Sha3_256, sha3::Sha3_256>(&digest::SHA3_256, op.steps)
        }
        Algorithm::Sha3_384 => {
            hash::<rind::digest::Sha3_384, sha3::Sha3_384>(&digest::SHA3_384, op.steps)
        }
        Algorithm::Sha3_512 => {
            hash::<rind::digest::Sha3_512, sha3::Sha3_512>(&digest::SHA3_512, op.steps)
        }
    }
}

fn hash<H: rind::digest::Algorithm, D: Digest>(
    theirs: &'static digest::Algorithm,
    steps: Vec<Step>,
) {
    let mut independent = D::new();
    let mut left = digest::Context::new(theirs);
    let mut right = rind::digest::Context::<H>::new();

    for s in steps {
        match s {
            Step::Clone => {
                left = left.clone();
                assert_eq!(left.clone().finish().as_ref(), right.fork_finish().as_ref());
                right = right.clone();
            }
            Step::Input(d) => {
                left.update(&d);
                right.update(&d);
                independent.update(&d);
            }
        }
    }

    let left = left.finish();
    let right = right.finish();
    assert_eq!(left.as_ref(), right.as_ref());
    assert_eq!(left.as_ref(), &independent.finalize()[..]);
}

#[derive(Arbitrary, Debug)]
pub(super) struct Operation {
    algorithm: Algorithm,
    steps: Vec<Step>,
}

#[derive(Arbitrary, Debug)]
enum Algorithm {
    Sha3_256,
    Sha3_384,
    Sha3_512,
}

#[derive(Arbitrary, Debug)]
enum Step {
    Clone,
    Input(Vec<u8>),
}
