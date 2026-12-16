// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Where pyca/verified-garbage's RSA `R² mod n` does not run: proof no CPU
//! can give, so callers keep `PosInt::pub_montifier`.

/// Proof that VG's routine runs for a modulus here, which it never does.
#[derive(Clone, Copy, Debug)]
pub enum Precompute {}

impl Precompute {
    pub fn check(_: usize) -> Option<Self> {
        None
    }

    pub fn precompute(self, _: &mut [u64], _: &[u8]) -> bool {
        match self {}
    }
}
