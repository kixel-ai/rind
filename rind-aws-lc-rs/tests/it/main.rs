// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind-aws-lc-rs's integration tests, one binary so the workspace links one
//! test executable per crate rather than one per file.

mod accessors;
mod algorithms;
mod ctgrind;
mod differential;
mod ec_public_keys;
mod io;
mod key_rejected;
mod keys;
mod parity;
mod parity_keys;
mod rsa_pss_keys;
mod tls_prf;

/// A DER element tagged `tag` holding `parts` in turn.
fn der(tag: u8, parts: &[&[u8]]) -> Vec<u8> {
    let contents = parts.concat();
    let len = contents.len();
    let header = match len {
        0..=0x7f => vec![tag, len as u8],
        0x80..=0xff => vec![tag, 0x81, len as u8],
        _ => vec![tag, 0x82, (len >> 8) as u8, len as u8],
    };
    [header, contents].concat()
}
