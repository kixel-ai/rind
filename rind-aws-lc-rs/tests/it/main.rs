// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind-aws-lc-rs's integration tests, one binary so the workspace links one
//! test executable per crate rather than one per file.

#[cfg(not(target_family = "wasm"))]
mod accessors;
#[cfg(not(target_family = "wasm"))]
mod algorithms;
#[cfg(not(target_family = "wasm"))]
mod ctgrind;
#[cfg(not(target_family = "wasm"))]
mod differential;
#[cfg(not(target_family = "wasm"))]
mod ec_public_keys;
#[cfg(not(target_family = "wasm"))]
mod io;
#[cfg(not(target_family = "wasm"))]
mod key_rejected;
#[cfg(not(target_family = "wasm"))]
mod keys;
#[cfg(not(target_family = "wasm"))]
mod parity;
#[cfg(not(target_family = "wasm"))]
mod parity_keys;
#[cfg(not(target_family = "wasm"))]
mod rsa_pss_keys;
#[cfg(not(target_family = "wasm"))]
mod tls_prf;

/// A DER element tagged `tag` holding `parts` in turn.
#[cfg(not(target_family = "wasm"))]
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
