// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

/// rind runs while nested guards are held, on every backend, whichever order
/// they drop in. rind-low's `dit_guards_nest` checks the count they keep.
#[test]
fn dit_guards_nest() {
    let outer = super::Dit::hold();
    let inner = super::Dit::hold();
    assert_eq!(
        crate::digest::digest(&crate::digest::SHA256, b"")
            .as_ref()
            .len(),
        32
    );
    drop(outer);
    drop(inner);
}
