use std::format;

use super::KeySize;

/// Each size asks rind for the size of its own name, without generating a
/// key: an 8192-bit one takes seconds.
#[test]
fn key_sizes_name_rinds() {
    for size in [
        KeySize::Rsa2048,
        KeySize::Rsa3072,
        KeySize::Rsa4096,
        KeySize::Rsa8192,
    ] {
        assert_eq!(format!("{size:?}"), format!("{:?}", size.rind()));
    }
}
