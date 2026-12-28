// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt::Debug;

/// Asserts that what `make` builds from two different secrets, whose bytes it
/// is given to repeat, has the same `Debug` output, so none of it depends on
/// the secret. A `make` that draws its own secret ignores the byte.
#[track_caller]
pub fn assert_redacted<T: Debug>(make: impl Fn(u8) -> T) {
    assert_eq!(format!("{:?}", make(0x5a)), format!("{:?}", make(0xa5)));
}

/// Asserts that no eight bytes in a row of `secret` show in the `Debug` output
/// of `value`, whose public parts may: as a list, in hex, or as a word.
#[track_caller]
pub fn assert_hides(value: &impl Debug, secret: &[u8]) {
    assert!(secret.len() >= 8, "too short to look for");
    if let Some(leak) = leak(&format!("{value:?}"), secret) {
        panic!("{leak} shows in {value:?}");
    }
}

fn leak(shown: &str, secret: &[u8]) -> Option<String> {
    let shown = shown.to_lowercase();
    secret.windows(8).find_map(|window| {
        let word: [u8; 8] = window.try_into().unwrap();
        let (be, le) = (u64::from_be_bytes(word), u64::from_le_bytes(word));
        let items = |list: String| list[1..list.len() - 1].to_string();
        [
            items(format!("{word:?}")),
            items(format!("{word:x?}")),
            items(format!("{word:02x?}")),
            format!("{be:016x}"),
            format!("{le:016x}"),
            be.to_string(),
            le.to_string(),
        ]
        .into_iter()
        .find(|form| shown.contains(form))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_each_form_of_a_leak() {
        // Bytes below 16 print differently as `x` and `02x`.
        let secret: [u8; 16] = core::array::from_fn(|i| 0x08 + i as u8);
        let word = u64::from_le_bytes(secret[4..12].try_into().unwrap());
        for shown in [
            format!("Key({secret:?})"),
            format!("Key({secret:x?})"),
            format!("Key({secret:02X?})"),
            format!("{:X}", u128::from_be_bytes(secret)),
            format!("{word}"),
            format!("{word:#x}"),
        ] {
            assert!(leak(&shown, &secret).is_some(), "{shown}");
        }
        assert_eq!(
            leak(&format!("Key {{ public: {:?}, .. }}", [1; 32]), &secret),
            None
        );
    }
}
