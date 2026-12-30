//! DER helpers shared by the adapter's refusal checks.

/// The bit length of a big-endian magnitude without leading zero bytes.
pub(crate) fn bits(magnitude: &[u8]) -> usize {
    magnitude.len().saturating_mul(8).saturating_sub(
        magnitude
            .first()
            .map_or(8, |top| top.leading_zeros() as usize),
    )
}
