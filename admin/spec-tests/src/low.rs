//! rind's private helpers that a Lean hand model stands for, compiled here from
//! rind's own files, so the models are compared with the code they quote. The
//! module is called `low` for the helpers visible only `in crate::low`.

#[expect(dead_code, reason = "only the compares have hand models")]
#[path = "../../../rind/src/low/portable/cpu.rs"]
mod cpu;
#[path = "../../../rind/src/low/generic/poly1305_32_words.rs"]
mod poly1305_32_words;

pub(crate) fn ct_compare_bytes(a: &[u8], b: &[u8]) -> u8 {
    cpu::ct_compare_bytes(a, b)
}

pub(crate) fn ct_compare_16(a: &[u8; 16], b: &[u8; 16]) -> usize {
    cpu::ct_compare_16(a, b)
}

/// The words of a whole number of aligned ones, which `words` casts.
pub(crate) fn poly1305_words(bytes: &[u8]) -> Option<&[u32]> {
    poly1305_32_words::aligned(bytes)
}
