//! rind's private helpers that a Lean hand model stands for, compiled here from
//! rind's own files, so the models are compared with the code they quote. The
//! module is called `low` for the helpers visible only `in crate::low`.

#[path = "../../../rind/src/low/generic/poly1305_32_words.rs"]
mod poly1305_32_words;

/// The words of a whole number of aligned ones, which `words` casts.
pub(crate) fn poly1305_words(bytes: &[u8]) -> Option<&[u32]> {
    poly1305_32_words::aligned(bytes)
}
