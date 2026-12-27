#![no_main]

//! One primitive per input. The selector prefixes the original target's
//! structured input so saved corpora can be reused (sh/fuzz-corpus.sh).

use libfuzzer_sys::arbitrary::{Arbitrary, Unstructured};
use libfuzzer_sys::{Corpus, fuzz_target};

mod aead;
mod aes_cbc;
mod aes_oracle;
mod argon2;
mod cipher;
mod edit;
mod hkdf;
mod key_wrap;
mod legacy;
mod pbkdf2;
mod sealer;
mod sha2;
mod sha3;
mod xchacha;
mod xwing;

fuzz_target!(|data: &[u8]| -> Corpus {
    let Some((&selector, bytes)) = data.split_first() else {
        return Corpus::Reject;
    };
    match selector % 13 {
        0 => run(bytes, sha2::check),
        1 => run(bytes, sha3::check),
        2 => run(bytes, hkdf::check),
        3 => run(bytes, pbkdf2::check),
        4 => run(bytes, legacy::check),
        5 => run(bytes, aes_cbc::check),
        6 => run(bytes, key_wrap::check),
        7 => run(bytes, xchacha::check),
        8 => run(bytes, sealer::check),
        9 => run(bytes, cipher::check),
        10 => run(bytes, aead::check),
        11 => run(bytes, xwing::check),
        _ => run(bytes, argon2::check),
    }
});

// Match fuzz_target!'s typed decoder, including its minimum input length.
fn run<'a, T: Arbitrary<'a>>(bytes: &'a [u8], check: fn(T)) -> Corpus {
    if bytes.len() < T::size_hint(0).0 {
        return Corpus::Reject;
    }
    let Ok(input) = T::arbitrary_take_rest(Unstructured::new(bytes)) else {
        return Corpus::Reject;
    };
    check(input);
    Corpus::Keep
}
