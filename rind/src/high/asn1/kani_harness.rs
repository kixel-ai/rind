// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Kani's bounded proofs that the DER reader neither panics, overflows, nor
//! indexes out of bounds on any input up to each harness's bound, checked on
//! the compiled MIR by `sh/kani.sh`. They supplement the unbounded Lean
//! `PanicFree` theorems (proofs/README.md, "Panic freedom") and replace none:
//! a bound says nothing of a longer input.
//!
//! Each input is every subslice, of every length and value, of a symbolic
//! array of the stated length. Each unwind bound covers every loop that input
//! can run, which Kani's unwinding assertions check. A loop that walks a whole
//! input takes one more unwinding than its length to see it has ended, so a
//! harness's bound is its array's length plus one. Kani has not confirmed
//! these bounds yet (`sh/kani.sh` runs only in its own shell); an unwinding
//! assertion that fails there means a bound is still short.

use super::{Any, Error, Integer, ObjectId, Parser, Tag, Type, oid, same_any};

/// The length reader, over every input up to 4 bytes, which holds every form
/// it takes or refuses: short, `0x81`, `0x82`, and longer. A length it
/// returns fits two bytes.
#[kani::proof]
fn take_len_never_panics() {
    let input: [u8; 4] = kani::any();
    if let Ok(len) = Parser::new(kani::slice::any_slice_of_array(&input)).take_len() {
        assert!(len <= 0xffff);
    }
}

/// One element, over every input up to 8 bytes: a tag, a length of up to three
/// bytes, and a body of up to seven. Its header, body, and what it leaves
/// make up its input.
#[kani::proof]
fn take_splits_its_input() {
    let input: [u8; 8] = kani::any();
    let input = kani::slice::any_slice_of_array(&input);
    let mut parser = Parser::new(input);
    if let Ok((_, body)) = parser.take(Tag(kani::any())) {
        assert!(body.len() + parser.left() + 2 <= input.len());
    }
}

/// Kani's own check, run with the harnesses above, that it catches this
/// class of fault at this bound: a copy of `take` without its bounds check,
/// as a broken parser would trust a length past its input, must fail over
/// `take_splits_its_input`'s input and bound. It runs a copy, not `take`, so
/// it does not show that harness non-vacuous; the copy must be kept in step
/// with `take` by reading.
#[kani::proof]
#[kani::should_panic]
fn planted_out_of_bounds_is_caught() {
    let input: [u8; 8] = kani::any();
    let mut parser = Parser::new(kani::slice::any_slice_of_array(&input));
    let _ = planted_take(&mut parser, Tag(kani::any()));
}

/// `Parser::take` with the check of its length against the input removed.
fn planted_take<'a>(parser: &mut Parser<'a>, want_tag: Tag) -> Result<&'a [u8], Error> {
    let tag = parser.one_byte()?;
    if !want_tag.acceptable(tag) {
        return Err(Error::UnexpectedTag);
    }
    let len = parser.take_len()?;
    let (body, rest) = parser.input.split_at(len);
    parser.input = rest;
    Ok(body)
}

/// An INTEGER, over every input up to 12 bytes: up to 10 content bytes, past
/// the 8 of a 64-bit `usize`, so `into_usize` refuses some. A value it
/// returns came from at most 8.
#[kani::proof]
#[kani::unwind(13)]
fn integer_never_panics() {
    let input: [u8; 12] = kani::any();
    if let Ok(integer) = Integer::from_bytes(kani::slice::any_slice_of_array(&input)) {
        let len = integer.as_bytes().len();
        if integer.into_usize().is_ok() {
            assert!(len <= (usize::BITS / 8) as usize);
        }
    }
}

/// An OBJECT IDENTIFIER, over every input up to 20 bytes: up to 18 content
/// bytes, past the 16 rind keeps, so the longest it takes and the shortest
/// it refuses are both in range. One it takes is compared with two of rind's.
#[kani::proof]
#[kani::unwind(21)]
fn object_id_never_panics() {
    let input: [u8; 20] = kani::any();
    if let Ok(id) = ObjectId::from_bytes(kani::slice::any_slice_of_array(&input)) {
        assert!(id.as_ref().len() <= ObjectId::MAX_LEN);
        let _ = id.is_one_of(&[&oid::id_ed25519, &oid::rsaEncryption]);
    }
}

/// Every primitive rind reads, NULL, INTEGER, OCTET STRING, BIT STRING, and
/// OBJECT IDENTIFIER, through the `ANY` that picks one by its tag, alone and
/// as an `OPTIONAL` that may be absent, over every input up to 20 bytes.
#[kani::proof]
#[kani::unwind(21)]
fn any_never_panics() {
    let input: [u8; 20] = kani::any();
    let input = kani::slice::any_slice_of_array(&input);
    let _ = Any::from_bytes(input);
    let _ = Option::<Any<'_>>::from_bytes(input);
}

/// `same_any`, through which the decoders compare parameters, against the
/// derived `==` it stands in for, over every pair of `OPTIONAL` `ANY`s from
/// inputs up to 10 bytes each.
#[kani::proof]
#[kani::unwind(18)]
fn same_any_is_eq() {
    let found: [u8; 10] = kani::any();
    let expected: [u8; 10] = kani::any();
    let found = Option::<Any<'_>>::from_bytes(kani::slice::any_slice_of_array(&found))
        .ok()
        .flatten();
    let expected = Option::<Any<'_>>::from_bytes(kani::slice::any_slice_of_array(&expected))
        .ok()
        .flatten();
    let equal = found == expected;
    let (back, same) = same_any(found.clone(), expected);
    assert_eq!(same, equal);
    assert_eq!(back, found);
}
