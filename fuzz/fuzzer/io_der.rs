//! The DER readers ring and aws-lc-rs expose, which rind-ring and
//! rind-aws-lc-rs copy.

/// What each reader in `$c::io::der`, over `$untrusted`'s input, takes from
/// `$input`, and what it leaves unread.
macro_rules! read_der {
    ($c:ident, $untrusted:ident, $input:expr) => {{
        use $c::error::Unspecified;
        use $c::io::der::{self, Tag};
        use $untrusted::{Input, Reader};

        let input: &[u8] = $input;
        let bytes = |value: Input<'_>| value.as_slice_less_safe().to_vec();
        let element = |reader: &mut Reader<'_>| {
            let (tag, value) = der::read_tag_and_get_value(reader)?;
            Ok([&[tag][..], value.as_slice_less_safe()].concat())
        };
        let readers: [&dyn Fn(&mut Reader<'_>) -> Result<Vec<u8>, Unspecified>; 8] = [
            &element,
            &|reader| der::expect_tag_and_get_value(reader, Tag::Sequence).map(bytes),
            &|reader| der::expect_tag_and_get_value(reader, Tag::OctetString).map(bytes),
            &|reader| der::bit_string_with_no_unused_bits(reader).map(bytes),
            &|reader| der::small_nonnegative_integer(reader).map(|value| vec![value]),
            &|reader| {
                let value = der::positive_integer(reader)?;
                Ok(value.big_endian_without_leading_zero().to_vec())
            },
            // Whether the decoder reads all there is decides these.
            &|reader| der::nested(reader, Tag::Sequence, Unspecified, element),
            &|reader| {
                der::nested(reader, Tag::Sequence, Unspecified, |reader| {
                    let mut all = Vec::new();
                    while !reader.at_end() {
                        all.push(element(reader)?);
                    }
                    Ok(all.concat())
                })
            },
        ];
        readers.map(|read| {
            let mut reader = Reader::new(Input::from(input));
            let value = read(&mut reader).ok();
            (value, bytes(reader.read_bytes_to_end()))
        })
    }};
}
pub(crate) use read_der;
