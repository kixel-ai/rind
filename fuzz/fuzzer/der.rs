//! Just enough DER to tell the shapes of input rind refuses by design.

// Each target uses some of these.
#![allow(dead_code)]

/// The DER element starting `input`: its tag, its contents, and the bytes
/// after it.
pub fn element(input: &[u8]) -> Option<(u8, &[u8], &[u8])> {
    let (&tag, rest) = input.split_first()?;
    let (&first, rest) = rest.split_first()?;
    let (len, rest) = match first {
        0..=0x7f => (usize::from(first), rest),
        0x81..=0x84 => {
            let (len, rest) = rest.split_at_checked(usize::from(first & 0x7f))?;
            let len = len.iter().fold(0, |len, &b| len << 8 | usize::from(b));
            (len, rest)
        }
        _ => return None,
    };
    let (contents, rest) = rest.split_at_checked(len)?;
    Some((tag, contents, rest))
}

/// The tags and contents of the DER elements in `contents`, up to the first
/// that does not parse.
pub fn elements(mut contents: &[u8]) -> impl Iterator<Item = (u8, &[u8])> {
    std::iter::from_fn(move || {
        let (tag, inner, rest) = element(contents)?;
        contents = rest;
        Some((tag, inner))
    })
}

/// The contents of the sequence starting `input`.
pub fn sequence(input: &[u8]) -> Option<&[u8]> {
    element(input).and_then(|(tag, contents, _)| (tag == 0x30).then_some(contents))
}

/// Whether bytes follow the DER element starting `input`, which aws-lc-rs
/// ignores and rind refuses as malformed.
pub fn trailing(input: &[u8]) -> bool {
    element(input).is_some_and(|(_, _, rest)| !rest.is_empty())
}

/// Whether `input` is shaped like a `SubjectPublicKeyInfo`: a sequence whose
/// first element is a sequence, the algorithm identifier. aws-lc-rs takes one
/// wherever it takes a public key, and rind only an RSA key's.
pub fn spki(input: &[u8]) -> bool {
    sequence(input).is_some_and(|contents| contents.first() == Some(&0x30))
}

/// As [`trailing`], of a public key that may be raw bytes instead, whose first
/// two can pass for a tag and a length: only a `SubjectPublicKeyInfo` counts.
pub fn trailing_spki(input: &[u8]) -> bool {
    spki(input) && trailing(input)
}

/// Whether `input` is a `SubjectPublicKeyInfo` whose algorithm identifier
/// holds more after its object identifier than the `NULL` parameters or
/// none. aws-lc ignores whatever follows it, and rind refuses it.
pub fn spki_parameters(input: &[u8]) -> bool {
    sequence(input)
        .and_then(sequence)
        .and_then(element)
        .is_some_and(|(_, _, parameters)| !matches!(parameters, [] | [0x05, 0x00]))
}

/// As [`spki_parameters`], of an RSA key alone, by any of its names: an
/// `rsaEncryption`, `id-RSAES-OAEP`, or `id-ea-rsa` one.
pub fn rsa_spki_parameters(input: &[u8]) -> bool {
    const ID_EA_RSA: &[u8] = &[0x55, 0x08, 0x01, 0x01];
    spki_parameters(input)
        && (matches!(pkcs1_spki(input), Some(0x01 | 0x07)) || spki_oid(input) == Some(ID_EA_RSA))
}

/// Whether `input` is a `SubjectPublicKeyInfo` that restricts its RSA key to
/// PSS, an `id-RSASSA-PSS` one, whatever its parameters.
pub fn pss_spki(input: &[u8]) -> bool {
    pkcs1_spki(input) == Some(0x0a)
}

/// The last arc of the PKCS#1 object identifier that names a
/// `SubjectPublicKeyInfo`'s algorithm.
fn pkcs1_spki(input: &[u8]) -> Option<u8> {
    const PKCS1: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01];
    match spki_oid(input)?.strip_prefix(PKCS1)? {
        &[arc] => Some(arc),
        _ => None,
    }
}

/// The object identifier of a `SubjectPublicKeyInfo`'s algorithm.
fn spki_oid(input: &[u8]) -> Option<&[u8]> {
    spki_algorithm(input).map(|(oid, _)| oid)
}

/// The object identifier and parameters of a `SubjectPublicKeyInfo`'s
/// algorithm.
pub fn spki_algorithm(input: &[u8]) -> Option<(&[u8], &[u8])> {
    let (tag, oid, parameters) = element(sequence(sequence(input)?)?)?;
    (tag == 0x06).then_some((oid, parameters))
}

/// Whether the `SubjectPublicKeyInfo` `input` gives its curve's parameters
/// in place of its name, which aws-lc-rs takes for a curve it knows. See
/// [`refused_private`] for a private key's.
pub fn spki_explicit_curve(input: &[u8]) -> bool {
    spki_algorithm(input).is_some_and(|(_, parameters)| parameters.first() == Some(&0x30))
}

/// Whether `key`, a PKCS#8 document or a `SubjectPublicKeyInfo`, names DSA,
/// or Diffie-Hellman by PKCS#3's name, the one aws-lc reads.
pub fn dsa_or_dh(key: &[u8]) -> bool {
    const DSA: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x38, 0x04, 0x01];
    const DH: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x03, 0x01];
    let pkcs8_oid = || {
        let (0x30, algorithm) = elements(sequence(key)?).nth(1)? else {
            return None;
        };
        let (tag, oid, _) = element(algorithm)?;
        (tag == 0x06).then_some(oid)
    };
    matches!(spki_oid(key).or_else(pkcs8_oid), Some(DSA | DH))
}

/// An ECDSA signature as `r || s`, each `len` bytes, from its algorithm's
/// encoding: a DER one's two integers when `der`, else a fixed-width one as
/// it is, or `None` if it is malformed. A DER signature can be `2 * len`
/// bytes too, so the length cannot tell them apart.
pub fn fixed_width(signature: &[u8], len: usize, der: bool) -> Option<Vec<u8>> {
    if !der {
        return (signature.len() == 2 * len).then(|| signature.to_vec());
    }
    let (0x30, body, []) = element(signature)? else {
        return None;
    };
    // Exactly two non-negative INTEGERs fill the body.
    let mut fixed = Vec::with_capacity(2 * len);
    let mut rest = body;
    for _ in 0..2 {
        let (0x02, int @ [first, ..], after) = element(rest)? else {
            return None;
        };
        if first & 0x80 != 0 {
            return None;
        }
        let int = &int[int.iter().take_while(|&&b| b == 0).count()..];
        if int.len() > len {
            return None;
        }
        fixed.extend(std::iter::repeat_n(0, len - int.len()));
        fixed.extend_from_slice(int);
        rest = after;
    }
    rest.is_empty().then_some(fixed)
}

/// The `subjectPublicKey` of a `SubjectPublicKeyInfo`, the BIT STRING's
/// bytes, whatever its algorithm identifier's parameters.
pub fn spki_key(input: &[u8]) -> Option<&[u8]> {
    let mut elements = elements(sequence(input)?);
    let (0x30, _) = elements.next()? else {
        return None;
    };
    let (0x03, [0, key @ ..]) = elements.next()? else {
        return None;
    };
    Some(key)
}

/// `point`, or the uncompressed point an X9.62 hybrid one carries, if its
/// prefix agrees with `y`'s parity. No oracle parses a hybrid point.
pub fn unhybrid(point: &[u8]) -> std::borrow::Cow<'_, [u8]> {
    match (point.first(), point.last()) {
        (Some(&prefix @ (0x06 | 0x07)), Some(&y)) if y & 1 == prefix & 1 => {
            [&[0x04][..], &point[1..]].concat().into()
        }
        _ => point.into(),
    }
}

/// The DER encoding of a fixed-width ECDSA signature, or `None` if it is not
/// `2 * len` bytes.
pub fn asn1(signature: &[u8], len: usize) -> Option<Vec<u8>> {
    if signature.len() != 2 * len {
        return None;
    }
    let mut body = Vec::new();
    for int in signature.chunks(len) {
        let int = &int[int.iter().take_while(|&&b| b == 0).count()..];
        // A zero is one zero byte, and a set high bit needs one before it.
        let pad = int.first().is_none_or(|&first| first & 0x80 != 0);
        body.extend([0x02, (int.len() + usize::from(pad)) as u8]);
        body.extend(pad.then_some(0));
        body.extend(int);
    }
    Some(encode(0x30, &body))
}

/// The DER element of `tag` and `contents`, up to 65535 bytes.
pub fn encode(tag: u8, contents: &[u8]) -> Vec<u8> {
    let len = u16::try_from(contents.len()).unwrap();
    let [high, low] = len.to_be_bytes();
    let header = match len {
        0..=0x7f => vec![tag, low],
        0x80..=0xff => vec![tag, 0x81, low],
        _ => vec![tag, 0x82, high, low],
    };
    [&header, contents].concat()
}

/// Whether rind refuses a private key by design that aws-lc loads: one with
/// bytes after it, or a curve given by explicit parameters.
pub fn refused_private(key: &[u8]) -> bool {
    trailing(key) || explicit_curve(key)
}

/// Whether a PKCS#8 or SEC1 `key` gives its curve's parameters, a sequence,
/// where a named curve is an object identifier. A PKCS#8 key may give them in
/// its algorithm identifier, or in the SEC1 key it holds.
fn explicit_curve(key: &[u8]) -> bool {
    let Some(fields) = sequence(key) else {
        return false;
    };
    let sequence_first = |(_, parameters)| {
        elements(parameters)
            .next()
            .is_some_and(|(tag, _)| tag == 0x30)
    };
    match elements(fields).nth(1) {
        Some((0x30, algorithm)) => {
            elements(algorithm)
                .nth(1)
                .is_some_and(|(tag, _)| tag == 0x30)
                || elements(fields)
                    .nth(2)
                    .is_some_and(|(_, inner)| explicit_curve(inner))
        }
        _ => elements(fields)
            .find(|(tag, _)| *tag == 0xa0)
            .is_some_and(sequence_first),
    }
}
