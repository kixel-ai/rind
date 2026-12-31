use super::{Document, ED25519, MAX_LEN, P256, P384};

/// The templates write what rind's own encoder does. The documents hold private
/// keys, so `==` would branch on a secret under `admin/ctgrind`.
#[test]
#[cfg(feature = "alloc")]
fn documents_match_rind() {
    use rind::ecdsa::sign::{P256_SHA256_ASN1, P384_SHA384_ASN1};

    for (algorithm, template) in [(&P256_SHA256_ASN1, &P256), (&P384_SHA384_ASN1, &P384)] {
        let key = rind::ecdsa::KeyPair::generate(algorithm).unwrap();
        let document = Document::new(
            template,
            key.to_scalar().as_ref(),
            key.public_key().as_ref(),
        );
        rind::constant_time::verify(document.as_ref(), key.to_pkcs8().as_ref()).unwrap();
    }

    let key = rind::ed25519::KeyPair::generate().unwrap();
    let document = Document::new(&ED25519, key.to_seed().as_ref(), key.public_key().as_ref());
    rind::constant_time::verify(document.as_ref(), key.to_pkcs8().as_ref()).unwrap();
}

/// Each template's lengths agree with its document's.
#[test]
fn documents_have_ring_lengths() {
    for (template, private_key, public_key, len) in [
        (&ED25519, 32, 32, 83),
        (&P256, 32, 65, 138),
        (&P384, 48, 97, MAX_LEN),
    ] {
        let document = Document::new(template, &[1; 48][..private_key], &[2; 97][..public_key]);
        assert_eq!(document.as_ref().len(), len);
    }
}
