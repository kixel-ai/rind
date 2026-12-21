use super::*;

#[test]
fn section_limit_counts_whitespace_across_lines() {
    let pem = b"-----BEGIN PRIVATE KEY-----\nAA \nAA\n-----END PRIVATE KEY-----";
    let mut base64 = Vec::new();
    assert!(matches!(
        next_section(&mut &pem[..], &mut base64, 5),
        Ok(Some((Kind::Pkcs8, 3)))
    ));
    assert!(matches!(
        next_section(&mut &pem[..], &mut base64, 4),
        Err("section too large")
    ));
}
