//! PEM for the targets of adapters that read private keys from it.

use base64ct::{Base64, Encoding};
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary};

use crate::edit::Edit;
use crate::fixtures::Material;

/// The labels rustls-pki-types and `pem` give private keys, and two others.
const LABELS: [&str; 5] = [
    "PRIVATE KEY",
    "RSA PRIVATE KEY",
    "EC PRIVATE KEY",
    "CERTIFICATE",
    "PUBLIC KEY",
];

/// PEM text: arbitrary, or sections holding key bytes, edited.
#[derive(Arbitrary, Debug)]
pub enum Text {
    Raw(Vec<u8>),
    Sections(Vec<Section>, Edit),
}

/// One key in PEM.
#[derive(Arbitrary, Debug)]
pub struct Section {
    key: Material,
    begin: u8,
    /// The END label, or BEGIN's.
    end: Option<u8>,
    /// Text before the BEGIN line, and before the base64, such as headers.
    before: Vec<u8>,
    headers: Vec<u8>,
    /// The base64's line length, less one.
    width: u8,
    eol: Eol,
    unpadded: bool,
}

#[derive(Arbitrary, Debug)]
enum Eol {
    Lf,
    Crlf,
    Cr,
    /// A space, and then a line feed.
    Space,
    None,
}

/// The most sections written.
const MAX_SECTIONS: usize = 3;

impl Text {
    pub fn bytes(&self) -> Vec<u8> {
        match self {
            Self::Raw(bytes) => bytes.clone(),
            Self::Sections(sections, edit) => {
                let sections = sections.iter().take(MAX_SECTIONS).map(Section::bytes);
                let mut text = sections.collect::<Vec<_>>().concat();
                edit.apply(&mut text);
                text
            }
        }
    }
}

impl Section {
    fn bytes(&self) -> Vec<u8> {
        let eol: &[u8] = match self.eol {
            Eol::Lf => b"\n",
            Eol::Crlf => b"\r\n",
            Eol::Cr => b"\r",
            Eol::Space => b" \n",
            Eol::None => b"",
        };
        let label = |index: u8| LABELS[usize::from(index) % LABELS.len()].as_bytes();
        let base64 = Base64::encode_string(&self.key.bytes());
        let base64 = match self.unpadded {
            true => base64.trim_end_matches('='),
            false => &base64,
        };
        let mut text = [
            &self.before,
            &b"-----BEGIN "[..],
            label(self.begin),
            b"-----",
            eol,
            &self.headers,
        ]
        .concat();
        for line in base64.as_bytes().chunks(usize::from(self.width) + 1) {
            text.extend([line, eol].concat());
        }
        let end = label(self.end.unwrap_or(self.begin));
        text.extend([&b"-----END "[..], end, b"-----", eol].concat());
        text
    }
}
