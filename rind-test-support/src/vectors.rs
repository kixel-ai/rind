// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Readers for the vector files under the workspace's `thirdparty/`, most of
//! them committed as `<name>.zst`.

use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};

use ruzstd::decoding::{FrameDecoder, StreamingDecoder};

pub mod file_test;

/// A zstd-compressed file, decompressed as it is read.
pub type Zst = BufReader<StreamingDecoder<BufReader<File>, FrameDecoder>>;

/// The absolute path of `name` under `thirdparty/`, so the tests run from any
/// directory, as the iOS simulator's do.
fn thirdparty(name: &str) -> PathBuf {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    workspace.join("thirdparty").join(name)
}

fn decompress(path: &Path) -> Zst {
    let file = File::open(path).unwrap_or_else(|e| panic!("cannot open {}: {e}", path.display()));
    let decoder = StreamingDecoder::new(BufReader::new(file))
        .unwrap_or_else(|e| panic!("cannot decode {}: {e}", path.display()));
    BufReader::new(decoder)
}

/// Opens the vector file `name` under `thirdparty/`, which is committed as
/// `<name>.zst`.
pub fn open_zst(name: &str) -> Zst {
    decompress(&thirdparty(&format!("{name}.zst")))
}

/// Reads the vector file at `path`, decompressing `<path>.zst` when present.
pub fn read_vector_bytes(path: &Path) -> Vec<u8> {
    let mut zst = path.as_os_str().to_os_string();
    zst.push(".zst");
    let zst = Path::new(&zst);
    if !zst.exists() {
        return std::fs::read(path)
            .unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
    }
    let mut out = Vec::new();
    decompress(zst)
        .read_to_end(&mut out)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", zst.display()));
    out
}

/// Reads the UTF-8 vector file at `path`, decompressing `<path>.zst` when
/// present.
pub fn read_vector_string(path: &Path) -> String {
    String::from_utf8(read_vector_bytes(path))
        .unwrap_or_else(|e| panic!("{} is not UTF-8: {e}", path.display()))
}

/// A DER element of `tag` holding `body`.
pub fn der(tag: u8, body: &[u8]) -> Vec<u8> {
    let len = match body.len() {
        len @ 0..=0x7f => vec![len as u8],
        len @ 0x80..=0xff => vec![0x81, len as u8],
        len => [&[0x82][..], &u16::try_from(len).unwrap().to_be_bytes()].concat(),
    };
    [&[tag][..], &len, body].concat()
}

pub trait CavpSink {
    fn on_meta(&mut self, meta: &str);
    fn on_value(&mut self, name: &str, value: Value<'_>);
}

#[derive(Debug)]
pub struct Value<'a>(&'a str);

impl Value<'_> {
    pub fn bytes(&self) -> Vec<u8> {
        if self.0.len().is_multiple_of(2) {
            return hex::decode(self.0).unwrap();
        }
        let mut buf = self.0.to_string();
        buf.insert(0, '0');
        hex::decode(buf).unwrap()
    }

    pub fn int(&self) -> u64 {
        self.str().parse::<u64>().unwrap()
    }

    pub fn str(&self) -> &str {
        self.0
    }
}

/// Feeds `sink` the CAVP vector file `name` under `thirdparty/`.
pub fn process_cavp(name: &str, sink: &mut dyn CavpSink) {
    for line in open_zst(name).lines() {
        let line = line.unwrap();
        // Some of NIST's files end their lines with CRLF.
        let line = line.strip_suffix('\r').unwrap_or(&line);

        match line.chars().next() {
            Some('[') => {
                let right = line.rfind(']').expect("missing ] for meta");
                sink.on_meta(&line[1..right]);
                continue;
            }
            Some('#') => {
                println!("{line}");
                continue;
            }
            None => continue,
            _ => {}
        };

        if let Some(equal_idx) = line.find(" = ") {
            let name = &line[..equal_idx];
            let value = &line[equal_idx + 3..];

            sink.on_value(name, Value(value));
        } else {
            sink.on_value(line, Value(""));
        }
    }
}

/// Reads every test from the Wycheproof vector file `name`.
pub fn wycheproof<T: serde::de::DeserializeOwned>(name: &str) -> Vec<T> {
    #[derive(serde::Deserialize)]
    struct TestGroup<T> {
        tests: Vec<T>,
    }

    let tests: Vec<T> = wycheproof_groups::<TestGroup<T>>(name)
        .into_iter()
        .flat_map(|g| g.tests)
        .collect();
    assert!(!tests.is_empty(), "{name} has no tests");
    tests
}

/// Reads every test group from the Wycheproof vector file `name`, for tests
/// that need a group's fields.
pub fn wycheproof_groups<G: serde::de::DeserializeOwned>(name: &str) -> Vec<G> {
    #[derive(serde::Deserialize)]
    struct TestFile<G> {
        #[serde(rename = "testGroups")]
        groups: Vec<G>,
    }

    let file = open_zst(&format!("vectors/wycheproof/testvectors_v1/{name}"));
    let file: TestFile<G> =
        serde_json::from_reader(file).unwrap_or_else(|e| panic!("invalid JSON in {name}: {e}"));
    assert!(!file.groups.is_empty(), "{name} has no test groups");
    file.groups
}

/// Reads the test groups of the ACVP vector set `name`, which
/// `admin/sync-acvp` trims to the groups rind runs.
pub fn acvp(name: &str) -> Vec<serde_json::Value> {
    #[derive(serde::Deserialize)]
    struct VectorSet {
        #[serde(rename = "testGroups")]
        groups: Vec<serde_json::Value>,
    }

    let set: VectorSet = serde_json::from_reader(open_zst(&format!("acvp/{name}.json")))
        .unwrap_or_else(|e| panic!("invalid JSON in {name}: {e}"));
    assert!(!set.groups.is_empty(), "{name} has no test groups");
    set.groups
}

/// Typed access to an ACVP test group's or test's fields, which panics on a
/// missing or mistyped field.
pub trait Acvp {
    /// The tests of this group.
    fn tests(&self) -> &[serde_json::Value];
    /// The hex field `name`, decoded.
    fn hex(&self, name: &str) -> Vec<u8>;
    /// The integer field `name`, which ACVP writes as a number or a string,
    /// and which must fit in a `usize`.
    fn int(&self, name: &str) -> usize;
    /// The string field `name`.
    fn str(&self, name: &str) -> &str;
    /// The boolean field `name`.
    fn flag(&self, name: &str) -> bool;
}

impl Acvp for serde_json::Value {
    fn tests(&self) -> &[serde_json::Value] {
        self["tests"].as_array().expect("group has no tests")
    }

    fn hex(&self, name: &str) -> Vec<u8> {
        hex::decode(self.str(name)).unwrap_or_else(|_| panic!("{name} is not hex"))
    }

    fn int(&self, name: &str) -> usize {
        match &self[name] {
            Self::Number(n) => n.as_u64().and_then(|n| usize::try_from(n).ok()),
            Self::String(s) => s.parse().ok(),
            _ => None,
        }
        .unwrap_or_else(|| panic!("{name} is not an integer"))
    }

    fn str(&self, name: &str) -> &str {
        self[name]
            .as_str()
            .unwrap_or_else(|| panic!("{name} is not a string"))
    }

    fn flag(&self, name: &str) -> bool {
        self[name]
            .as_bool()
            .unwrap_or_else(|| panic!("{name} is not a boolean"))
    }
}

/// A Wycheproof test's expected result.
#[derive(Clone, Copy, Debug, PartialEq, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ExpectedResult {
    Valid,
    Invalid,
    Acceptable,
}

/// Opens `name` in C2SP's CCTV vectors.
pub fn cctv(name: &str) -> Zst {
    open_zst(&format!("vectors/cctv/{name}"))
}
