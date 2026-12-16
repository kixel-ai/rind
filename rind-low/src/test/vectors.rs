// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

/// Opens a zstd-compressed vector file at `path` for buffered reading.
pub(crate) fn open_zst(
    path: impl AsRef<Path>,
) -> BufReader<ruzstd::decoding::StreamingDecoder<BufReader<File>, ruzstd::decoding::FrameDecoder>>
{
    let path = path.as_ref();
    let file = File::open(path).unwrap_or_else(|e| panic!("cannot open {}: {e}", path.display()));
    let decoder = ruzstd::decoding::StreamingDecoder::new(BufReader::new(file))
        .unwrap_or_else(|e| panic!("cannot decode {}: {e}", path.display()));
    BufReader::new(decoder)
}

pub(crate) trait CavpSink {
    fn on_meta(&mut self, meta: &str);
    fn on_value(&mut self, name: &str, value: Value<'_>);
}

#[derive(Debug)]
pub(crate) struct Value<'a>(&'a str);

impl Value<'_> {
    pub(crate) fn bytes(&self) -> Vec<u8> {
        if self.0.len().is_multiple_of(2) {
            return hex::decode(self.0).unwrap();
        }
        let mut buf = self.0.to_string();
        buf.insert(0, '0');
        hex::decode(buf).unwrap()
    }

    pub(crate) fn int(&self) -> u64 {
        self.str().parse::<u64>().unwrap()
    }

    pub(crate) fn str(&self) -> &str {
        self.0
    }
}

/// Feeds `sink` the CAVP vector file at `filename`, relative to this crate's
/// directory, so the tests run from any directory, as the iOS simulator's do.
pub(crate) fn process_cavp(filename: impl AsRef<Path>, sink: &mut dyn CavpSink) {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("{}.zst", filename.as_ref().display()));
    for line in open_zst(&path).lines() {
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
pub(crate) fn wycheproof<T: serde::de::DeserializeOwned>(name: &str) -> Vec<T> {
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
pub(crate) fn wycheproof_groups<G: serde::de::DeserializeOwned>(name: &str) -> Vec<G> {
    #[derive(serde::Deserialize)]
    struct TestFile<G> {
        #[serde(rename = "testGroups")]
        groups: Vec<G>,
    }

    let path = format!(
        "{}/../thirdparty/vectors/wycheproof/testvectors_v1/{name}.zst",
        env!("CARGO_MANIFEST_DIR")
    );
    let file: TestFile<G> = serde_json::from_reader(open_zst(&path)).expect("invalid test JSON");
    assert!(!file.groups.is_empty(), "{path} has no test groups");
    file.groups
}

/// Reads the test groups of the ACVP vector set `name`, which
/// `admin/sync-acvp` trims to the groups rind runs.
pub(crate) fn acvp(name: &str) -> Vec<serde_json::Value> {
    #[derive(serde::Deserialize)]
    struct VectorSet {
        #[serde(rename = "testGroups")]
        groups: Vec<serde_json::Value>,
    }

    let path = format!(
        "{}/../thirdparty/acvp/{name}.json.zst",
        env!("CARGO_MANIFEST_DIR")
    );
    let set: VectorSet = serde_json::from_reader(open_zst(&path)).expect("invalid ACVP JSON");
    assert!(!set.groups.is_empty(), "{path} has no test groups");
    set.groups
}

/// Typed access to an ACVP test group's or test's fields, which panics on a
/// missing or mistyped field.
pub(crate) trait Acvp {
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
pub(crate) enum Expected {
    Valid,
    Invalid,
    Acceptable,
}

/// The path of `name` in C2SP's CCTV vectors.
pub(crate) fn cctv(name: &str) -> String {
    format!(
        "{}/../thirdparty/vectors/cctv/{name}",
        env!("CARGO_MANIFEST_DIR")
    )
}
