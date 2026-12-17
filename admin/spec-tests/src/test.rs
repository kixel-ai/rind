#[test]
fn panic_replies_require_a_registered_core_model() {
    let model = "core.num.Usize.div_ceil";
    assert!(super::valid_reply(model, "panic"));
    assert!(!super::valid_reply(model, "panic 0"));
    assert!(!super::valid_reply("core.unregistered", "panic"));
    assert!(!super::valid_reply("hmac", "panic"));
}

/// Every group has a nightly job.
#[test]
fn workflow_runs_every_group() {
    let path = std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap())
        .join("../../.github/workflows/prove.yml");
    let workflow = std::fs::read_to_string(path).unwrap();
    let line = workflow
        .lines()
        .find_map(|l| l.trim().strip_prefix("group: ["))
        .expect("prove.yml's spec-tests job has no `group: [...]` matrix axis");
    let mut groups: Vec<_> = line.trim_end_matches(']').split(", ").collect();
    assert!(workflow.contains("  model-check:\n"));
    assert!(workflow.contains("admin/prove model-check"));
    groups.push("models");
    assert_eq!(groups, super::GROUPS);
}

#[test]
fn vector_loader_reads_compressed_and_plain_files() {
    let vectors = std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap())
        .join("../../thirdparty/vectors");
    for rel in [
        "wycheproof/testvectors_v1/ed25519_test.json",
        "../acvp/EDDSA-SigVer-1.0.json",
        "../cavp-sha1/SHA1ShortMsg.rsp",
        "cavp/ecdh/KAS_ECC_CDH_PrimitiveTest.txt",
        "rfc9180/test-vectors.json",
        "hpke-pq/test-vectors.json",
        "rfc6979/rfc6979.txt",
        "xwing/spec/test-vectors.json",
        "cctv/ed25519/ed25519vectors.json",
        // Uncompressed files still read directly.
        "cctv/RFC6979/README.md",
        "../../rind-ring/tests/ring/rsa_pss_sign_tests.txt",
    ] {
        let text = super::cases::read_vector_string(&vectors.join(rel));
        assert!(!text.is_empty(), "{rel} decoded empty");
    }
    // Preserve NIST's CRLF line endings inside compressed CAVP SHA-1 vectors.
    let sha1 = super::cases::read_vector_string(&vectors.join("../cavp-sha1/SHA1ShortMsg.rsp"));
    assert!(sha1.contains("\r\n"), "CAVP SHA-1 lost CRLF line endings");
}
