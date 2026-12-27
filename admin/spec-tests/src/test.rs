use rind_test_support::vectors::read_vector_string;

#[test]
fn panic_replies_require_a_registered_core_model() {
    let model = "core.num.Usize.div_ceil";
    assert!(super::valid_reply(model, "panic"));
    assert!(!super::valid_reply(model, "panic 0"));
    assert!(!super::valid_reply("core.unregistered", "panic"));
    assert!(!super::valid_reply("hmac", "panic"));
}

/// Every group has a weekly job.
#[test]
fn workflow_runs_every_group() {
    // Cargo and admin/x86-cpu both run tests from the package directory.
    let workflow = std::fs::read_to_string("../../.github/workflows/prove.yml").unwrap();
    let jobs = [
        ("specs", "admin/prove spec-tests"),
        ("models", "admin/prove model-check"),
    ];
    assert_eq!(jobs.map(|(group, _)| group), super::GROUPS);
    for (group, command) in jobs {
        assert!(workflow.contains(command), "no job runs {group}");
    }
}

#[test]
fn vector_loader_reads_compressed_and_plain_files() {
    let vectors = std::path::Path::new("../../thirdparty/vectors");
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
        let text = read_vector_string(&vectors.join(rel));
        assert!(!text.is_empty(), "{rel} decoded empty");
    }
    // Preserve NIST's CRLF line endings inside compressed CAVP SHA-1 vectors.
    let sha1 = read_vector_string(&vectors.join("../cavp-sha1/SHA1ShortMsg.rsp"));
    assert!(sha1.contains("\r\n"), "CAVP SHA-1 lost CRLF line endings");
}
