#[test]
fn panic_replies_require_a_registered_core_model() {
    let model = "core.num.Usize.div_ceil";
    assert!(super::valid_reply(model, "panic"));
    assert!(!super::valid_reply(model, "panic 0"));
    assert!(!super::valid_reply("core.unregistered", "panic"));
    assert!(!super::valid_reply("hmac", "panic"));
}

/// `prove.yml` runs each group, and no other: a group left out of its
/// matrix would never run.
#[test]
fn workflow_runs_every_group() {
    let path = std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap())
        .join("../../.github/workflows/prove.yml");
    let workflow = std::fs::read_to_string(path).unwrap();
    let line = workflow
        .lines()
        .find_map(|l| l.trim().strip_prefix("group: ["))
        .expect("prove.yml's spec-tests job has no `group: [...]` matrix axis");
    let groups: Vec<_> = line.trim_end_matches(']').split(", ").collect();
    assert_eq!(groups, super::GROUPS);
}
