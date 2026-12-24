//! Compiles rind's files over `src/sync.rs`. The cfg is not loom's own, which
//! a crate testing itself with loom sets for every dependency, rind included.

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rustc-check-cfg=cfg(rind_loom)");
    println!("cargo::rustc-cfg=rind_loom");
}
