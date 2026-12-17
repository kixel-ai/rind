// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[path = "../rind/build.rs"]
mod rind_build;

fn main() {
    println!("cargo::rerun-if-changed=../rind/build.rs");
    rind_build::main();
}
