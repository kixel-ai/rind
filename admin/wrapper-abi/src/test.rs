// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

#[test]
fn operands_and_comments() {
    let source = r#"unsafe fn f(a: &mut [u64; 8], b: &[u8]) -> usize {
        unsafe { core::arch::asm!("// {},", in("rsi") b.len(), inout("rdi") a.as_mut_ptr() => _, out("rax") n, options(nostack)) };
        n
    }"#;
    let module = manifest("x86_64", source).unwrap();
    let f = &module["functions"]["f"];
    assert_eq!(f["params"][0]["mutability"], "mut");
    assert_eq!(f["params"][0]["len_expr"], "8");
    assert_eq!(f["params"][1]["len_expr"], "b.len()");
    assert_eq!(f["ret"], "usize");
    assert_eq!(f["blocks"][0]["clobbers"], json!(["rdi", "rax"]));
    assert_eq!(f["blocks"][0]["operands"][0]["input"], "b.len()");
    assert_eq!(f["blocks"][0]["operands"][2]["output"], "n");
    let edited = source
        .replace("unsafe fn", "/// documentation\nunsafe\nfn")
        .replace("b.len()", "b /* ) */ . len ( )")
        .replace("8]", "8 ]");
    assert_eq!(manifest("x86_64", &edited).unwrap(), module);
}

#[test]
fn foreign_call() {
    let m = manifest(
        "aarch64",
        r#"unsafe extern "C" { fn g(x: *const u8, n: usize) -> i32; }
        fn f(x: &[u8]) { unsafe { asm_call!(unsafe extern "C" g(x.as_ptr(), n(x, 8),)) } }"#,
    )
    .unwrap();
    assert_eq!(
        m["functions"]["f"]["calls"][0]["registers"],
        json!(["x0", "x1"])
    );
    assert_eq!(m["functions"]["g"]["calling_conv"], "C");
    assert_eq!(m["functions"]["g"]["params"][0]["mutability"], "*const");
    assert_eq!(
        m["functions"]["f"]["calls"][0]["args"],
        json!(["x.as_ptr()", "n(x,8)"])
    );
}

#[test]
fn sysv_seventh_argument() {
    let m = manifest(
        "x86_64",
        r#"fn f() { unsafe { asm_call!(unsafe extern "sysv64" g(a,b,c,d,e,f,g)) } }"#,
    )
    .unwrap();
    let call = &m["functions"]["f"]["calls"][0];
    assert_eq!(
        call["registers"],
        json!(["rdi", "rsi", "rdx", "rcx", "r8", "r9"])
    );
    assert_eq!(call["stack_offsets"], json!([8]));
}
