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
    // A function that says it returns `()` returns nothing.
    let unit = source
        .replace("-> usize", "-> ()")
        .replace("        n\n", "");
    let unit = manifest("x86_64", &unit).unwrap();
    assert_eq!(unit["functions"]["f"]["ret"], json!(null));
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

#[test]
fn functions_macros_write() {
    let rule = r#"macro_rules! kernel {
        ($asm:ident, $name:ident, $n:literal, [$($k:literal)*]) => {
            #[unsafe(naked)]
            unsafe extern "C" fn $asm(x: &[u8; $n]) { naked_asm!($("ldr", $k,)* $n) }
            fn $name(x: &[u8; $n]) { unsafe { asm_call!(unsafe extern "C" $asm(x)) } }
        };
    }"#;
    let functions = |source: &str| manifest("aarch64", source).unwrap()["functions"].clone();
    let all = functions(&format!(
        "{rule} kernel!(a_asm, a, 11, [1 2]); kernel!(b_asm, b, 13, [1]);"
    ));
    assert_eq!(all.as_object().unwrap().len(), 4);
    assert_eq!(all["b"]["params"][0]["ty"], "&[u8;13]");
    assert_eq!(all["b"]["calls"][0]["symbol"], "b_asm");
    assert_eq!(all["b_asm"]["attrs"], json!(["unsafe(naked)"]));

    // A parameter that takes any one token takes this one.
    let tree = rule.replace("$asm:ident", "$asm:tt") + "kernel!(a_asm, a, 11, []);";
    assert_eq!(functions(&tree)["a"]["calls"][0]["symbol"], "a_asm");

    // An expansion that repeats a function's name stays an error.
    let twice = functions(&format!("{rule} kernel!(a_asm, a, 11, []); fn a() {{}}"));
    assert_eq!(twice["a"], json!({"error": "ambiguous function"}));

    // A macro this cannot read whole writes nothing.
    for source in [
        "kernel!(a_asm, a, 11, []);".to_string(),
        format!("{rule} {rule} kernel!(a_asm, a, 11, []);"),
        format!("{rule} kernel!(a_asm, a, 11);"),
        format!("{rule} kernel!(a_asm, a, 11, [], 12);"),
        format!("{rule} kernel!(a_asm, a, N, []);"),
        format!("{rule} kernel!(a_asm; a, 11, []);"),
        format!("{rule} kernel!(a_asm, a, 11, ());"),
        rule.replace("};\n    }", "}; () => {}; }") + "kernel!(a_asm, a, 11, []);",
        rule.replace("$asm:ident", "$asm:path") + "kernel!(a_asm, a, 11, []);",
        rule.replace("fn $name(", "fn $other(") + "kernel!(a_asm, a, 11, []);",
    ] {
        assert_eq!(functions(&source), json!({}), "{source}");
    }
}

#[test]
fn repetitions_expand() {
    let rule = r#"macro_rules! routine {
        ($(#[$doc:meta])* $(@apple($section:literal))? $name:ident($($arg:ident: $ty:ty),*) $(, $table:ident = $sym:ident)*) => {
            $(#[$doc])*
            $(#[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))])?
            #[unsafe(naked)]
            unsafe extern "sysv64" fn $name($($arg: $ty),*) {
                naked_asm!(include_str!(concat!(stringify!($name), ".s")), $($table = sym $sym,)* options(att_syntax))
            }
        };
    }"#;
    let functions =
        |calls: &str| manifest("x86_64", &format!("{rule} {calls}")).unwrap()["functions"].clone();
    let all = functions(
        r#"routine!(/** One. */ @apple("one") one(r: *mut u64, a: *const [u64; 4]), mask = MASK, k = K);
        routine!(two());"#,
    );
    let one = &all["one"];
    assert_eq!(one["params"][0]["ty"], "*mut u64");
    assert_eq!(one["params"][1]["ty"], "*const[u64;4]");
    assert_eq!(
        one["attrs"],
        json!([
            r#"cfg_attr(target_vendor="apple",unsafe(link_section="one"))"#,
            "unsafe(naked)"
        ])
    );
    assert_eq!(
        one["body"][0],
        r#"naked_asm!(include_str!(concat!(stringify!(one),".s")),mask=sym MASK,k=sym K,options(att_syntax))"#
    );
    assert_eq!(all["two"]["params"], json!([]));
    assert_eq!(all["two"]["attrs"], json!(["unsafe(naked)"]));

    // A call the pattern does not match, and a body that repeats two names of
    // different lengths, write nothing.
    for call in [
        "routine!(one(r: *mut u64) mask = MASK);",
        "routine!(one(r: *mut u64), mask = 1);",
        r#"routine!(@apple("a") @apple("b") one());"#,
    ] {
        assert_eq!(functions(call), json!({}), "{call}");
    }
    let uneven = r#"macro_rules! m { ($($a:ident)*, $($b:ident)*) => { fn f($($a: $b),*) {} }; }"#;
    let functions =
        |call| manifest("x86_64", &format!("{uneven} {call}")).unwrap()["functions"].clone();
    assert_eq!(functions("m!(x y, A B);")["f"]["params"][1]["ty"], "B");
    assert_eq!(functions("m!(x y, A);"), json!({}));
}
