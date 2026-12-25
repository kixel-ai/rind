// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

/// Routines that need no harness call of their own, with why.
const EXEMPT: &[(&str, &str, &str)] = &[
    ("x86_64/aes_gcm_avx.rs", "gcm128_encrypt_opt", DISPATCHED),
    ("x86_64/aes_gcm_avx.rs", "gcm128_decrypt_opt", DISPATCHED),
    ("x86_64/aes_gcm_avx.rs", "gcm256_encrypt_opt", DISPATCHED),
    ("x86_64/aes_gcm_avx.rs", "gcm256_decrypt_opt", DISPATCHED),
    ("x86_64/rsa_ifma.rs", "crt_vg", DISPATCHED),
    ("x86_64/rsa_ifma.rs", "crt_vg512", DISPATCHED),
    (
        "aarch64/cpu.rs",
        "reads_dit",
        "a test, whose assembly only reads DIT",
    ),
    (
        "x86_64/sha1.rs",
        "finish_padded",
        "always inlined into `sha1_compress_padded_shaext`, whose harness call covers it",
    ),
    (
        "x86_64/sha256.rs",
        "finish_padded",
        "always inlined into `sha256_finish_shaext`, whose harness call covers it",
    ),
    (
        "arm/keccak1600_armv4.rs",
        "keccak_f1600_neon_regs",
        "an entry on registers that only `keccak_f1600_neon`, whose harness call covers it, reaches",
    ),
    (
        "x86_64/mlkem768_vg.rs",
        "vg_keccak_squeeze_scratch_avx512",
        "a test, which only VG's key generation calls, by its own convention",
    ),
];

const DISPATCHED: &str = "picked into a function pointer that `asm_call!` calls";

/// The name of each assembly routine in `text` that Rust calls: each
/// function holding `asm!` or `naked_asm!`, directly or through a macro
/// in `text`, and each declared in an `extern` block over `global_asm!`.
/// An internal entry, which only other assembly reaches through a `sym`
/// operand, is left out: its callers' harness calls cover it.
fn routines(text: &str) -> Vec<String> {
    let mut names = Vec::new();
    for (at, _) in text.match_indices("asm!(") {
        if !text[..at].ends_with("global_") {
            let fn_at = text[..at]
                .rfind("fn ")
                .expect("assembly outside a function");
            names.push(ident(&text[fn_at + 3..]));
        }
    }
    for (at, _) in text.match_indices("extern \"C\" {") {
        let block = &text[at..at + text[at..].find("\n}").unwrap()];
        for (fn_at, _) in block.match_indices("fn ") {
            names.push(ident(&block[fn_at + 3..]));
        }
    }

    // Each macro holding assembly defines the routine its invocations
    // name first; one invoking such a macro, each it lists.
    let macros: Vec<(String, &str)> = text
        .match_indices("macro_rules! ")
        .map(|(at, _)| {
            let rest = &text[at + 13..];
            (ident(rest), braced(rest))
        })
        .collect();
    let mut defining: Vec<(&str, bool)> = macros
        .iter()
        .filter(|(_, body)| body.contains("asm!("))
        .map(|(name, _)| (name.as_str(), false))
        .collect();
    for (name, body) in &macros {
        if !defining.iter().any(|(d, _)| d == name)
            && defining
                .iter()
                .any(|(d, _)| body.contains(&format!("{d}!")))
        {
            defining.push((name, true));
        }
    }
    for (name, lists) in defining {
        for args in invocations(text, name) {
            if lists {
                let list = &args[..args.find(')').unwrap()];
                names.extend(list.split(',').map(|name| ident(skip_trivia(name))));
            } else {
                names.push(ident(args.strip_prefix("fn ").unwrap_or(args)));
            }
        }
    }

    // A `global_asm!`'s `sym` operand names the routine it defines, not
    // an internal entry.
    let blocks: Vec<&str> = text
        .match_indices("asm!(")
        .filter(|&(at, _)| !text[..at].ends_with("global_"))
        .map(|(at, _)| parenthesized(&text[at + 4..]))
        .collect();
    names.retain(|name| {
        !name.is_empty()
            && !blocks.iter().any(|b| b.contains(&format!("sym {name}")))
            && !text.contains(&format!("{name} = {name}"))
    });
    names.sort();
    names.dedup();
    names
}

/// The name of each routine `text` passes to `call!` or `asm_call!`,
/// and the one each invocation of a macro names first where the macro
/// passes its first parameter, as `routines` reads such a macro.
fn harness_calls(text: &str) -> Vec<String> {
    let mut names: Vec<String> = text
        .match_indices("call!(")
        .map(|(at, _)| callee(&text[at + 6..]))
        .collect();
    for (at, _) in text.match_indices("macro_rules! ") {
        let rest = &text[at + 13..];
        let body = braced(rest);
        let matcher = body[body.find('{').unwrap() + 1..].trim_start();
        let Some(first) = matcher.strip_prefix("($").map(ident) else {
            continue;
        };
        let passes = body
            .match_indices("call!(")
            .any(|(at, _)| callee(&body[at + 6..]) == format!("${first}"));
        if passes {
            for args in invocations(text, &ident(rest)) {
                names.push(ident(args.strip_prefix("fn ").unwrap_or(args)));
            }
        }
    }
    names
}

/// The routine a `call!` or `asm_call!` names, from just past its
/// parenthesis: its path's last segment, `$`-prefixed where it is a macro
/// parameter.
fn callee(text: &str) -> String {
    let mut rest = text.trim_start();
    for prefix in ["unsafe ", "extern "] {
        rest = rest.strip_prefix(prefix).unwrap_or(rest).trim_start();
    }
    if let Some(abi) = rest.strip_prefix('"') {
        rest = abi.split_once('"').unwrap().1.trim_start();
    }
    let path = rest.split([',', '(', ')']).next().unwrap();
    let path = path.split("::<").next().unwrap();
    let last = path.rsplit("::").next().unwrap().trim_start();
    match last.strip_prefix('$') {
        Some(param) => format!("${}", ident(param)),
        None => ident(last),
    }
}

/// The arguments of each invocation of macro `name` in `text`, past the
/// opening delimiter and any leading trivia.
fn invocations<'a>(text: &'a str, name: &str) -> Vec<&'a str> {
    text.match_indices(&format!("{name}!"))
        .filter(|&(at, _)| !text[..at].ends_with("macro_rules! "))
        .map(|(at, _)| skip_trivia(&text[at + name.len() + 1..].trim_start()[1..]))
        .collect()
}

// `options(nostack)` promises rustc the block leaves the stack alone, so
// rustc may keep data below the stack pointer, in the red zone, across
// it. The harness cannot see a block clobber that, so this fails on a
// `nostack` block naming the stack pointer or an instruction that moves
// it.
#[test]
fn nostack_blocks_leave_the_stack_alone() {
    const STACK: [&str; 11] = [
        "push", "pop", "call", "bl", "blx", "vpush", "vpop", "rsp", "esp", "sp", "wsp",
    ];
    fn visit(dir: &std::path::Path, blocks: &mut usize) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                visit(&path, blocks);
                continue;
            }
            // This file names `asm!(` in its scans.
            if path.extension().is_none_or(|e| e != "rs") || path.ends_with("abi_inventory.rs") {
                continue;
            }
            let text = std::fs::read_to_string(&path).unwrap();
            for (at, _) in text.match_indices("asm!(") {
                let block = parenthesized(&text[at + 4..]);
                if !block.contains("nostack") {
                    continue;
                }
                *blocks += 1;
                let words = block.split(|c: char| !c.is_alphanumeric() && c != '_');
                for word in words {
                    assert!(
                        !STACK.contains(&word),
                        "{}: a nostack block names {word}",
                        path.display()
                    );
                }
            }
        }
    }

    let mut blocks = 0;
    visit(
        &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/low"),
        &mut blocks,
    );
    assert!(blocks >= 10, "found only {blocks} nostack blocks");
}

/// `text` up to the parenthesis closing its first, skipping those in
/// strings and line comments.
fn parenthesized(text: &str) -> &str {
    let (mut depth, mut string, mut comment, mut escaped) = (0, false, false, false);
    let mut chars = text.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        if comment {
            comment = c != '\n';
        } else if string {
            string = escaped || c != '"';
            escaped = !escaped && c == '\\';
        } else {
            match c {
                '"' => string = true,
                '/' if chars.peek().is_some_and(|&(_, n)| n == '/') => comment = true,
                '(' => depth += 1,
                ')' if depth == 1 => return &text[..at],
                ')' => depth -= 1,
                _ => {}
            }
        }
    }
    panic!("unclosed parenthesis")
}

/// `text` up to the brace closing its first.
fn braced(text: &str) -> &str {
    let mut depth = 0;
    for (at, c) in text.char_indices() {
        match c {
            '{' => depth += 1,
            '}' if depth == 1 => return &text[..at],
            '}' => depth -= 1,
            _ => {}
        }
    }
    panic!("unclosed brace")
}

/// `text` past leading whitespace, `//` comments (doc comments too), and
/// `#[...]` attributes, which may precede a macro invocation's first
/// argument.
fn skip_trivia(mut text: &str) -> &str {
    loop {
        text = text.trim_start();
        if text.starts_with("//") {
            text = text.find('\n').map_or("", |at| &text[at..]);
        } else if text.starts_with("#[") {
            let mut depth = 0;
            let end = text
                .char_indices()
                .skip(1)
                .find(|&(_, c)| {
                    depth += i32::from(c == '[') - i32::from(c == ']');
                    depth == 0
                })
                .expect("unclosed attribute")
                .0;
            text = &text[end + 1..];
        } else {
            return text;
        }
    }
}

fn ident(text: &str) -> String {
    text.trim_start()
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect()
}

const ROUTINE_MACRO: &str = r#"
macro_rules! routine {
    ($(#[$doc:meta])* $name:ident) => {
        $(#[$doc])*
        unsafe extern "sysv64" fn $name() {
            core::arch::naked_asm!("ret");
        }
    };
}
"#;

// A doc comment, line comment, or attribute before the name must not
// hide the routine from the inventory.
#[test]
fn routines_skip_comments_and_attributes_in_a_macro_invocation() {
    let text = format!(
        "{ROUTINE_MACRO}
routine!(plain);
routine!(
    /// Documented.
    /// Twice.
    documented
);
routine!(
    // Commented.
    #[cfg(any(a, b))]
    #[inline(never)]
    attributed
);
routine!(#[cfg(a)] fn spelled);
"
    );
    assert_eq!(
        routines(&text),
        ["attributed", "documented", "plain", "spelled"]
    );
}

// The four ChaCha20-Poly1305 routines carry doc comments inside their
// `routine!` calls.
#[test]
fn routines_inventory_the_x86_64_chacha20poly1305_routines() {
    let path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/low/x86_64/chacha20poly1305.rs");
    let text = std::fs::read_to_string(path).unwrap();
    let found = routines(&text);
    for name in ["seal_avx2", "open_avx2", "seal_sse", "open_sse"] {
        assert!(found.iter().any(|f| f == name), "{name} not inventoried");
    }
}

// A routine the inventory finds but no `asm_call!` exercises is the
// failure `every_routine_has_a_harness_call` reports.
#[test]
fn an_inventoried_routine_without_a_harness_call_is_reported() {
    let text = format!(
        "{ROUTINE_MACRO}
routine!(
    /// Never called.
    orphan
);
routine!(called);
fn test() {{ asm_call!(called, ()); }}
"
    );
    let calls = harness_calls(&text);
    let uncalled: Vec<_> = routines(&text)
        .into_iter()
        .filter(|name| !calls.contains(name))
        .collect();
    assert_eq!(uncalled, ["orphan"]);
}

// A macro that defines a routine and its safe wrapper makes the harness
// call through the parameter naming the routine, which only counts as
// the routine's call when that parameter comes first.
#[test]
fn a_harness_call_through_a_macro_parameter_covers_each_invocation() {
    let kernel = |params: &str| {
        format!(
            r#"
macro_rules! kernel {{
    ({params}) => {{
        unsafe extern "C" fn $asm() {{ core::arch::naked_asm!("ret"); }}
        fn $name() {{ unsafe {{ asm_call!(unsafe extern "C" $asm()) }} }}
    }};
}}
kernel!(first, second);
"#
        )
    };
    let uncalled = |text: &str| -> Vec<String> {
        let calls = harness_calls(text);
        routines(text)
            .into_iter()
            .filter(|name| !calls.contains(name))
            .collect()
    };
    let text = kernel("$asm:ident, $name:ident");
    assert_eq!(routines(&text), ["first"]);
    assert!(uncalled(&text).is_empty());
    assert_eq!(uncalled(&kernel("$name:ident, $asm:ident")), ["first"]);
}

// Scans every backend's sources, wherever it runs, so a routine added
// for another target fails here too.
#[test]
fn every_routine_has_a_harness_call() {
    let low = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/low");
    let mut missing = Vec::new();
    let mut found = 0;
    for arch in ["x86_64", "aarch64", "arm"] {
        for entry in std::fs::read_dir(low.join(arch)).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_none_or(|e| e != "rs") {
                continue;
            }
            let file = format!("{arch}/{}", path.file_name().unwrap().to_str().unwrap());
            let text = std::fs::read_to_string(&path).unwrap();
            let calls = harness_calls(&text);
            for name in routines(&text) {
                found += 1;
                let exempt = EXEMPT.iter().any(|(f, n, _)| *f == file && *n == name);
                if !exempt && !calls.contains(&name) {
                    missing.push(format!("{file}: {name}"));
                }
            }
        }
    }
    assert!(found > 200, "found only {found} routines");
    assert!(
        missing.is_empty(),
        "no harness call:\n{}",
        missing.join("\n")
    );
}
