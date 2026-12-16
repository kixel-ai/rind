// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
macro_rules! rows {
    ($keygen:ident,$sign:ident,$verify:ident,$load:ident,$set:ident,
     $sk:ident,$pk:ident,$generate:ident,$parse:ident,$sign_fn:ident,$verify_fn:ident,$pl:ident,$sl:ident) => {
        mod $keygen {
            use std::mem::MaybeUninit;

            use super::*;
            pub(super) const MSG: &[u8] = b"rind ML-DSA benchmark message";
            pub(super) type Pair = ([u8; b::$pl as usize], b::$sk);
            pub(super) type Signature = [u8; b::$sl as usize];
            pub(super) fn generate() -> Pair {
                let mut pk = [0; b::$pl as usize];
                let mut sk = MaybeUninit::uninit();
                let mut seed = [0; 32];
                // SAFETY: matching parameter-set sizes, successful generation initializes sk.
                unsafe {
                    assert_eq!(
                        b::$generate(pk.as_mut_ptr(), seed.as_mut_ptr(), sk.as_mut_ptr()),
                        1
                    );
                    (pk, sk.assume_init())
                }
            }
            pub(super) fn parse(bytes: &[u8]) -> b::$pk {
                let mut pk = MaybeUninit::uninit();
                let mut cbs = b::CBS {
                    data: bytes.as_ptr(),
                    len: bytes.len(),
                };
                // SAFETY: CBS borrows bytes for this call. Success initializes pk.
                unsafe {
                    assert_eq!(b::$parse(pk.as_mut_ptr(), &mut cbs), 1);
                    pk.assume_init()
                }
            }
            pub(super) fn check() -> (Pair, Signature) {
                let pair = generate();
                let sig = $sign::boringssl(&pair.1);
                rind::ml_dsa::PublicKey::<rind::ml_dsa::$set>::new(&pair.0)
                    .unwrap()
                    .verify(b"", MSG, &sig)
                    .unwrap();
                $verify::boringssl(&(parse(&pair.0), sig));
                (pair, sig)
            }
            fn setup() {
                check();
            }
            #[swole::bench(setup = setup)]
            fn boringssl(_: &()) {
                std::hint::black_box(generate());
            }
        }
        mod $sign {
            use super::$keygen::*;
            use super::*;
            fn setup() -> b::$sk {
                check().0.1
            }
            #[swole::bench(setup = setup)]
            pub(super) fn boringssl(sk: &b::$sk) -> Signature {
                let mut sig = [0; b::$sl as usize];
                // SAFETY: sig matches the key's parameter set. No context.
                unsafe {
                    assert_eq!(
                        b::$sign_fn(
                            sig.as_mut_ptr(),
                            sk,
                            MSG.as_ptr(),
                            MSG.len(),
                            std::ptr::null(),
                            0
                        ),
                        1
                    )
                }
                sig
            }
        }
        mod $verify {
            use super::$keygen::*;
            use super::*;
            fn setup() -> (b::$pk, Signature) {
                let ((pk, _), sig) = check();
                (parse(&pk), sig)
            }
            pub(super) fn verify(pk: &b::$pk, sig: &Signature) {
                // SAFETY: parsed key and live inputs with their exact lengths.
                unsafe {
                    assert_eq!(
                        b::$verify_fn(
                            pk,
                            sig.as_ptr(),
                            sig.len(),
                            MSG.as_ptr(),
                            MSG.len(),
                            std::ptr::null(),
                            0
                        ),
                        1
                    )
                }
            }
            #[swole::bench(setup = setup)]
            pub(super) fn boringssl((pk, sig): &(b::$pk, Signature)) {
                verify(pk, sig)
            }
        }
        mod $load {
            use super::$keygen::*;
            use super::*;
            fn setup() -> (Vec<u8>, Signature) {
                let ((pk, _), sig) = check();
                (pk.to_vec(), sig)
            }
            #[swole::bench(setup = setup)]
            fn boringssl((pk, sig): &(Vec<u8>, Signature)) {
                $verify::verify(&parse(pk), sig)
            }
        }
    };
}
#[cfg(unix)]
rows!(
    mldsa44_keygen,
    mldsa44_sign,
    mldsa44_verify,
    mldsa44_load_verify,
    MlDsa44,
    MLDSA44_private_key,
    MLDSA44_public_key,
    MLDSA44_generate_key,
    MLDSA44_parse_public_key,
    MLDSA44_sign,
    MLDSA44_verify,
    MLDSA44_PUBLIC_KEY_BYTES,
    MLDSA44_SIGNATURE_BYTES
);
#[cfg(unix)]
rows!(
    mldsa65_keygen,
    mldsa65_sign,
    mldsa65_verify,
    mldsa65_load_verify,
    MlDsa65,
    MLDSA65_private_key,
    MLDSA65_public_key,
    MLDSA65_generate_key,
    MLDSA65_parse_public_key,
    MLDSA65_sign,
    MLDSA65_verify,
    MLDSA65_PUBLIC_KEY_BYTES,
    MLDSA65_SIGNATURE_BYTES
);
#[cfg(unix)]
rows!(
    mldsa87_keygen,
    mldsa87_sign,
    mldsa87_verify,
    mldsa87_load_verify,
    MlDsa87,
    MLDSA87_private_key,
    MLDSA87_public_key,
    MLDSA87_generate_key,
    MLDSA87_parse_public_key,
    MLDSA87_sign,
    MLDSA87_verify,
    MLDSA87_PUBLIC_KEY_BYTES,
    MLDSA87_SIGNATURE_BYTES
);
