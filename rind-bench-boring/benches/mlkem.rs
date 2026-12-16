// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;
#[cfg(unix)]
use rind_bench_common::per_call;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
macro_rules! rows {
    ($keygen:ident,$encaps:ident,$decaps:ident,$set:ident,$sk:ident,$generate:ident,$parse:ident,$enc:ident,$dec:ident,$pl:ident,$cl:ident $(, before = $before:ident)?) => {
        mod $keygen {
            use super::*;
            pub(super) type Public = [u8; b::$pl as usize];
            pub(super) type Ct = [u8; b::$cl as usize];
            pub(super) fn generate() -> (Public, b::$sk, [u8; 64]) {
                let mut pk = [0; b::$pl as usize];
                let mut seed = [0; 64];
                let mut sk = std::mem::MaybeUninit::uninit();
                // SAFETY: the infallible generator fills the matching set's buffers.
                unsafe {
                    b::$generate(pk.as_mut_ptr(), seed.as_mut_ptr(), sk.as_mut_ptr());
                    (pk, sk.assume_init(), seed)
                }
            }
            pub(super) fn check() -> (Public, (b::$sk, Ct)) {
                let (pk, sk, seed) = generate();
                let key = rind::kem::DecapsulationKey::<rind::kem::$set>::from_seed(&seed).unwrap();
                assert_eq!(key.public_key().as_ref(), pk);
                let (ct, secret) = $encaps::boringssl(&pk);
                assert_eq!(
                    key.decapsulate(&rind::kem::Ciphertext::new(&ct).unwrap())
                        .as_ref(),
                    secret
                );
                let pair = (sk, ct);
                assert_eq!($decaps::boringssl(&pair), secret);
                (pk, pair)
            }
            fn setup() {
                check();
            }
            #[swole::bench(setup = setup)]
            fn boringssl(_: &()) {
                std::hint::black_box(generate());
            }
        }
        mod $encaps {
            use super::$keygen::*;
            use super::*;
            fn setup() -> Public {
                check().0
            }
            #[swole::bench(setup = setup)]
            pub(super) fn boringssl(bytes: &Public) -> (Ct, [u8; 32]) {
                let mut cbs = b::CBS {
                    data: bytes.as_ptr(),
                    len: bytes.len(),
                };
                let mut pk = std::mem::MaybeUninit::uninit();
                let mut ct = [0; b::$cl as usize];
                let mut secret = [0; 32];
                // SAFETY: parse initializes pk before encap writes both full outputs.
                unsafe {
                    assert_eq!(b::$parse(pk.as_mut_ptr(), &mut cbs), 1);
                    b::$enc(ct.as_mut_ptr(), secret.as_mut_ptr(), pk.as_ptr());
                }
                (ct, secret)
            }
        }
        mod $decaps {
            use super::$keygen::*;
            use super::*;
            fn setup() -> (b::$sk, Ct) {
                check().1
            }
            #[swole::bench(setup = setup $(, before = $before)?)]
            pub(super) fn boringssl((key, ct): &(b::$sk, Ct)) -> [u8; 32] {
                let mut out = [0; 32];
                // SAFETY: the ciphertext and key match and out holds the secret.
                unsafe { assert_eq!(b::$dec(out.as_mut_ptr(), ct.as_ptr(), ct.len(), key), 1) }
                out
            }
        }
    };
}
#[cfg(unix)]
rows!(
    mlkem768_keygen,
    mlkem768_encaps,
    mlkem768_decaps,
    MlKem768,
    MLKEM768_private_key,
    MLKEM768_generate_key,
    MLKEM768_parse_public_key,
    MLKEM768_encap,
    MLKEM768_decap,
    MLKEM768_PUBLIC_KEY_BYTES,
    MLKEM768_CIPHERTEXT_BYTES,
    before = per_call
);
#[cfg(unix)]
rows!(
    mlkem1024_keygen,
    mlkem1024_encaps,
    mlkem1024_decaps,
    MlKem1024,
    MLKEM1024_private_key,
    MLKEM1024_generate_key,
    MLKEM1024_parse_public_key,
    MLKEM1024_encap,
    MLKEM1024_decap,
    MLKEM1024_PUBLIC_KEY_BYTES,
    MLKEM1024_CIPHERTEXT_BYTES
);

#[cfg(unix)]
mod mlkem768_combined {
    use super::*;
    fn setup() {
        mlkem768_keygen::check();
    }
    #[swole::bench(setup = setup)]
    fn boringssl(_: &()) -> [u8; 32] {
        let (pk, sk, _) = mlkem768_keygen::generate();
        let (ct, _) = mlkem768_encaps::boringssl(&pk);
        mlkem768_decaps::boringssl(&(sk, ct))
    }
}
