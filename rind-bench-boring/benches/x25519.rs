// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
fn generate() -> ([u8; 32], [u8; 32]) {
    let mut pk = [0; 32];
    let mut sk = [0; 32];
    // SAFETY: both disjoint outputs have X25519's fixed width.
    unsafe { b::X25519_keypair(pk.as_mut_ptr(), sk.as_mut_ptr()) }
    (pk, sk)
}
#[cfg(unix)]
fn agree(sk: &[u8; 32], peer: &[u8; 32]) -> [u8; 32] {
    let mut out = [0; 32];
    // SAFETY: all three buffers have X25519's fixed width.
    unsafe { assert_eq!(b::X25519(out.as_mut_ptr(), sk.as_ptr(), peer.as_ptr()), 1) }
    out
}
#[cfg(unix)]
fn checked() -> ([u8; 32], [u8; 32]) {
    let (pk, sk) = generate();
    let peer = rind::agreement::PrivateKey::generate(&rind::agreement::X25519).unwrap();
    let bytes = peer.public_key().as_ref().try_into().unwrap();
    assert_eq!(agree(&sk, &bytes), peer.agree(&pk).unwrap().as_ref());
    (sk, bytes)
}
#[cfg(unix)]
mod x25519_keygen {
    use super::*;
    #[swole::bench(setup = checked)]
    fn boringssl(_: &([u8; 32], [u8; 32])) -> ([u8; 32], [u8; 32]) {
        generate()
    }
}
#[cfg(unix)]
mod x25519_ecdh {
    use super::*;
    #[swole::bench(setup = checked)]
    fn boringssl((_, peer): &([u8; 32], [u8; 32])) -> [u8; 32] {
        let (pk, sk) = generate();
        std::hint::black_box(pk);
        agree(&sk, peer)
    }
}
#[cfg(unix)]
mod x25519_ecdh_stored {
    use super::*;
    #[swole::bench(setup = checked)]
    fn boringssl((sk, peer): &([u8; 32], [u8; 32])) -> [u8; 32] {
        agree(sk, peer)
    }
}
