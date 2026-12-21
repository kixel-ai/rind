//! Instantiate the actual downstream drop glue and capture its target layout.
#![no_std]

macro_rules! glue {
    ($name:ident, $size:ident, $ty:ty) => {
        #[unsafe(no_mangle)]
        pub static $size: usize = size_of::<$ty>();

        #[unsafe(no_mangle)]
        pub unsafe fn $name(value: *mut $ty) {
            // SAFETY: proof entry points take one live, exclusively owned value.
            unsafe { core::ptr::drop_in_place(value) }
        }
    };
}

glue!(drop_private, SIZE_PRIVATE, rind::agreement::PrivateKey);
glue!(drop_secret, SIZE_SECRET, rind::agreement::SharedSecret);
glue!(drop_hmac, SIZE_HMAC, rind::hmac::Key);
glue!(drop_ed25519, SIZE_ED25519, rind::ed25519::KeyPair);
