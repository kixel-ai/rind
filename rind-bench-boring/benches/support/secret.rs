use boring_sys as b;

/// Secret key material that BoringSSL's `OPENSSL_cleanse` wipes on drop, as the other
/// libraries' key types wipe theirs, so keygen rows time the wipe too.
pub struct Secret<T>(pub T);

impl<T> Drop for Secret<T> {
    fn drop(&mut self) {
        // SAFETY: the pointer covers exactly the owned value, which nothing reads after drop.
        unsafe { b::OPENSSL_cleanse((&raw mut self.0).cast(), size_of::<T>()) }
    }
}

impl<T> std::ops::Deref for Secret<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}
