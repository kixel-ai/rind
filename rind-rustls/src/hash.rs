use alloc::boxed::Box;

use rind::digest;
use rustls::crypto::hash;

pub struct Hash<H>(hash::HashAlgorithm, core::marker::PhantomData<H>);

pub static SHA256: Hash<digest::Sha256> =
    Hash(hash::HashAlgorithm::SHA256, core::marker::PhantomData);
pub static SHA384: Hash<digest::Sha384> =
    Hash(hash::HashAlgorithm::SHA384, core::marker::PhantomData);

impl<H: digest::Algorithm> hash::Hash for Hash<H> {
    fn start(&self) -> Box<dyn hash::Context> {
        Box::new(Context(digest::Context::<H>::new()))
    }

    fn hash(&self, data: &[u8]) -> hash::Output {
        hash::Output::new(digest::digest::<H>(data).as_ref())
    }

    fn algorithm(&self) -> hash::HashAlgorithm {
        self.0
    }

    fn output_len(&self) -> usize {
        H::OUTPUT_LEN
    }
}

struct Context<H: digest::Algorithm>(digest::Context<H>);

impl<H: digest::Algorithm> hash::Context for Context<H> {
    fn fork_finish(&self) -> hash::Output {
        hash::Output::new(self.0.fork_finish().as_ref())
    }

    fn fork(&self) -> Box<dyn hash::Context> {
        Box::new(Self(self.0.clone()))
    }

    fn finish(self: Box<Self>) -> hash::Output {
        hash::Output::new(self.0.finish().as_ref())
    }

    fn update(&mut self, data: &[u8]) {
        self.0.update(data);
    }
}

#[cfg(test)]
mod test {
    use rustls::crypto::hash::Hash;
    #[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
    use wasm_bindgen_test::wasm_bindgen_test as test;

    use super::*;

    #[test]
    fn fork_finish_keeps_the_transcript() {
        #[cfg(target_pointer_width = "64")]
        assert_eq!(size_of::<Context<digest::Sha256>>(), 112);
        for hash in [&SHA256 as &dyn Hash, &SHA384] {
            let mut ctx = hash.start();
            ctx.update(b"first");
            assert_eq!(ctx.fork_finish().as_ref(), hash.hash(b"first").as_ref());
            ctx.update(b" second");
            assert_eq!(ctx.finish().as_ref(), hash.hash(b"first second").as_ref());
        }
    }

    #[test]
    fn test_sha256() {
        let hash = &SHA256;
        assert_eq!(hash.algorithm(), hash::HashAlgorithm::SHA256);
        assert_eq!(hash.output_len(), 32);
        let input = b"graviola";
        assert_eq!(hash.hash(input).as_ref(),
            b"\x08\xea\xf2\xeb\x21\x07\x25\xb3\x9f\x46\x3a\x45\x0c\xe9\xe2\xe0\x16\x44\x33\x98\x6a\x08\x70\xf6\x9d\x15\x89\xd4\x55\x7d\x76\xbb"
        );
    }

    #[test]
    fn test_sha384() {
        let hash = &SHA384;
        assert_eq!(hash.algorithm(), hash::HashAlgorithm::SHA384);
        assert_eq!(hash.output_len(), 48);
        let input = b"graviola";
        assert_eq!(hash.hash(input).as_ref(),
                   b"\x5e\xbd\x63\x2e\xc3\x17\x2c\x56\x36\x99\x32\x0e\xc9\x38\xb2\x24\x8b\xf6\x97\xa5\x55\x52\xe3\x43\x13\xc4\xce\x5b\x1c\x03\x66\x4f\xcb\x2e\x01\x54\x63\xd1\xdd\x23\x50\x23\x19\xf4\x3a\x30\xc8\xad"
        );
    }
}
