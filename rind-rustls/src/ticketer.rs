use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::fmt;
use core::sync::atomic::{AtomicUsize, Ordering};

use rind::aead::RandomizedNonceKey;
use rind::rand;
use rustls::crypto::GetRandomFailed;
use rustls::server::ProducesTickets;
use rustls::{Error, TicketRotator};

/// A rustls session ticketer, sealing tickets with XChaCha20-Poly1305.
pub struct Ticketer {}

impl Ticketer {
    /// Makes a ticketer.
    ///
    /// Tickets are encrypted with XChaCha20Poly1305.
    /// Ticket keys are rotated every 6 hours.
    #[expect(
        clippy::new_ret_no_self,
        reason = "rustls's providers return the ticketer as a trait object"
    )]
    pub fn new() -> Result<Arc<dyn ProducesTickets>, Error> {
        Ok(Arc::new(TicketRotator::new(
            ONE_TICKET_LIFETIME_SECS,
            make_ticket_generator,
        )?))
    }
}

fn make_ticket_generator() -> Result<Box<dyn ProducesTickets>, GetRandomFailed> {
    Ok(Box::new(XChaCha20Ticketer::new()?))
}

struct XChaCha20Ticketer {
    key: RandomizedNonceKey,
    key_name: [u8; KEY_NAME_LEN],
    lifetime: u32,
    maximum_ciphertext_len: AtomicUsize,
}

impl XChaCha20Ticketer {
    fn new() -> Result<Self, GetRandomFailed> {
        let mut key = [0u8; 32];
        let mut key_name = [0u8; KEY_NAME_LEN];

        rand::fill(&mut key).map_err(|_| GetRandomFailed)?;
        rand::fill(&mut key_name).map_err(|_| GetRandomFailed)?;

        let key = RandomizedNonceKey::new(&key);

        Ok(Self {
            key,
            key_name,
            lifetime: ONE_TICKET_LIFETIME_SECS,
            maximum_ciphertext_len: AtomicUsize::new(0),
        })
    }
}

impl ProducesTickets for XChaCha20Ticketer {
    fn enabled(&self) -> bool {
        true
    }

    fn lifetime(&self) -> u32 {
        self.lifetime
    }

    fn encrypt(&self, message: &[u8]) -> Option<Vec<u8>> {
        // wire format is:
        // - key_name [u8; 16]
        // - nonce [u8; 24]
        // - ciphertext [u8; n]
        // - tag [u8; 16]
        //
        // aad is key_name

        let len = HEADER_LEN
            .checked_add(message.len())?
            .checked_add(TAG_LEN)?;
        let mut ticket = Vec::with_capacity(len);
        ticket.extend_from_slice(&self.key_name);
        // The nonce, once sealing has picked it.
        ticket.extend_from_slice(&[0; NONCE_LEN]);
        ticket.extend_from_slice(message);

        let (header, sealed) = ticket.split_first_chunk_mut::<HEADER_LEN>()?;
        let (nonce, tag) = self
            .key
            .seal_in_place_separate_tag(&[&self.key_name], sealed)
            .ok()?;
        *header.last_chunk_mut()? = *nonce.as_bytes();
        ticket.extend_from_slice(tag.as_ref());

        // It orders no other memory: a ticket reaches `decrypt` through the
        // client.
        self.maximum_ciphertext_len
            .fetch_max(ticket.len(), Ordering::Relaxed);

        Some(ticket)
    }

    fn decrypt(&self, ciphertext: &[u8]) -> Option<Vec<u8>> {
        if ciphertext.len() > self.maximum_ciphertext_len.load(Ordering::Relaxed) {
            return None;
        }

        let (alleged_key_name, rest) = ciphertext.split_first_chunk::<KEY_NAME_LEN>()?;

        // nb. key_name is public data
        if *alleged_key_name != self.key_name {
            return None;
        }

        let (nonce, sealed) = rest.split_first_chunk::<NONCE_LEN>()?;
        let plain_len = sealed.len().checked_sub(TAG_LEN)?;
        let mut plain = sealed.to_vec();

        self.key
            .open_in_place(nonce, &[alleged_key_name], &mut plain)
            .ok()?;
        plain.truncate(plain_len);
        Some(plain)
    }
}

impl fmt::Debug for XChaCha20Ticketer {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.debug_struct("XChaCha20Ticketer")
            .field("lifetime", &self.lifetime)
            .finish_non_exhaustive()
    }
}

const ONE_TICKET_LIFETIME_SECS: u32 = 6 * 60 * 60;
const KEY_NAME_LEN: usize = 16;
const NONCE_LEN: usize = 24;
const HEADER_LEN: usize = KEY_NAME_LEN + NONCE_LEN;
const TAG_LEN: usize = 16;

#[cfg(test)]
mod tests {
    use std::format;

    #[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
    use wasm_bindgen_test::wasm_bindgen_test as test;

    use super::*;

    #[test]
    fn roundtrip() {
        let t = Ticketer::new().unwrap();
        let ehello = t.encrypt(b"hello").unwrap();
        assert_eq!(t.decrypt(&ehello).unwrap(), b"hello");

        assert!(t.enabled());
        assert_eq!(t.lifetime(), ONE_TICKET_LIFETIME_SECS * 2);
        // aws-lc-rs does not build for wasm.
        #[cfg(not(target_family = "wasm"))]
        {
            let theirs = rustls::crypto::aws_lc_rs::Ticketer::new().unwrap();
            assert_eq!(t.lifetime(), theirs.lifetime());
        }
    }

    #[test]
    fn make_generator() {
        let g = make_ticket_generator().unwrap();
        // rustls requires `Debug`, which shows the lifetime but no key.
        assert_eq!(
            format!("{g:?}"),
            format!("XChaCha20Ticketer {{ lifetime: {ONE_TICKET_LIFETIME_SECS}, .. }}")
        );
        assert!(g.enabled());
        // aws-lc-rs's `Ticketer` is a rotator of two of these generators, so
        // one generator's lifetime is half of that rotator's. A change to
        // `ONE_TICKET_LIFETIME_SECS` no longer matches aws-lc-rs.
        #[cfg(not(target_family = "wasm"))]
        let one_ticket = rustls::crypto::aws_lc_rs::Ticketer::new()
            .unwrap()
            .lifetime()
            / 2;
        // aws-lc-rs does not build for wasm, so there the constant stands in.
        #[cfg(target_family = "wasm")]
        let one_ticket = ONE_TICKET_LIFETIME_SECS;
        assert_eq!(g.lifetime(), one_ticket);
    }

    #[test]
    fn shorter_ticket_decrypts_after_a_longer_one() {
        // `decrypt` refuses a ciphertext longer than any ticket this key has
        // sealed, but not a shorter one.
        let t = XChaCha20Ticketer::new().unwrap();
        let long = t.encrypt(&[0xab; 48]).unwrap();
        let short = t.encrypt(b"hello").unwrap();
        assert!(long.len() > short.len());
        assert_eq!(t.decrypt(&short).as_deref(), Some(&b"hello"[..]));
        assert_eq!(t.decrypt(&long).unwrap().len(), 48);
    }

    #[test]
    fn length_checks() {
        let t = Ticketer::new().unwrap();
        assert_eq!(t.decrypt(b""), None);
        assert_eq!(t.decrypt(b"a"), None);

        for message in [&b""[..], b"a", b"hello"] {
            let e = t.encrypt(message).unwrap();
            assert_eq!(e.len(), KEY_NAME_LEN + NONCE_LEN + message.len() + TAG_LEN);
            assert_eq!(t.decrypt(&e).as_deref(), Some(message));
            for len in 0..e.len() {
                assert_eq!(t.decrypt(&e[..len]), None, "{message:?} cut to {len}");
            }
        }
    }

    // aws-lc-rs does not build for wasm.
    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn opens_and_refuses_what_aws_lc_rs_does() {
        for message in [&b""[..], b"a", b"hello"] {
            let [ours, theirs] = [
                Ticketer::new().unwrap(),
                rustls::crypto::aws_lc_rs::Ticketer::new().unwrap(),
            ]
            .map(|t| {
                let ticket = t.encrypt(message).unwrap();
                // An empty input, a ticket one byte short, and the whole ticket.
                [0, ticket.len() - 1, ticket.len()].map(|len| t.decrypt(&ticket[..len]))
            });
            assert_eq!(ours, theirs, "{message:?}");
        }
    }

    #[test]
    fn non_malleable() {
        let t = Ticketer::new().unwrap();
        for message in [&b""[..], b"hello"] {
            let ticket = t.encrypt(message).unwrap();

            for i in 0..ticket.len() {
                let mut tampered = ticket.clone();
                tampered[i] ^= 1;
                assert_eq!(None, t.decrypt(&tampered));
            }
        }
    }
}
