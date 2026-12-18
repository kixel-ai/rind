// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Buffers against `PROT_NONE` pages, for the guard page tests here
//! (`low::guard_pages`) and in `rind-tests/tests/it/guard_pages.rs`, which
//! includes this file by path.

/// Past the widest stride of every backend (AVX-512 ChaCha20's 1 KiB) and
/// each short-message threshold below it.
pub(crate) const MAX_LEN: usize = 1100;

/// AES-GCM's 512-bit VAES kernel starts at 2048 bytes; these cover its
/// threshold, a stride past it, and the tails.
pub(crate) const LONG_AEAD_LENS: core::ops::RangeInclusive<usize> = 2000..=2600;

/// Start offsets for the placement just after the leading guard page. The
/// placement against the trailing one starts at every alignment as `len`
/// varies.
const START_OFFSETS: [usize; 3] = [0, 1, 15];

/// One writable page between two `PROT_NONE` pages.
pub(crate) struct Guarded {
    base: *mut u8,
    page: usize,
}

impl Guarded {
    pub(crate) fn new() -> Self {
        // SAFETY: sysconf has no preconditions.
        let page = usize::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) }).unwrap();
        assert!(page >= LONG_AEAD_LENS.end() + START_OFFSETS[2]);
        // SAFETY: a fresh anonymous mapping aliases nothing.
        let base = unsafe {
            libc::mmap(
                core::ptr::null_mut(),
                3 * page,
                libc::PROT_NONE,
                libc::MAP_PRIVATE | libc::MAP_ANON,
                -1,
                0,
            )
        };
        assert_ne!(base, libc::MAP_FAILED);
        let base = base.cast::<u8>();
        // SAFETY: the middle page lies inside the mapping just made.
        let made = unsafe {
            libc::mprotect(
                base.add(page).cast(),
                page,
                libc::PROT_READ | libc::PROT_WRITE,
            )
        };
        assert_eq!(made, 0);
        Self { base, page }
    }

    /// `len` bytes starting `offset` past the leading guard page.
    pub(crate) fn after_start(&mut self, offset: usize, len: usize) -> &mut [u8] {
        assert!(offset + len <= self.page);
        // SAFETY: the range lies in the writable page, borrowed from `self`.
        unsafe { core::slice::from_raw_parts_mut(self.base.add(self.page + offset), len) }
    }

    /// `len` bytes ending at the trailing guard page.
    pub(crate) fn before_end(&mut self, len: usize) -> &mut [u8] {
        let page = self.page;
        self.after_start(page - len, len)
    }

    /// Copies `src` into each placement in turn and runs `f` on it.
    pub(crate) fn each(&mut self, src: &[u8], mut f: impl FnMut(&mut [u8])) {
        let buf = self.before_end(src.len());
        buf.copy_from_slice(src);
        f(buf);
        for offset in START_OFFSETS {
            let buf = self.after_start(offset, src.len());
            buf.copy_from_slice(src);
            f(buf);
        }
    }
}

impl Drop for Guarded {
    fn drop(&mut self) {
        // SAFETY: unmaps exactly the mapping `new` made.
        assert_eq!(unsafe { libc::munmap(self.base.cast(), 3 * self.page) }, 0);
    }
}

/// `len` bytes counting up from zero.
pub(crate) fn message(len: usize) -> Vec<u8> {
    (0..len).map(|i| i as u8).collect()
}
