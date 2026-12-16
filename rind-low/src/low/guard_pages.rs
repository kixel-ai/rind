// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Runs each kernel that takes a caller's slice with that slice against a
//! `PROT_NONE` page, so a load or store past either end faults. Valgrind
//! cannot decode the fastest tiers and AddressSanitizer does not instrument
//! assembly, so nothing else checks their bounds. The sweeps through rind's
//! public API, which reach the AEAD, cipher and digest kernels, are in
//! `rind-tests/tests/it/guard_pages.rs`.

use crate::test::guarded::{Guarded, MAX_LEN, message};

// The public API keeps a tail back for padding and buffering, so it never
// puts a compression function's input end against the guard; call them on
// whole blocks directly. The finishing functions take the tail, which the
// public API's one-shot sweep guards.
#[test]
fn compress_blocks() {
    let mut guarded = Guarded::new();
    for blocks in 0..=MAX_LEN / 64 {
        let src = message(blocks * 64);
        let mut expect = [0u32; 4];
        super::md5_compress_blocks(&mut expect, &src);
        guarded.each(&src, |buf| {
            let mut state = [0u32; 4];
            super::md5_compress_blocks(&mut state, buf);
            assert_eq!(state, expect);
        });
        let mut expect = [0u32; 5];
        super::sha1_compress_blocks(&mut expect, &src);
        guarded.each(&src, |buf| {
            let mut state = [0u32; 5];
            super::sha1_compress_blocks(&mut state, buf);
            assert_eq!(state, expect);
        });
        let mut expect = [0u32; 8];
        super::sha256_compress_blocks(&mut expect, &src);
        guarded.each(&src, |buf| {
            let mut state = [0u32; 8];
            super::sha256_compress_blocks(&mut state, buf);
            assert_eq!(state, expect);
        });
    }
    for blocks in 0..=MAX_LEN / 128 {
        let src = message(blocks * 128);
        let mut expect = [0u64; 8];
        super::sha512_compress_blocks(&mut expect, &src);
        guarded.each(&src, |buf| {
            let mut state = [0u64; 8];
            super::sha512_compress_blocks(&mut state, buf);
            assert_eq!(state, expect);
        });
    }
}

// `constant_time::verify`'s comparison is in rind-tests' sweep.
#[test]
fn zero() {
    let mut a = Guarded::new();
    for len in 0..=MAX_LEN {
        a.each(&message(len), |a| {
            // SAFETY: `a` is `a.len()` writable bytes.
            unsafe { super::zero_bytes(a.as_mut_ptr(), a.len()) };
            assert!(a.iter().all(|&x| x == 0));
        });
    }
}

/// Checks the guard pages fault, by reading one byte before and after a
/// placed buffer in a forked child. A fork, not a new process, so it runs
/// under the same qemu runner as the parent. The expected fault must leave
/// no core dump under qemu-user or natively.
#[test]
fn planted_over_read_faults() {
    for before in [true, false] {
        let mut guarded = Guarded::new();
        let buf = guarded.after_start(0, 64);
        let past = if before {
            buf.as_ptr().wrapping_sub(1)
        } else {
            guarded.before_end(64).as_ptr().wrapping_add(64)
        };
        // SAFETY: the child's libc calls are async-signal-safe except for
        // setrlimit, whose locks are accounted for below.
        let pid = unsafe { libc::fork() };
        assert!(pid >= 0);
        if pid == 0 {
            // SAFETY: glibc, Bionic and libSystem implement setrlimit with a
            // bare syscall. musl takes a lock that no test thread holds
            // across fork. The limit changes only in the child. Restoring
            // the default actions lets the deliberate fault kill the child.
            unsafe {
                if libc::setrlimit(
                    libc::RLIMIT_CORE,
                    &libc::rlimit {
                        rlim_cur: 0,
                        rlim_max: 0,
                    },
                ) != 0
                {
                    libc::_exit(2);
                }
                libc::signal(libc::SIGSEGV, libc::SIG_DFL);
                libc::signal(libc::SIGBUS, libc::SIG_DFL);
                core::ptr::read_volatile(past);
                libc::_exit(0);
            }
        }
        let mut status = 0;
        // SAFETY: waits on the child just forked.
        assert_eq!(unsafe { libc::waitpid(pid, &mut status, 0) }, pid);
        assert!(
            !(libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == 2),
            "setrlimit(RLIMIT_CORE) failed in the child",
        );
        assert!(
            libc::WIFSIGNALED(status)
                && matches!(libc::WTERMSIG(status), libc::SIGSEGV | libc::SIGBUS),
            "reading {} the buffer did not fault: status {status:#x}",
            if before { "before" } else { "after" },
        );
    }
}
