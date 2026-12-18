// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! What `rind::cpu` wraps: its public items keep their docs there, so
//! `cargo semver-checks -p rind` sees them.

/// Whether rind runs AES on CPU instructions (`rind::cpu::has_aes_hardware`).
#[inline]
pub fn has_aes_hardware() -> bool {
    #[cfg(any(rind_backend = "arm", rind_backend = "aarch64"))]
    return super::HaveCryptoExt::check().is_some();
    #[cfg(rind_backend = "x86_64")]
    return super::x86_64::cpu::HaveAesHardware::check().is_some();
    #[cfg(rind_backend = "portable")]
    return false;
}

/// Counts a `rind::cpu::Dit` guard in, turning DIT on for this thread with
/// the first. Each call needs one `dit_release` on the same thread.
#[inline]
pub fn dit_hold() {
    #[cfg(all(rind_backend = "aarch64", rind_std))]
    {
        let (guards, cpu_state) = DIT_GUARDS.get();
        let cpu_state = if guards == 0 {
            super::enter_cpu_state()
        } else {
            cpu_state
        };
        // Saturating, here and in `dit_release`: past `usize::MAX` guards the
        // count is inexact and DIT may turn off early, which costs speed but
        // never safety, since every rind call sets DIT itself.
        DIT_GUARDS.set((guards.saturating_add(1), cpu_state));
    }
}

/// Counts a guard out, restoring DIT with the thread's last.
#[inline]
pub fn dit_release() {
    #[cfg(all(rind_backend = "aarch64", rind_std))]
    {
        let (guards, cpu_state) = DIT_GUARDS.get();
        DIT_GUARDS.set((guards.saturating_sub(1), cpu_state));
        if guards == 1 {
            super::leave_cpu_state(cpu_state);
        }
    }
}

// Counted per thread, so only on aarch64 targets with an OS, which have
// threads and `std`; elsewhere the guard holds nothing.
#[cfg(all(rind_backend = "aarch64", rind_std))]
std::thread_local! {
    // This thread's live guards, and what the first one's `enter_cpu_state`
    // returned, for the last one to drop to restore.
    static DIT_GUARDS: core::cell::Cell<(usize, u32)> = const { core::cell::Cell::new((0, 0)) };
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    #[cfg(not(rind_backend = "portable"))]
    use crate::low::AesKey;

    /// The flag agrees with the AES keys run, whichever features are denied.
    #[test]
    fn has_aes_hardware_matches_keys() {
        #[cfg(not(rind_backend = "portable"))]
        let hardware = matches!(AesKey::new(&[0; 16]), AesKey::Hw(_));
        #[cfg(rind_backend = "portable")]
        let hardware = false;
        assert_eq!(super::has_aes_hardware(), hardware);
    }

    /// Nested guards count up and back down to none on aarch64.
    #[test]
    fn dit_guards_nest() {
        let guards = |_expected: usize| {
            #[cfg(all(rind_backend = "aarch64", rind_std))]
            assert_eq!(super::DIT_GUARDS.get().0, _expected);
        };
        super::dit_hold();
        super::dit_hold();
        guards(2);
        drop(crate::low::Entry::new_secret());
        super::dit_release();
        guards(1);
        super::dit_release();
        guards(0);
    }
}
