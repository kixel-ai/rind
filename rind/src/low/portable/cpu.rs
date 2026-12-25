// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use crate::low::ct;

/// No data-independent timing mode to enable.
pub(crate) fn enter_cpu_state() -> u32 {
    0
}

/// Nothing to restore, since `enter_cpu_state` changed nothing.
pub(crate) fn leave_cpu_state(_old: u32) {}

/// Effectively memset(ptr, 0, len), but not visible to optimiser
///
/// # Safety:
/// There must be `len` writable bytes at `ptr`; with no alignment
/// requirement.
pub(in crate::low) unsafe fn zero_bytes(ptr: *mut u8, len: usize) {
    for i in 0..len {
        // SAFETY: the caller guarantees `len` writable bytes at `ptr`, and a
        // volatile write is one the compiler must keep.
        unsafe { ptr.add(i).write_volatile(0) };
    }
}

/// Compares the first `min(a.len(), b.len())` bytes of `a` and `b`, reading
/// every one of them whatever their values.
///
/// Returns zero if they are equal, otherwise non-zero. The difference is
/// hidden after each byte, so the compiler cannot stop early once it has every
/// bit set.
pub(in crate::low) fn ct_compare_bytes(a: &[u8], b: &[u8]) -> u8 {
    let mut diff = 0;
    for (&x, &y) in a.iter().zip(b) {
        diff = ct::opaque(diff | (x ^ y));
    }
    diff
}

/// Compares two 16-byte blocks, such as AEAD tags, in constant time.
///
/// Returns zero if `a == b`, otherwise non-zero. The difference is hidden
/// once folded, so the compiler cannot split the test into early exits.
pub(in crate::low) fn ct_compare_16(a: &[u8; 16], b: &[u8; 16]) -> usize {
    let diff = u128::from_le_bytes(*a) ^ u128::from_le_bytes(*b);
    let diff = ct::opaque(diff as u64 | (diff >> 64) as u64);
    (diff as u32 | (diff >> 32) as u32) as usize
}
