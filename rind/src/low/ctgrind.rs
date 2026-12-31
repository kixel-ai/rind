// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The small subset of Valgrind requests used by the workspace's ctgrind tests.

use core::ffi::c_void;

/// How many Valgrind instances are translating this program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunningMode {
    /// No Valgrind instance is running.
    Native,
    /// One Valgrind instance is running.
    Valgrind,
    /// More than one Valgrind instance is running.
    Nested(usize),
}

/// The Memcheck validity state to assign to a memory range.
#[derive(Clone, Copy)]
pub enum MemState {
    /// Mark the bytes as addressable and defined.
    Defined,
    /// Mark the bytes as addressable and undefined.
    Undefined,
}

/// A Memcheck request returned an unsuccessful status.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RequestError(usize);

/// Query the Valgrind core, or return Native in an uninstrumented build.
#[inline]
pub fn running_on_valgrind() -> RunningMode {
    #[cfg(rind_ctgrind)]
    {
        // VG_USERREQ__RUNNING_ON_VALGRIND (valgrind.h).
        match client_request([0x1001, 0, 0, 0, 0, 0]) {
            0 => RunningMode::Native,
            1 => RunningMode::Valgrind,
            count => RunningMode::Nested(count),
        }
    }
    #[cfg(not(rind_ctgrind))]
    RunningMode::Native
}

/// Set the Memcheck validity state for this address and byte count.
#[inline]
pub fn mark_memory(
    address: *const c_void,
    len: usize,
    state: MemState,
) -> Result<(), RequestError> {
    #[cfg(rind_ctgrind)]
    {
        // VG_USERREQ__MAKE_MEM_DEFINED and VG_USERREQ__MAKE_MEM_UNDEFINED
        // (memcheck.h). Memcheck reports success as all ones.
        let request = match state {
            MemState::Defined => 0x4d43_0002,
            MemState::Undefined => 0x4d43_0001,
        };
        match client_request([request, address.expose_provenance(), len, 0, 0, 0]) {
            usize::MAX => Ok(()),
            reply => Err(RequestError(reply)),
        }
    }
    #[cfg(not(rind_ctgrind))]
    {
        let _ = (address, len, state);
        Ok(())
    }
}

/// Mark the bytes as addressable and undefined under Memcheck.
#[inline]
pub fn make_mem_undefined(address: *const c_void, len: usize) -> Result<(), RequestError> {
    mark_memory(address, len, MemState::Undefined)
}

/// Mark the bytes as addressable and defined under Memcheck.
#[inline]
pub fn make_mem_defined(address: *const c_void, len: usize) -> Result<(), RequestError> {
    mark_memory(address, len, MemState::Defined)
}

/// Ask Memcheck to write one validity byte per source byte into the output slice.
#[inline]
pub fn get_vbits(address: *const c_void, bits: &mut [u8]) -> Result<(), RequestError> {
    #[cfg(rind_ctgrind)]
    {
        // VG_USERREQ__GET_VBITS (memcheck.h). It writes only to the
        // addressable output, and rejects an unaddressable source range.
        match client_request([
            0x4d43_0008,
            address.expose_provenance(),
            bits.as_mut_ptr().expose_provenance(),
            bits.len(),
            0,
            0,
        ]) {
            1 => Ok(()),
            reply => Err(RequestError(reply)),
        }
    }
    #[cfg(not(rind_ctgrind))]
    {
        let _ = (address, bits);
        Ok(())
    }
}

// VALGRIND_DO_CLIENT_REQUEST_EXPR in valgrind.h passes a pointer to six native
// words and uses a fixed default-result register. The magic instructions
// preserve the guest's registers outside Valgrind. Keep the default memory
// clobber: Valgrind can read the words and write the GET_VBITS output.
#[cfg(all(rind_ctgrind, target_arch = "x86_64"))]
#[inline]
fn client_request(words: [usize; 6]) -> usize {
    let result;
    // SAFETY: words lives through the request. The four rotations restore
    // RDI, and the exchange preserves RBX. RDX is the only result.
    unsafe {
        core::arch::asm!(
            "rol rdi, 3",
            "rol rdi, 13",
            "rol rdi, 61",
            "rol rdi, 51",
            "xchg rbx, rbx",
            in("rax") words.as_ptr(),
            inlateout("rdx") 0usize => result,
            options(nostack),
        );
    }
    result
}

#[cfg(all(rind_ctgrind, target_arch = "aarch64"))]
#[inline]
fn client_request(words: [usize; 6]) -> usize {
    let result;
    // SAFETY: words lives through the request. The preamble preserves X12,
    // the final instruction preserves X10, and X3 is the result.
    unsafe {
        core::arch::asm!(
            "ror x12, x12, #3",
            "ror x12, x12, #13",
            "ror x12, x12, #51",
            "ror x12, x12, #61",
            "orr x10, x10, x10",
            in("x4") words.as_ptr(),
            inlateout("x3") 0usize => result,
            options(nostack, preserves_flags),
        );
    }
    result
}

#[cfg(all(rind_ctgrind, target_arch = "arm", not(target_os = "none")))]
#[inline]
fn client_request(words: [usize; 6]) -> usize {
    let result;
    // SAFETY: words lives through the request. The preamble preserves R12,
    // the final instruction preserves R10, and R3 is the result.
    unsafe {
        core::arch::asm!(
            "mov r12, r12, ror #3",
            "mov r12, r12, ror #13",
            "mov r12, r12, ror #29",
            "mov r12, r12, ror #19",
            "orr r10, r10, r10",
            in("r4") words.as_ptr(),
            inlateout("r3") 0usize => result,
            options(nostack, preserves_flags),
        );
    }
    result
}

// The thumbv6m test image runs as a Linux process on ARMv7. Its ordinary
// code is Thumb, but Valgrind recognizes this client request in A32 mode.
#[cfg(all(rind_ctgrind, target_arch = "arm", target_os = "none"))]
core::arch::global_asm!(
    ".pushsection .text.__rind_valgrind_request,\"ax\",%progbits",
    ".arch armv7-a",
    ".arm",
    ".p2align 2",
    ".global __rind_valgrind_request",
    ".hidden __rind_valgrind_request",
    ".type __rind_valgrind_request,%function",
    "__rind_valgrind_request:",
    "push {r4}",
    "mov r4, r0",
    "mov r3, #0",
    "mov r12, r12, ror #3",
    "mov r12, r12, ror #13",
    "mov r12, r12, ror #29",
    "mov r12, r12, ror #19",
    "orr r10, r10, r10",
    "mov r0, r3",
    "pop {r4}",
    "bx lr",
    ".size __rind_valgrind_request,.-__rind_valgrind_request",
    ".popsection",
    ".thumb",
    options(raw),
);

#[cfg(all(rind_ctgrind, target_arch = "arm", target_os = "none"))]
#[inline]
fn client_request(words: [usize; 6]) -> usize {
    unsafe extern "C" {
        fn __rind_valgrind_request(words: *const usize) -> usize;
    }
    // SAFETY: words lives through the call. The A32 helper preserves the
    // callee-saved registers and returns to Thumb through BX LR.
    unsafe { __rind_valgrind_request(words.as_ptr()) }
}

#[cfg(all(
    rind_ctgrind,
    not(any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "arm"))
))]
compile_error!("rind_ctgrind needs an x86_64, aarch64, or arm Valgrind client ABI");
