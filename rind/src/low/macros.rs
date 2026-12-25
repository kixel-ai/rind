// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

/// takes a sequence of expressions (not separated by commas),
/// and feeds them into concat!() to form a single string
///
/// named after perl's q operator.
macro_rules! Q {
    ($($e:expr)*) => {
        concat!($($e ,)*)
    };
}

/// Label macro, which just resolves to the id as a string,
/// but keeps the name close to it in the code.
///
/// See the warnings about labels in the rust guide, this
/// means we use local labels without compromising so much
/// on readability.
macro_rules! Label {
    // declaration form
    ($name:literal, $id:literal) => {
        stringify!($id)
    };

    // reference form (downwards)
    ($name:literal, $id:literal, After) => {
        stringify!($id f)
    };

    // reference form (upwards)
    ($name:literal, $id:literal, Before) => {
        stringify!($id b)
    }
}

/// Plasters over the difference between ELF and Mach-O relocation
/// syntax, for page-aligned items.  (Only makes sense on aarch64).
#[cfg(target_vendor = "apple")]
macro_rules! PageRef {
    ($sym:literal) => { Q!( "{" $sym "}@PAGE" ) }
}

#[cfg(target_vendor = "apple")]
macro_rules! PageOffRef {
    ($sym:literal) => { Q!( "{" $sym "}@PAGEOFF" ) }
}

#[allow(
    clippy::allow_attributes,
    unused_macros,
    reason = "only some aarch64 routines take page-relative addresses"
)]
#[cfg(not(target_vendor = "apple"))]
macro_rules! PageRef {
    ($sym:literal) => { Q!( "{" $sym "}" ) }
}

#[allow(
    clippy::allow_attributes,
    unused_macros,
    reason = "only some aarch64 routines take page-relative addresses"
)]
#[cfg(not(target_vendor = "apple"))]
macro_rules! PageOffRef {
    ($sym:literal) => { Q!( ":lo12:" "{" $sym "}" ) }
}

/// Marks a value public in the middle of a routine: one that is public by
/// design, but that the routine computes from a secret and then branches or
/// indexes on.
///
/// The `__ctgrind` build makes memcheck's `MAKE_MEM_DEFINED` client request
/// (0x4d430002, through valgrind.h's `VALGRIND_DO_CLIENT_REQUEST_EXPR`) on
/// that value alone, so memcheck still flags a leak of any other. Every other
/// build assembles nothing here.
#[allow(
    clippy::allow_attributes,
    unused_macros,
    reason = "only ML-DSA's eta samplers mark values, which some feature sets leave out"
)]
#[cfg(not(feature = "__ctgrind"))]
macro_rules! Public {
    ($($value:tt)*) => {
        ""
    };
}

#[cfg(all(feature = "__ctgrind", rind_backend = "x86_64"))]
macro_rules! Public {
    // The carry flag, clearing the other flags so none is marked with it.
    (carry) => {
        Q!("pushfq\n" "and qword ptr [rsp], 1\n" Public!(top) "popfq")
    };
    // The eight bytes at `[rsp]`, clobbering the flags.
    (top) => {
        "push rax
        push rdx
        lea rax, [rsp + 16]
        push 0
        push 0
        push 0
        push 8
        push rax
        push 0x4d430002
        mov rax, rsp
        xor edx, edx
        rol rdi, 3
        rol rdi, 13
        rol rdi, 61
        rol rdi, 51
        xchg rbx, rbx
        add rsp, 48
        pop rdx
        pop rax
        "
    };
    // A 64-bit register, clobbering the flags.
    ($reg:literal) => {
        Q!("push " $reg "\n" Public!(top) "pop " $reg)
    };
}

#[cfg(all(feature = "__ctgrind", rind_backend = "aarch64"))]
macro_rules! Public {
    // Two vector registers.
    ($a:literal, $b:literal) => {
        Q!("sub sp, sp, #96
        stp x3, x4, [sp, #80]
        stp " $a ", " $b ", [sp, #48]
        mov x3, #0x0002
        movk x3, #0x4d43, lsl #16
        add x4, sp, #48
        stp x3, x4, [sp]
        mov x3, #32
        stp x3, xzr, [sp, #16]
        stp xzr, xzr, [sp, #32]
        mov x3, #0
        mov x4, sp
        ror x12, x12, #3
        ror x12, x12, #13
        ror x12, x12, #51
        ror x12, x12, #61
        orr x10, x10, x10
        ldp " $a ", " $b ", [sp, #48]
        ldp x3, x4, [sp, #80]
        add sp, sp, #96")
    };
}
