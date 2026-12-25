// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! What a hosted test binary takes from `std` and libtest: an entry point, a
//! heap, random bytes, and the arguments nextest passes, over 32-bit ARM
//! Linux's system calls.

use core::alloc::{GlobalAlloc, Layout};
use core::arch::{asm, global_asm};
use core::ffi::{CStr, c_char};
use core::fmt::{self, Write};
use core::sync::atomic::{AtomicUsize, Ordering};

const EXIT: usize = 1;
const WRITE: usize = 4;
const GETRANDOM: usize = 384;

// Linux enters with the argument count at the stack pointer and the
// arguments' addresses above it.
global_asm!(
    ".globl _start",
    ".thumb_func",
    "_start:",
    "ldr r0, [sp]",
    "add r1, sp, #4",
    "bl {main}",
    main = sym main,
);

extern "C" fn main(argc: usize, argv: *const *const c_char) -> ! {
    let args = || {
        // SAFETY: Linux passes `argc` addresses of C strings, which live as
        // long as the process.
        (1..argc).map(|i| unsafe { CStr::from_ptr(*argv.add(i)) }.to_bytes())
    };
    if args().any(|arg| arg == b"--list") {
        // No test here is ignored.
        if !args().any(|arg| arg == b"--ignored") {
            for (name, _) in crate::TESTS {
                let _ = writeln!(Fd(1), "{name}: test");
            }
        }
        exit(0);
    }
    let mut found = false;
    for (name, test) in crate::TESTS {
        if args().any(|arg| arg == name.as_bytes()) {
            test();
            found = true;
        }
    }
    exit(if found { 0 } else { 2 })
}

fn syscall(number: usize, a: usize, b: usize, c: usize) -> isize {
    let result;
    // SAFETY: the callers pass buffers valid for the call. `r7`, which holds
    // the number and which Thumb code may use as its frame pointer, is
    // restored.
    unsafe {
        asm!(
            "mov {saved}, r7",
            "mov r7, {number}",
            "svc #0",
            "mov r7, {saved}",
            saved = out(reg) _,
            number = in(reg) number,
            inout("r0") a => result,
            in("r1") b,
            in("r2") c,
        );
    }
    result
}

fn exit(status: usize) -> ! {
    syscall(EXIT, status, 0, 0);
    unreachable!()
}

struct Fd(usize);

impl Write for Fd {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        syscall(WRITE, self.0, s.as_ptr() as usize, s.len());
        Ok(())
    }
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo<'_>) -> ! {
    let _ = writeln!(Fd(2), "{info}");
    exit(101)
}

#[unsafe(no_mangle)]
unsafe extern "Rust" fn __getrandom_v03_custom(
    dest: *mut u8,
    len: usize,
) -> Result<(), getrandom::Error> {
    // Linux fills a request of up to 256 bytes whole.
    for at in (0..len).step_by(256) {
        let n = (len - at).min(256);
        if syscall(GETRANDOM, dest as usize + at, n, 0) != n as isize {
            return Err(getrandom::Error::UNEXPECTED);
        }
    }
    Ok(())
}

/// Hands out a static region and takes nothing back: each test runs in a
/// process of its own.
struct Heap;

const HEAP_LEN: usize = 64 << 20;
static mut HEAP: [u64; HEAP_LEN / 8] = [0; HEAP_LEN / 8];
// Not zero, so the linker writes a data segment to the file: without one
// valgrind reads no symbols, and names no function in a report.
static USED: AtomicUsize = AtomicUsize::new(8);

#[global_allocator]
static ALLOCATOR: Heap = Heap;

// SAFETY: each allocation is an aligned part of `HEAP` that no other overlaps,
// in a program with one thread.
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let base = (&raw mut HEAP).cast::<u8>();
        let start = (base as usize + USED.load(Ordering::Relaxed)).next_multiple_of(layout.align())
            - base as usize;
        match start.checked_add(layout.size()) {
            Some(end) if end <= HEAP_LEN => {
                USED.store(end, Ordering::Relaxed);
                // SAFETY: `start` is within `HEAP`.
                unsafe { base.add(start) }
            }
            _ => core::ptr::null_mut(),
        }
    }

    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}
