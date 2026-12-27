//! A global allocator that implements allocation failure and freed-block
//! recording for tests.
//!
//! It records only on the thread that asked, so the rest of the test binary,
//! and tests running beside it, allocate as they would under `System`.
//!
//! Is this sound? No: it reads a block the program has freed, including bytes
//! it never initialized, such as padding and a vector's spare capacity. It
//! reads them with volatile byte loads into plain integers before handing the
//! block back to `System`, so the compiler cannot assume their contents, and
//! the block is still allocated as far as the system allocator knows. Each
//! user's `detects_a_leak` checks it catches a missing wipe in practice.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

thread_local! {
    /// Whether this thread's frees are being recorded. Cleared while a record
    /// is made, so the record's own allocations are not recorded.
    static RECORDING: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    static FAIL_NEXT: Cell<bool> = const { Cell::new(false) };
}

pub struct Record;

// SAFETY: returns null for the selected allocation failure and otherwise
// forwards to `System`. For recording it only reads a block it is about
// to free. The module documentation explains what that read risks.
unsafe impl GlobalAlloc for Record {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if FAIL_NEXT.try_with(Cell::take).unwrap_or(false) {
            return std::ptr::null_mut();
        }
        // SAFETY: the caller's contract, passed on.
        unsafe { System.alloc(layout) }
    }

    // `realloc` is left to the default, which frees the old block here.
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if RECORDING.get() {
            RECORDING.set(false);
            // SAFETY: `ptr` is `layout.size()` bytes that `System` keeps
            // allocated until the call below.
            let block = (0..layout.size())
                .map(|i| unsafe { ptr.add(i).read_volatile() })
                .collect();
            FREED.with_borrow_mut(|freed| freed.push(block));
            RECORDING.set(true);
        }
        // SAFETY: the caller's contract, passed on.
        unsafe { System.dealloc(ptr, layout) }
    }
}

/// Runs `op` with its first allocation failing on this thread.
#[allow(
    dead_code,
    reason = "only the AWS-LC adapter exercises allocation failure"
)]
pub fn fail_next_allocation<R>(op: impl FnOnce() -> R) -> R {
    struct Reset<'a>(&'a Cell<bool>);

    impl Drop for Reset<'_> {
        fn drop(&mut self) {
            self.0.set(false);
        }
    }

    FAIL_NEXT.with(|fail| {
        let _reset = Reset(fail);
        fail.set(true);
        let result = op();
        assert!(!fail.replace(false), "operation did not try to allocate");
        result
    })
}

/// Counts the blocks freed on this thread while `op` runs that still hold
/// any of `needles`.
// Not `expect`: `heap_scratch.rs` includes this module and compares the
// blocks itself, while the adapters' zeroing tests call this.
#[allow(dead_code, reason = "unused by heap_scratch.rs alone")]
pub fn leaks(needles: &[&[u8]], op: impl FnOnce()) -> usize {
    let ((), blocks) = freed(op);
    blocks
        .iter()
        .filter(|block| {
            needles
                .iter()
                .any(|needle| block.windows(needle.len()).any(|w| w == *needle))
        })
        .count()
}

/// Runs `op`, returning its result and the blocks it freed on this thread, in
/// the order it freed them. The result is dropped after the recording stops.
pub fn freed<R>(op: impl FnOnce() -> R) -> (R, Vec<Vec<u8>>) {
    FREED.with_borrow_mut(Vec::clear);
    RECORDING.set(true);
    let result = op();
    RECORDING.set(false);
    (result, FREED.take())
}
