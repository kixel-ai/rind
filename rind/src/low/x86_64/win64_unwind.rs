// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Checks that Windows can unwind an assembly routine's frame from any of its
//! instructions, as it does to dispatch an exception.

#![allow(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::unwrap_used,
    reason = "a test harness, which uses fixed layouts and panics on failure"
)]

use core::ffi::c_void;
use core::ptr::{null, null_mut};
use std::sync::{Mutex, PoisonError};
use std::vec::Vec;

/// `CONTEXT`, as words.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
struct Context([u64; 154]);

const RSP: usize = 19;
const RIP: usize = 31;

/// Where `CONTEXT` holds what a Win64 call preserves: rbx, rsp, rbp, rsi, rdi,
/// r12 to r15, the return address as rip, and xmm6 to xmm15.
fn preserved() -> impl Iterator<Item = usize> {
    (18..=22).chain(27..=31).chain(64..84)
}

/// `EFLAGS`' trap flag, in the word that holds it.
const EFLAGS: usize = 8;
const TRAP: u64 = 0x100 << 32;

/// The exception that starts a trace, and the one each step of it raises.
const START: u32 = 0xe000_5e40;
const SINGLE_STEP: u32 = 0x8000_0004;

const CONTINUE_EXECUTION: i32 = -1;
const CONTINUE_SEARCH: i32 = 0;

/// `EXCEPTION_POINTERS`, whose record starts with its code.
#[repr(C)]
struct Exception {
    record: *mut u32,
    context: *mut Context,
}

/// `DISPATCHER_CONTEXT`.
#[repr(C)]
struct Dispatcher {
    pc: u64,
    image: u64,
    entry: *const c_void,
    frame: u64,
    target: u64,
    context: *mut Context,
    handler: Option<Handler>,
    data: *mut c_void,
    history: *mut c_void,
    scope: u32,
}

type Handler = unsafe extern "system" fn(*mut u32, u64, *mut Context, *mut Dispatcher) -> i32;

#[link(name = "kernel32")]
unsafe extern "system" {
    fn AddVectoredExceptionHandler(
        first: u32,
        handler: unsafe extern "system" fn(*mut Exception) -> i32,
    ) -> *mut c_void;
    fn RemoveVectoredExceptionHandler(handle: *mut c_void) -> u32;
    fn RaiseException(code: u32, flags: u32, count: u32, arguments: *const usize);
    fn RtlLookupFunctionEntry(pc: u64, image: *mut u64, history: *mut c_void) -> *const c_void;
    fn RtlVirtualUnwind(
        kind: u32,
        image: u64,
        pc: u64,
        entry: *const c_void,
        context: *mut Context,
        data: *mut *mut c_void,
        frame: *mut u64,
        pointers: *mut c_void,
    ) -> Option<Handler>;
}

/// The routine being traced.
struct Trace {
    routine: u64,
    /// The caller's registers as the routine must return them, once called.
    caller: Option<Context>,
    steps: usize,
    /// Each instruction unwinding failed at, as an offset into the routine.
    failed: Vec<u64>,
}

static TRACE: Mutex<Option<Trace>> = Mutex::new(None);

/// Held for a whole trace, since a handler sees every thread's exceptions.
static ONE_TRACE: Mutex<()> = Mutex::new(());

/// Runs `call`, which calls `routine` once, and at each of its instructions
/// checks that Windows' unwinder finds the caller with every register the
/// Win64 ABI preserves. It takes over the process's single-step exceptions, so
/// traces run one at a time.
pub(super) fn check(routine: usize, call: impl FnOnce()) {
    // A trace that failed poisons the lock but leaves nothing behind.
    let _one = ONE_TRACE.lock().unwrap_or_else(PoisonError::into_inner);
    *TRACE.lock().unwrap() = Some(Trace {
        routine: routine as u64,
        caller: None,
        steps: 0,
        failed: Vec::new(),
    });
    // SAFETY: `step` is a vectored handler. The exception is one it continues.
    unsafe {
        let handle = AddVectoredExceptionHandler(1, step);
        assert!(!handle.is_null());
        RaiseException(START, 0, 0, null());
        call();
        assert_ne!(RemoveVectoredExceptionHandler(handle), 0);
    }
    let trace = TRACE.lock().unwrap().take().unwrap();
    assert!(trace.steps > 1000, "traced only {} steps", trace.steps);
    assert!(
        trace.failed.is_empty(),
        "cannot unwind from offsets {:x?}",
        trace.failed
    );
}

/// Steps from the starting exception to the traced routine's return, checking
/// each instruction of the routine before it runs.
unsafe extern "system" fn step(exception: *mut Exception) -> i32 {
    // SAFETY: Windows passes a valid record and context.
    let (code, context) = unsafe { (*(*exception).record, &mut *(*exception).context) };
    if code != START && code != SINGLE_STEP {
        return CONTINUE_SEARCH;
    }
    let mut guard = TRACE.lock().unwrap();
    let trace = guard.as_mut().unwrap();
    let pc = context.0[RIP];
    if pc == trace.routine {
        // SAFETY: a routine starts with its return address on the stack.
        trace.caller = Some(unsafe { leaf(*context) });
    }
    if let Some(caller) = &trace.caller {
        if pc == caller.0[RIP] {
            context.0[EFLAGS] &= !TRAP;
            return CONTINUE_EXECUTION;
        }
        trace.steps += 1;
        // SAFETY: the context is of a thread stopped at `pc`.
        let unwound = unsafe { unwind((*exception).record, context) };
        if preserved().any(|i| unwound.0[i] != caller.0[i]) {
            trace.failed.push(pc.wrapping_sub(trace.routine));
        }
    }
    context.0[EFLAGS] |= TRAP;
    CONTINUE_EXECUTION
}

/// The caller of a function that has not moved the stack pointer or changed a
/// register it must preserve.
///
/// # Safety
///
/// The stack pointer in `context` must be at a return address.
unsafe fn leaf(mut context: Context) -> Context {
    // SAFETY: the caller's.
    context.0[RIP] = unsafe { *(context.0[RSP] as *const u64) };
    context.0[RSP] += 8;
    context
}

/// The context of the caller of the function `context` is in, as Windows
/// finds it to dispatch the exception `record` past that function's handler.
///
/// # Safety
///
/// `context` must be of a thread stopped at `record`'s exception.
unsafe fn unwind(record: *mut u32, context: &Context) -> Context {
    let pc = context.0[RIP];
    let mut image = 0;
    // SAFETY: the history table is optional.
    let entry = unsafe { RtlLookupFunctionEntry(pc, &mut image, null_mut()) };
    if entry.is_null() {
        // SAFETY: only a leaf function has no entry.
        return unsafe { leaf(*context) };
    }
    let mut unwound = *context;
    let (mut data, mut frame) = (null_mut(), 0);
    // SAFETY: `entry` is the function's at `pc`. 1 asks for its exception
    // handler.
    let handler = unsafe {
        RtlVirtualUnwind(
            1,
            image,
            pc,
            entry,
            &mut unwound,
            &mut data,
            &mut frame,
            null_mut(),
        )
    };
    if let Some(handler) = handler {
        let mut dispatcher = Dispatcher {
            pc,
            image,
            entry,
            frame,
            target: 0,
            context: &mut unwound,
            handler: Some(handler),
            data,
            history: null_mut(),
            scope: 0,
        };
        // SAFETY: these are the arguments Windows passes a handler.
        let disposition = unsafe { handler(record, frame, &mut { *context }, &mut dispatcher) };
        assert_eq!(disposition, 1, "the handler must continue the search");
    }
    unwound
}
