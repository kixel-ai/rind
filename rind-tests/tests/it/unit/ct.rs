// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Mark test inputs secret and release outputs for assertions under ctgrind.

#[cfg(target_os = "none")]
use alloc::boxed::Box;

use rind::__ctgrind::{MemState, RunningMode, mark_memory, running_on_valgrind};

fn mark<T>(values: &mut [T], state: MemState) {
    if running_on_valgrind() == RunningMode::Valgrind {
        mark_memory(values.as_mut_ptr().cast(), size_of_val(values), state).unwrap();
    }
}

pub(super) fn secret_slice<T>(values: &mut [T]) {
    mark(values, MemState::Undefined);
}

pub(super) fn public_slice<T>(values: &mut [T]) {
    mark(values, MemState::Defined);
}

pub(super) fn into_public<T>(mut value: T) -> T {
    public_slice(core::slice::from_mut(&mut value));
    value
}

pub(super) fn public_bytes(bytes: &[u8]) -> Box<[u8]> {
    let mut copy = Box::from(bytes);
    public_slice(&mut copy);
    copy
}
