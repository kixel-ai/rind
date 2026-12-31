use core::cell::Cell;
use core::convert::Infallible;
use core::sync::atomic::{AtomicUsize, Ordering};
#[cfg(not(target_arch = "wasm32"))]
use std::panic::{AssertUnwindSafe, catch_unwind};
#[cfg(not(target_arch = "wasm32"))]
use std::sync::Barrier;
use std::sync::MutexGuard;
#[cfg(not(target_arch = "wasm32"))]
use std::thread;
#[cfg(not(target_arch = "wasm32"))]
use std::vec::Vec;

use super::OnceBox;

/// Counts its drops in `dropped`.
struct Counted<'a> {
    id: usize,
    dropped: &'a AtomicUsize,
}

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        self.dropped.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn builds_once() {
    let dropped = AtomicUsize::new(0);
    let cell = OnceBox::new();
    let build = |id| {
        let dropped = &dropped;
        move || Ok::<_, Infallible>(Counted { id, dropped })
    };
    let Ok(first) = cell.get_or_try_init(build(1));
    let Ok(second) = cell.get_or_try_init(|| -> Result<_, Infallible> { panic!("built twice") });
    assert_eq!(first.id, 1);
    assert!(core::ptr::eq(first, second));
    assert_eq!(dropped.load(Ordering::Relaxed), 0);
    drop(cell);
    assert_eq!(dropped.load(Ordering::Relaxed), 1);
}

/// An initializer that finds the cell filled when it returns, as a thread that
/// loses a race does, drops its own value and returns the winner's.
#[test]
fn loser_is_dropped() {
    let dropped = AtomicUsize::new(0);
    let dropped = &dropped;
    let cell = OnceBox::new();
    let Ok(value) = cell.get_or_try_init(|| {
        let Ok(winner) = cell.get_or_try_init(|| Ok::<_, Infallible>(Counted { id: 1, dropped }));
        assert_eq!(winner.id, 1);
        Ok::<_, Infallible>(Counted { id: 2, dropped })
    });
    assert_eq!(value.id, 1);
    assert_eq!(dropped.load(Ordering::Relaxed), 1);
    drop(cell);
    assert_eq!(dropped.load(Ordering::Relaxed), 2);
}

/// Racing threads all get one value, and every value built is dropped once.
#[cfg(not(target_arch = "wasm32"))]
#[test]
fn racing_threads_agree() {
    const THREADS: usize = 4;
    for _ in 0..if cfg!(miri) { 4 } else { 256 } {
        let built = AtomicUsize::new(0);
        let dropped = AtomicUsize::new(0);
        let cell = OnceBox::new();
        let start = Barrier::new(THREADS);
        let ids: Vec<usize> = thread::scope(|scope| {
            let threads: Vec<_> = (0..THREADS)
                .map(|id| {
                    let (cell, start, built, dropped) = (&cell, &start, &built, &dropped);
                    scope.spawn(move || {
                        start.wait();
                        let Ok(value) = cell.get_or_try_init(|| {
                            built.fetch_add(1, Ordering::Relaxed);
                            Ok::<_, Infallible>(Counted { id, dropped })
                        });
                        value.id
                    })
                })
                .collect();
            threads.into_iter().map(|t| t.join().unwrap()).collect()
        });
        assert!(ids.iter().all(|id| *id == ids[0]), "{ids:?}");
        let built = built.into_inner();
        assert_eq!(dropped.load(Ordering::Relaxed), built - 1);
        drop(cell);
        assert_eq!(dropped.load(Ordering::Relaxed), built);
    }
}

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn stays_empty_after_a_failure() {
    let cell = OnceBox::new();
    assert_eq!(cell.get_or_try_init(|| Err("refused")), Err("refused"));
    let panicked = catch_unwind(AssertUnwindSafe(|| {
        let _ = cell.get_or_try_init(|| -> Result<_, Infallible> { panic!("initializer") });
    }));
    assert!(panicked.is_err());
    assert_eq!(cell.get_or_try_init(|| Ok::<_, Infallible>(3)), Ok(&3));
}

/// Fails to compile, as ambiguous, if `$type` implements `$trait`.
macro_rules! assert_not_impl {
    ($type:ty: $trait:ident) => {
        const _: () = {
            trait Ambiguous<A> {
                const CHECK: () = ();
            }
            impl<T: ?Sized> Ambiguous<()> for T {}
            impl<T: ?Sized + $trait> Ambiguous<u8> for T {}
            <$type as Ambiguous<_>>::CHECK
        };
    };
}

const _: () = {
    const fn send_sync<T: Send + Sync>() {}
    send_sync::<OnceBox<u8>>();
};
// `Cell` is `Send` alone, and `MutexGuard` is `Sync` alone.
assert_not_impl!(OnceBox<Cell<u8>>: Sync);
assert_not_impl!(OnceBox<MutexGuard<'static, u8>>: Sync);
assert_not_impl!(OnceBox<MutexGuard<'static, u8>>: Send);
