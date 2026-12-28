//! Differential checks for the executable standard-library models in `Rind.Core.*`.
use std::cell::Cell;
use std::hint::black_box;
use std::mem::ManuallyDrop;
use std::num::NonZeroU32;
use std::ops::DerefMut;

use crate::From::{Rind, Vector};
use crate::{Run, hex};

struct Case {
    a: Vec<u8>,
    b: Vec<u8>,
    x: u64,
    y: u64,
}

impl Case {
    fn array<const N: usize>(&self) -> [u8; N] {
        std::array::from_fn(|i| self.b.get(i).copied().unwrap_or_default())
    }

    // Match a small set of const generic lengths, including the zero case.
    fn width(&self) -> usize {
        (self.x % 3) as usize
    }

    fn range(&self) -> bool {
        let start = self.x as u8;
        let end = self.y as u8;
        let item = self.a.first().copied().unwrap_or_default();
        let mut range = start..=end;
        if self.b.first().is_some_and(|b| b % 2 == 1) {
            for _ in range.by_ref() {}
        }
        range.contains(&item)
    }
}

fn number(n: impl std::fmt::Display) -> String {
    n.to_string()
}

fn flag(b: bool) -> String {
    (b as u8).to_string()
}

fn opt<T>(v: Option<T>, show: impl FnOnce(T) -> String) -> String {
    v.map_or_else(|| "none".to_owned(), show)
}

fn pair(a: String, b: String) -> String {
    format!("{a} {b}")
}

fn split((head, tail): (&u8, &[u8])) -> String {
    pair(number(head), hex(tail))
}

fn mutated(x: u8) -> u8 {
    x ^ 0xa5
}

fn mutate(xs: &mut [u8]) {
    xs.iter_mut().for_each(|x| *x = mutated(*x));
}

fn flat_chunks<const N: usize>(arrays: &[[u8; N]]) -> String {
    hex(arrays.as_flattened())
}

fn as_chunks<const N: usize>(i: &Case) -> String {
    let (chunks, rest) = i.a.as_chunks::<N>();
    pair(flat_chunks(chunks), hex(rest))
}

fn as_chunks_mut<const N: usize>(i: &Case) -> String {
    let mut a = i.a.clone();
    let (chunks, rest) = a.as_chunks_mut::<N>();
    let before = pair(flat_chunks(chunks), hex(rest));
    mutate(chunks.as_flattened_mut());
    mutate(rest);
    pair(before, hex(&a))
}

fn width(i: &Case, by_width: [fn(&Case) -> String; 3]) -> String {
    by_width[i.width()](i)
}

fn flatten(i: &Case, mutable: bool) -> String {
    // Use [[T; 2]] with empty, singleton and multi-array inputs.
    let mut rows = i.a.as_chunks::<2>().0.to_vec();
    if mutable {
        let slice = rows.as_flattened_mut();
        let before = hex(slice);
        mutate(slice);
        pair(before, flat_chunks(&rows))
    } else {
        hex(rows.as_flattened())
    }
}

fn branch(i: &Case) -> String {
    // The real ? operator calls Try::branch. Record the value seen by the
    // continuation, so incorrect break and continue arms cannot agree.
    let mut seen = None;
    let mut use_qmark = || {
        let value = i.a.first().copied()?;
        seen = Some(value);
        Some(())
    };
    let _ = use_qmark();
    opt(seen, number)
}

#[expect(
    clippy::needless_question_mark,
    reason = "the question mark exercises the real FromResidual impl"
)]
fn residual() -> Option<u8> {
    // The None branch of ? calls FromResidual.
    Some(None::<u8>?)
}

struct Byte(u8);

impl Clone for Byte {
    fn clone(&self) -> Self {
        Self(self.0.wrapping_add(1))
    }
}

fn option_clone(i: &Case) -> String {
    let value = i.a.first().copied().map(Byte);
    opt(Clone::clone(&value), |b| number(b.0))
}

fn as_mut(i: &Case) -> String {
    let mut v = i.a.clone();
    let s = AsMut::<[u8]>::as_mut(&mut v);
    let before = hex(s);
    mutate(s);
    pair(before, hex(&v))
}

fn extend(i: &Case) -> String {
    let mut v = i.a.clone();
    Extend::<&u8>::extend(&mut v, &i.b);
    hex(&v)
}

type Model = (&'static str, fn(&Case) -> String);

const MODELS: &[Model] = &[
    ("core.slice.Slice.first", |i| opt(i.a.first(), number)),
    ("core.slice.Slice.split_first", |i| {
        opt(i.a.split_first(), split)
    }),
    ("core.option.Option.as_deref_mut", |i| {
        let mut value = (i.x & 1 == 1).then(|| i.a.clone());
        let before = opt(value.as_deref_mut(), |view| {
            let before = hex(view);
            mutate(view);
            before
        });
        pair(before, opt(value.as_deref(), hex))
    }),
    ("Mut0Slice.Insts.CoreDefaultDefault.default", |_| {
        hex(<&mut [u8]>::default())
    }),
    ("core.option.Option.unwrap_or_default", |i| {
        let mut value = (i.x & 1 == 1).then(|| i.a.clone());
        let view = value.as_deref_mut().unwrap_or_default();
        let before = hex(view);
        mutate(view);
        pair(before, opt(value.as_deref(), hex))
    }),
    (
        "core.option.Option.Insts.CoreOpsTry_traitTry.branch",
        branch,
    ),
    (
        "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual",
        |_| opt(residual(), number),
    ),
    ("core.slice.SliceArray.as_flattened_mut", |i| {
        flatten(i, true)
    }),
    ("core.slice.SliceArray.as_flattened", |i| flatten(i, false)),
    (
        "core.option.Option.Insts.CoreCloneClone.clone",
        option_clone,
    ),
    ("Shared0Slice.Insts.CoreCmpPartialEqArray.eq", |i| {
        flag(PartialEq::<[u8; 2]>::eq(&i.a.as_slice(), &i.array::<2>()))
    }),
    ("core.num.I8.unsigned_abs", |i| {
        number((i.x as i8).unsigned_abs())
    }),
    ("core.slice.Slice.as_chunks", |i| {
        width(i, [as_chunks::<0>, as_chunks::<1>, as_chunks::<2>])
    }),
    ("core.slice.Slice.as_chunks_mut", |i| {
        width(
            i,
            [as_chunks_mut::<0>, as_chunks_mut::<1>, as_chunks_mut::<2>],
        )
    }),
    (
        "Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from",
        |i| opt(usize::try_from(i.x).ok(), number),
    ),
    ("core.slice.raw.from_mut", |i| {
        let mut x = i.x as u8;
        let s = std::slice::from_mut(&mut x);
        let before = hex(s);
        mutate(s);
        pair(before, number(x))
    }),
    ("core.num.Usize.next_multiple_of", |i| {
        number((i.x as usize).next_multiple_of(i.y as usize))
    }),
    ("core.mem.manually_drop.ManuallyDrop.new", |i| {
        number(ManuallyDrop::into_inner(ManuallyDrop::new(i.x)))
    }),
    (
        "core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref",
        |i| number(*ManuallyDrop::new(i.x)),
    ),
    (
        "core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDerefMut.deref_mut",
        |i| {
            let mut value = ManuallyDrop::new(i.x as u8);
            let view = DerefMut::deref_mut(&mut value);
            let before = *view;
            *view = mutated(*view);
            pair(number(before), number(ManuallyDrop::into_inner(value)))
        },
    ),
    ("BoxSlice.Insts.CoreConvertFromShared0Slice.from", |i| {
        hex(&Box::<[u8]>::from(i.a.as_slice()))
    }),
    ("alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut", as_mut),
    ("alloc.vec.Vec.Insts.CoreConvertAsMutSlice", as_mut),
    (
        "alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend",
        extend,
    ),
    (
        "alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT",
        extend,
    ),
    ("core.num.U64.ilog2", |i| number(i.x.ilog2())),
    ("core.ops.range.RangeInclusive.contains", |i| {
        flag(i.range())
    }),
    ("core.option.Option.Insts.CoreCmpPartialEqOption.eq", |i| {
        flag(i.a.first() == i.b.first())
    }),
    ("Mut1A.Insts.CoreCmpPartialEqMut0B.eq", |i| {
        flag(<&mut u64>::eq(&&mut { i.x }, &&mut { i.y }))
    }),
    ("core.num.nonzero.NonZero.get", |i| {
        number(NonZeroU32::new((i.x as u32).max(1)).unwrap().get())
    }),
    ("core.convert.FromU64Bool", |i| {
        number(u64::from(i.x & 1 == 1))
    }),
    ("I32.Insts.CoreConvertFromU8.from", |i| {
        number(i32::from(i.y as u8))
    }),
    ("I64.Insts.CoreConvertFromU32.from", |i| {
        number(i64::from(i.y as u32))
    }),
    (
        "U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from",
        |i| opt(u8::try_from(i.y as usize).ok(), number),
    ),
    (
        "U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from",
        |i| opt(u16::try_from(i.y as usize).ok(), number),
    ),
    (
        "core.option.Option.Insts.CoreDefaultDefault.default",
        |_| opt(Option::<u8>::default(), number),
    ),
    ("alloc.vec.Vec.into_boxed_slice", |i| {
        hex(&i.a.clone().into_boxed_slice())
    }),
    ("core.num.U32.wrapping_div", |i| {
        number((i.x as u32).wrapping_div(i.y as u32))
    }),
    ("core.num.U32.wrapping_rem", |i| {
        number((i.x as u32).wrapping_rem(i.y as u32))
    }),
    ("core.num.U64.wrapping_rem", |i| {
        number(i.x.wrapping_rem(i.y))
    }),
    ("Shared0T.Insts.CoreConvertAsRef.as_ref", |i| {
        hex(<&[u8] as AsRef<[u8]>>::as_ref(&i.a.as_slice()))
    }),
    ("Slice.Insts.CoreConvertAsRefSlice.as_ref", |i| {
        hex(<[u8] as AsRef<[u8]>>::as_ref(i.a.as_slice()))
    }),
];

pub fn names() -> impl Iterator<Item = &'static str> {
    MODELS.iter().map(|(name, _)| *name)
}

thread_local! {
    static IN_ORACLE: Cell<bool> = const { Cell::new(false) };
}

/// Keep expected Rust panics out of stderr while preserving other diagnostics.
pub fn install_panic_hook() {
    let previous = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if !IN_ORACLE.get() {
            previous(info);
        }
    }));
}

pub(crate) fn catch<T>(
    oracle: impl FnOnce() -> T + std::panic::UnwindSafe,
) -> std::thread::Result<T> {
    IN_ORACLE.set(true);
    let result = std::panic::catch_unwind(oracle);
    IN_ORACLE.set(false);
    result
}

pub fn run(run: &mut Run) {
    // The check is in the release-built oracle itself, so overriding Cargo's
    // package profile cannot quietly replace panics with wrapping.
    assert!(
        catch(|| black_box(usize::MAX) + black_box(1)).is_err(),
        "the core oracle must be compiled with overflow checks"
    );
    let numbers = [
        (0, 0),
        (0, 1),
        (1, 1),
        (2, 0),
        (3, 2),
        (4, 2),
        (0x80, 7),
        (0x8000, 8),
        (0x8000_0000, 31),
        (0xffff_ffff, 2),
        (1 << 32, 32),
        (1 << 63, 63),
        (0x100, 64),
        (u64::MAX, 1),
        (u64::MAX, 2),
        (u64::MAX, u64::MAX),
        (usize::MAX as u64, 0),
        (usize::MAX as u64, 2),
        (255, 255),
        (255, 256),
        (0, 65535),
        (0, 65536),
        (3, 1),
        (3, 9),
    ];
    let slices: &[(&[u8], &[u8])] = &[
        (&[], &[]),
        (&[], &[1]),
        (&[1], &[]),
        (&[1], &[1]),
        (&[1], &[2]),
        (&[1, 2], &[1, 2]),
        (&[1, 2], &[1, 3]),
        (&[2, 1], &[1, 2]),
        (&[0, 128, 255], &[3, 0, 5]),
        (&[255, 4, 5, 6, 7], &[1, 2, 3, 4, 5, 6, 7, 8]),
    ];
    for (x, y) in numbers {
        for &(a, b) in slices {
            check(
                run,
                Vector,
                &Case {
                    a: a.to_vec(),
                    b: b.to_vec(),
                    x,
                    y,
                },
            );
        }
    }
    random(run);
}

pub(crate) fn random(run: &mut Run) {
    for _ in 0..run.random {
        let x = run.rng.u64();
        let y = run.rng.u64();
        let len = (x >> 60) as usize;
        let other_len = (y >> 60) as usize;
        let a = run.rng.bytes(len);
        let b = run.rng.bytes(other_len);
        check(run, Rind, &Case { a, b, x, y });
    }
}

fn check(run: &mut Run, from: crate::From, case: &Case) {
    let args = [hex(&case.a), hex(&case.b), number(case.x), number(case.y)];
    for &(model, oracle) in MODELS {
        let want = catch(|| oracle(case)).unwrap_or_else(|_| "panic".to_owned());
        run.check(
            from,
            "Rust core oracle",
            &[model, &args[0], &args[1], &args[2], &args[3]],
            &want,
        );
    }
}
