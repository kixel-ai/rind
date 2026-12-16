// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

/// Splits one test's `$cases` cases into a test per shard, which nextest runs
/// in parallel: shard `s` of `n` hands `$run` the indices `s`, `s + n`, and so
/// on, and the shard test's fully qualified name, which proptest needs to fork.
/// `$run` asserts its corpus holds `$cases` cases. Takes a module of its
/// own, whose `shards_cover_every_case` fails unless the shards listed run each
/// case exactly once.
macro_rules! sharded {
    ($cases:expr, $run:path; $(#[test] fn $name:ident($shard:literal);)+) => {
        pub(super) const SHARDS: &[usize] = &[$($shard),+];

        fn cases(shard: usize) -> impl ExactSizeIterator<Item = usize> {
            (0..$cases).skip(shard).step_by(SHARDS.len())
        }

        $(
            #[test]
            fn $name() {
                $run(cases($shard), concat!(module_path!(), "::", stringify!($name)));
            }
        )+

        #[test]
        fn shards_cover_every_case() {
            let cover = |shards: &[usize]| {
                let mut ran: Vec<usize> = shards.iter().flat_map(|s| cases(*s)).collect();
                ran.sort_unstable();
                ran.into_iter().eq(0..$cases)
            };
            assert!(cover(SHARDS));
            for missing in 0..SHARDS.len() {
                let mut rest = SHARDS.to_vec();
                rest.remove(missing);
                assert!(!cover(&rest), "shard {missing} runs no case of its own");
            }
        }
    };
}
pub(crate) use sharded;
