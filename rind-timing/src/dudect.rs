//! dudect's leak test: Reparaz, Balasch, and Verbauwhede, "Dude, is my code
//! constant time?" (DATE 2017), following its reference implementation,
//! <https://github.com/oreparaz/dudect/blob/master/src/dudect.h>.
//!
//! An operation is timed on inputs of two classes, in random order, and
//! Welch's t-test compares the two classes' times: once raw, once below each
//! of 100 percentile cutoffs, which drop the long tail that interrupts add,
//! and once on the squared distance from the class mean, which catches a
//! difference in spread rather than in mean.
//!
//! Each such A/B test runs between two A/A controls, whose classes both hold
//! the fixed secret, so only noise can tell them apart. A control over the
//! threshold voids the run, and a case leaks only if two runs cross it.

use std::hint::black_box;
use std::time::Instant;

use crate::clock::ticks;

/// The |t| the paper takes as strong evidence of a leak. dudect.h asks for
/// 10; here the controls and the second run weed out noise instead.
pub const THRESHOLD: f64 = 4.5;

/// The cropped tests, as in dudect.h.
const CROPS: usize = 100;

/// The fewest timer ticks one measurement may span. An operation shorter than
/// this is repeated, since a coarse counter (24 MHz on Apple's cores) would
/// otherwise round most of its times to the same few ticks.
const MIN_TICKS: u64 = 200;

pub struct Config {
    /// How long each test measures for, once every t-test it reports has
    /// `enough` measurements, the second-order one included, which starts
    /// only once the fixed class has that many.
    pub seconds: f64,
    /// dudect.h's `enough_measurements`: a t-test with fewer gives no
    /// verdict.
    pub enough: usize,
    /// The counter's rate, from [`crate::clock::ticks_per_second`].
    pub ticks_per_second: u64,
}

/// An A/B test and the A/A controls around it.
pub struct Run {
    pub before: Report,
    pub test: Report,
    pub after: Report,
}

impl Run {
    pub fn outcome(&self) -> Outcome {
        if self.before.crosses() || self.after.crosses() {
            Outcome::Void
        } else if self.test.crosses() {
            Outcome::Crossed
        } else {
            Outcome::Below
        }
    }
}

/// What one [`Run`] of a case shows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The A/B test stayed below the threshold, as did both controls.
    Below,
    /// The A/B test crossed it, and neither control did.
    Crossed,
    /// A control crossed it, so the A/B test shows nothing either way.
    Void,
}

/// What a case's two runs show together.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Neither run crossed the threshold.
    Clean,
    /// One run crossed it and the other did not.
    Unrepeated,
    /// Both runs crossed it, all four controls quiet.
    Leak,
    /// A control crossed it: run the case again on a quieter machine.
    Void,
}

impl Verdict {
    pub fn new(runs: [Outcome; 2]) -> Self {
        match runs {
            [Outcome::Void, _] | [_, Outcome::Void] => Self::Void,
            [Outcome::Crossed, Outcome::Crossed] => Self::Leak,
            [Outcome::Below, Outcome::Below] => Self::Clean,
            _ => Self::Unrepeated,
        }
    }
}

/// One test's result.
pub struct Report {
    /// Measurements in the raw t-test.
    pub measurements: usize,
    /// Calls of the operation each measurement times.
    pub reps: u64,
    /// The t-test with the largest |t|.
    pub test: Test,
    /// Its t statistic: positive when the fixed class is slower.
    pub t: f64,
    /// The difference in mean ticks per call that t-test saw, fixed minus
    /// random.
    pub delta: f64,
}

impl Report {
    fn crosses(&self) -> bool {
        self.t.abs() > THRESHOLD
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Test {
    Raw,
    /// Only times below the given percentile of the first batch.
    Cropped(f64),
    SecondOrder,
}

impl std::fmt::Display for Test {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Raw => f.write_str("raw"),
            Self::Cropped(p) => write!(f, "below p{:.1}", p * 100.0),
            Self::SecondOrder => f.write_str("second order"),
        }
    }
}

/// The two classes of input: `[fixed, random]`, each a power of two in
/// length. The fixed class holds one secret, as many times as the random
/// class holds secrets.
pub type Classes<T> = [Vec<T>; 2];

/// Builds [`Classes`] of `len` values each.
pub fn classes<T: Clone>(len: usize, fixed: T, random: impl FnMut() -> T) -> Classes<T> {
    [
        vec![fixed; len],
        std::iter::repeat_with(random).take(len).collect(),
    ]
}

/// Tests `op` on what `build` makes from `classes`, between two controls
/// whose classes both hold the fixed secret.
pub fn run<S: Clone, T, R>(
    config: &Config,
    classes: &Classes<S>,
    build: impl Fn(&S) -> T,
    op: impl Fn(&T) -> R,
) -> Run {
    let control = [classes[0].clone(), classes[0].clone()];
    Run {
        before: measure(config, &control, &build, &op),
        test: measure(config, classes, &build, &op),
        after: measure(config, &control, &build, &op),
    }
}

/// Times `op` on what `build` makes from inputs drawn from `classes` at
/// random, until `config`'s budget is spent.
///
/// As in dudect.h, each measurement gets an input of its own: every batch
/// builds its inputs in the random order of their classes, then times them
/// in that order. Reusing a few values per class instead would give each
/// class the costs of its values' addresses, from the cache sets and the
/// store-to-load aliasing they fall in, which never average out.
fn measure<S, T, R>(
    config: &Config,
    classes: &Classes<S>,
    build: impl Fn(&S) -> T,
    op: impl Fn(&T) -> R,
) -> Report {
    let len = classes[0].len();
    assert!(len.is_power_of_two() && classes[1].len() == len);
    let mask = len - 1;
    let draw = |draws: &mut Vec<u8>, count: usize| -> (Vec<T>, Vec<usize>) {
        draws.resize(count * 4, 0);
        rind::rand::fill(draws).expect("system random source");
        draws
            .as_chunks::<4>()
            .0
            .iter()
            .map(|draw| {
                let draw = u32::from_le_bytes(*draw) as usize;
                let c = draw & 1;
                (build(&classes[c][(draw >> 1) & mask]), c)
            })
            .unzip()
    };
    let mut draws = Vec::new();

    // Warm up, and repeat a call that spans too few ticks.
    let (inputs, _) = draw(&mut draws, (config.enough / 50).max(1));
    let mut warm: Vec<u64> = inputs
        .iter()
        .map(|input| time(1, || op(black_box(input))))
        .collect();
    drop(inputs);
    warm.sort_unstable();
    let median = warm[warm.len() / 2].max(1);
    let reps = MIN_TICKS.div_ceil(median).next_power_of_two();

    // About a quarter second of measurements a batch: the first batch sets
    // the crop cutoffs. At most half of `enough` bounds the memory its inputs
    // take, about 100 MB of 9 KB messages.
    let batch = ((config.ticks_per_second / 4) / (median * reps)) as usize;
    let batch = batch.clamp(config.enough / 10, config.enough / 2);

    let mut stats: Option<Stats> = None;
    let start = Instant::now();
    loop {
        let (inputs, class) = draw(&mut draws, batch);
        let times: Vec<u64> = inputs
            .iter()
            .map(|input| time(reps, || op(black_box(input))))
            .collect();
        drop(inputs);

        let Some(stats) = &mut stats else {
            stats = Some(Stats::new(&times, config.enough));
            continue;
        };
        for (&time, &c) in times.iter().zip(&class) {
            stats.push(time as f64, c);
        }
        if stats.enough() && start.elapsed().as_secs_f64() >= config.seconds {
            return stats.report(reps);
        }
    }
}

/// The ticks `reps` calls of `op` take.
#[inline(always)]
fn time<R>(reps: u64, op: impl Fn() -> R) -> u64 {
    let begin = ticks();
    for _ in 0..reps {
        black_box(op());
    }
    ticks().wrapping_sub(begin)
}

/// Welch's t-test, updated one value at a time.
#[derive(Clone, Copy, Default)]
struct Welch {
    n: [f64; 2],
    mean: [f64; 2],
    m2: [f64; 2],
}

impl Welch {
    fn push(&mut self, x: f64, class: usize) {
        self.n[class] += 1.0;
        let delta = x - self.mean[class];
        self.mean[class] += delta / self.n[class];
        self.m2[class] += delta * (x - self.mean[class]);
    }

    fn len(&self) -> f64 {
        self.n[0] + self.n[1]
    }

    fn t(&self) -> f64 {
        // Equal means show no difference, even in times that never vary.
        if self.mean[0] == self.mean[1] {
            return 0.0;
        }
        let var = |c: usize| self.m2[c] / (self.n[c] - 1.0) / self.n[c];
        (self.mean[0] - self.mean[1]) / (var(0) + var(1)).sqrt()
    }
}

struct Stats {
    enough: f64,
    cutoffs: [f64; CROPS],
    /// Raw, then one per cutoff, then second order.
    tests: [Welch; CROPS + 2],
}

impl Stats {
    /// Sets the crop cutoffs from a first batch, as dudect.h does: the
    /// percentiles `1 - 0.5^(10 (i + 1) / 100)`, which crowd towards the top
    /// where the tail starts.
    fn new(first: &[u64], enough: usize) -> Self {
        let mut sorted = first.to_vec();
        sorted.sort_unstable();
        let cutoffs = std::array::from_fn(|i| {
            let p = percentile(i);
            sorted[(sorted.len() as f64 * p) as usize] as f64
        });
        Self {
            enough: enough as f64,
            cutoffs,
            tests: [Welch::default(); CROPS + 2],
        }
    }

    fn push(&mut self, x: f64, class: usize) {
        self.tests[0].push(x, class);
        // The cutoffs rise, so `x` falls below every one from this on.
        let from = self.cutoffs.partition_point(|&cutoff| x >= cutoff);
        for test in &mut self.tests[1 + from..=CROPS] {
            test.push(x, class);
        }
        if self.tests[0].n[0] > self.enough {
            let centered = x - self.tests[0].mean[class];
            self.tests[CROPS + 1].push(centered * centered, class);
        }
    }

    /// Whether the second-order test, the last to fill, has a verdict.
    fn enough(&self) -> bool {
        self.tests[CROPS + 1].len() > self.enough
    }

    fn report(&self, reps: u64) -> Report {
        let (i, welch) = self
            .tests
            .iter()
            .enumerate()
            .filter(|(_, w)| w.len() > self.enough && !w.t().is_nan())
            .max_by(|a, b| a.1.t().abs().total_cmp(&b.1.t().abs()))
            .expect("the raw test has enough measurements");
        let test = match i {
            0 => Test::Raw,
            i if i <= CROPS => Test::Cropped(percentile(i - 1)),
            _ => Test::SecondOrder,
        };
        let delta = match test {
            Test::SecondOrder => f64::NAN,
            _ => (welch.mean[0] - welch.mean[1]) / reps as f64,
        };
        Report {
            measurements: self.tests[0].len() as usize,
            reps,
            test,
            t: welch.t(),
            delta,
        }
    }
}

fn percentile(i: usize) -> f64 {
    1.0 - 0.5f64.powf(10.0 * (i + 1) as f64 / CROPS as f64)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// SplitMix64, so each test sees the same times on every run.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }

        /// Uniform below `n`.
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    /// The report on 200,000 synthetic times, each `shape`'s for its class.
    fn report(seed: u64, shape: impl Fn(&mut Rng, usize) -> u64) -> Report {
        let mut rng = Rng(seed);
        let mut draw = || {
            let class = rng.below(2) as usize;
            (shape(&mut rng, class), class)
        };
        let first: Vec<u64> = (0..5_000).map(|_| draw().0).collect();
        let mut stats = Stats::new(&first, 10_000);
        for _ in 0..200_000 {
            let (time, class) = draw();
            stats.push(time as f64, class);
        }
        assert!(stats.enough());
        stats.report(1)
    }

    /// About 10,000 ticks, give or take 60, and for one call in 50 an
    /// interrupt's tail of up to 200,000 more.
    fn call(rng: &mut Rng) -> u64 {
        let jitter: u64 = (0..12).map(|_| rng.below(60)).sum();
        let interrupt = match rng.below(50) {
            0 => rng.below(200_000),
            _ => 0,
        };
        10_000 + jitter + interrupt
    }

    /// The fixed class takes 5 ticks more.
    fn leaky(rng: &mut Rng, class: usize) -> u64 {
        call(rng) + if class == 0 { 5 } else { 0 }
    }

    fn equal(rng: &mut Rng, _: usize) -> u64 {
        call(rng)
    }

    fn run(before: Report, test: Report, after: Report) -> Outcome {
        Run {
            before,
            test,
            after,
        }
        .outcome()
    }

    #[test]
    fn flags_a_synthetic_leak() {
        let outcomes = [1, 2].map(|seed| {
            let test = report(seed, leaky);
            // The tail hides 5 ticks from the raw test, so this also needs
            // the cropping.
            assert!(matches!(test.test, Test::Cropped(_)), "{:?}", test.test);
            assert!((test.delta - 5.0).abs() < 1.0, "{}", test.delta);
            run(report(seed + 10, equal), test, report(seed + 20, equal))
        });
        assert_eq!(outcomes, [Outcome::Crossed; 2]);
        assert_eq!(Verdict::new(outcomes), Verdict::Leak);
    }

    // Two classes of one mean, one twice as spread as the other.
    #[test]
    fn flags_a_leak_in_spread_alone() {
        let spread = |rng: &mut Rng, class| match class {
            0 => 10_000 + 2 * rng.below(101),
            _ => 10_050 + rng.below(101),
        };
        assert!(report(3, spread).crosses());

        // The raw means agree, so with every time cropped only the
        // second-order test sees it.
        let mut rng = Rng(4);
        let mut stats = Stats::new(&[0], 10_000);
        for _ in 0..200_000 {
            let class = rng.below(2) as usize;
            stats.push(spread(&mut rng, class) as f64, class);
        }
        assert!(stats.tests[0].t().abs() < THRESHOLD);
        let report = stats.report(1);
        assert_eq!(report.test, Test::SecondOrder);
        assert!(report.crosses());
    }

    #[test]
    fn passes_equal_classes() {
        let outcomes = [100, 200].map(|seed| {
            run(
                report(seed, equal),
                report(seed + 1, equal),
                report(seed + 2, equal),
            )
        });
        assert_eq!(outcomes, [Outcome::Below; 2]);
        assert_eq!(Verdict::new(outcomes), Verdict::Clean);

        // Times that never vary have no variance to divide by.
        assert_eq!(report(5, |_, _| 10_000).t, 0.0);
    }

    // A control that crosses the threshold, on either side, voids the run it
    // surrounds and the case with it, whatever the other run shows.
    #[test]
    fn a_noisy_control_voids_the_case() {
        for test in [leaky, equal] {
            let before = run(report(6, leaky), report(7, test), report(8, equal));
            let after = run(report(6, equal), report(7, test), report(8, leaky));
            assert_eq!([before, after], [Outcome::Void; 2]);
        }
        for other in [Outcome::Below, Outcome::Crossed, Outcome::Void] {
            assert_eq!(Verdict::new([Outcome::Void, other]), Verdict::Void);
            assert_eq!(Verdict::new([other, Outcome::Void]), Verdict::Void);
        }
    }

    #[test]
    fn a_leak_must_repeat() {
        use Outcome::{Below, Crossed};
        assert_eq!(Verdict::new([Crossed, Below]), Verdict::Unrepeated);
        assert_eq!(Verdict::new([Below, Crossed]), Verdict::Unrepeated);
    }
}
