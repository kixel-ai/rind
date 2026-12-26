//! Times rind's secret operations on the hardware it runs on: dudect's leak
//! test, and the RSA-OAEP decryptions the Marvin toolkit analyses.
//! `admin/timing` runs them; see it for how.

mod cases;
mod clock;
mod dudect;
mod marvin;

use std::process::ExitCode;

use dudect::{Config, Run, Verdict};

const USAGE: &str = "usage:
  rind-timing dudect [--seconds S] [FILTER...]
      runs dudect's leak test twice on a planted leak, which it must find, and
      on each case whose name contains a FILTER (every case without one); each
      run is three tests of at least S seconds (default 10)
  rind-timing marvin KEY CIPHERTEXTS OUT
      times the RSA-OAEP decryption of each ciphertext the Marvin toolkit wrote";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["marvin", key, ciphertexts, out] => marvin::run(key, ciphertexts, out),
        ["dudect", "--seconds", seconds, ref filters @ ..] => dudect(seconds, filters),
        ["dudect", ref filters @ ..] => dudect("10", filters),
        _ => Err(USAGE.into()),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("rind-timing: {e}");
            ExitCode::FAILURE
        }
    }
}

fn dudect(seconds: &str, filters: &[&str]) -> Result<(), String> {
    // A flag out of place, not a case's name.
    if filters.iter().any(|filter| filter.starts_with('-')) {
        return Err(USAGE.into());
    }
    let config = Config {
        seconds: seconds
            .parse()
            .ok()
            .filter(|s: &f64| s.is_finite() && *s >= 0.0)
            .ok_or_else(|| format!("--seconds: not a duration: {seconds}"))?,
        enough: 10_000,
        ticks_per_second: clock::ticks_per_second(),
    };
    let mut cases = cases::all();
    let names: Vec<String> = cases.iter().map(|case| case.name.clone()).collect();
    let planted = cases.remove(0);
    cases.retain(|case| filters.is_empty() || filters.iter().any(|f| case.name.contains(f)));
    if cases.is_empty() {
        return Err(format!(
            "no case matches {filters:?}, only: {}",
            names[1..].join(", ")
        ));
    }
    cases.insert(0, planted);

    println!(
        "{:<33} {:>9} {:>4} {:>8} {:>8} {:>8} {:>10}  test",
        "case", "measured", "reps", "A/A t", "A/B t", "A/A t", "ticks/call"
    );
    // Every case once, then every case again, so what disturbs one run of a
    // case has passed by the other.
    let passes: [Vec<Run>; 2] = [(); 2].map(|()| {
        let runs = cases.iter().map(|case| {
            let run = (case.run)(&config);
            println!(
                "{:<33} {:>9} {:>4} {:>+8.2} {:>+8.2} {:>+8.2} {:>+10.2}  {}",
                case.name,
                run.test.measurements,
                run.test.reps,
                run.before.t,
                run.test.t,
                run.after.t,
                run.test.delta,
                run.test.test,
            );
            run
        });
        runs.collect()
    });

    println!("\n|t| over {} crosses the threshold:", dudect::THRESHOLD);
    let mut failed = Vec::new();
    for (i, case) in cases.iter().enumerate() {
        let verdict = Verdict::new([&passes[0][i], &passes[1][i]]);
        let (text, ok) = match (verdict, i == 0) {
            (Verdict::Leak, true) => ("found, as it must be", true),
            (Verdict::Clean, true) => ("MISSED: these runs show nothing", false),
            (Verdict::Leak, false) => ("LEAK: crossed in both runs", false),
            (Verdict::Clean, false) => ("below in both runs", true),
            (Verdict::Inconclusive, _) => ("INCONCLUSIVE: rerun on a quieter machine", false),
        };
        println!("{:<33} {text}", case.name);
        if !ok {
            failed.push(case.name.as_str());
        }
    }
    if failed.is_empty() {
        Ok(())
    } else {
        Err(format!("failed: {}", failed.join(", ")))
    }
}
