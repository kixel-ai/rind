//! Times rind's secret operations on the hardware it runs on: dudect's leak
//! test, and the RSA-OAEP decryptions the Marvin toolkit analyses.
//! `admin/timing` runs them; see it for how.

mod cases;
mod clock;
mod dudect;
mod host;
mod marvin;

use std::process::{Command, ExitCode};

use dudect::{Config, Outcome, Verdict};

const USAGE: &str = "usage:
  rind-timing dudect [--seconds S] [--list] [FILTER...]
      runs dudect's leak test twice on each case whose name contains a FILTER
      (every case without one), after a planted leak it must find; each run is
      three tests of at least S seconds (default 10)
  rind-timing marvin KEY CIPHERTEXTS OUT
      times the RSA-OAEP decryption of each ciphertext the Marvin toolkit wrote";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["marvin", key, ciphertexts, out] => marvin::run(key, ciphertexts, out),
        ["dudect", ref args @ ..] => dudect(args),
        // One run of one case, which `dudect` starts.
        ["dudect-run", name, seconds] => match dudect_run(name, seconds) {
            Ok(outcome) => return ExitCode::from(status(outcome)),
            Err(e) => Err(e),
        },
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

fn dudect(mut args: &[&str]) -> Result<(), String> {
    let mut seconds = "10";
    let mut list = false;
    let mut filters = Vec::new();
    while let [arg, rest @ ..] = args {
        args = rest;
        match *arg {
            "--list" => list = true,
            "--seconds" => {
                let [value, rest @ ..] = args else {
                    return Err(USAGE.into());
                };
                args = rest;
                parse_seconds(value)?;
                seconds = value;
            }
            _ if arg.starts_with('-') => return Err(USAGE.into()),
            _ => filters.push(*arg),
        }
    }

    let mut all = cases::all().into_iter().map(|case| case.name);
    let planted = all.next().unwrap();
    let selected: Vec<String> = all
        .filter(|name| filters.is_empty() || filters.iter().any(|f| name.contains(f)))
        .collect();
    if selected.is_empty() {
        return Err(format!("no case matches {filters:?}"));
    }
    if list {
        for name in &selected {
            println!("{name}");
        }
        return Ok(());
    }

    println!("{}", host::describe());
    println!(
        "a run crosses when |t| > {}, and is void when either A/A control does\n",
        dudect::THRESHOLD
    );
    println!(
        "{:<33} {:>9} {:>4} {:>8} {:>8} {:>8} {:>10} {:<12} {:>5} {:>5}  outcome",
        "case", "measured", "reps", "A/A t", "A/B t", "A/A t", "ticks/call", "test", "MHz", "load"
    );
    // Every case once, then every case again, each run in a process of its
    // own, so that nothing but the code and the CPU carries over: not the
    // secrets, nor where the memory that holds them lies.
    let names: Vec<&String> = std::iter::once(&planted).chain(&selected).collect();
    let mut outcomes = [Vec::new(), Vec::new()];
    for outcomes in &mut outcomes {
        for name in &names {
            outcomes.push(spawn_run(name, seconds)?);
        }
        println!();
    }

    let mut failed = Vec::new();
    let [first, second] = outcomes;
    for (i, (name, runs)) in names.iter().zip(first.into_iter().zip(second)).enumerate() {
        let verdict = Verdict::new(runs.into());
        let (text, ok) = judge(verdict, i == 0);
        println!("{name:<33} {text}");
        if !ok {
            failed.push(name.as_str());
        }
    }
    println!("{}", host::describe());
    if failed.is_empty() {
        Ok(())
    } else {
        Err(format!("failed: {}", failed.join(", ")))
    }
}

/// What `verdict` says of a case, or of the planted leak, and whether the
/// command can pass on it. One crossing of two settles nothing, so it fails.
fn judge(verdict: Verdict, planted: bool) -> (&'static str, bool) {
    match (verdict, planted) {
        (Verdict::Leak, true) => ("found, as it must be", true),
        (Verdict::Void, _) => ("VOID: a control crossed; rerun on a quieter machine", false),
        (_, true) => ("MISSED: this run shows nothing", false),
        (Verdict::Clean, false) => ("below the threshold in both runs", true),
        (Verdict::Unrepeated, false) => ("INCONCLUSIVE: crossed in one run of two; rerun", false),
        (Verdict::Leak, false) => ("LEAK: crossed in both runs", false),
    }
}

/// Runs one case in a new process, which prints its row.
fn spawn_run(name: &str, seconds: &str) -> Result<Outcome, String> {
    let status = std::env::current_exe()
        .and_then(|exe| {
            Command::new(exe)
                .args(["dudect-run", name, seconds])
                .status()
        })
        .map_err(|e| format!("{name}: {e}"))?;
    [Outcome::Below, Outcome::Crossed, Outcome::Void]
        .into_iter()
        .find(|&outcome| status.code() == Some(self::status(outcome).into()))
        .ok_or_else(|| format!("{name}: {status}"))
}

/// The exit status that reports `outcome`, apart from an error's 1 and a
/// panic's 101.
fn status(outcome: Outcome) -> u8 {
    match outcome {
        Outcome::Below => 0,
        Outcome::Crossed => 10,
        Outcome::Void => 11,
    }
}

fn dudect_run(name: &str, seconds: &str) -> Result<Outcome, String> {
    let config = Config {
        seconds: parse_seconds(seconds)?,
        enough: 10_000,
        ticks_per_second: clock::ticks_per_second(),
    };
    let case = cases::all()
        .into_iter()
        .find(|case| case.name == name)
        .ok_or_else(|| format!("no case is named {name}"))?;
    let run = (case.run)(&config);
    let outcome = run.outcome();
    println!(
        "{name:<33} {:>9} {:>4} {:>+8.2} {:>+8.2} {:>+8.2} {:>10} {:<12} {:>5} {:>5}  {}",
        run.test.measurements,
        run.test.reps,
        run.before.t,
        run.test.t,
        run.after.t,
        // The second-order test compares squares, not ticks.
        match run.test.test {
            dudect::Test::SecondOrder => "-".into(),
            _ => format!("{:+.2}", run.test.delta),
        },
        run.test.test.to_string(),
        host::mhz(),
        host::load(),
        match outcome {
            Outcome::Below => "below",
            Outcome::Crossed => "crossed",
            Outcome::Void => "void",
        }
    );
    Ok(outcome)
}

fn parse_seconds(value: &str) -> Result<f64, String> {
    value
        .parse()
        .ok()
        .filter(|s: &f64| s.is_finite() && *s >= 0.0)
        .ok_or_else(|| format!("--seconds: not a duration: {value}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_clean_case_and_a_found_plant_pass() {
        for (verdict, case, planted) in [
            (Verdict::Clean, true, false),
            (Verdict::Unrepeated, false, false),
            (Verdict::Leak, false, true),
            (Verdict::Void, false, false),
        ] {
            assert_eq!(judge(verdict, false).1, case, "{verdict:?}");
            assert_eq!(judge(verdict, true).1, planted, "{verdict:?}");
        }
    }
}
