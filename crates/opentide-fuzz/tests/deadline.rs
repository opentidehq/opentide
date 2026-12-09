//! A random run ends an input that never returns, and says which one (#2834).
//!
//! The watchdog aborts the process, so the test runs the hung run in a child: itself, run again
//! with `OPENTIDE_FUZZ_HANG_CHILD` set. The parent checks that the child died, quickly, and
//! that what it printed names the seed (and says how to run the input again).

use std::process::Command;
use std::time::{Duration, Instant};

use arbitrary::Unstructured;
use opentide_fuzz::Target;
use opentide_fuzz::random::{self, Mode};

/// A target that outlasts the deadline by far (long enough, short enough that a run without
/// the watchdog still ends, and the test fails instead of hanging).
fn hangs(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    std::thread::sleep(Duration::from_secs(3));
    Ok(())
}

const HANGING: Target = Target {
    name: "hanging",
    format: 1,
    run: hangs,
};

/// The base the child's input comes from (the first seed of it).
const BASE: u64 = 0x5eed;

/// The deadline the child gives an input.
const DEADLINE: Duration = Duration::from_millis(400);

const TEST: &str = "a_hung_input_fails_the_run_naming_its_seed";

#[test]
fn a_hung_input_fails_the_run_naming_its_seed() {
    if std::env::var_os("OPENTIDE_FUZZ_HANG_CHILD").is_some() {
        // The child: the input outlasts the deadline, and the watchdog aborts the process.
        random::run_mode_within(
            &HANGING,
            Mode::Reproduce(random::seed_at(BASE, 0)),
            Duration::from_secs(60),
            DEADLINE,
        );
        unreachable!("the watchdog ends the process");
    }
    let started = Instant::now();
    let output = Command::new(std::env::current_exe().expect("this test's binary"))
        .args(["--exact", TEST, "--nocapture"])
        .env("OPENTIDE_FUZZ_HANG_CHILD", "1")
        .output()
        .expect("runs the child");
    let took = started.elapsed();
    let seed = random::seed_at(BASE, 0);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "the run passed:\n{stderr}");
    assert!(
        took < Duration::from_secs(30),
        "ended after {took:?}, not within the deadline of {DEADLINE:?}:\n{stderr}"
    );
    assert!(
        stderr.contains(&format!("seed {seed:#x}")) && stderr.contains("hanging"),
        "no seed in:\n{stderr}"
    );
    assert!(
        stderr.contains(&format!("ARBTEST_SEED={seed:#x}")),
        "no way to run it again in:\n{stderr}"
    );
    assert!(
        stderr.contains(&format!("({} bytes)", seed & 0xffff_ffff)),
        "no size in:\n{stderr}"
    );
}

/// An input that returns inside the deadline is not touched, whatever the run's length.
#[test]
fn inputs_inside_the_deadline_pass() {
    fn quick(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        std::thread::sleep(Duration::from_millis(2));
        Ok(())
    }
    let target = Target {
        name: "quick",
        format: 1,
        run: quick,
    };
    random::run_mode_within(
        &target,
        Mode::Fixed(1),
        Duration::ZERO,
        Duration::from_secs(5),
    );
    random::run_mode_within(
        &target,
        Mode::Search,
        Duration::from_millis(100),
        Duration::from_secs(5),
    );
}
