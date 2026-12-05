//! A target on random bytes, for a time budget: [arbtest] drives it.
//!
//! Under `CI` the seeds are fixed by the target's name and their number is
//! fixed too, so the pull request gate runs the same inputs on every run;
//! elsewhere arbtest searches with fresh ones for the time budget. A failure prints its seed, and `ARBTEST_SEED` runs just that
//! input again. `ARBTEST_BUDGET_MS` sets the budget (2000 by default) and `0`
//! skips the run: test coverage must not move with random inputs.
//!
//! arbtest's `seed` runs one input, so the fixed mode is a loop over seeds
//! derived from the name, [`FIXED_INPUTS`] of them: the same inputs on every
//! runner, whatever its speed. Only a budget of `0` changes it (no run).

use std::time::Duration;

use crate::Target;

/// The budget when `ARBTEST_BUDGET_MS` is not set.
pub const DEFAULT_BUDGET: Duration = Duration::from_millis(2000);

/// How many inputs a fixed run (`CI`) takes: a count, not a time, so the same
/// inputs run on every runner, slow or fast, and the gate passes or fails the
/// same code the same way. About two seconds for the slowest target on a
/// CI runner; the rest take less.
pub const FIXED_INPUTS: u64 = 400;

/// The size of the first input, in bytes, and the largest. The sizes grow by
/// a quarter every third input, as arbtest's do. Larger than a rule file
/// helps no target and slows each run.
const SIZE_MIN: u32 = 32;
const SIZE_MAX: u32 = 4096;

/// How a target's random run goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// No run: the budget is `0`.
    Skip,
    /// One input: `ARBTEST_SEED` names it.
    Reproduce(u64),
    /// The first [`FIXED_INPUTS`] seeds that follow from this base (`CI`).
    Fixed(u64),
    /// arbtest's own search, with random seeds.
    Search,
}

/// What `ARBTEST_BUDGET_MS`, `ARBTEST_SEED` and `CI` make of a run of
/// `name`, with `var` reading the environment.
///
/// # Panics
/// On a budget or a seed that is not a number: a typo must not run a
/// different test than the one asked for.
pub fn plan(name: &str, var: &dyn Fn(&str) -> Option<String>) -> (Mode, Duration) {
    let budget = match var("ARBTEST_BUDGET_MS").filter(|value| !value.is_empty()) {
        None => DEFAULT_BUDGET,
        Some(value) => Duration::from_millis(
            value
                .parse::<u64>()
                .unwrap_or_else(|_| panic!("ARBTEST_BUDGET_MS={value:?} is not a number")),
        ),
    };
    if budget.is_zero() {
        return (Mode::Skip, budget);
    }
    if let Some(seed) = var("ARBTEST_SEED").filter(|value| !value.is_empty()) {
        return (Mode::Reproduce(parse_seed(&seed)), budget);
    }
    if var("CI").is_some_and(|value| !matches!(value.as_str(), "" | "0" | "false")) {
        return (Mode::Fixed(base_seed(name)), budget);
    }
    (Mode::Search, budget)
}

/// A seed as arbtest prints it: hexadecimal, with or without `0x`.
///
/// # Panics
/// When it is not a number.
pub fn parse_seed(text: &str) -> u64 {
    let digits = text.strip_prefix("0x").unwrap_or(text);
    u64::from_str_radix(digits, 16)
        .unwrap_or_else(|_| panic!("ARBTEST_SEED={text:?} is not a hexadecimal number"))
}

/// The seed a target's sequence starts from: FNV-1a of its name.
pub fn base_seed(name: &str) -> u64 {
    name.bytes().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

/// The `index`th seed of the sequence from `base`, in arbtest's layout: the
/// low 32 bits are the input's size, the high 32 bits seed its bytes (and are
/// never `0`, which would be all zero bytes).
pub fn seed_at(base: u64, index: u64) -> u64 {
    let steps = index / 3;
    let mut size = u64::from(SIZE_MIN);
    for _ in 0..steps {
        size = (size * 5 / 4).min(u64::from(SIZE_MAX));
        if size == u64::from(SIZE_MAX) {
            break;
        }
    }
    // splitmix64.
    let mut z = base.wrapping_add(index.wrapping_add(1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^= z >> 31;
    let random = (z >> 32).max(1);
    (random << 32) | size
}

/// Runs `target` as the process's environment says ([`plan`]).
///
/// # Panics
/// When the target does: arbtest prints the seed first, and so does this.
pub fn run(target: &Target) {
    let (mode, budget) = plan(target.name, &|name| std::env::var(name).ok());
    run_mode(target, mode, budget);
}

/// Runs `target` in `mode`, for `budget`.
///
/// # Panics
/// When the target does.
pub fn run_mode(target: &Target, mode: Mode, budget: Duration) {
    // Random inputs run tolerantly: a fault class `known.toml` lists does not
    // stop a run that is looking for others (`known::Scope`).
    let _scope = crate::known::Scope::enter(target.name, false);
    let ran = std::cell::Cell::new(0u64);
    let property = |u: &mut arbitrary::Unstructured<'_>| {
        ran.set(ran.get() + 1);
        // An input the target cannot read (`Err`) is not a failure.
        let _ = (target.run)(u);
        Ok(())
    };
    match mode {
        Mode::Skip => {}
        Mode::Reproduce(seed) => {
            report_seed(target, seed, || arbtest::arbtest(property).seed(seed).run());
        }
        Mode::Search => {
            arbtest::arbtest(property).budget(budget).run();
            // What the run covered, for a log that says a 5-minute run was one.
            eprintln!(
                "{}: {} random inputs in {budget:?} (arbtest's own seeds)",
                target.name,
                ran.get()
            );
        }
        Mode::Fixed(base) => {
            for index in 0..FIXED_INPUTS {
                let seed = seed_at(base, index);
                report_seed(target, seed, || arbtest::arbtest(property).seed(seed).run());
            }
            eprintln!(
                "{}: {FIXED_INPUTS} random inputs from seed {base:#x}",
                target.name
            );
        }
    }
    // The classes `known.toml` listed that hid a failure in this run.
    crate::known::report(target.name);
}

/// Runs `body`; when it panics, says how to run just this input again.
fn report_seed(target: &Target, seed: u64, body: impl FnOnce()) {
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(body));
    if let Err(panic) = outcome {
        eprintln!(
            "{name}: failed on seed {seed:#x}; run it again with \
             `ARBTEST_SEED={seed:#x} cargo nextest run -p opentide-fuzz {name}_random`",
            name = target.name
        );
        std::panic::resume_unwind(panic);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arbitrary::Unstructured;
    use std::collections::HashMap;

    fn environment<'a>(pairs: &'a [(&'a str, &'a str)]) -> impl Fn(&str) -> Option<String> + 'a {
        let map: HashMap<&str, &str> = pairs.iter().copied().collect();
        move |name| map.get(name).map(|value| (*value).to_owned())
    }

    #[test]
    fn nothing_set_is_a_search_for_the_default_budget() {
        let plan = plan("kql", &environment(&[]));
        assert_eq!(plan, (Mode::Search, DEFAULT_BUDGET));
    }

    #[test]
    fn ci_fixes_the_seeds_by_the_name_and_a_budget_of_zero_skips() {
        let (mode, budget) = plan("kql", &environment(&[("CI", "1")]));
        assert_eq!(mode, Mode::Fixed(base_seed("kql")));
        assert_eq!(budget, DEFAULT_BUDGET);
        let (other, _) = plan("spl", &environment(&[("CI", "true")]));
        assert_ne!(other, mode);
        for off in ["", "0", "false"] {
            assert_eq!(plan("kql", &environment(&[("CI", off)])).0, Mode::Search);
        }
        let (mode, budget) = plan(
            "kql",
            &environment(&[("CI", "1"), ("ARBTEST_BUDGET_MS", "0")]),
        );
        assert_eq!((mode, budget), (Mode::Skip, Duration::ZERO));
        let (_, budget) = plan("kql", &environment(&[("ARBTEST_BUDGET_MS", "250")]));
        assert_eq!(budget, Duration::from_millis(250));
    }

    #[test]
    fn a_seed_reproduces_one_input_whatever_ci_says() {
        let env = environment(&[("CI", "1"), ("ARBTEST_SEED", "0x2a00000020")]);
        assert_eq!(plan("kql", &env).0, Mode::Reproduce(0x2a_0000_0020));
        assert_eq!(parse_seed("ff"), 0xff);
        assert_eq!(parse_seed("0xFF"), 0xff);
        // The budget `0` still skips.
        let env = environment(&[("ARBTEST_SEED", "1"), ("ARBTEST_BUDGET_MS", "0")]);
        assert_eq!(plan("kql", &env).0, Mode::Skip);
    }

    #[test]
    #[should_panic(expected = "ARBTEST_BUDGET_MS")]
    fn a_budget_that_is_not_a_number_is_refused() {
        let _ = plan("kql", &environment(&[("ARBTEST_BUDGET_MS", "2s")]));
    }

    #[test]
    #[should_panic(expected = "ARBTEST_SEED")]
    fn a_seed_that_is_not_hexadecimal_is_refused() {
        let _ = plan("kql", &environment(&[("ARBTEST_SEED", "xyz")]));
    }

    #[test]
    fn the_sequence_is_the_same_for_a_name_and_differs_between_names() {
        let seeds = |name: &str| -> Vec<u64> {
            (0..40)
                .map(|index| seed_at(base_seed(name), index))
                .collect()
        };
        assert_eq!(seeds("kql"), seeds("kql"));
        assert_ne!(seeds("kql"), seeds("spl"));
        let unique: std::collections::BTreeSet<u64> = seeds("kql").into_iter().collect();
        assert_eq!(unique.len(), 40);
    }

    #[test]
    fn the_sizes_grow_to_the_cap_and_no_seed_has_a_zero_random_part() {
        let base = base_seed("kql");
        let size = |index| seed_at(base, index) & 0xffff_ffff;
        assert_eq!(size(0), u64::from(SIZE_MIN));
        assert_eq!(size(2), u64::from(SIZE_MIN));
        assert_eq!(size(3), u64::from(SIZE_MIN) * 5 / 4);
        assert!(size(30) > size(3));
        assert_eq!(size(10_000), u64::from(SIZE_MAX));
        for index in 0..1000 {
            assert_ne!(seed_at(base, index) >> 32, 0);
        }
    }

    fn counting(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        COUNT.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        Ok(())
    }
    static COUNT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

    fn failing(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        assert!(u.len() < 100, "an input of {} bytes", u.len());
        Ok(())
    }

    fn unreadable(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        Err(arbitrary::Error::IncorrectFormat)
    }

    const fn target(run: fn(&mut Unstructured<'_>) -> arbitrary::Result<()>) -> Target {
        Target {
            name: "probe",
            format: 1,
            run,
        }
    }

    #[test]
    fn the_modes_run_the_target_as_they_say() {
        let probe = target(counting);
        run_mode(&probe, Mode::Skip, Duration::from_secs(1));
        assert_eq!(COUNT.load(std::sync::atomic::Ordering::SeqCst), 0);
        run_mode(
            &probe,
            Mode::Reproduce(0x1_0000_0020),
            Duration::from_secs(1),
        );
        assert_eq!(COUNT.load(std::sync::atomic::Ordering::SeqCst), 1);
        // A fixed run takes its count of inputs whatever the budget.
        run_mode(&probe, Mode::Fixed(7), Duration::ZERO);
        let ran = COUNT.load(std::sync::atomic::Ordering::SeqCst);
        assert_eq!(ran, 1 + usize::try_from(FIXED_INPUTS).unwrap());
        let before = COUNT.load(std::sync::atomic::Ordering::SeqCst);
        run_mode(&probe, Mode::Search, Duration::from_millis(20));
        assert!(COUNT.load(std::sync::atomic::Ordering::SeqCst) > before);
    }

    #[test]
    fn an_input_the_target_cannot_read_is_not_a_failure() {
        run_mode(&target(unreadable), Mode::Fixed(1), Duration::ZERO);
        run_mode(&target(unreadable), Mode::Search, Duration::from_millis(10));
    }

    #[test]
    #[should_panic(expected = "an input of")]
    fn a_target_that_panics_fails_the_run() {
        // The sizes of the sequence pass 100 bytes within a few dozen inputs.
        run_mode(&target(failing), Mode::Fixed(3), Duration::from_secs(60));
    }

    #[test]
    #[should_panic(expected = "an input of")]
    fn a_reproduced_seed_that_fails_fails_the_run() {
        run_mode(
            &target(failing),
            Mode::Reproduce(0x1_0000_0200),
            Duration::ZERO,
        );
    }
}
