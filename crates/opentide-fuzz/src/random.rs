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
//! runner, whatever its speed. Only a budget of `0` changes it (no run). The
//! search is the same loop over seeds from a base taken from the clock (printed
//! at the start), until the budget is spent: every input has a seed that
//! `ARBTEST_SEED` reproduces, which arbtest's own search does not give.
//!
//! An input that never returns is ended by a watchdog ([`INPUT_DEADLINE`]): a
//! thread of the run that, when one input outlasts the deadline, prints its
//! seed and size and aborts the process, so the test fails naming the input
//! and not at nextest's kill of the whole run (#2834).

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use crate::Target;

/// The budget when `ARBTEST_BUDGET_MS` is not set.
pub const DEFAULT_BUDGET: Duration = Duration::from_millis(2000);

/// How long one input may run in a random run before the watchdog ends the process: what the
/// replay allows a saved input (a debug build runs the fuzzer's own 10 s limit slower).
pub const INPUT_DEADLINE: Duration = Duration::from_secs(30);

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
    // The size is under 2^32 and the shifted half has no bit there: the sum cannot carry.
    (random << 32) + size
}

/// Runs `target` as the process's environment says ([`plan`]).
///
/// # Panics
/// When the target does: arbtest prints the seed first, and so does this.
pub fn run(target: &Target) {
    let (mode, budget) = plan(target.name, &|name| std::env::var(name).ok());
    run_mode(target, mode, budget);
}

/// Runs `target` in `mode`, for `budget`, each input under [`INPUT_DEADLINE`].
///
/// # Panics
/// When the target does.
pub fn run_mode(target: &Target, mode: Mode, budget: Duration) {
    let _ = run_mode_within(target, mode, budget, INPUT_DEADLINE);
}

/// Runs `target` in `mode`, for `budget`, each input under `deadline`: one that is still running
/// when it passes ends the process, after saying which input it was (`Watchdog`).
///
/// Returns how many inputs the target was run on (the count its log line reports).
///
/// # Panics
/// When the target does.
pub fn run_mode_within(target: &Target, mode: Mode, budget: Duration, deadline: Duration) -> u64 {
    // Random inputs run tolerantly: a fault class `known.toml` lists does not
    // stop a run that is looking for others (`known::Scope`).
    let _scope = crate::known::Scope::enter(target.name, false);
    let ran = std::cell::Cell::new(0u64);
    if mode != Mode::Skip {
        let watchdog = Watchdog::start(target.name, deadline);
        // One input, by its seed: armed once it runs (not while it waits for a
        // target that runs alone, `global::hold`), and disarmed after.
        let one = |seed: u64| {
            let property = |u: &mut arbitrary::Unstructured<'_>| {
                ran.set(ran.get() + 1);
                // An input the target cannot read (`Err`) is not a failure.
                let _ = target.call_after(u, || watchdog.arm(seed));
                Ok(())
            };
            report_seed(target, seed, || arbtest::arbtest(property).seed(seed).run());
            watchdog.disarm();
        };
        match mode {
            Mode::Skip => {}
            Mode::Reproduce(seed) => one(seed),
            Mode::Search => {
                let base = search_base();
                eprintln!(
                    "{}: random search from seed base {base:#x}, for {budget:?}",
                    target.name
                );
                let started = Instant::now();
                let mut index = 0;
                loop {
                    one(seed_at(base, index));
                    index += 1;
                    if started.elapsed() >= budget {
                        break;
                    }
                }
                // What the run covered, for a log that says a 5-minute run was one.
                eprintln!(
                    "{}: {} random inputs in {budget:?} (seeds from {base:#x})",
                    target.name,
                    ran.get()
                );
            }
            Mode::Fixed(base) => {
                for index in 0..FIXED_INPUTS {
                    one(seed_at(base, index));
                }
                eprintln!(
                    "{}: {FIXED_INPUTS} random inputs from seed {base:#x}",
                    target.name
                );
            }
        }
    }
    // The classes `known.toml` listed that hid a failure in this run.
    crate::known::report(target.name);
    ran.get()
}

/// The base of a search's seeds: the clock and the process, so two runs differ.
fn search_base() -> u64 {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |since| since.as_nanos());
    #[expect(
        clippy::cast_possible_truncation,
        reason = "a hash input: the low 64 bits of the clock are enough"
    )]
    let clock = nanos as u64;
    base_of(clock, std::process::id())
}

/// The base of a search from a clock reading and a process id: the id in the high half.
fn base_of(clock: u64, process: u32) -> u64 {
    seed_at(clock ^ (u64::from(process) << 32), 0)
}

/// The input a run has under way, for the watchdog to name.
struct Running {
    since: Instant,
    seed: u64,
}

/// A thread of one random run that ends the process when an input outlasts the deadline.
///
/// A thread cannot be interrupted from another, so the watchdog does not try: it prints the
/// seed and size of the input (the size is the low half of the seed) and the command that runs
/// it again, then aborts, and the test fails with that in its output. An input that returns
/// within the deadline never wakes it.
struct Watchdog {
    current: Arc<Mutex<Option<Running>>>,
    done: Arc<AtomicBool>,
    thread: Option<std::thread::JoinHandle<()>>,
}

/// How often the watchdog looks: a twentieth of the deadline, between 5 and 250 ms.
fn tick_of(deadline: Duration) -> Duration {
    (deadline / 20).clamp(Duration::from_millis(5), Duration::from_millis(250))
}

/// The seed of the input under way, when it has run longer than `deadline` by `now`.
fn overdue(running: Option<&Running>, now: Instant, deadline: Duration) -> Option<u64> {
    running
        .filter(|running| now.duration_since(running.since) > deadline)
        .map(|running| running.seed)
}

/// What the watchdog says of an input still running: its seed, its size (the low half of the
/// seed) and the command that runs it again.
fn overdue_message(name: &str, seed: u64, deadline: Duration) -> String {
    format!(
        "{name}: the input of seed {seed:#x} ({} bytes) was still running \
         after {deadline:?}; run it again with \
         `ARBTEST_SEED={seed:#x} cargo nextest run -p opentide-fuzz {name}_random`",
        seed & 0xffff_ffff
    )
}

impl Watchdog {
    /// Watches the inputs armed on it; one that outlasts `deadline` ends the process, after
    /// saying which it was.
    fn start(name: &'static str, deadline: Duration) -> Self {
        Self::start_with(name, deadline, move |seed| {
            eprintln!("{}", overdue_message(name, seed, deadline));
            std::process::abort();
        })
    }

    /// A watchdog that calls `on_overdue` with the seed of an input still running after `deadline`.
    fn start_with(
        name: &'static str,
        deadline: Duration,
        on_overdue: impl Fn(u64) + Send + 'static,
    ) -> Self {
        let current: Arc<Mutex<Option<Running>>> = Arc::new(Mutex::new(None));
        let done = Arc::new(AtomicBool::new(false));
        let tick = tick_of(deadline);
        let watched = (Arc::clone(&current), Arc::clone(&done));
        // If no thread can be started the run goes on unwatched.
        let thread = std::thread::Builder::new()
            .name(format!("{name}-watchdog"))
            .spawn(move || {
                let (current, done) = watched;
                while !done.load(Ordering::Relaxed) {
                    std::thread::sleep(tick);
                    if done.load(Ordering::Relaxed) {
                        return;
                    }
                    let late = overdue(
                        current
                            .lock()
                            .unwrap_or_else(PoisonError::into_inner)
                            .as_ref(),
                        Instant::now(),
                        deadline,
                    );
                    if let Some(seed) = late {
                        on_overdue(seed);
                    }
                }
            })
            .ok();
        Self {
            current,
            done,
            thread,
        }
    }

    fn arm(&self, seed: u64) {
        *self.current.lock().unwrap_or_else(PoisonError::into_inner) = Some(Running {
            since: Instant::now(),
            seed,
        });
    }

    fn disarm(&self) {
        *self.current.lock().unwrap_or_else(PoisonError::into_inner) = None;
    }
}

impl Drop for Watchdog {
    fn drop(&mut self) {
        self.done.store(true, Ordering::Relaxed);
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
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

    #[test]
    fn a_search_base_mixes_the_process_id_into_the_high_half_of_the_clock() {
        assert_eq!(base_of(5, 3), seed_at(5 ^ (3 << 32), 0));
        assert_ne!(base_of(5, 3), base_of(5, 4));
        assert_ne!(base_of(5, 3), seed_at(5, 0));
        // The id's bits and the clock's overlap: XOR clears them, OR keeps them.
        assert_eq!(base_of(3 << 32 | 1, 3), seed_at(1, 0));
        assert!(search_base() > 1);
    }

    fn running(since: Instant, seed: u64) -> Running {
        Running { since, seed }
    }

    #[test]
    fn an_input_is_overdue_only_after_the_deadline_has_passed() {
        let ms = Duration::from_millis;
        let since = Instant::now();
        let input = running(since, 0xabc);
        let deadline = ms(100);
        assert_eq!(overdue(Some(&input), since, deadline), None);
        assert_eq!(overdue(Some(&input), since + ms(99), deadline), None);
        // Exactly the deadline is not past it.
        assert_eq!(overdue(Some(&input), since + deadline, deadline), None);
        assert_eq!(
            overdue(
                Some(&input),
                since + deadline + Duration::from_nanos(1),
                deadline
            ),
            Some(0xabc)
        );
        assert_eq!(overdue(None, since + ms(500), deadline), None);
    }

    #[test]
    fn the_overdue_message_names_the_seed_its_size_and_the_command_to_run_it_again() {
        let message = overdue_message("kql", 0x1234_0000_0abc, Duration::from_secs(2));
        assert_eq!(
            message,
            "kql: the input of seed 0x123400000abc (2748 bytes) was still running after 2s; \
             run it again with `ARBTEST_SEED=0x123400000abc cargo nextest run -p opentide-fuzz \
             kql_random`"
        );
    }

    /// A watchdog on a 100 ms deadline, with the seeds it reports sent down a channel.
    fn watched() -> (Watchdog, std::sync::mpsc::Receiver<u64>) {
        let (sender, receiver) = std::sync::mpsc::channel();
        let sender = Mutex::new(sender);
        let watchdog = Watchdog::start_with("t", Duration::from_millis(100), move |seed| {
            let _ = sender
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .send(seed);
        });
        (watchdog, receiver)
    }

    #[test]
    fn the_watchdog_reports_an_armed_input_that_outlasts_the_deadline() {
        let (watchdog, reports) = watched();
        watchdog.arm(7);
        assert_eq!(reports.recv_timeout(Duration::from_secs(10)), Ok(7));
    }

    #[test]
    fn dropping_the_watchdog_ends_its_thread() {
        // The thread's closure holds `token`: it is released only when the thread has ended, and
        // `drop` joins the thread before it returns.
        let token = Arc::new(());
        let held = Arc::clone(&token);
        let watchdog = Watchdog::start_with("t", Duration::from_secs(60), move |_| {
            let _ = &held;
        });
        assert_eq!(Arc::strong_count(&token), 2);
        drop(watchdog);
        assert_eq!(Arc::strong_count(&token), 1);
    }

    #[test]
    fn a_disarmed_input_is_never_reported() {
        let (watchdog, reports) = watched();
        watchdog.arm(7);
        watchdog.disarm();
        // Well past the deadline and many ticks.
        assert!(reports.recv_timeout(Duration::from_millis(600)).is_err());
        drop(watchdog);
    }

    #[test]
    fn the_watchdog_looks_a_twentieth_of_the_deadline_within_5_and_250_ms() {
        let ms = Duration::from_millis;
        assert_eq!(tick_of(ms(1)), ms(5));
        assert_eq!(tick_of(ms(100)), ms(5));
        assert_eq!(tick_of(ms(400)), ms(20));
        assert_eq!(tick_of(ms(2000)), ms(100));
        assert_eq!(tick_of(Duration::from_secs(60)), ms(250));
    }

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

    /// [`counting`] with a counter of its own, for the test of [`run`]: `cargo test` runs
    /// tests on threads of one process, and a shared counter would race with
    /// [`the_modes_run_the_target_as_they_say`]'s exact counts.
    fn counting_for_run(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        RUN_COUNT.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        Ok(())
    }
    static RUN_COUNT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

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

    #[test]
    fn the_base_seed_is_fnv_1a_of_the_name() {
        // FNV-1a's published values: the empty input is the offset basis.
        assert_eq!(base_seed(""), 0xcbf2_9ce4_8422_2325);
        assert_eq!(base_seed("a"), 0xaf63_dc4c_8601_ec8c);
        assert_eq!(base_seed("kql"), 0x3df2_3719_367d_f5b7);
    }

    #[test]
    fn the_sequence_has_these_seeds() {
        // splitmix64 over the base and the index, in arbtest's layout. Every
        // xor, shift and or of the mixer changes some of these.
        let base = base_seed("kql");
        let seeds: Vec<u64> = [0, 1, 2, 3, 7, 20]
            .into_iter()
            .map(|index| seed_at(base, index))
            .collect();
        assert_eq!(
            seeds,
            [
                0x44aa_1bee_0000_0020,
                0x224e_e06f_0000_0020,
                0x3efd_835f_0000_0020,
                0x9eef_a3ba_0000_0028,
                0x37f9_7f76_0000_0032,
                0xa270_f9ec_0000_0078,
            ]
        );
        assert_eq!(seed_at(0, 0), 0xe220_a839_0000_0020);
        assert_eq!(seed_at(0xdead_beef, 5), 0xab20_3e50_0000_0028);
    }

    #[test]
    fn distinct_seeds_make_distinct_streams() {
        // The high half seeds the bytes; two indexes of one base, and one index
        // of two bases, never share it.
        let base = base_seed("kql");
        let randoms: std::collections::BTreeSet<u64> =
            (0..500).map(|index| seed_at(base, index) >> 32).collect();
        assert_eq!(randoms.len(), 500);
        assert_ne!(seed_at(1, 0) >> 32, seed_at(2, 0) >> 32);
    }

    #[test]
    fn a_run_counts_the_inputs_it_ran() {
        // Counted by the run itself, so the target does nothing (and leaves `COUNT`, which
        // another test holds to exact values, alone).
        let probe = target(|_| Ok(()));
        let within = |mode, budget| run_mode_within(&probe, mode, budget, Duration::from_secs(30));
        assert_eq!(within(Mode::Skip, Duration::from_secs(1)), 0);
        assert_eq!(within(Mode::Reproduce(0x1_0000_0020), Duration::ZERO), 1);
        assert_eq!(within(Mode::Fixed(9), Duration::ZERO), FIXED_INPUTS);
        // A search goes on until its budget is spent: many inputs, not one.
        assert!(within(Mode::Search, Duration::from_millis(50)) > 1);
    }

    fn first_byte(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        SEEN.lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .insert(u.arbitrary::<u64>().unwrap_or(0));
        Ok(())
    }
    static SEEN: Mutex<std::collections::BTreeSet<u64>> =
        Mutex::new(std::collections::BTreeSet::new());

    #[test]
    fn a_search_runs_a_different_input_each_time() {
        let probe = Target {
            name: "probe-distinct",
            format: 1,
            run: first_byte,
        };
        let ran = run_mode_within(
            &probe,
            Mode::Search,
            Duration::from_millis(100),
            Duration::from_secs(30),
        );
        let seen = SEEN.lock().unwrap_or_else(PoisonError::into_inner).len();
        assert!(ran > 3, "{ran}");
        assert!(seen > 3, "{seen} distinct inputs in {ran} runs");
    }

    #[test]
    fn run_runs_the_target_as_the_environment_says() {
        // `run` reads the process's environment: a skip (a zero budget) is the
        // only plan that runs nothing.
        let probe = target(counting_for_run);
        let (mode, _) = plan(probe.name, &|name| std::env::var(name).ok());
        run(&probe);
        let ran = RUN_COUNT.load(std::sync::atomic::Ordering::SeqCst);
        if mode == Mode::Skip {
            assert_eq!(ran, 0, "a skip ran the target");
        } else {
            assert!(ran > 0, "run did not call the target");
        }
    }
}
