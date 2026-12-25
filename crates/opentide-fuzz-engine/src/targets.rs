//! The targets the engine can run, by name: `opentide_fuzz::all()`, and the planted ones.
//!
//! The harness crate holds the targets, instrumented as the engine's crate cannot be (its
//! hooks would call themselves), including the built-in `magic` that `cargo xtask fuzz
//! smoke` solves. The `plant-*` targets are the engine's own, for its tests of what happens when
//! a target fails: they are not listed, and a name finds them.

use crate::engine::{RunFn, STAND_IN};
use arbitrary::Unstructured;
use std::sync::atomic::Ordering::Relaxed;

/// The planted targets: a name and a function.
const PLANTED: &[(&str, RunFn)] = &[
    ("plant-panic", plant_panic),
    ("plant-hang", plant_hang),
    ("plant-memory", plant_memory),
    ("plant-bytes", plant_bytes),
    ("plant-slow", plant_slow),
    ("plant-thread-hang", plant_thread_hang),
    ("plant-thread-spin", plant_thread_spin),
    ("plant-thread-panic", plant_thread_panic),
];

/// The byte that sets off the planted failures.
pub const TRIGGER: u8 = 7;

/// Counts each byte value the input holds on the stand-in map, so that an input's edges are
/// its distinct bytes: what `cmin`'s test measures.
fn count_bytes(bytes: &[u8]) {
    for byte in bytes {
        STAND_IN[usize::from(*byte)].fetch_add(1, Relaxed);
    }
}

/// Panics when the input starts with [`TRIGGER`]; the message has the input's length in it, as
/// a real one has what varies, so that every such input has the one signature.
fn plant_panic(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let bytes = input.peek_bytes(input.len()).unwrap_or_default().to_vec();
    count_bytes(&bytes);
    assert!(
        bytes.first() != Some(&TRIGGER),
        "planted panic on {} bytes",
        bytes.len()
    );
    Ok(())
}

/// Never returns when the input starts with [`TRIGGER`].
fn plant_hang(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let bytes = input.peek_bytes(input.len()).unwrap_or_default().to_vec();
    count_bytes(&bytes);
    if bytes.first() == Some(&TRIGGER) {
        loop {
            std::hint::spin_loop();
        }
    }
    Ok(())
}

/// Holds more and more memory when the input starts with [`TRIGGER`].
fn plant_memory(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let bytes = input.peek_bytes(input.len()).unwrap_or_default().to_vec();
    count_bytes(&bytes);
    if bytes.first() == Some(&TRIGGER) {
        let mut held: Vec<Vec<u8>> = Vec::new();
        loop {
            // Written to, so that the pages are resident.
            held.push(vec![1; 16 << 20]);
            std::hint::black_box(&held);
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
    }
    Ok(())
}

/// Sleeps in a thread of its own while the main thread waits for it, when the input starts with
/// [`TRIGGER`]: a target that runs its work on a runtime's thread (#2838).
fn plant_thread_hang(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let bytes = input.peek_bytes(input.len()).unwrap_or_default().to_vec();
    count_bytes(&bytes);
    if bytes.first() == Some(&TRIGGER) {
        let worker = std::thread::spawn(|| std::thread::sleep(std::time::Duration::from_secs(60)));
        let _ = worker.join();
    }
    Ok(())
}

/// Spins in a thread of its own while the main thread sleeps, when the input starts with
/// [`TRIGGER`]: the thread, not the main one, is what a timer's signal may find running (#2838).
fn plant_thread_spin(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let bytes = input.peek_bytes(input.len()).unwrap_or_default().to_vec();
    count_bytes(&bytes);
    if bytes.first() == Some(&TRIGGER) {
        std::thread::spawn(|| {
            loop {
                std::hint::spin_loop();
            }
        });
        std::thread::sleep(std::time::Duration::from_secs(60));
    }
    Ok(())
}

/// Panics in a thread of its own while the main thread waits for it, when the input starts with
/// [`TRIGGER`]: a target whose work runs on a runtime's thread (#2838).
fn plant_thread_panic(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let bytes = input.peek_bytes(input.len()).unwrap_or_default().to_vec();
    count_bytes(&bytes);
    if bytes.first() == Some(&TRIGGER) {
        let length = bytes.len();
        let worker = std::thread::spawn(move || panic!("planted thread panic on {length} bytes"));
        let _ = worker.join();
    }
    Ok(())
}

/// Counts the input's bytes and fails never.
fn plant_bytes(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let bytes = input.peek_bytes(input.len()).unwrap_or_default().to_vec();
    count_bytes(&bytes);
    Ok(())
}

/// How long [`plant_slow`] takes for an input.
pub const SLOW: std::time::Duration = std::time::Duration::from_millis(100);

/// Counts the input's bytes and takes [`SLOW`] for each input: a target of the speed `kql` has
/// under instrumentation (80 to 100 ms), for the tests of the time budget (#2965).
fn plant_slow(input: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let bytes = input.peek_bytes(input.len()).unwrap_or_default().to_vec();
    count_bytes(&bytes);
    std::thread::sleep(SLOW);
    Ok(())
}

/// Every listed target's name.
#[must_use]
pub fn listed() -> Vec<&'static str> {
    opentide_fuzz::all()
        .iter()
        .map(|target| target.name)
        .collect()
}

/// A target to run, and the lock it runs under ([`opentide_fuzz::global`]): held
/// as long as this is, so by every input a process runs.
pub struct Found {
    /// What runs an input.
    pub run: RunFn,
    _held: opentide_fuzz::global::Held,
}

/// The target called `name`, a planted one included, with its lock taken. A
/// thread that has one asks for no other: some locks are exclusive.
#[must_use]
pub fn find(name: &str) -> Option<Found> {
    run_of(name).map(|run| Found {
        run,
        _held: opentide_fuzz::global::hold(name),
    })
}

/// What runs an input of the target called `name`.
fn run_of(name: &str) -> Option<RunFn> {
    opentide_fuzz::find(name)
        .map(|target| target.run)
        .or_else(|| {
            PLANTED
                .iter()
                .find(|(planted, _)| *planted == name)
                .map(|(_, run)| *run)
        })
}

/// The dictionary of `name`: the tokens its mutations insert; empty for a target with none.
#[must_use]
pub fn dictionary(name: &str) -> Vec<Vec<u8>> {
    opentide_fuzz::dictionary::tokens(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn targets_are_found_by_name() {
        assert!(find("magic").is_some());
        assert!(find("kql").is_some());
        assert!(find("plant-panic").is_some());
        assert!(find("nope").is_none());
        assert_eq!(listed().len(), opentide_fuzz::all().len());
        assert!(!listed().iter().any(|name| name.starts_with("plant-")));
    }

    #[test]
    fn the_dictionary_is_the_languages_and_nothing_for_other_targets() {
        assert!(dictionary("kql").iter().any(|token| token == b"summarize"));
        assert!(dictionary("magic").is_empty());
        assert!(dictionary("nope").is_empty());
    }

    #[test]
    fn the_planted_panic_names_the_trigger_only() {
        assert!(plant_panic(&mut Unstructured::new(&[1, 2, 3])).is_ok());
        assert!(plant_panic(&mut Unstructured::new(&[])).is_ok());
        assert!(plant_bytes(&mut Unstructured::new(&[TRIGGER])).is_ok());
    }

    #[test]
    #[should_panic(expected = "planted panic on 3 bytes")]
    fn the_planted_panic_panics_on_the_trigger() {
        let _ = plant_panic(&mut Unstructured::new(&[TRIGGER, 1, 2]));
    }

    #[test]
    fn the_planted_hang_and_memory_targets_return_for_an_input_without_the_trigger() {
        // They fail only on the trigger as the first byte; any other input, and an empty one,
        // returns at once (a mutant that fails on the others never returns, or runs out of memory).
        for input in [&[1u8, TRIGGER][..], &[], &[TRIGGER + 1]] {
            assert!(plant_hang(&mut Unstructured::new(input)).is_ok());
            assert!(plant_memory(&mut Unstructured::new(input)).is_ok());
        }
    }

    #[test]
    fn the_slow_target_takes_its_time_for_each_input() {
        let started = std::time::Instant::now();
        assert!(plant_slow(&mut Unstructured::new(b"abc")).is_ok());
        assert!(started.elapsed() >= SLOW, "{:?}", started.elapsed());
    }

    /// #4973: the targets that install a transport refuse to run beside another
    /// target, and the engine runs each under its lock, input after input.
    #[test]
    fn the_targets_that_run_alone_run_here() {
        for name in opentide_fuzz::global::WRITERS {
            let found = find(name).expect("a target");
            for byte in [0_u8, 1, 7, 200] {
                let _ = (found.run)(&mut Unstructured::new(&[byte; 256]));
            }
        }
    }
}
