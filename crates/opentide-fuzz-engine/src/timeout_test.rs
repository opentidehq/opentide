//! The timeout objective (2 s of CPU time) saves the input and ends the process (ADR 0020,
//! #2829, #3796). A test
//! target in `src/`, not in `tests/`: the sdist leaves `crates/*/tests` out, and cargo reads a
//! `[[test]]` table's file whenever it parses the manifest (tests/test_package/test_layout.py).
//!
//! LibAFL's in-process handler ends the process from whichever thread takes SIGALRM, so the loop
//! must run on the thread that does: the main thread, as in the engine's `main`. libtest runs a
//! test on a thread of its own, where the save races the process's end. This test has no
//! harness (`harness = false`, so `main` is the process's main thread), runs the engine's loop
//! in a child of itself, and looks at what the child saved. It answers nextest's `--list`.

// Linux only (ADR 0020): elsewhere the test is a `main` that lists and runs nothing, as a
// harness-less target needs one on every platform (a crate-level `cfg` leaves none, E0601).
#![cfg_attr(
    target_os = "linux",
    expect(clippy::expect_used, reason = "a test: a panic is a failed test")
)]

// The engine is a binary: its modules are compiled in here, as `main.rs` declares them.
#[cfg(target_os = "linux")]
#[expect(
    dead_code,
    unused_imports,
    reason = "the test uses the loop and the log, not every hook, and compiles the module's own tests as cfg(test) dead code"
)]
#[path = "hooks.rs"]
mod hooks;

#[cfg(target_os = "linux")]
#[expect(
    dead_code,
    reason = "the test runs the loop only, and compiles the module's own tests as cfg(test) dead code"
)]
#[path = "guard.rs"]
mod guard;

#[cfg(target_os = "linux")]
#[expect(dead_code, reason = "the test runs the loop only")]
#[path = "engine.rs"]
mod engine;

#[cfg(target_os = "linux")]
use std::path::PathBuf;
#[cfg(target_os = "linux")]
use std::time::Duration;

#[cfg(target_os = "linux")]
use arbitrary::Unstructured;

#[cfg(target_os = "linux")]
const CHILD: &str = "OPENTIDE_ENGINE_TIMEOUT_CHILD";

/// Spins for up to the wall clock's limit: CPU time, which the monitor stops at the limit
/// (a sleep uses none, and only the wall clock's limit, ten times longer, would end it).
#[cfg(target_os = "linux")]
fn spinner(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let began = std::time::Instant::now();
    while began.elapsed() < guard::wall_limit(guard::EXEC_TIMEOUT) {
        std::hint::spin_loop();
    }
    Ok(())
}

#[cfg(target_os = "linux")]
fn child(out: PathBuf) -> ! {
    let mut options = engine::Options::new(spinner, Duration::from_secs(60), out);
    options.seed = Some(1);
    let _ = engine::fuzz(&options);
    // Not reached: the handler ends the process after saving the input.
    std::process::exit(0);
}

/// What LibAFL's in-process handler exits with after it saved the input.
#[cfg(target_os = "linux")]
const SAVED_AND_ENDED: i32 = 55;

#[cfg(target_os = "linux")]
fn parent() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let status = std::process::Command::new(std::env::current_exe().expect("this binary"))
        .env(CHILD, out.path())
        .status()
        .expect("run the child");
    assert_eq!(
        status.code(),
        Some(SAVED_AND_ENDED),
        "the child ended on the timeout: {status:?}"
    );
    let names: Vec<String> = std::fs::read_dir(out.path().join("crashes"))
        .expect("the crashes directory")
        .map(|entry| {
            entry
                .expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    // The objective is one input file with its name as LibAFL gives it. Its metadata and
    // bookkeeping are dot files; a `.tmp` is a write the process left unfinished.
    let inputs: Vec<&String> = names
        .iter()
        .filter(|name| {
            !name.starts_with('.')
                && std::path::Path::new(name)
                    .extension()
                    .is_none_or(|extension| extension != "json")
        })
        .collect();
    assert_eq!(inputs.len(), 1, "exactly one saved input: {names:?}");
    let input = inputs[0];
    // The monitor of `guard` saved it (LibAFL's own save keeps no metadata here: `no_meta`),
    // with the signature beside it.
    assert!(
        names.iter().any(|name| *name == format!("{input}.json")),
        "the signature is beside the input: {names:?}"
    );
    assert!(
        !names.iter().any(|name| {
            std::path::Path::new(name)
                .extension()
                .is_some_and(|extension| extension.eq_ignore_ascii_case("tmp"))
        }),
        "no unfinished write: {names:?}"
    );
    let saved = std::fs::read(out.path().join("crashes").join(input)).expect("the saved input");
    assert!(
        !saved.is_empty(),
        "the saved input holds the bytes that timed out"
    );
}

#[cfg(target_os = "linux")]
fn main() {
    if let Some(out) = std::env::var_os(CHILD) {
        child(PathBuf::from(out));
    }
    let arguments: Vec<String> = std::env::args().collect();
    if arguments.iter().any(|argument| argument == "--list") {
        if !arguments.iter().any(|argument| argument == "--ignored") {
            println!("timeout: test");
        }
        return;
    }
    parent();
}

/// Off Linux: nothing to list or run.
#[cfg(not(target_os = "linux"))]
fn main() {}
