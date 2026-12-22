//! What the engine does when a target fails, and with several cores, and its corpus tools
//! (#2762), through the binary: a failure ends a process, so the tests start processes.
//!
//! The targets are the engine's planted ones (`plant-*`): they fail on an input whose first
//! byte is 7, which the loop finds in a moment, and `plant-bytes` gives each byte value an edge
//! of its own on the stand-in map. The binary is built without instrumentation here; the real
//! thing (the planted panic's restarts, `kql` on two cores) is measured by `cargo xtask fuzz`.

#![cfg(target_os = "linux")]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const ENGINE: &str = env!("CARGO_BIN_EXE_opentide-fuzz-engine");

#[expect(clippy::expect_used, reason = "a test helper")]
fn engine(args: &[&str]) -> Output {
    Command::new(ENGINE)
        .args(args)
        .stdin(std::process::Stdio::null())
        .output()
        .expect("the engine starts")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// The inputs in a crashes folder, and the signature files beside them.
#[expect(clippy::expect_used, reason = "a test helper")]
fn crashes(out: &Path) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let mut inputs = Vec::new();
    let mut sidecars = Vec::new();
    for entry in std::fs::read_dir(out.join("crashes"))
        .expect("a crashes folder")
        .flatten()
    {
        let path = entry.path();
        if path
            .extension()
            .is_some_and(|extension| extension == "json")
        {
            sidecars.push(path);
        } else {
            inputs.push(path);
        }
    }
    (inputs, sidecars)
}

#[expect(clippy::expect_used, reason = "a test helper")]
fn signature(path: &Path) -> serde_json::Value {
    serde_json::from_slice(&std::fs::read(path).expect("the signature file")).expect("JSON")
}

/// The number after `restart(s)` in the run's summary: "..., 3 restart(s), ended: ..." .
fn restarts(stderr: &str) -> u32 {
    stderr
        .lines()
        .find(|line| line.starts_with("fuzz: ") && line.contains("core(s)"))
        .and_then(|line| line.split(", ").find(|part| part.ends_with("restart(s)")))
        .and_then(|part| part.split(' ').next())
        .and_then(|number| number.parse().ok())
        .unwrap_or_else(|| panic!("no restart count in {stderr}"))
}

#[test]
fn a_target_that_panics_keeps_running_and_its_crash_is_saved_once() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("run");
    let output = engine(&[
        "run",
        "plant-panic",
        "--seconds",
        "8",
        "--seed",
        "1",
        "--out",
        dir.to_str().expect("UTF-8"),
    ]);
    let stderr = text(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "a crash was kept: {stderr}");
    assert!(
        stderr.contains("ended: the time was up"),
        "the run lasted its time, crash or not: {stderr}"
    );
    let restarts = restarts(&stderr);
    assert!(restarts >= 1, "the worker was started again: {stderr}");
    // Every restart found the failure again (the corpus never holds it): one signature, one
    // input, whatever the number of times it was found.
    let (inputs, sidecars) = crashes(&dir);
    assert_eq!(inputs.len(), 1, "one input kept: {inputs:?}");
    assert_eq!(sidecars.len(), 1);
    let kept = signature(&sidecars[0]);
    assert_eq!(kept["kind"], "panic");
    assert_eq!(kept["target"], "plant-panic");
    let key = kept["signature"].as_str().expect("a signature");
    assert!(key.ends_with("planted panic on # bytes"), "{key}");
    assert!(
        key.contains("src/targets.rs"),
        "the location is in it: {key}"
    );
    // The input is the one the signature file names, and starts with the trigger.
    let bytes = std::fs::read(&inputs[0]).expect("the input");
    assert_eq!(bytes.first(), Some(&7));
    assert_eq!(
        inputs[0].file_name().and_then(|name| name.to_str()),
        kept["input"].as_str()
    );
    assert!(stderr.contains("1 crash signature(s)"), "{stderr}");
}

#[test]
fn a_run_past_its_time_is_a_timeout_and_the_worker_goes_on() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("run");
    let output = engine(&[
        "run",
        "plant-hang",
        "--seconds",
        "9",
        "--seed",
        "3",
        "--out",
        dir.to_str().expect("UTF-8"),
    ]);
    let stderr = text(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(restarts(&stderr) >= 1, "{stderr}");
    let (inputs, sidecars) = crashes(&dir);
    assert_eq!((inputs.len(), sidecars.len()), (1, 1), "{inputs:?}");
    let kept = signature(&sidecars[0]);
    assert_eq!(kept["kind"], "timeout");
    assert_eq!(kept["signature"], "timeout");
    // A run is timed by its CPU time (#3796).
    assert_eq!(kept["message"], PAST_ITS_CPU_TIME);
}

/// What a run past its CPU time says.
const PAST_ITS_CPU_TIME: &str = "a run used more than 2000 ms of CPU time";

/// What a run blocked past the wall clock says, under `--timeout-ms 200`.
const BLOCKED: &str = "a run was blocked: more than 2000 ms on the wall clock, with ";

/// A timeout with the work on a thread of the target's own (#2838): the save is whole, once per
/// signature, and nothing half-written is left, run again and again. Its message starts with
/// `message`; `limit` is the run's `--timeout-ms`.
#[expect(clippy::expect_used, reason = "a test helper")]
fn thread_timeout(target: &str, seed: &str, limit: &str, message: &str) {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("run");
    let output = engine(&[
        "run",
        target,
        "--seconds",
        "9",
        "--seed",
        seed,
        "--timeout-ms",
        limit,
        "--out",
        dir.to_str().expect("UTF-8"),
    ]);
    let stderr = text(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(restarts(&stderr) >= 1, "{stderr}");
    let (inputs, sidecars) = crashes(&dir);
    assert_eq!((inputs.len(), sidecars.len()), (1, 1), "{inputs:?}");
    let kept = signature(&sidecars[0]);
    assert_eq!(kept["signature"], "timeout");
    let said = kept["message"].as_str().expect("a message");
    assert!(said.starts_with(message), "{said}");
    assert_eq!(
        std::fs::read(&inputs[0]).expect("the input").first(),
        Some(&7)
    );
    // No unfinished save anywhere in the run's folders.
    for core in std::fs::read_dir(dir.join("cores"))
        .expect("cores")
        .flatten()
    {
        let left = std::fs::read_dir(core.path().join("crashes"))
            .expect("crashes")
            .flatten()
            .count();
        assert_eq!(left, 0, "a save left in a worker's folder");
    }
    for entry in std::fs::read_dir(dir.join("crashes"))
        .expect("crashes")
        .flatten()
    {
        let name = entry.file_name().to_string_lossy().into_owned();
        let extension = Path::new(&name).extension().and_then(|e| e.to_str());
        assert!(
            !matches!(extension, Some("tmp" | "partial")),
            "an unfinished save: {name}"
        );
    }
}

/// A sleep uses no CPU time: the wall clock ends it, at ten times the CPU limit (200 ms here,
/// so 2 s, not the default's 20 s).
#[test]
fn a_timeout_with_the_work_on_a_sleeping_thread_is_saved_whole() {
    for seed in ["1", "2", "3"] {
        thread_timeout("plant-thread-hang", seed, "200", BLOCKED);
    }
}

/// The process's CPU time counts the target's own thread, with the run's thread asleep.
#[test]
fn a_timeout_with_the_work_on_a_spinning_thread_is_saved_whole() {
    for seed in ["4", "5", "6"] {
        thread_timeout("plant-thread-spin", seed, "2000", PAST_ITS_CPU_TIME);
    }
}

/// A panic on a thread of the target's own, with the main thread waiting: the input is saved
/// whole with the panic's signature, again and again.
#[test]
fn a_panic_on_a_thread_of_the_target_is_saved_whole_with_its_signature() {
    for seed in ["1", "2", "3"] {
        let out = tempfile::tempdir().expect("a temporary directory");
        let dir = out.path().join("run");
        let output = engine(&[
            "run",
            "plant-thread-panic",
            "--seconds",
            "6",
            "--seed",
            seed,
            "--out",
            dir.to_str().expect("UTF-8"),
        ]);
        let stderr = text(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{stderr}");
        assert!(restarts(&stderr) >= 1, "{stderr}");
        let (inputs, sidecars) = crashes(&dir);
        assert_eq!((inputs.len(), sidecars.len()), (1, 1), "{inputs:?}");
        let kept = signature(&sidecars[0]);
        assert_eq!(kept["kind"], "panic");
        assert!(
            kept["signature"]
                .as_str()
                .expect("a key")
                .ends_with("planted thread panic on # bytes"),
            "{kept}"
        );
        assert_eq!(
            std::fs::read(&inputs[0]).expect("the input").first(),
            Some(&7)
        );
    }
}

#[test]
fn memory_past_the_cap_is_out_of_memory_and_the_worker_goes_on() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("run");
    let output = engine(&[
        "run",
        "plant-memory",
        "--seconds",
        "6",
        "--seed",
        "5",
        "--rss-limit-mb",
        "300",
        "--out",
        dir.to_str().expect("UTF-8"),
    ]);
    let stderr = text(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(restarts(&stderr) >= 1, "{stderr}");
    let (inputs, sidecars) = crashes(&dir);
    let kept: Vec<_> = sidecars.iter().map(|path| signature(path)).collect();
    assert_eq!(
        (inputs.len(), sidecars.len()),
        (1, 1),
        "{inputs:?}: {kept:?}"
    );
    let kept = signature(&sidecars[0]);
    assert_eq!(kept["kind"], "out-of-memory");
    assert_eq!(kept["signature"], "out-of-memory");
    assert!(
        kept["message"]
            .as_str()
            .expect("a message")
            .contains("300 MB cap")
    );
}

#[test]
fn restarts_stop_at_the_most_and_say_so() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("run");
    let output = engine(&[
        "run",
        "plant-panic",
        "--seconds",
        "30",
        "--seed",
        "1",
        "--max-restarts",
        "1",
        "--out",
        dir.to_str().expect("UTF-8"),
    ]);
    let stderr = text(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(stderr.contains("the restarts were used up"), "{stderr}");
    assert_eq!(crashes(&dir).0.len(), 1, "what was found is kept");
}

#[test]
fn two_cores_each_find_entries_and_the_run_ends_on_time() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("run");
    let started = std::time::Instant::now();
    let output = engine(&[
        "run",
        "plant-bytes",
        "--seconds",
        "6",
        "--cores",
        "2",
        "--seed",
        "11",
        "--out",
        dir.to_str().expect("UTF-8"),
    ]);
    let stderr = text(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    assert!(
        started.elapsed().as_secs() < 12,
        "finished on time: {:?}",
        started.elapsed()
    );
    for core in ["0", "1"] {
        let corpus = dir.join("cores").join(core).join("corpus");
        let entries = std::fs::read_dir(&corpus)
            .expect("the core's corpus")
            .flatten()
            .count();
        assert!(entries > 0, "core {core} kept nothing");
        assert!(dir.join("cores").join(core).join("stats.json").is_file());
    }
    for line in stderr.lines().filter(|line| line.contains(": core ")) {
        // "core 0: N execs, R execs/s, 0 restart(s), corpus C (F found here, S from the other cores)"
        let found: usize = line
            .split("corpus ")
            .nth(1)
            .and_then(|rest| rest.split('(').nth(1))
            .and_then(|rest| rest.split(' ').next())
            .and_then(|number| number.parse().ok())
            .unwrap_or_else(|| panic!("no count in {line}"));
        assert!(found > 0, "a core found nothing of its own: {line}");
    }
    // The cores' corpora are merged for the next run.
    let merged = std::fs::read_dir(dir.join("corpus"))
        .expect("the merged corpus")
        .flatten()
        .count();
    assert!(merged >= 2, "{stderr}");
}

#[test]
fn a_slow_target_ends_within_the_budget_and_the_figures_are_written() {
    // 100 ms an input, 60 seeds, 2 cores: loading the corpus takes longer than the 5-second
    // budget, and the cores' sync stage imports each other's entries (#2965).
    let out = tempfile::tempdir().expect("a temporary directory");
    let seeds = out.path().join("seeds");
    std::fs::create_dir_all(&seeds).expect("a seeds folder");
    for number in 0..60u8 {
        std::fs::write(seeds.join(format!("seed{number}")), [number, 9]).expect("a seed");
    }
    let dir = out.path().join("run");
    let started = std::time::Instant::now();
    let output = engine(&[
        "run",
        "plant-slow",
        "--seconds",
        "5",
        "--cores",
        "2",
        "--seed",
        "3",
        "--out",
        dir.to_str().expect("UTF-8"),
        "--",
        seeds.to_str().expect("UTF-8"),
    ]);
    let wall = started.elapsed();
    let stderr = text(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    // The loop ends at 5 s; the rest is the processes' start and the merge.
    assert!(wall.as_secs_f64() < 8.0, "{wall:?}\n{stderr}");
    let summary = stderr
        .lines()
        .find(|line| line.starts_with("fuzz: ") && line.contains("core(s)"))
        .unwrap_or_else(|| panic!("no summary in {stderr}"));
    assert!(summary.contains("ended: the time was up"), "{summary}");
    assert!(!stderr.contains("stopped"), "{stderr}");
    for core in ["0", "1"] {
        let stats = std::fs::read(dir.join("cores").join(core).join("stats.json"))
            .expect("the core's stats");
        let stats: serde_json::Value = serde_json::from_slice(&stats).expect("JSON");
        let elapsed = stats["elapsed_ms"].as_u64().expect("a number");
        assert!(elapsed < 6_000, "core {core} ran {elapsed} ms: {stats}");
        assert!(
            stats["executions"].as_u64().expect("a number") > 0,
            "{stats}"
        );
    }
    assert!(dir.join("corpus").is_dir());
}

#[test]
fn the_next_run_starts_from_the_corpus_the_last_one_left() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("run");
    let dir = dir.to_str().expect("UTF-8");
    let first = engine(&[
        "run",
        "plant-bytes",
        "--seconds",
        "3",
        "--seed",
        "2",
        "--out",
        dir,
    ]);
    assert_eq!(first.status.code(), Some(0), "{}", text(&first.stderr));
    let before = std::fs::read_dir(Path::new(dir).join("corpus"))
        .expect("a corpus")
        .flatten()
        .count();
    assert!(before > 0);
    let second = engine(&[
        "run",
        "plant-bytes",
        "--seconds",
        "2",
        "--seed",
        "3",
        "--out",
        dir,
    ]);
    assert_eq!(second.status.code(), Some(0), "{}", text(&second.stderr));
    let after = std::fs::read_dir(Path::new(dir).join("corpus"))
        .expect("a corpus")
        .flatten()
        .count();
    assert!(
        after >= before,
        "the corpus only grows: {before} then {after}"
    );
}

#[test]
fn a_plateau_ends_the_run_early() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("run");
    let started = std::time::Instant::now();
    // plant-panic's edges are its input's byte values; with a 1-second plateau the run ends once
    // the loop has stopped finding new ones, long before 60 s.
    let output = engine(&[
        "run",
        "plant-bytes",
        "--seconds",
        "60",
        "--plateau-seconds",
        "2",
        "--seed",
        "4",
        "--out",
        dir.to_str().expect("UTF-8"),
    ]);
    let stderr = text(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    assert!(stderr.contains("no new corpus entry"), "{stderr}");
    assert!(started.elapsed().as_secs() < 45, "{:?}", started.elapsed());
}

#[test]
fn cmin_keeps_the_smallest_input_for_each_edge_and_loses_none() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("corpus");
    std::fs::create_dir_all(&dir).expect("make the corpus");
    // plant-bytes: an input's edges are its distinct byte values.
    for (name, bytes) in [
        ("a", &b"a"[..]),
        ("ab", b"ab"),
        ("abc", b"abc"),
        ("b", b"b"),
        ("zz", b"zz"),
        ("empty", b""),
    ] {
        std::fs::write(dir.join(name), bytes).expect("write an input");
    }
    let output = engine(&["cmin", "plant-bytes", "--dir", dir.to_str().expect("UTF-8")]);
    let stdout = text(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output.stderr));
    // c only in abc, a and b in one byte each, z in zz: four inputs of six, four edges kept of four.
    assert!(stdout.contains("inputs 6 -> 4"), "{stdout}");
    assert!(
        stdout.contains("edges 4 -> 4 (a second run of the kept inputs: 4)"),
        "{stdout}"
    );
    let mut kept: Vec<String> = std::fs::read_dir(&dir)
        .expect("the corpus")
        .flatten()
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect();
    kept.sort();
    assert_eq!(kept, ["a", "abc", "b", "zz"]);
}

#[test]
fn cmin_to_another_folder_leaves_the_corpus_alone() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let (from, to) = (out.path().join("from"), out.path().join("to"));
    std::fs::create_dir_all(&from).expect("make the corpus");
    std::fs::write(from.join("x"), b"x").expect("write");
    std::fs::write(from.join("xx"), b"xx").expect("write");
    let output = engine(&[
        "cmin",
        "plant-bytes",
        "--dir",
        from.to_str().expect("UTF-8"),
        "--out",
        to.to_str().expect("UTF-8"),
    ]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output.stderr));
    assert!(text(&output.stdout).contains("inputs 2 -> 1"));
    assert_eq!(std::fs::read_dir(&from).expect("from").flatten().count(), 2);
    assert_eq!(std::fs::read_dir(&to).expect("to").flatten().count(), 1);
}

#[test]
fn cmin_refuses_to_minimise_committed_inputs_in_place_but_copies_them() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let seeds = out.path().join("crates/x/seeds/plant-bytes");
    std::fs::create_dir_all(&seeds).expect("make the seeds");
    std::fs::write(seeds.join("x"), b"x").expect("write");
    std::fs::write(seeds.join("xx"), b"xx").expect("write");
    let output = engine(&[
        "cmin",
        "plant-bytes",
        "--dir",
        seeds.to_str().expect("UTF-8"),
    ]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output.stdout));
    assert!(
        text(&output.stderr).contains("committed inputs"),
        "{}",
        text(&output.stderr)
    );
    assert_eq!(
        std::fs::read_dir(&seeds).expect("seeds").flatten().count(),
        2,
        "nothing deleted"
    );
    let copy = out.path().join("min");
    let output = engine(&[
        "cmin",
        "plant-bytes",
        "--dir",
        seeds.to_str().expect("UTF-8"),
        "--out",
        copy.to_str().expect("UTF-8"),
    ]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output.stderr));
    assert_eq!(
        std::fs::read_dir(&seeds).expect("seeds").flatten().count(),
        2
    );
    assert_eq!(std::fs::read_dir(&copy).expect("copy").flatten().count(), 1);
}

#[test]
fn cmin_leaves_out_an_input_that_kills_the_trace() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("corpus");
    std::fs::create_dir_all(&dir).expect("make the corpus");
    std::fs::write(dir.join("fine"), b"fine").expect("write");
    std::fs::write(dir.join("fatal"), [7, 1, 2]).expect("write");
    std::fs::write(dir.join("last"), b"last one").expect("write");
    let output = engine(&["cmin", "plant-panic", "--dir", dir.to_str().expect("UTF-8")]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output.stderr));
    assert!(
        text(&output.stderr).contains("left out, it killed the trace"),
        "{}",
        text(&output.stderr)
    );
    assert!(text(&output.stdout).contains("inputs 3 ->"));
}

#[test]
fn triage_groups_by_signature_and_minimises() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("crashes");
    std::fs::create_dir_all(&dir).expect("make the folder");
    // Three inputs that panic the one way, none with a signature file; one that does not fail.
    std::fs::write(dir.join("one"), [7, 1, 2, 3, 4, 5, 6, 7, 8]).expect("write");
    std::fs::write(dir.join("two"), [7, 200, 100]).expect("write");
    std::fs::write(dir.join("three"), [7; 20]).expect("write");
    let minimised = out.path().join("minimised");
    let output = engine(&[
        "triage",
        dir.to_str().expect("UTF-8"),
        "--target",
        "plant-panic",
        "--out",
        minimised.to_str().expect("UTF-8"),
        "--json",
    ]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output.stderr));
    let crashes: serde_json::Value = serde_json::from_slice(&output.stdout).expect("JSON");
    let crashes = crashes.as_array().expect("a list");
    assert_eq!(crashes.len(), 1, "one crash: {crashes:?}");
    let crash = &crashes[0];
    assert_eq!(crash["inputs"].as_array().expect("inputs").len(), 3);
    assert_eq!(crash["kind"], "panic");
    assert_eq!(crash["reproduces"], true);
    assert_eq!(crash["size"], 3);
    assert_eq!(crash["minimised_size"], 1, "{crash}");
    let written = std::fs::read(crash["minimised"].as_str().expect("a path")).expect("the input");
    assert_eq!(written, [7]);
    assert!(
        crash["signature"]
            .as_str()
            .expect("a key")
            .ends_with("planted panic on # bytes")
    );
}

#[test]
fn triage_reads_the_signatures_a_run_wrote_and_prints_a_report() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("run");
    let run = engine(&[
        "run",
        "plant-panic",
        "--seconds",
        "5",
        "--seed",
        "8",
        "--out",
        dir.to_str().expect("UTF-8"),
    ]);
    assert_eq!(run.status.code(), Some(1), "{}", text(&run.stderr));
    // A run's folder, whole: the sidecars name the target, so no --target.
    let minimised = out.path().join("minimised");
    let output = engine(&[
        "triage",
        dir.to_str().expect("UTF-8"),
        "--out",
        minimised.to_str().expect("UTF-8"),
    ]);
    let stdout = text(&output.stdout);
    assert_eq!(
        output.status.code(),
        Some(0),
        "{stdout}{}",
        text(&output.stderr)
    );
    assert!(stdout.contains("triage: 1 crash(es)"), "{stdout}");
    assert!(
        stdout.contains("planted panic on # bytes [panic] target plant-panic"),
        "{stdout}"
    );
    assert!(stdout.contains("minimised: "), "{stdout}");
    assert!(stdout.contains("input: \\x07"), "{stdout}");
}

#[test]
fn a_run_writes_its_figures_under_stats_and_triage_does_not_take_them_for_a_crash() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("run");
    let run = engine(&[
        "run",
        "plant-bytes",
        "--seconds",
        "3",
        "--seed",
        "2",
        "--out",
        dir.to_str().expect("UTF-8"),
    ]);
    assert_eq!(run.status.code(), Some(0), "{}", text(&run.stderr));
    // The nightly reads `<out>/stats/summary.json`; a copy at the top of `<out>` would be
    // read by `triage` as an input.
    let figures: serde_json::Value = serde_json::from_slice(
        &std::fs::read(dir.join("stats/summary.json")).expect("stats/summary.json"),
    )
    .expect("JSON");
    assert!(
        figures["executions"].as_u64().is_some_and(|n| n > 0),
        "{figures}"
    );
    assert!(
        figures["seconds"].as_f64().is_some_and(|n| n > 0.0),
        "{figures}"
    );
    assert!(
        !dir.join("summary.json").exists(),
        "summary.json must not sit loose in the run's folder"
    );
    let triage = engine(&[
        "triage",
        dir.to_str().expect("UTF-8"),
        "--target",
        "plant-bytes",
        "--json",
    ]);
    assert_eq!(triage.status.code(), Some(0), "{}", text(&triage.stderr));
    let crashes: serde_json::Value = serde_json::from_slice(&triage.stdout).expect("JSON");
    assert_eq!(crashes, serde_json::json!([]), "no crash in a clean run");
}

#[test]
fn the_figures_count_fuzzing_apart_from_the_load_of_the_corpus() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("run");
    let dir_arg = dir.to_str().expect("UTF-8");
    let figures = |seed: &str| {
        let run = engine(&[
            "run",
            "plant-bytes",
            "--seconds",
            "3",
            "--seed",
            seed,
            "--out",
            dir_arg,
        ]);
        assert_eq!(run.status.code(), Some(0), "{}", text(&run.stderr));
        let bytes = std::fs::read(dir.join("stats/summary.json")).expect("stats/summary.json");
        serde_json::from_slice::<serde_json::Value>(&bytes).expect("JSON")
    };
    let first = figures("2");
    // The second run starts from the first's corpus: it runs every entry once before it fuzzes,
    // in the scan round (the round that fuzzes takes the entries in without running them).
    let second = figures("3");
    let loaded = first["corpus"].as_u64().expect("a corpus");
    assert!(loaded > 0);
    let all = second["executions"].as_u64().expect("executions");
    let fuzzing = second["fuzz_executions"].as_u64().expect("fuzz_executions");
    assert!(fuzzing > 0, "{second}");
    assert!(
        all >= fuzzing + loaded,
        "the corpus ({loaded} inputs) is loaded once a run, by the scan, and that is in \
         `executions` and not in `fuzz_executions`: {second}"
    );
    let wall = second["seconds"].as_f64().expect("seconds");
    let loop_seconds = second["fuzz_seconds"].as_f64().expect("fuzz_seconds");
    assert!(loop_seconds > 0.0 && loop_seconds <= wall, "{second}");
}

#[test]
fn triage_says_when_a_crash_does_not_reproduce() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("crashes");
    std::fs::create_dir_all(&dir).expect("make the folder");
    std::fs::write(dir.join("fixed"), b"passes now").expect("write");
    let output = engine(&[
        "triage",
        dir.to_str().expect("UTF-8"),
        "--target",
        "plant-panic",
        "--out",
        out.path().join("m").to_str().expect("UTF-8"),
    ]);
    let stdout = text(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output.stderr));
    assert!(stdout.contains("does not reproduce"), "{stdout}");
}

#[test]
fn triage_without_a_target_for_an_unsigned_input_is_a_usage_error() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let dir = out.path().join("crashes");
    std::fs::create_dir_all(&dir).expect("make the folder");
    std::fs::write(dir.join("x"), b"x").expect("write");
    let output = engine(&[
        "triage",
        dir.to_str().expect("UTF-8"),
        "--out",
        out.path().join("m").to_str().expect("UTF-8"),
    ]);
    assert_eq!(output.status.code(), Some(2));
    assert!(
        text(&output.stderr).contains("--target"),
        "{}",
        text(&output.stderr)
    );
}

#[test]
fn list_hides_the_planted_targets() {
    let output = engine(&["list"]);
    let names = text(&output.stdout);
    assert!(names.lines().any(|line| line == "kql"));
    assert!(!names.contains("plant-"), "{names}");
}

#[test]
fn a_worker_prints_its_figures_unless_it_is_quiet() {
    let out = tempfile::tempdir().expect("a temporary directory");
    let run = |name: &str, extra: &[&str]| {
        let dir = out.path().join(name);
        let mut args = vec![
            "worker",
            "plant-bytes",
            "--seconds",
            "1",
            "--seed",
            "1",
            "--out",
            dir.to_str().expect("UTF-8"),
        ];
        args.extend_from_slice(extra);
        let output = engine(&args);
        assert!(output.status.success(), "{}", text(&output.stderr));
        text(&output.stderr)
    };
    let loud = run("loud", &[]);
    assert!(loud.contains("edges instrumented: "), "{loud}");
    assert!(loud.contains("start: edges "), "{loud}");
    assert!(
        loud.contains("\nend: ") || loud.starts_with("end: "),
        "{loud}"
    );
    assert!(loud.contains("cmplog: "), "{loud}");
    let quiet = run("quiet", &["--quiet"]);
    assert!(!quiet.contains("edges instrumented"), "{quiet}");
    assert!(!quiet.contains("start: edges"), "{quiet}");
    assert!(!quiet.contains("end: "), "{quiet}");
}
