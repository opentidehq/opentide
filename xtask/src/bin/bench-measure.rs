//! `bench-measure RESULT PROGRAM ARGS...`: runs PROGRAM in this process's
//! directory, environment and standard streams, and writes `wall_s
//! peak_rss_bytes exit_code own_peak_rss` to RESULT (`-` for a value it has
//! not): what `xtask::bench::measure::run_isolated` reads.
//!
//! A separate small executable, not a mode of `xtask`: on Linux a child's
//! peak RSS is at least the spawning process's own at the spawn, and the
//! `xtask` binary holds about 17 MiB by the time it has started (the
//! relocations of an executable that links the whole workspace), which the
//! smallest Rust commands (`rules unreviewed`) peak under. This one holds a
//! few hundred KiB. It repeats `measure::spawn`'s steps on purpose, and
//! shares no code with the `xtask` library, which would bring that memory back.
//! It does not wait for the child's exec as `spawn` does: all it touches before
//! the child's floor is settled is its read of `/proc/self/status`.

use std::process::{Command, ExitCode};
use std::time::Instant;
use wait4::Wait4;

/// This process's peak RSS (`VmHWM` in `/proc/self/status`), in bytes.
fn own_peak_rss() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let kb = status
        .lines()
        .find_map(|line| line.strip_prefix("VmHWM:"))?
        .trim()
        .strip_suffix("kB")?
        .trim()
        .parse::<u64>()
        .ok()?;
    Some(kb * 1024)
}

/// Spawns PROGRAM, waits for it and returns the line to write.
fn measure(program: &str, args: &[String]) -> Result<String, String> {
    // The mark restarts at the current RSS, so what this process touched
    // while starting is not the floor of the child's peak.
    let _ = std::fs::write("/proc/self/clear_refs", "5");
    let start = Instant::now();
    let child = Command::new(program)
        .args(args)
        .spawn()
        .map_err(|error| format!("spawn {program}: {error}"))?;
    let own = own_peak_rss();
    let usage = child
        .wait4()
        .map_err(|error| format!("wait4 {program}: {error}"))?;
    let wall = start.elapsed().as_secs_f64();
    let or_dash = |value: Option<String>| value.unwrap_or_else(|| "-".to_owned());
    Ok(format!(
        "{wall} {} {} {}\n",
        usage.rusage.maxrss,
        or_dash(usage.status.code().map(|code| code.to_string())),
        or_dash(own.map(|rss| rss.to_string())),
    ))
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [result, program, rest @ ..] = args.as_slice() else {
        eprintln!("usage: bench-measure RESULT PROGRAM ARGS...");
        return ExitCode::from(2);
    };
    match measure(program, rest).and_then(|line| {
        std::fs::write(result, line).map_err(|error| format!("write {result}: {error}"))
    }) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("bench-measure: {message}");
            ExitCode::from(2)
        }
    }
}
