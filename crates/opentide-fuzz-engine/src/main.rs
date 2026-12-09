//! The coverage-guided fuzzing engine: `opentide-fuzz-engine <target> [options]`.
//!
//! Built and run by `cargo xtask fuzz` (ADR 0020). Fuzzing runs on Linux; elsewhere the
//! binary says so and exits 2, so the workspace builds everywhere without LibAFL.

#[cfg(target_os = "linux")]
mod cli;
#[cfg(target_os = "linux")]
mod cmin;
#[cfg(target_os = "linux")]
mod crashes;
#[cfg(target_os = "linux")]
mod engine;
#[cfg(target_os = "linux")]
mod guard;
#[cfg(target_os = "linux")]
mod hooks;
#[cfg(target_os = "linux")]
mod probe;
#[cfg(target_os = "linux")]
mod supervisor;
#[cfg(target_os = "linux")]
mod targets;
#[cfg(target_os = "linux")]
mod triage;

#[cfg(target_os = "linux")]
fn main() -> std::process::ExitCode {
    cli::main()
}

#[cfg(not(target_os = "linux"))]
fn main() {
    eprintln!("opentide-fuzz-engine: fuzzing runs on Linux");
    std::process::exit(2);
}
