//! The compiler wrapper of a fuzz build.
//!
//! `cargo xtask fuzz build` sets `RUSTC_WORKSPACE_WRAPPER` to this binary and
//! `OPENTIDE_FUZZ_WRAPPER=1`. Cargo then runs `xtask rustc <arguments>` for each
//! workspace crate (and only those: a dependency from crates.io is built as it
//! always is), so [`main`] runs before the command line is parsed, adds what the
//! crate needs and runs rustc.
//!
//! What a crate needs ([`extra_flags`], one decision per compiler call):
//!
//! - **`--cfg fuzzing`** for every workspace crate, a build script's or a proc
//!   macro's included. `opentide-lsp` leaves its debug-only `opentide/__panic` and
//!   `opentide/__sleep` handlers and its prefetch thread out of such a build.
//! - **SanitizerCoverage** (inline 8-bit counters and comparison tracing) for the
//!   crates under test only: named `opentide_*`, built with `--target` (so not a
//!   build script, which an explicit target builds for the host), not a proc macro,
//!   and neither the engine (`opentide_fuzz_engine`, whose hooks would call
//!   themselves) nor xtask. `OPENTIDE_FUZZ_INSTRUMENT`, a comma-separated list of
//!   crate names, narrows that set (the PR tier fuzzes the crates a diff touches).

use std::ffi::{OsStr, OsString};
use std::process::{Command, ExitCode};

/// The variable that turns xtask into the wrapper.
pub const WRAPPER_VAR: &str = "OPENTIDE_FUZZ_WRAPPER";
/// The variable that narrows which crates get coverage flags.
pub const INSTRUMENT_VAR: &str = "OPENTIDE_FUZZ_INSTRUMENT";
/// The variable that names a compiler cache to run rustc through (sccache).
pub const CACHE_VAR: &str = "OPENTIDE_FUZZ_CACHE";

/// The crates that are never instrumented, though they are named `opentide_*`.
const NEVER_INSTRUMENTED: &[&str] = &["opentide_fuzz_engine", "xtask"];

/// The flags that make a crate report its coverage.
pub const COVERAGE_FLAGS: &[&str] = &[
    "-Cpasses=sancov-module",
    "-Cllvm-args=-sanitizer-coverage-level=3",
    "-Cllvm-args=-sanitizer-coverage-inline-8bit-counters",
    "-Cllvm-args=-sanitizer-coverage-trace-compares",
];

/// What one compiler call is for, read from its arguments.
#[derive(Debug, Default, Eq, PartialEq)]
pub struct Call {
    /// `--crate-name`, as rustc takes it (underscores).
    pub crate_name: Option<String>,
    /// Whether `--target` is given.
    pub has_target: bool,
    /// Whether `--crate-type proc-macro` is given.
    pub proc_macro: bool,
}

impl Call {
    /// Reads `arguments` (those after the `rustc` cargo passes first).
    #[must_use]
    pub fn parse<S: AsRef<OsStr>>(arguments: &[S]) -> Self {
        let mut call = Self::default();
        let mut previous = "";
        for argument in arguments {
            let argument = argument.as_ref().to_str().unwrap_or("");
            match previous {
                "--crate-name" => call.crate_name = Some(argument.to_string()),
                "--crate-type" if argument == "proc-macro" => call.proc_macro = true,
                _ => {}
            }
            if let Some(name) = argument.strip_prefix("--crate-name=") {
                call.crate_name = Some(name.to_string());
            }
            if argument == "--target" || argument.starts_with("--target=") {
                call.has_target = true;
            }
            if argument == "--crate-type=proc-macro" {
                call.proc_macro = true;
            }
            previous = argument;
        }
        call
    }
}

/// The names `OPENTIDE_FUZZ_INSTRUMENT` lists, as rustc spells them. An empty value
/// narrows nothing, as an unset one.
#[must_use]
pub fn parse_instrument(value: Option<&str>) -> Option<Vec<String>> {
    let names: Vec<String> = value?
        .split(',')
        .map(|name| name.trim().replace('-', "_"))
        .filter(|name| !name.is_empty())
        .collect();
    (!names.is_empty()).then_some(names)
}

/// Whether the coverage flags go to `call`.
#[must_use]
pub fn instrumented(call: &Call, only: Option<&[String]>) -> bool {
    let Some(name) = call.crate_name.as_deref() else {
        return false;
    };
    name.starts_with("opentide_")
        && call.has_target
        && !call.proc_macro
        && !NEVER_INSTRUMENTED.contains(&name)
        && only.is_none_or(|names| names.iter().any(|only| only == name))
}

/// The flags to add to `call`: none for a call that names no crate (cargo's
/// `rustc -vV` probes), `--cfg fuzzing` for a workspace crate, and the coverage
/// flags when [`instrumented`].
#[must_use]
pub fn extra_flags(call: &Call, only: Option<&[String]>) -> Vec<&'static str> {
    if call.crate_name.is_none() {
        return Vec::new();
    }
    let mut flags = vec!["--cfg", "fuzzing"];
    if instrumented(call, only) {
        flags.extend_from_slice(COVERAGE_FLAGS);
    }
    flags
}

/// Runs as the wrapper: `arguments` are cargo's, `rustc` first. The compiler's own
/// exit status is this process's.
#[must_use]
pub fn main(arguments: &[OsString]) -> ExitCode {
    let Some((rustc, rest)) = arguments.split_first() else {
        eprintln!("xtask: {WRAPPER_VAR} is set, but cargo passed no compiler");
        return ExitCode::from(2);
    };
    let call = Call::parse(rest);
    let only = parse_instrument(std::env::var(INSTRUMENT_VAR).ok().as_deref());
    let flags = extra_flags(&call, only.as_deref());
    let cache = std::env::var_os(CACHE_VAR).filter(|cache| !cache.is_empty());
    let mut command = match &cache {
        Some(cache) => {
            let mut command = Command::new(cache);
            command.arg(rustc);
            command
        }
        None => Command::new(rustc),
    };
    command.args(rest).args(flags);
    match command.status() {
        Ok(status) => status
            .code()
            .and_then(|code| u8::try_from(code).ok())
            .map_or(ExitCode::FAILURE, ExitCode::from),
        Err(error) => {
            eprintln!("xtask: cannot run {}: {error}", rustc.to_string_lossy());
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(arguments: &[&str]) -> Call {
        Call::parse(arguments)
    }

    const KQL_TARGET: &[&str] = &[
        "--crate-name",
        "opentide_kql",
        "--edition=2024",
        "src/lib.rs",
        "--crate-type",
        "lib",
        "--target",
        "x86_64-unknown-linux-gnu",
    ];

    #[test]
    fn a_crate_under_test_gets_the_cfg_and_the_coverage_flags() {
        let flags = extra_flags(&call(KQL_TARGET), None);
        assert_eq!(&flags[..2], ["--cfg", "fuzzing"]);
        assert_eq!(&flags[2..], COVERAGE_FLAGS);
    }

    #[test]
    fn the_engine_and_xtask_get_the_cfg_but_never_coverage() {
        for name in ["opentide_fuzz_engine", "xtask"] {
            let arguments = ["--crate-name", name, "--target", "t"];
            assert_eq!(
                extra_flags(&call(&arguments), None),
                ["--cfg", "fuzzing"],
                "{name}"
            );
        }
    }

    #[test]
    fn a_build_for_the_host_gets_no_coverage() {
        // With an explicit --target, build scripts and proc macros are built without it.
        let arguments = ["--crate-name", "build_script_build", "--crate-type", "bin"];
        assert_eq!(extra_flags(&call(&arguments), None), ["--cfg", "fuzzing"]);
        let arguments = ["--crate-name", "opentide_kql", "--crate-type", "lib"];
        assert_eq!(extra_flags(&call(&arguments), None), ["--cfg", "fuzzing"]);
    }

    #[test]
    fn a_proc_macro_gets_no_coverage() {
        for crate_type in [
            ["--crate-type", "proc-macro"],
            ["--crate-type=proc-macro", "--target"],
        ] {
            let mut arguments = vec!["--crate-name", "opentide_schema_derive", "--target", "t"];
            arguments.extend(crate_type);
            assert_eq!(extra_flags(&call(&arguments), None), ["--cfg", "fuzzing"]);
        }
    }

    #[test]
    fn a_crate_not_named_opentide_gets_no_coverage() {
        let arguments = ["--crate-name", "serde_json", "--target", "t"];
        assert_eq!(extra_flags(&call(&arguments), None), ["--cfg", "fuzzing"]);
        // The prefix is the name's, not a substring of it.
        let arguments = ["--crate-name", "xopentide_x", "--target", "t"];
        assert!(!instrumented(&call(&arguments), None));
    }

    #[test]
    fn the_equals_forms_are_read() {
        let arguments = [
            "--crate-name=opentide_spl",
            "--target=x86_64-unknown-linux-gnu",
        ];
        assert!(instrumented(&call(&arguments), None));
    }

    #[test]
    fn a_probe_that_names_no_crate_is_left_alone() {
        assert!(extra_flags(&call(&["-vV"]), None).is_empty());
        assert!(extra_flags(&call(&["-", "--print=file-names"]), None).is_empty());
    }

    #[test]
    fn the_instrument_list_narrows_the_coverage_flags_only() {
        let only = parse_instrument(Some("opentide-kql, opentide_spl")).expect("a list");
        assert_eq!(only, ["opentide_kql", "opentide_spl"]);
        assert!(instrumented(&call(KQL_TARGET), Some(&only)));
        let lsp = ["--crate-name", "opentide_lsp", "--target", "t"];
        assert!(!instrumented(&call(&lsp), Some(&only)));
        assert_eq!(extra_flags(&call(&lsp), Some(&only)), ["--cfg", "fuzzing"]);
    }

    #[test]
    fn an_empty_or_missing_list_narrows_nothing() {
        assert_eq!(parse_instrument(None), None);
        assert_eq!(parse_instrument(Some("")), None);
        assert_eq!(parse_instrument(Some(" , ")), None);
        assert!(instrumented(&call(KQL_TARGET), None));
    }

    #[test]
    fn the_wrapper_runs_the_compiler_it_is_given_and_passes_its_status_on() {
        let run = |program: &str, arguments: &[&str]| {
            let mut all = vec![OsString::from(program)];
            all.extend(arguments.iter().map(OsString::from));
            main(&all)
        };
        assert_eq!(run("true", &["-vV"]), ExitCode::SUCCESS);
        assert_eq!(run("false", &["-vV"]), ExitCode::FAILURE);
        assert_eq!(run("/nonexistent/rustc", &[]), ExitCode::from(2));
        assert_eq!(main(&[]), ExitCode::from(2));
    }
}
