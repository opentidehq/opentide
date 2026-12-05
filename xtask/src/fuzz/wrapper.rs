//! The compiler wrapper of a fuzz build.
//!
//! `cargo xtask fuzz build` sets `RUSTC_WORKSPACE_WRAPPER` to this binary and
//! `OPENTIDE_FUZZ_WRAPPER=1`. Cargo then runs `xtask rustc <arguments>` for each
//! workspace crate (and only those: a dependency from crates.io is built as it
//! always is), so [`main`] runs before the command line is parsed, adds what the
//! crate needs and runs rustc.
//!
//! **With a compiler cache** (CI sets `RUSTC_WRAPPER=sccache`) cargo would run
//! `sccache xtask rustc <arguments>`, and sccache, which takes its first argument
//! for the compiler, cannot cache that: it reads `rustc` and the crate's source
//! as two inputs and gives up (measured in ADR 0020: every workspace crate
//! "non-cacheable", while the third-party crates around them hit 100%). So with a
//! `RUSTC_WRAPPER` in the environment, `build` makes xtask the outer wrapper
//! instead, for every crate: the cache's name moves to `OPENTIDE_FUZZ_CACHE`, the
//! workspace members' directories go in `OPENTIDE_FUZZ_MEMBERS` (cargo sets
//! `CARGO_MANIFEST_DIR` for each compile, which says whose it is), and xtask runs
//! `<cache> rustc <arguments> <flags>`, so the flags are part of the cache's key.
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
use std::path::PathBuf;
use std::process::{Command, ExitCode};

/// The variable that turns xtask into the wrapper.
pub const WRAPPER_VAR: &str = "OPENTIDE_FUZZ_WRAPPER";
/// The variable that narrows which crates get coverage flags.
pub const INSTRUMENT_VAR: &str = "OPENTIDE_FUZZ_INSTRUMENT";
/// The variable that names a compiler cache to run rustc through (sccache).
pub const CACHE_VAR: &str = "OPENTIDE_FUZZ_CACHE";
/// The variable that lists the workspace members' directories (as `PATH` does its own),
/// set when xtask is the outer wrapper and so sees every crate cargo builds. Unset,
/// every crate the wrapper sees is a member: cargo wraps only those.
pub const MEMBERS_VAR: &str = "OPENTIDE_FUZZ_MEMBERS";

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

/// The names `OPENTIDE_FUZZ_INSTRUMENT` lists, as rustc spells them, sorted and without
/// repeats. An empty value narrows nothing, as an unset one; `none` instruments no crate.
#[must_use]
pub fn parse_instrument(value: Option<&str>) -> Option<Vec<String>> {
    let value = value?.trim();
    if value == "none" {
        return Some(Vec::new());
    }
    let mut names: Vec<String> = value
        .split(',')
        .map(|name| name.trim().replace('-', "_"))
        .filter(|name| !name.is_empty())
        .collect();
    names.sort();
    names.dedup();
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

/// What the environment says about a compiler call.
#[derive(Debug, Default)]
pub struct Policy {
    /// `OPENTIDE_FUZZ_INSTRUMENT`, parsed.
    pub only: Option<Vec<String>>,
    /// `OPENTIDE_FUZZ_MEMBERS`, parsed: the workspace members' directories.
    pub members: Option<Vec<PathBuf>>,
    /// `CARGO_MANIFEST_DIR`: the directory of the package being compiled.
    pub manifest_dir: Option<PathBuf>,
}

impl Policy {
    /// Reads the policy from the process's environment.
    #[must_use]
    pub fn from_environment() -> Self {
        let members = std::env::var_os(MEMBERS_VAR)
            .map(|list| std::env::split_paths(&list).collect::<Vec<_>>());
        Self {
            only: parse_instrument(std::env::var(INSTRUMENT_VAR).ok().as_deref()),
            members,
            manifest_dir: std::env::var_os("CARGO_MANIFEST_DIR").map(PathBuf::from),
        }
    }

    /// Whether the crate being compiled is a workspace member. Without a member list the
    /// wrapper is cargo's workspace wrapper, which sees members only.
    #[must_use]
    pub fn is_member(&self) -> bool {
        match (&self.members, &self.manifest_dir) {
            (None, _) => true,
            (Some(members), Some(dir)) => members.iter().any(|member| member == dir),
            (Some(_), None) => false,
        }
    }
}

/// The flags to add to `call`: none for a call that names no crate (cargo's
/// `rustc -vV` probes) or a crate that is not a workspace member, `--cfg fuzzing` for a
/// member, and the coverage flags when [`instrumented`].
#[must_use]
pub fn extra_flags(call: &Call, policy: &Policy) -> Vec<&'static str> {
    if call.crate_name.is_none() || !policy.is_member() {
        return Vec::new();
    }
    let mut flags = vec!["--cfg", "fuzzing"];
    if instrumented(call, policy.only.as_deref()) {
        flags.extend_from_slice(COVERAGE_FLAGS);
    }
    flags
}

/// Whether `arguments` are a compiler call from cargo: the first is the compiler's own path
/// (`rustc`, which cargo passes first). A shell that exports [`WRAPPER_VAR`] must not turn
/// every `cargo xtask <command>` into a bare compiler wrapper.
#[must_use]
pub fn is_compiler_call(arguments: &[OsString]) -> bool {
    arguments
        .first()
        .and_then(|first| std::path::Path::new(first).file_stem())
        .is_some_and(|stem| stem == "rustc")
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
    let flags = extra_flags(&call, &Policy::from_environment());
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

    /// Every crate cargo's workspace wrapper sees is a member.
    fn all() -> Policy {
        Policy::default()
    }

    fn only(names: &[String]) -> Policy {
        Policy {
            only: Some(names.to_vec()),
            ..Policy::default()
        }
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
        let flags = extra_flags(&call(KQL_TARGET), &all());
        assert_eq!(&flags[..2], ["--cfg", "fuzzing"]);
        assert_eq!(&flags[2..], COVERAGE_FLAGS);
    }

    #[test]
    fn the_engine_and_xtask_get_the_cfg_but_never_coverage() {
        for name in ["opentide_fuzz_engine", "xtask"] {
            let arguments = ["--crate-name", name, "--target", "t"];
            assert_eq!(
                extra_flags(&call(&arguments), &all()),
                ["--cfg", "fuzzing"],
                "{name}"
            );
        }
    }

    #[test]
    fn a_build_for_the_host_gets_no_coverage() {
        // With an explicit --target, build scripts and proc macros are built without it.
        let arguments = ["--crate-name", "build_script_build", "--crate-type", "bin"];
        assert_eq!(extra_flags(&call(&arguments), &all()), ["--cfg", "fuzzing"]);
        let arguments = ["--crate-name", "opentide_kql", "--crate-type", "lib"];
        assert_eq!(extra_flags(&call(&arguments), &all()), ["--cfg", "fuzzing"]);
    }

    #[test]
    fn a_proc_macro_gets_no_coverage() {
        for crate_type in [
            ["--crate-type", "proc-macro"],
            ["--crate-type=proc-macro", "--target"],
        ] {
            let mut arguments = vec!["--crate-name", "opentide_schema_derive", "--target", "t"];
            arguments.extend(crate_type);
            assert_eq!(extra_flags(&call(&arguments), &all()), ["--cfg", "fuzzing"]);
        }
    }

    #[test]
    fn a_crate_not_named_opentide_gets_no_coverage() {
        let arguments = ["--crate-name", "serde_json", "--target", "t"];
        assert_eq!(extra_flags(&call(&arguments), &all()), ["--cfg", "fuzzing"]);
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
        assert!(extra_flags(&call(&["-vV"]), &all()).is_empty());
        assert!(extra_flags(&call(&["-", "--print=file-names"]), &all()).is_empty());
    }

    #[test]
    fn the_instrument_list_narrows_the_coverage_flags_only() {
        let names = parse_instrument(Some("opentide-kql, opentide_spl")).expect("a list");
        assert_eq!(names, ["opentide_kql", "opentide_spl"]);
        assert!(instrumented(&call(KQL_TARGET), Some(&names)));
        let lsp = ["--crate-name", "opentide_lsp", "--target", "t"];
        assert!(!instrumented(&call(&lsp), Some(&names)));
        assert_eq!(
            extra_flags(&call(&lsp), &only(&names)),
            ["--cfg", "fuzzing"]
        );
    }

    #[test]
    fn none_instruments_no_crate_and_the_list_is_a_set() {
        let none = parse_instrument(Some("none")).expect("an explicit none");
        assert!(none.is_empty());
        assert!(!instrumented(&call(KQL_TARGET), Some(&none)));
        assert_eq!(
            extra_flags(&call(KQL_TARGET), &only(&none)),
            ["--cfg", "fuzzing"]
        );
        assert_eq!(
            parse_instrument(Some("opentide-spl,opentide_kql,opentide-spl")),
            Some(vec!["opentide_kql".to_string(), "opentide_spl".to_string()])
        );
    }

    #[test]
    fn an_empty_or_missing_list_narrows_nothing() {
        assert_eq!(parse_instrument(None), None);
        assert_eq!(parse_instrument(Some("")), None);
        assert_eq!(parse_instrument(Some(" , ")), None);
        assert!(instrumented(&call(KQL_TARGET), None));
    }

    #[test]
    fn as_the_outer_wrapper_only_a_member_gets_flags() {
        // With a member list the wrapper sees every crate cargo builds, third-party ones too.
        let policy = |dir: &str| Policy {
            members: Some(vec![
                PathBuf::from("/w/crates/opentide-kql"),
                PathBuf::from("/w/xtask"),
            ]),
            manifest_dir: Some(PathBuf::from(dir)),
            ..Policy::default()
        };
        let own = policy("/w/crates/opentide-kql");
        assert!(own.is_member());
        assert_eq!(
            &extra_flags(&call(KQL_TARGET), &own)[..2],
            ["--cfg", "fuzzing"]
        );
        assert_eq!(
            extra_flags(&call(KQL_TARGET), &own).len(),
            2 + COVERAGE_FLAGS.len()
        );
        // A crate of the registry, even one named like ours, is left as cargo built it.
        let other = policy("/root/.cargo/registry/src/x/opentide_kql-1.0.0");
        assert!(!other.is_member());
        assert!(extra_flags(&call(KQL_TARGET), &other).is_empty());
        // A directory that merely starts like a member's is not the member's.
        assert!(!policy("/w/crates/opentide-kql-extra").is_member());
        // No manifest directory: not known to be a member.
        let blind = Policy {
            manifest_dir: None,
            ..policy("")
        };
        assert!(!blind.is_member());
    }

    #[test]
    fn only_a_call_that_starts_with_rustc_is_a_wrapper_call() {
        let args = |list: &[&str]| list.iter().map(OsString::from).collect::<Vec<_>>();
        assert!(is_compiler_call(&args(&[
            "/root/.rustup/toolchains/t/bin/rustc",
            "-vV"
        ])));
        assert!(is_compiler_call(&args(&["rustc"])));
        assert!(
            is_compiler_call(&args(&["C:\\rust\\rustc.exe", "--crate-name", "x"])) || cfg!(unix)
        );
        // An exported variable with the xtask command line: `cargo xtask fuzz list`.
        assert!(!is_compiler_call(&args(&["fuzz", "list"])));
        assert!(!is_compiler_call(&args(&["check-layers"])));
        assert!(!is_compiler_call(&[]));
    }

    #[test]
    fn the_member_list_is_read_as_a_path_list() {
        let joined = std::env::join_paths(["/a/one", "/b/two"]).expect("joinable");
        let split: Vec<PathBuf> = std::env::split_paths(&joined).collect();
        assert_eq!(split, [PathBuf::from("/a/one"), PathBuf::from("/b/two")]);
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
