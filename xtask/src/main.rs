//! `cargo xtask <command>`: the repository's Rust tooling (`xtask/AGENTS.md`).
//!
//! Exit status: 0 when the command passed, 1 when a check failed or the
//! command is not implemented yet, 2 on a usage error or when the check could
//! not run (no `cargo metadata`, an unreadable file).

use anyhow::{Context, Result, bail};
use clap::{Args, Parser, Subcommand};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use xtask::coverage;
use xtask::duties;
use xtask::languages;
use xtask::layers::{self, LayerTable, Metadata};
use xtask::toml_values;

/// The repository's Rust tooling.
///
/// Exit status: 0 passed, 1 a check failed or the command is not implemented
/// yet, 2 a usage error or the check could not run.
#[derive(Parser)]
#[command(
    name = "xtask",
    bin_name = "cargo xtask",
    arg_required_else_help = true
)]
struct Cli {
    #[command(subcommand)]
    command: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Check that every dependency between workspace crates points down the
    /// layer table (xtask/layers.toml, plan section 4)
    CheckLayers(CheckLayersArgs),
    /// Check that `toml::Value`, `toml::Table` and `toml::map` appear in the
    /// workspace's library code only in the modules xtask/src/toml_values.rs
    /// lists (#1967)
    CheckTomlValues,
    /// Check that every query language (LanguageId::QUERY_LANGUAGES) has the
    /// artefacts of the add-language checklist, but the gaps
    /// xtask/src/languages.rs grandfathers (#2237)
    CheckLanguages,
    /// Check that every platform of the registry has, for each duty of
    /// xtask/src/duties.rs, a test, a documented exception or a named gap
    CheckDuties,
    /// Hold the workspace to the coverage rule: every line runs in a test, or says why it
    /// cannot (xtask/coverage.toml, docs/internal/test-strength.md)
    Coverage {
        #[command(subcommand)]
        command: CoverageCmd,
    },
    /// Run every operation of tests/conformance/manifest.json on every corpus
    /// through the Rust, Python and Node SDKs and require byte-identical
    /// documents (UC-5.4, #839)
    Conformance(xtask::conformance::cli::ConformanceArgs),
    /// Generate the heavy workspace, run the fault catalogue through the
    /// command line, report coverage (UC-0.6, #804); `corpus help` lists its commands
    Corpus {
        #[command(subcommand)]
        command: xtask::corpus::cli::Cmd,
    },
    /// For each fault kind `opentide validate` reports, the language server's
    /// published diagnostics against validate's findings (UC-2.6, #821)
    Lsp {
        #[command(subcommand)]
        command: xtask::lsp::Cmd,
    },
    /// Write the artifacts generated from the Rust model (the platform
    /// templates); `--check` compares them (UC-1.8, #814)
    Codegen(xtask::codegen::CodegenArgs),
    /// The recorded-HTTP cassettes of tests/cassettes (UC-4.1, #831)
    Cassettes {
        #[command(subcommand)]
        command: xtask::cassettes::Cmd,
    },
    /// Run the benchmarks against their budgets (UC-0.8, #806)
    Bench(xtask::bench::BenchArgs),
    /// Count each language's parse and analysis in instructions (callgrind) and
    /// hold them to tests/bench/instructions.toml (#1571, ADR 0014)
    Throughput(xtask::throughput::ThroughputArgs),
    /// The vocabularies: sync, generate and ingest (UC-1.6, #812);
    /// `vocab --help` lists the commands
    Vocab {
        #[command(subcommand)]
        command: xtask::vocab::Cmd,
    },
    /// Check every model field's description against its row in the field
    /// tables of the specifications checkout
    ///
    /// The checkout is DIR, else $OPENTIDE_SPECIFICATIONS_ROOT, else
    /// ../specifications: specs/platforms/*.md, specs/objects/*-1.0.md and
    /// specs/metadata.md. --list prints each row it matched with a model field.
    ///
    /// Exit status: 0 no drift, 1 drift (or fewer rows matched than the
    /// floor), 2 usage error or no checkout.
    SpecFields(xtask::spec_fields::SpecFieldsArgs),
    /// Generate src/opentide/_native/models.pyi and sdk.pyi from the
    /// extension's introspection data (UC-1.9, #815; UC-5.2b, #837)
    Stubs(xtask::stubs::StubsArgs),
    /// Build and run the coverage-guided fuzzing engine: `fuzz build`, `fuzz run
    /// TARGET`, `fuzz list` and `fuzz smoke` (ADR 0020, #2761)
    ///
    /// The engine is `crates/opentide-fuzz-engine`: LibAFL's core with the
    /// SanitizerCoverage hooks written in Rust, on the pinned stable toolchain, with no
    /// C compiler. `build` runs this binary as RUSTC_WORKSPACE_WRAPPER so that only
    /// the crates under test are instrumented. Linux only.
    Fuzz {
        #[command(subcommand)]
        command: xtask::fuzz::Cmd,
    },
    /// Check that the fuzz floors (`xtask/coverage.toml`'s `[fuzz.floor]`, `xtask/fuzz.toml`'s
    /// `floor_inputs`) only rise against `--base`, unless the pull request is labelled
    /// `fuzz-floor-lowered` with its reason in the body (#2891)
    ///
    /// The label and the body come from the environment (FUZZ_FLOOR_LABELS, a JSON list;
    /// FUZZ_FLOOR_BODY). Exit status: 0 none lowered (or allowed), 1 one lowered, 2 could not run.
    FuzzFloors(xtask::fuzz_floors::Args),
    /// Prove the verified crates with Verus: the pin, the crates and the
    /// Verus it runs are in xtask/verus.toml (#2588)
    ///
    /// Checks first that the pin, the root Cargo.toml and the crates'
    /// `[package.metadata.verus]` agree, then runs `cargo verus focus` on the
    /// crates, in the target directory's `verus/` (Verus compiles with its
    /// own Rust release), and prints each crate's proving time. The driver
    /// is the package xtask-verus (`cargo run -p xtask-verus` builds it
    /// alone). `cargo-verus` and `verus` must be on PATH:
    /// `export PATH="$(scripts/verus-install.sh):$PATH"`.
    ///
    /// Exit status: 0 every proof holds, 1 a proof failed, the pin
    /// disagrees or a crate is past its budget, 2 usage error or Verus
    /// could not run.
    Verify(xtask_verus::VerifyArgs),
    /// Check that every workspace crate, module and function has answered the
    /// proof question: proved, or why not (#4115, #5275)
    ///
    /// A function of a shipped crate that decides something is proved, or says
    /// above it `// unproved(<cause>): <reason>` or `// unproved(pending #N)`.
    /// `--base` asks the functions a branch adds or edits. xtask/verus.toml's
    /// `[functions]` has each crate's number of "no", and whether an
    /// unanswered function fails the run or is only printed.
    ///
    /// A crate is in `[crates] verified`, or in `unverified` with a reason. A
    /// `.rs` file of a verified crate holds a proof (`verus!`, `#[verus_spec]`,
    /// `#[verus_verify]`), or its functions answer, or its first doc comment
    /// has an older `//! Verus:` line. Generated files and tests are exempt,
    /// and `[modules] baseline` lists the files that predate the gate. The
    /// baseline only shrinks: `--update-baseline` removes what has no use left,
    /// lowers the budgets and refuses to grow either.
    ///
    /// Exit status: 0 everything asked is answered, 1 something is not, 2 it
    /// could not run.
    VerifyScope(xtask_verus::ScopeArgs),
    /// Format what stays in `verus!` with the pinned verusfmt (#4122)
    ///
    /// verusfmt formats the `verus!` blocks only (`--verus-only`: `cargo fmt`
    /// owns the code outside them). It runs on every file under crates/ with a
    /// `verus!` block, which CI holds to it, or on the FILES named (those
    /// without one are skipped). The release xtask/verus.toml pins is used from
    /// PATH, or installed once by scripts/verusfmt-install.sh.
    ///
    /// Exit status: 0 formatted (nothing to change under `--check`), 1 a file
    /// needs formatting, 2 usage error or the formatter could not run.
    Verusfmt(xtask_verus::FmtArgs),
    /// Build the verified crates' rustdoc with each contract shown (#4122)
    ///
    /// `cargo doc` of the crates xtask/verus.toml lists (or `-p` some), in Verus's
    /// ghost mode with `VERUSDOC=1` so that `requires` and `ensures` reach the
    /// docs, on the Rust release Verus runs on, then Verus's `verusdoc`
    /// post-processor. The result is `target/verusdoc/doc` (`$CARGO_TARGET_DIR`).
    /// The release must be on PATH (`scripts/verus-install.sh`), and so must
    /// `verusdoc`, which the release does not ship: `export
    /// PATH="$(scripts/verusdoc-install.sh):$PATH"`.
    ///
    /// Exit status: 0 documented, 1 the build failed, 2 usage error or a tool
    /// is missing.
    Verusdoc(xtask_verus::DocArgs),
}

#[derive(Args)]
struct CheckLayersArgs {
    /// Read `cargo metadata --format-version 1` output from FILE instead of
    /// running cargo
    #[arg(long, value_name = "FILE")]
    metadata: Option<PathBuf>,
    /// Read another layer table than the workspace's xtask/layers.toml
    #[arg(long, value_name = "FILE")]
    layers: Option<PathBuf>,
}

#[derive(Subcommand)]
enum CoverageCmd {
    /// Print a Markdown table of every crate's coverage and fail below a floor;
    /// with `--fuzz`, of every crate's fuzz reach, against the floors and the
    /// ratchet of `[fuzz]`
    Gate {
        /// The report of `cargo llvm-cov report --lcov`; more than one are added up
        #[arg(long, value_name = "FILE", required_unless_present = "fuzz")]
        lcov: Vec<PathBuf>,
        /// The workspace's path where the tests ran, when it is not this one
        #[arg(long, value_name = "DIR", requires = "lcov")]
        measured_in: Option<PathBuf>,
        /// Also list this crate's lines that no test runs and that give no reason
        #[arg(long, value_name = "CRATE", requires = "lcov")]
        list: Vec<String>,
        /// A `reach.json` (`coverage fuzz`) instead of a coverage report
        #[arg(long, value_name = "FILE", conflicts_with = "lcov")]
        fuzz: Option<PathBuf>,
        /// With `--fuzz`: the previous run's `reach.json`, for the ratchet
        #[arg(long, value_name = "FILE", requires = "fuzz")]
        previous: Option<PathBuf>,
        #[arg(long, value_name = "FILE")]
        policy: Option<PathBuf>,
        #[arg(long, value_name = "FILE")]
        metadata: Option<PathBuf>,
    },
    /// Fail when a line of Rust that the working tree adds to `--base` runs in no test and gives
    /// no reason
    New {
        /// The report of `cargo llvm-cov report --lcov`; more than one are added up
        #[arg(long, value_name = "FILE", required = true)]
        lcov: Vec<PathBuf>,
        /// The revision to compare with, such as the base branch's commit
        #[arg(long, value_name = "REV")]
        base: String,
        /// The workspace's path where the tests ran, when it is not this one
        #[arg(long, value_name = "DIR")]
        measured_in: Option<PathBuf>,
        /// A crate whose tests the counts leave out: its added lines are named, not judged; more
        /// than one can be given
        #[arg(long, value_name = "CRATE")]
        not_measured: Vec<String>,
    },
    /// Check every reason why a line cannot run, in Rust and in Python, and each crate's number of them
    /// against `[reasons]`; runs no test
    Reasons {
        /// Lower the numbers that are too high
        #[arg(long)]
        lower: bool,
    },
    /// Replay the fuzz targets' saved inputs under cargo llvm-cov and write
    /// `reach.json` and `reach-by-target/<target>.json` (#2763)
    Fuzz {
        /// Where the files go
        #[arg(long, value_name = "DIR", default_value = "target/fuzz-reach")]
        out: PathBuf,
        /// A grown corpus, one folder a target (default: $OPENTIDE_FUZZ_CORPUS)
        #[arg(long, value_name = "DIR", env = "OPENTIDE_FUZZ_CORPUS")]
        corpus: Option<PathBuf>,
        /// Measure these targets alone (default: every target of the replay)
        #[arg(long, value_name = "NAME")]
        target: Vec<String>,
    },
    /// Per crate, the files whose lines the test suite reaches and the fuzz
    /// replay does not, as Markdown
    Gaps {
        /// The replay's `reach.json`
        #[arg(long, value_name = "FILE")]
        reach: PathBuf,
        /// The test suite's `cargo llvm-cov report --lcov` (coverage.yml's `target/lcov.info`)
        #[arg(long, value_name = "FILE")]
        suite: PathBuf,
        /// Files listed per crate
        #[arg(long, value_name = "N", default_value_t = coverage::fuzz::TOP)]
        top: usize,
        #[arg(long, value_name = "FILE")]
        metadata: Option<PathBuf>,
    },
}

fn main() -> ExitCode {
    // The benchmarks call this binary for their child processes; those modes are
    // not part of the command line.
    // `cargo xtask fuzz build` makes this binary cargo's RUSTC_WORKSPACE_WRAPPER: cargo
    // passes the compiler first, so the variable is read before any parsing.
    if std::env::var_os(xtask::fuzz::wrapper::WRAPPER_VAR).is_some() {
        let arguments: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
        // Only a compiler call (`rustc` first): a variable left exported in a shell leaves
        // the other commands alone.
        if xtask::fuzz::wrapper::is_compiler_call(&arguments) {
            return xtask::fuzz::wrapper::main(&arguments);
        }
    }
    let raw: Vec<String> = std::env::args().skip(1).collect();
    if let [verb, rest @ ..] = raw.as_slice()
        && verb == "bench"
        && let Some(code) = xtask::bench::internal(rest)
    {
        return code;
    }
    let command = Cli::parse().command;
    match command {
        Cmd::CheckLayers(args) => verdict("check-layers", check_layers(&args)),
        Cmd::CheckTomlValues => verdict("check-toml-values", check_toml_values()),
        Cmd::CheckLanguages => verdict("check-languages", check_languages()),
        Cmd::CheckDuties => verdict("check-duties", check_duties()),
        Cmd::Coverage { command } => verdict("coverage", coverage_command(&command)),
        Cmd::Conformance(args) => status("conformance", xtask::conformance::cli::run(&args)),
        Cmd::Corpus { command } => status("corpus", xtask::corpus::cli::run_command(&command)),
        Cmd::Lsp { command } => status("lsp", xtask::lsp::run(&command)),
        Cmd::Codegen(args) => status("codegen", xtask::codegen::run(&args)),
        Cmd::Cassettes { command } => status("cassettes", xtask::cassettes::run(&command)),
        Cmd::Bench(args) => xtask::bench::main(args),
        Cmd::Throughput(args) => xtask::throughput::main(&args),
        Cmd::Vocab { command } => xtask::vocab::main(&command),
        Cmd::SpecFields(args) => xtask::spec_fields::main(&args),
        Cmd::Stubs(args) => xtask::stubs::main(&args),
        Cmd::Fuzz { command } => status("fuzz", xtask::fuzz::run(&command)),
        Cmd::FuzzFloors(args) => verdict("fuzz-floors", xtask::fuzz_floors::run(&args)),
        Cmd::Verify(args) => verdict("verify", xtask_verus::run(&args)),
        Cmd::VerifyScope(args) => verdict("verify-scope", xtask_verus::scope::run(&args)),
        Cmd::Verusdoc(args) => verdict("verusdoc", xtask_verus::doc::run(&args)),
        Cmd::Verusfmt(args) => verdict("verusfmt", xtask_verus::fmt::run(&args)),
    }
}

/// A check's result as the exit status: 0 passed, 1 failed, 2 could not run.
fn verdict(name: &str, result: Result<bool>) -> ExitCode {
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("xtask {name}: {error:#}");
            ExitCode::from(2)
        }
    }
}

/// A command's own exit code, or 2 when it could not run.
fn status(name: &str, result: Result<u8>) -> ExitCode {
    match result {
        Ok(code) => ExitCode::from(code),
        Err(error) => {
            eprintln!("xtask {name}: {error:#}");
            ExitCode::from(2)
        }
    }
}

/// Runs the check and prints its report: whether the workspace passed.
fn check_layers(args: &CheckLayersArgs) -> Result<bool> {
    let metadata_text = match &args.metadata {
        Some(path) => read(path)?,
        None => cargo_metadata()?,
    };
    let metadata = Metadata::parse(&metadata_text).context("parse the cargo metadata")?;
    // The table of the workspace being checked, never a path compiled in: with
    // a CARGO_TARGET_DIR shared between worktrees, cargo may run a binary that
    // another worktree built.
    let layers_file = match &args.layers {
        Some(path) => path.clone(),
        None => metadata
            .layer_table()
            .context("the metadata names no workspace_root: pass --layers FILE")?,
    };
    let table_text = read(&layers_file)?;
    let table = LayerTable::parse(&table_text)
        .with_context(|| format!("parse {}", layers_file.display()))?;

    let report = layers::check(&table, &metadata);
    for violation in &report.violations {
        eprintln!("error: {violation}");
    }
    if report.passed() {
        println!(
            "check-layers: {} crates in {} layers; all {} dependencies between them point down",
            report.crates, report.layers, report.edges
        );
    } else {
        eprintln!(
            "check-layers: {} violation(s) of the layer table ({})",
            report.violations.len(),
            layers_file.display()
        );
    }
    Ok(report.passed())
}

/// Runs the TOML value check and prints its report: whether every use is in
/// a listed module.
fn check_toml_values() -> Result<bool> {
    let root = repository_root()?;
    let sources = toml_values::read_sources(&root)?;
    if sources.is_empty() {
        bail!(
            "no crates/*/src or bindings/*/src files under {}: run it from the repository",
            root.display()
        );
    }
    let report = toml_values::check(&sources, toml_values::ALLOWED);
    for violation in &report.violations {
        eprintln!("error: {violation}");
    }
    if report.passed() {
        println!(
            "check-toml-values: {} source files; toml::Value, toml::Table and toml::map appear \
             only in the {} listed modules ({} uses)",
            report.files,
            toml_values::ALLOWED.len(),
            report.allowed_hits
        );
    } else {
        eprintln!(
            "check-toml-values: {} violation(s) (the list is xtask/src/toml_values.rs)",
            report.violations.len()
        );
    }
    Ok(report.passed())
}

/// Runs the language check and prints its report: whether every query
/// language has every artefact, but the grandfathered gaps.
fn check_duties() -> Result<bool> {
    let root = repository_root()?;
    let problems = duties::check(&root, duties::TABLE).context("could not read crates/")?;
    for problem in &problems {
        eprintln!("error: {problem}");
    }
    if problems.is_empty() {
        println!(
            "check-duties: {} duties, every platform answered",
            duties::TABLE.len()
        );
    } else {
        eprintln!(
            "check-duties: {} violation(s) (xtask/src/duties.rs)",
            problems.len()
        );
    }
    Ok(problems.is_empty())
}

fn check_languages() -> Result<bool> {
    let root = repository_root()?;
    if !root.join("crates/opentide-core/src/lib.rs").is_file() {
        bail!(
            "no crates/opentide-core/src/lib.rs under {}: run it from the repository",
            root.display()
        );
    }
    let (query_languages, registry) = languages::repository_inputs();
    let report = languages::check(
        &root,
        &query_languages,
        &registry,
        languages::EXCEPTIONS,
        languages::parse_name,
    );
    for violation in &report.violations {
        eprintln!("error: {violation}");
    }
    if report.passed() {
        println!(
            "check-languages: {} query languages, {} artefacts each; {} found, {} grandfathered \
             (xtask/src/languages.rs EXCEPTIONS)",
            report.languages,
            languages::Artefact::every().len(),
            report.found,
            report.waived
        );
    } else {
        eprintln!(
            "check-languages: {} violation(s) (the checklist is .agents/skills/add-language/SKILL.md)",
            report.violations.len()
        );
    }
    Ok(report.passed())
}

/// The repository to check, found at run time and never compiled in
/// (xtask/AGENTS.md, "Rules"): the parent of `CARGO_MANIFEST_DIR`, which
/// `cargo run` sets to xtask's directory, else the working directory.
fn repository_root() -> Result<PathBuf> {
    match std::env::var_os("CARGO_MANIFEST_DIR") {
        Some(dir) => Path::new(&dir)
            .parent()
            .map(Path::to_path_buf)
            .context("CARGO_MANIFEST_DIR has no parent"),
        None => std::env::current_dir().context("the working directory"),
    }
}

/// The `coverage` commands. A check prints its report and returns whether it passed.
fn coverage_command(command: &CoverageCmd) -> Result<bool> {
    match command {
        CoverageCmd::Gate {
            lcov,
            measured_in,
            list,
            fuzz,
            previous,
            policy,
            metadata,
        } => coverage_gate(
            &Counts {
                lcov,
                measured_in: measured_in.as_deref(),
                list,
            },
            fuzz.as_deref(),
            previous.as_deref(),
            policy.as_deref(),
            metadata.as_deref(),
        ),
        CoverageCmd::New {
            lcov,
            base,
            measured_in,
            not_measured,
        } => coverage_new(lcov, base, measured_in.as_deref(), not_measured),
        CoverageCmd::Reasons { lower } => coverage_reasons(*lower),
        CoverageCmd::Fuzz {
            out,
            corpus,
            target,
        } => coverage_fuzz(out, corpus.as_deref(), target),
        CoverageCmd::Gaps {
            reach,
            suite,
            top,
            metadata,
        } => coverage_gaps(reach, suite, *top, metadata.as_deref()),
    }
}

/// The counts `coverage gate` reads, and what it lists of them.
struct Counts<'a> {
    lcov: &'a [PathBuf],
    measured_in: Option<&'a Path>,
    list: &'a [String],
}

fn coverage_gate(
    counts: &Counts<'_>,
    fuzz_file: Option<&Path>,
    previous_file: Option<&Path>,
    policy_file: Option<&Path>,
    metadata_file: Option<&Path>,
) -> Result<bool> {
    let (root, members) = workspace(metadata_file)?;
    let policy_file = policy_file.map_or_else(|| policy_path(&root), Path::to_path_buf);
    let Some(policy) = coverage_policy(&policy_file, &members)? else {
        return Ok(false);
    };
    if let Some(fuzz_file) = fuzz_file {
        let Some(fuzz_policy) = &policy.fuzz else {
            bail!(
                "{} has no [fuzz] table to gate reach with",
                policy_file.display()
            );
        };
        let current = coverage::fuzz::Reach::parse(&read(fuzz_file)?)
            .with_context(|| format!("read {}", fuzz_file.display()))?;
        let previous = previous_file
            .map(|path| {
                coverage::fuzz::Reach::parse(&read(path)?)
                    .with_context(|| format!("read {}", path.display()))
            })
            .transpose()?;
        let report = coverage::fuzz::gate_reach(fuzz_policy, &current, previous.as_ref());
        print!("{}", report.markdown());
        return Ok(report.passed());
    }
    if let Some(name) = counts
        .list
        .iter()
        .find(|name| !members.iter().any(|member| member.name == **name))
    {
        bail!("`{name}` is not a workspace member");
    }
    let measured = coverage::counted::measured(counts.lcov, counts.measured_in, &root)?;
    let files = coverage::counted::count_all(&members, &measured)?;
    let report = coverage::gate(&policy, &members, &files.counted);
    print!("{}", report.markdown(&root));
    for name in counts.list {
        print!(
            "{}",
            coverage::missed_lines(name, &members, &files.counted, &root)
        );
    }
    Ok(report.passed())
}

fn policy_path(root: &Path) -> PathBuf {
    root.join("xtask").join("coverage.toml")
}

/// The policy in `file`; none, its mistakes printed, when it has any.
fn coverage_policy(file: &Path, members: &[coverage::Member]) -> Result<Option<coverage::Policy>> {
    let policy = coverage::Policy::parse(&read(file)?)
        .with_context(|| format!("parse {}", file.display()))?;
    let errors = coverage::check_policy(&policy, members);
    if errors.is_empty() {
        return Ok(Some(policy));
    }
    for error in &errors {
        eprintln!("error: {error}");
    }
    eprintln!(
        "coverage: {} error(s) in the policy ({})",
        errors.len(),
        file.display()
    );
    Ok(None)
}

/// `coverage new`: the lines the working tree adds to `base`, against the counts.
fn coverage_new(
    lcov: &[PathBuf],
    base: &str,
    measured_in: Option<&Path>,
    not_measured: &[String],
) -> Result<bool> {
    let (root, members) = workspace(None)?;
    for name in not_measured {
        if !members.iter().any(|member| member.name == *name) {
            bail!("--not-measured {name}: no such crate in the workspace");
        }
    }
    let Some(policy) = coverage_policy(&policy_path(&root), &members)? else {
        return Ok(false);
    };
    let measured = coverage::counted::measured(lcov, measured_in, &root)?;
    let files = coverage::counted::count_all(&members, &measured)?;
    let mut added = coverage::added::added_since(&root, base)?;
    let left_out = coverage::added::leave_out(&mut added, &members, not_measured);
    // Another machine's clock and checkout say nothing of this one's files.
    if measured_in.is_none() {
        coverage::added::not_edited_since(&added, lcov)?;
    }
    let found = coverage::added::judge(&members, &policy.ghosts(), &added, &files);
    print!("{}", found.text(&root));
    for name in left_out {
        println!(
            "note: {name}: these counts leave its tests out, so its added lines are not judged"
        );
    }
    Ok(found.passed())
}

/// `coverage reasons`: their form, and each crate's number against its budget.
fn coverage_reasons(lower: bool) -> Result<bool> {
    let (root, members) = workspace(None)?;
    let policy_file = policy_path(&root);
    let Some(mut policy) = coverage_policy(&policy_file, &members)? else {
        return Ok(false);
    };
    let found = coverage::counted::all_reasons(&members, &root.join("src").join("opentide"))?;
    if lower {
        let text = xtask_verus::reasons::lower(&read(&policy_file)?, "[reasons]", &found.counts);
        std::fs::write(&policy_file, &text)
            .with_context(|| format!("write {}", policy_file.display()))?;
        policy = coverage::Policy::parse(&text)
            .with_context(|| format!("parse {}", policy_file.display()))?;
    }
    let checked = coverage::counted::check(&found, &policy.reasons, &root);
    for error in &checked.errors {
        eprintln!("error: {error}");
    }
    println!("coverage reasons: {}", checked.summary);
    Ok(checked.errors.is_empty())
}

/// The workspace's root and members, from `cargo metadata` or a file.
fn workspace(metadata_file: Option<&Path>) -> Result<(PathBuf, Vec<coverage::Member>)> {
    let text = match metadata_file {
        Some(path) => read(path)?,
        None => cargo_metadata()?,
    };
    let root = Metadata::parse(&text)
        .context("parse the cargo metadata")?
        .workspace_root
        .context("the metadata names no workspace_root")?;
    Ok((
        root,
        coverage::members(&text).context("parse the cargo metadata")?,
    ))
}

/// `coverage fuzz`: writes `reach.json` and the per-target maps; prints where.
fn coverage_fuzz(out: &Path, corpus: Option<&Path>, targets: &[String]) -> Result<bool> {
    let (root, members) = workspace(None)?;
    let known: Vec<String> = opentide_fuzz::all()
        .iter()
        .map(|target| target.name.to_owned())
        .collect();
    for name in targets {
        if !known.contains(name) {
            bail!(
                "no fuzz target called `{name}` (the targets: {})",
                known.join(", ")
            );
        }
    }
    let targets = if targets.is_empty() {
        known
    } else {
        targets.to_vec()
    };
    let out = std::path::absolute(out).with_context(|| format!("resolve {}", out.display()))?;
    let args = coverage::fuzz::MeasureArgs {
        out: out.clone(),
        corpus: corpus.map(Path::to_path_buf),
        targets,
    };
    let reach = coverage::fuzz::measure(&args, &root, &members)?;
    println!(
        "coverage fuzz: wrote {} and {} per-target maps under {}",
        out.join("reach.json").display(),
        args.targets.len(),
        out.join("reach-by-target").display()
    );
    for (name, krate) in &reach.crates {
        println!("  {name}: {} / {} lines", krate.reached, krate.lines);
    }
    Ok(true)
}

/// `coverage gaps`: the Markdown list of what the suite reaches and the replay
/// does not.
fn coverage_gaps(reach: &Path, suite: &Path, top: usize, metadata: Option<&Path>) -> Result<bool> {
    let (root, members) = workspace(metadata)?;
    let scope = coverage::fuzz::Scope::new(root, &members, &[coverage::fuzz::HARNESS]);
    let reach = coverage::fuzz::Reach::parse(&read(reach)?)?;
    let suite = coverage::fuzz::parse_lcov(&read(suite)?)
        .with_context(|| format!("parse {} as lcov", suite.display()))?;
    let gaps = coverage::fuzz::gaps(&scope, &reach, &suite, top)?;
    print!("{}", coverage::fuzz::gaps_markdown(&gaps, top));
    Ok(true)
}

fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("read {}", path.display()))
}

/// `cargo metadata` for the workspace to check: its members and their
/// declared dependencies, without resolving the dependency graph.
///
/// The workspace is found at run time: from `CARGO_MANIFEST_DIR`, which
/// `cargo run` (the `cargo xtask` alias) sets to this package's directory in
/// the workspace it ran, or else from the working directory.
fn cargo_metadata() -> Result<String> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));
    let mut command = Command::new(&cargo);
    command.args(["metadata", "--format-version", "1", "--no-deps"]);
    if let Some(dir) = std::env::var_os("CARGO_MANIFEST_DIR") {
        command.current_dir(dir);
    }
    let output = command
        .output()
        .with_context(|| format!("run {} metadata", cargo.to_string_lossy()))?;
    if !output.status.success() {
        bail!(
            "cargo metadata failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        );
    }
    String::from_utf8(output.stdout).context("cargo metadata printed something other than UTF-8")
}
