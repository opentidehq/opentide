//! Every saved input of every target, and a few seconds of random ones, on
//! every test run (#2760).
//!
//! `<target>_saved` runs each input [`saved`] finds for the target: the
//! language corpora, `seeds/`, `regressions/` and `$OPENTIDE_FUZZ_CORPUS`. A
//! failure names the file. The inputs `known.toml` lists must fail, and each
//! known seed (`seeds/<target>/known/`) must answer what its expected file
//! holds (`opentide_fuzz::expected`).
//! `<target>_random` runs [`random`]: 2 s of arbtest, seeded by the target's
//! name under `CI`.
//!
//! A replay of a corpus can take long enough to be left to the push. So
//! `every_known_answer_holds` and `every_regression_holds` run the saved inputs
//! that say what is right, of every target, on every pull request too.
//!
//! `OPENTIDE_FUZZ_TARGET=<name>` limits a run to one target.

use std::cell::Cell;
use std::collections::BTreeSet;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::{Duration, Instant};

use opentide_fuzz::known::{self, Scope};
use opentide_fuzz::saved::{self, Input, Known};
use opentide_fuzz::{Target, all, expected, find, random};

/// The fuzzer's `-timeout` in CI is 10 s per input; a debug build gets more. A random run's
/// watchdog allows an input the same.
const BUDGET: Duration = random::INPUT_DEADLINE;

/// Runs `target` on `bytes`; what it panicked with, when it did, and how long
/// it ran (not counting its wait for a target that runs alone).
fn attempt(target: &Target, bytes: &[u8]) -> (Option<String>, Duration) {
    let started = Cell::new(Instant::now());
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        let mut u = arbitrary::Unstructured::new(bytes);
        let _ = target.call_after(&mut u, || started.set(Instant::now()));
    }));
    let took = started.get().elapsed();
    let panicked = outcome.err().map(|payload| {
        payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| {
                payload
                    .downcast_ref::<&str>()
                    .map(|text| (*text).to_owned())
            })
            .unwrap_or_else(|| "a panic with no message".to_owned())
    });
    (panicked, took)
}

/// What a replay found: the files that panicked or ran past the budget, and
/// the known inputs that no longer fail.
#[derive(Default, Debug)]
struct Outcome {
    ran: usize,
    failed: Vec<String>,
    mended: Vec<String>,
}

/// Replays `inputs` and the rows of `known` that name `target`.
fn replay(target: &Target, inputs: &[Input], known: &[Known]) -> Outcome {
    let mut outcome = Outcome::default();
    let regressions = saved::crate_dir().join("regressions");
    let mut slowest: Option<(Duration, &std::path::Path)> = None;
    for input in inputs {
        // The seeds and the corpora run tolerantly, like the random inputs: a
        // fault class `known.toml` lists does not fail them. A regression
        // reproduces a bug that was fixed: it is strict.
        let _scope = Scope::enter(target.name, input.path.starts_with(&regressions));
        let (panicked, took) = attempt(target, &input.bytes);
        outcome.ran += 1;
        if slowest.is_none_or(|(longest, _)| took > longest) {
            slowest = Some((took, input.path.as_path()));
        }
        if let Some(message) = panicked {
            outcome
                .failed
                .push(format!("{}: {message}", input.path.display()));
        } else if took >= BUDGET {
            outcome
                .failed
                .push(format!("{}: took {took:?}", input.path.display()));
        }
    }
    // The slowest saved input, for a log that shows how near the limit one is.
    if let Some((took, path)) = slowest {
        eprintln!(
            "{}: slowest saved input {took:?}: {}",
            target.name,
            path.display()
        );
    }
    for row in known.iter().filter(|row| row.target == target.name) {
        let path = row.path();
        let bytes = std::fs::read(&path)
            .unwrap_or_else(|error| panic!("known.toml: {}: {error}", path.display()));
        // A known input is strict: it must still fail, tolerated class or not.
        let _scope = Scope::enter(target.name, true);
        if attempt(target, &bytes).0.is_none() {
            outcome.mended.push(format!(
                "{} (issue #{}) no longer fails: move it to regressions/{}/ and remove its \
                 row from known.toml",
                path.display(),
                row.issue,
                target.name
            ));
        }
    }
    outcome
}

fn saved_inputs(name: &str) {
    if !saved::selected_by_environment(name) {
        return;
    }
    let target = find(name).unwrap_or_else(|| panic!("no target called {name}"));
    let known = saved::known();
    let corpus = saved::corpus_from_environment();
    let inputs = saved::inputs(name, corpus.as_deref(), &known);
    // A target whose directory was renamed or emptied would pass with nothing
    // replayed: every target has saved inputs.
    assert!(
        !inputs.is_empty(),
        "{name}: no saved input found: seeds/{name}/, regressions/{name}/ and the corpora hold none"
    );
    let outcome = replay(target, &inputs, &known);
    eprintln!("{name}: {} saved inputs", outcome.ran);
    known::report(name);
    // The known seeds' answers (`seeds/<name>/known/`): each must be the one its
    // expected file holds.
    let answers = expected::check(
        name,
        &expected::folder(name),
        expected::mode_from_environment(),
    );
    // An expected answer anywhere else is read by nothing: a failure, not a
    // file skipped.
    let answers = [answers, expected::strays(name)].concat();
    assert!(
        outcome.failed.is_empty() && outcome.mended.is_empty() && answers.is_empty(),
        "{name}: {} of {} saved inputs failed:\n{}\n{}\n{}",
        outcome.failed.len() + answers.len(),
        outcome.ran,
        outcome.failed.join("\n"),
        outcome.mended.join("\n"),
        answers.join("\n"),
    );
}

fn random_inputs(name: &str) {
    if !saved::selected_by_environment(name) {
        return;
    }
    random::run(find(name).unwrap_or_else(|| panic!("no target called {name}")));
}

/// Two tests for a target: `<target>_saved` and `<target>_random`.
macro_rules! target {
    ($($(#[$meta:meta])* $name:ident: $saved:ident, $random:ident;)*) => {
        /// Every target the macro was given.
        const LISTED: &[&str] = &[$($(#[$meta])* stringify!($name)),*];
        $(
            $(#[$meta])*
            #[test]
            fn $saved() {
                saved_inputs(stringify!($name));
            }

            $(#[$meta])*
            #[test]
            fn $random() {
                random_inputs(stringify!($name));
            }
        )*
    };
}

target! {
    magic: magic_saved, magic_random;
    kql: kql_saved, kql_random;
    spl: spl_saved, spl_random;
    esql: esql_saved, esql_random;
    eql: eql_saved, eql_random;
    kuery: kuery_saved, kuery_random;
    lucene: lucene_saved, lucene_random;
    falco: falco_saved, falco_random;
    cql: cql_saved, cql_random;
    datadog: datadog_saved, datadog_random;
    s1ql: s1ql_saved, s1ql_random;
    exabeam: exabeam_saved, exabeam_random;
    yara: yara_saved, yara_random;
    yaral: yaral_saved, yaral_random;
    sigma: sigma_saved, sigma_random;
    query_at: query_at_saved, query_at_random;
    lower: lower_saved, lower_random;
    tide: tide_saved, tide_random;
    from_node: from_node_saved, from_node_random;
    config: config_saved, config_random;
    revisions: revisions_saved, revisions_random;
    config_resolve: config_resolve_saved, config_resolve_random;
    vocabularies: vocabularies_saved, vocabularies_random;
    semantic: semantic_saved, semantic_random;
    sysdig_falco: sysdig_falco_saved, sysdig_falco_random;
    splunk_macros: splunk_macros_saved, splunk_macros_random;
    inflight: inflight_saved, inflight_random;
    protocol: protocol_saved, protocol_random;
    framing: framing_saved, framing_random;
    session: session_saved, session_random;
    message_session: message_session_saved, message_session_random;
    cli: cli_saved, cli_random;
    serve: serve_saved, serve_random;
    lint: lint_saved, lint_random;
    fix: fix_saved, fix_random;
    index: index_saved, index_random;
    state: state_saved, state_random;
    promotion: promotion_saved, promotion_random;
    rewriters: rewriters_saved, rewriters_random;
    docs: docs_saved, docs_random;
    // Needs tokio's paused clock: the feature that turns it on.
    #[cfg(feature = "paused-clock")]
    answers: answers_saved, answers_random;
    core: core_saved, core_random;
    catalogs: catalogs_saved, catalogs_random;
    dataset: dataset_saved, dataset_random;
    toolkit: toolkit_saved, toolkit_random;
    extract: extract_saved, extract_random;
    share: share_saved, share_random;
    credentials: credentials_saved, credentials_random;
    mcp: mcp_saved, mcp_random;
    jsonc: jsonc_saved, jsonc_random;
    redact: redact_saved, redact_random;
    mcp_protocol: mcp_protocol_saved, mcp_protocol_random;
    mcp_framing: mcp_framing_saved, mcp_framing_random;
}

/// Every known seed's answer, of every target: also a part of `<target>_saved`,
/// which a pull request leaves to the push where its corpora are slow (#5326).
#[test]
fn every_known_answer_holds() {
    let wrong: Vec<String> = all()
        .iter()
        .filter(|target| saved::selected_by_environment(target.name))
        .flat_map(|target| {
            let folder = expected::folder(target.name);
            expected::check(target.name, &folder, expected::mode_from_environment())
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Every input that once found a bug, of every target.
#[test]
fn every_regression_holds() {
    let regressions = saved::crate_dir().join("regressions");
    let known = saved::known();
    let mut ran = 0;
    let mut failed = Vec::new();
    for target in all() {
        if !saved::selected_by_environment(target.name) {
            continue;
        }
        let mut inputs = saved::inputs(target.name, None, &known);
        inputs.retain(|input| input.path.starts_with(&regressions));
        let outcome = replay(target, &inputs, &[]);
        ran += outcome.ran;
        failed.extend(outcome.failed);
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(
        ran > 0 || std::env::var_os("OPENTIDE_FUZZ_TARGET").is_some(),
        "no regression was replayed: regressions/ was renamed or emptied"
    );
}

/// A target added to `opentide_fuzz::all()` gets its two tests here.
#[test]
fn every_target_has_its_two_replay_tests() {
    let targets: BTreeSet<&str> = all().iter().map(|target| target.name).collect();
    let listed: BTreeSet<&str> = LISTED.iter().copied().collect();
    assert_eq!(
        targets, listed,
        "add `<name>: <name>_saved, <name>_random;` to `target!` in tests/replay.rs"
    );
}

#[test]
fn known_toml_names_real_targets_and_inputs() {
    for row in saved::known() {
        if row.target == "answers" && !cfg!(feature = "paused-clock") {
            continue;
        }
        assert!(find(&row.target).is_some(), "{row:?}: no such target");
        assert!(row.path().is_file(), "{row:?}: no such file");
        assert!(row.issue > 0, "{row:?}: an issue number");
    }
}

/// Whether *message* is a failure of class *code*: `known::fail` writes the
/// code in `[brackets]` first, and a code that another code starts with is not
/// the same class.
fn carries(message: &str, code: &str) -> bool {
    message.contains(&format!("[{code}] "))
}

#[test]
fn a_class_code_is_matched_whole() {
    assert!(carries("[no_secret] x", "no_secret"));
    assert!(!carries("[no_secret_datadog] x", "no_secret"));
    assert!(!carries("[no_secret] x", "no_secret_datadog"));
}

/// Whether a known input of `class`'s target, replayed strictly, fails with a
/// message that carries the class's code in `[brackets]`, as `known::fail`
/// writes it: a code that another code starts with does not match.
fn reproduced(target: &Target, class: &known::Class, rows: &[Known]) -> bool {
    rows.iter()
        .filter(|row| row.target == class.target)
        .any(|row| {
            let bytes = std::fs::read(row.path()).unwrap_or_default();
            let _scope = Scope::enter(target.name, true);
            attempt(target, &bytes)
                .0
                .is_some_and(|message| carries(&message, &class.code))
        })
}

/// A `[[class]]` row is a promise that some known input reproduces it: with
/// the input replayed strictly, the target fails with a message that contains
/// the row's code. The fix removes the input and the class together; a class
/// left behind tolerates a fault nothing shows any more.
#[test]
fn every_class_row_has_a_known_input_that_reproduces_it() {
    let known_rows = saved::known();
    for class in known::classes() {
        if class.target == "answers" && !cfg!(feature = "paused-clock") {
            continue;
        }
        let target = find(&class.target)
            .unwrap_or_else(|| panic!("known.toml: class {class:?}: no such target"));
        assert!(class.issue > 0, "{class:?}: an issue number");
        assert!(!class.reason.trim().is_empty(), "{class:?}: a reason");
        assert!(
            reproduced(target, class, &known_rows),
            "known.toml: class {class:?} has no [[known]] input of {} that fails with `{}`: \
             add the input, or remove the class if its bug is fixed",
            class.target,
            class.code
        );
    }
}

/// The replay's own checks, on a target that fails on purpose: a saved input
/// that fails names its file, a known input is expected to fail, and one
/// that passes is reported.
mod mechanics {
    use super::*;
    use arbitrary::Unstructured;
    use std::path::Path;

    fn picky(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        assert!(
            !opentide_fuzz::input::rest(u).starts_with(b"bad"),
            // As `known::fail` writes a failure of a class.
            "[a bad input] a bad input"
        );
        Ok(())
    }

    fn unreadable(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        Err(arbitrary::Error::IncorrectFormat)
    }

    const PICKY: Target = Target {
        name: "picky",
        format: 1,
        run: picky,
    };

    fn input(name: &str, bytes: &[u8]) -> Input {
        Input {
            path: Path::new("/saved").join(name),
            bytes: bytes.to_vec(),
        }
    }

    fn class(code: &str) -> known::Class {
        known::Class {
            target: "picky".into(),
            code: code.into(),
            issue: 1,
            reason: "a test".into(),
        }
    }

    fn known_row(dir: &Path, name: &str, bytes: &[u8]) -> Known {
        std::fs::write(dir.join(name), bytes).unwrap_or_else(|e| panic!("a scratch file: {e}"));
        Known {
            target: "picky".into(),
            input: dir.join(name),
            issue: 1,
        }
    }

    #[test]
    fn a_class_needs_a_known_input_that_fails_with_its_code() {
        let dir = tempfile::tempdir().expect("a scratch folder");
        let fails = known_row(dir.path(), "fails", b"bad one");
        let passes = known_row(dir.path(), "passes", b"fine");
        // The class is reproduced by the input that fails with its code ...
        assert!(reproduced(
            &PICKY,
            &class("a bad input"),
            std::slice::from_ref(&fails)
        ));
        // ... not by one that fails with another message, nor by one that passes,
        // nor with no known input at all.
        assert!(!reproduced(&PICKY, &class("a different code"), &[fails]));
        assert!(!reproduced(&PICKY, &class("a bad input"), &[passes]));
        assert!(!reproduced(&PICKY, &class("a bad input"), &[]));
    }

    #[test]
    fn a_known_input_is_strict_and_a_seed_is_tolerant_but_a_regression_is_strict() {
        // `picky` fails with `fail`-less asserts, so what this holds is the scope
        // each kind of input runs under: seeds tolerant, regressions strict.
        fn scope_of(path: &str) -> (bool, bool) {
            use std::cell::Cell;
            thread_local! { static SEEN: Cell<Option<bool>> = const { Cell::new(None) }; }
            fn seen(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
                // A class for the target would be tolerated only when not strict.
                let rows = [known::Class {
                    target: "seen".into(),
                    code: "c".into(),
                    issue: 1,
                    reason: "r".into(),
                }];
                SEEN.set(Some(known::tolerated_here_in(&rows, "c")));
                Ok(())
            }
            let target = Target {
                name: "seen",
                format: 1,
                run: seen,
            };
            let _ = replay(
                &target,
                &[Input {
                    path: path.into(),
                    bytes: vec![],
                }],
                &[],
            );
            (SEEN.get() == Some(true), SEEN.get().is_some())
        }
        let regressions = saved::crate_dir().join("regressions/kql/a");
        let seeds = saved::crate_dir().join("seeds/kql/a");
        assert_eq!(
            scope_of(&seeds.to_string_lossy()),
            (true, true),
            "a seed is tolerant"
        );
        assert_eq!(
            scope_of(&regressions.to_string_lossy()),
            (false, true),
            "a regression is strict"
        );
    }

    #[test]
    fn a_saved_input_that_fails_is_named() {
        let outcome = replay(
            &PICKY,
            &[input("good", b"ok"), input("evil", b"bad one")],
            &[],
        );
        assert_eq!(outcome.ran, 2);
        assert_eq!(outcome.failed.len(), 1, "{outcome:?}");
        let evil = Path::new("/saved").join("evil").display().to_string();
        assert!(outcome.failed[0].contains(&evil), "{outcome:?}");
        assert!(outcome.failed[0].contains("a bad input"), "{outcome:?}");
        assert!(outcome.mended.is_empty());
    }

    #[test]
    fn a_known_input_is_expected_to_fail_and_reported_when_it_does_not() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("fails"), "bad").unwrap();
        std::fs::write(dir.path().join("passes"), "fine").unwrap();
        let row = |file: &str, target: &str| Known {
            target: target.into(),
            input: dir.path().join(file),
            issue: 4242,
        };
        let outcome = replay(&PICKY, &[], &[row("fails", "picky")]);
        assert!(
            outcome.failed.is_empty() && outcome.mended.is_empty(),
            "{outcome:?}"
        );
        let outcome = replay(&PICKY, &[], &[row("passes", "picky")]);
        assert_eq!(outcome.mended.len(), 1, "{outcome:?}");
        assert!(outcome.mended[0].contains("#4242"), "{outcome:?}");
        assert!(
            outcome.mended[0].contains("regressions/picky/"),
            "{outcome:?}"
        );
        // A row of another target is not this one's.
        let outcome = replay(&PICKY, &[], &[row("passes", "other")]);
        assert!(outcome.mended.is_empty(), "{outcome:?}");
    }

    #[test]
    fn an_input_the_target_cannot_read_has_not_failed() {
        let target = Target {
            name: "unreadable",
            format: 1,
            run: unreadable,
        };
        let outcome = replay(&target, &[input("any", b"")], &[]);
        assert!(outcome.failed.is_empty(), "{outcome:?}");
    }
}
