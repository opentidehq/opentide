//! Every saved input of every target, and a few seconds of random ones, on
//! every test run (#2760).
//!
//! `<target>_saved` runs each input [`saved`] finds for the target: the
//! language corpora, `seeds/`, `regressions/` and `$OPENTIDE_FUZZ_CORPUS`. A
//! failure names the file. The inputs `known.toml` lists must fail.
//! `<target>_random` runs [`random`]: 2 s of arbtest, seeded by the target's
//! name under `CI`.
//!
//! `OPENTIDE_FUZZ_TARGET=<name>` limits a run to one target.

use std::collections::BTreeSet;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::{Duration, Instant};

use opentide_fuzz::saved::{self, Input, Known};
use opentide_fuzz::{Target, all, find, random};

/// The fuzzer's `-timeout` in CI is 10 s per input; a debug build gets more.
const BUDGET: Duration = Duration::from_secs(30);

/// Runs `target` on `bytes`; what it panicked with, when it did.
fn attempt(target: &Target, bytes: &[u8]) -> Option<String> {
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        let mut u = arbitrary::Unstructured::new(bytes);
        let _ = (target.run)(&mut u);
    }));
    outcome.err().map(|payload| {
        payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| {
                payload
                    .downcast_ref::<&str>()
                    .map(|text| (*text).to_owned())
            })
            .unwrap_or_else(|| "a panic with no message".to_owned())
    })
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
    for input in inputs {
        let started = Instant::now();
        let panicked = attempt(target, &input.bytes);
        let took = started.elapsed();
        outcome.ran += 1;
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
    for row in known.iter().filter(|row| row.target == target.name) {
        let path = row.path();
        let bytes = std::fs::read(&path)
            .unwrap_or_else(|error| panic!("known.toml: {}: {error}", path.display()));
        // A finding the lsp sessions look past is not looked past here.
        opentide_fuzz::targets::lsp::strict(true);
        let mended = attempt(target, &bytes).is_none();
        opentide_fuzz::targets::lsp::strict(false);
        if mended {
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

/// The targets with no saved input yet: `tide` has no corpus of its own
/// here (the object files of `crates/testdata/objects/` are for #2774).
const NO_SAVED_INPUTS: &[&str] = &["tide"];

fn saved_inputs(name: &str) {
    if !saved::selected_by_environment(name) {
        return;
    }
    let target = find(name).unwrap_or_else(|| panic!("no target called {name}"));
    let known = saved::known();
    let corpus = saved::corpus_from_environment();
    let inputs = saved::inputs(name, corpus.as_deref(), &known);
    // A target whose directory was renamed or emptied would pass with nothing
    // replayed: only the targets listed here have no saved input.
    assert!(
        !inputs.is_empty() || NO_SAVED_INPUTS.contains(&name),
        "{name}: no saved input found: seeds/{name}/, regressions/{name}/ and the corpora hold none"
    );
    let outcome = replay(target, &inputs, &known);
    eprintln!("{name}: {} saved inputs", outcome.ran);
    assert!(
        outcome.failed.is_empty() && outcome.mended.is_empty(),
        "{name}: {} of {} saved inputs failed:\n{}\n{}",
        outcome.failed.len(),
        outcome.ran,
        outcome.failed.join("\n"),
        outcome.mended.join("\n"),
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
    ($($name:ident: $saved:ident, $random:ident;)*) => {
        /// Every target the macro was given.
        const LISTED: &[&str] = &[$(stringify!($name)),*];
        $(
            #[test]
            fn $saved() {
                saved_inputs(stringify!($name));
            }

            #[test]
            fn $random() {
                random_inputs(stringify!($name));
            }
        )*
    };
}

target! {
    kql: kql_saved, kql_random;
    spl: spl_saved, spl_random;
    esql: esql_saved, esql_random;
    eql: eql_saved, eql_random;
    kuery: kuery_saved, kuery_random;
    lucene: lucene_saved, lucene_random;
    falco: falco_saved, falco_random;
    cql: cql_saved, cql_random;
    datadog: datadog_saved, datadog_random;
    exabeam: exabeam_saved, exabeam_random;
    yara: yara_saved, yara_random;
    yaral: yaral_saved, yaral_random;
    tide: tide_saved, tide_random;
    from_node: from_node_saved, from_node_random;
    config: config_saved, config_random;
    semantic: semantic_saved, semantic_random;
    protocol: protocol_saved, protocol_random;
    framing: framing_saved, framing_random;
    session: session_saved, session_random;
    message_session: message_session_saved, message_session_random;
    cli: cli_saved, cli_random;
    serve: serve_saved, serve_random;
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
        assert!(find(&row.target).is_some(), "{row:?}: no such target");
        assert!(row.path().is_file(), "{row:?}: no such file");
        assert!(row.issue > 0, "{row:?}: an issue number");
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
            "a bad input"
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

    #[test]
    fn a_saved_input_that_fails_is_named() {
        let outcome = replay(
            &PICKY,
            &[input("good", b"ok"), input("evil", b"bad one")],
            &[],
        );
        assert_eq!(outcome.ran, 2);
        assert_eq!(outcome.failed.len(), 1, "{outcome:?}");
        assert!(outcome.failed[0].contains("/saved/evil"), "{outcome:?}");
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
