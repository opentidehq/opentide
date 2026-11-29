//! Several `validate` and `lint` runs on one rayon pool (#2199): each run
//! carries its own workspace's declared datasets to its own jobs and takes
//! no process-wide lock, so runs that share a pool's threads neither wait
//! for each other nor see each other's datasets. A thread of the pool that
//! waits for one run's job runs another run's job meanwhile: a run that held
//! a lock around its jobs would deadlock here, and a run whose datasets were
//! the process's would leak them into the other workspace's findings.

#![cfg(feature = "queries")]

mod common;

use opentide::lint::LintCheck;
use opentide::{LintOptions, Options, ValidateOptions, Workspace};

/// The rule whose query reads `SecurityEvent`.
const SENTINEL_RULE: &str = "rule-0001-sentinel-kql.yaml";

/// Declares a Sentinel table the corpus does not read: `SecurityEvent` is
/// then undeclared.
const VISIBILITY: &str = r#"[[logsources]]
name = "DeviceProcessEvents"
description = "Process events."
system = "sentinel"
"#;

/// How many times the runs share the pool.
const ROUNDS: usize = 4;

/// Whether lint's queries check reports `SecurityEvent` as undeclared.
fn undeclared(ws: &Workspace) -> bool {
    let lint = ws.lint(&LintOptions::default().check(LintCheck::Queries));
    assert_ne!(lint.failure_code, Some("engine_unavailable"));
    lint.findings.iter().any(|finding| {
        finding.diagnostic.code == "kql_table_not_declared"
            && finding.entry.path.ends_with(SENTINEL_RULE)
    })
}

#[test]
fn validate_and_lint_runs_on_one_pool_neither_wait_for_nor_see_each_other() {
    let declaring = common::tide_corpus();
    std::fs::write(
        declaring
            .path()
            .join(".opentide/configurations/visibility.toml"),
        VISIBILITY,
    )
    .unwrap();
    let plain = common::tide_corpus();
    let declaring_ws = Workspace::open(declaring.path(), &Options::default()).unwrap();
    let plain_ws = Workspace::open(plain.path(), &Options::default()).unwrap();
    // Each workspace on its own, one run at a time.
    assert!(undeclared(&declaring_ws));
    assert!(!undeclared(&plain_ws));

    let (done, finished) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        use rayon::prelude::*;
        // Few threads, many runs, several rounds: a thread that waits for
        // one run's jobs runs another run's meanwhile. A lock held around a
        // run's jobs deadlocked about one round in three here.
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(4)
            .build()
            .unwrap();
        let mut runs: Vec<(bool, Option<usize>, bool)> = Vec::new();
        for _ in 0..ROUNDS {
            runs.extend(pool.install(|| {
                (0..24)
                    .into_par_iter()
                    .map(|run| {
                        let declares = run % 2 == 0;
                        let ws = if declares { &declaring_ws } else { &plain_ws };
                        let validate = || ws.validate(&ValidateOptions::default()).summary.queries;
                        let (queries, (again, undeclared)) =
                            rayon::join(validate, || rayon::join(validate, || undeclared(ws)));
                        assert_eq!(queries, again);
                        (declares, queries, undeclared)
                    })
                    .collect::<Vec<_>>()
            }));
        }
        let _ = done.send(runs);
    });
    let runs = finished
        .recv_timeout(std::time::Duration::from_secs(120))
        .expect("the runs on one pool did not finish: they wait for each other");
    for (declares, queries, undeclared) in runs {
        assert!(queries.is_some_and(|queries| queries > 0));
        assert_eq!(
            undeclared, declares,
            "a run saw the other workspace's declared datasets"
        );
    }
}
