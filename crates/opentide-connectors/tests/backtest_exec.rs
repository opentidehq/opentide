//! The executor (`opentide_connectors::backtest::exec`) against a fake
//! backtester: no network. The simulator is a stand-in that counts one alert
//! per row a run reads, so each test pins what the executor does with the
//! answers (folding, lower bounds, the self-check, the cache), not the
//! simulator's semantics, which have tests of their own.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use std::sync::atomic::Ordering;
use std::time::Duration;

use jiff::Timestamp;
use opentide_analysis::backtest::SourceFilter;
use opentide_compile::Json;
use opentide_compile::backtest::sample::{Stratum, extrapolate};
use opentide_compile::backtest::{
    Alert, AlertModel, Clock, Daily, Extracted, Fidelity, LowerBound, Measurement, Note,
    Observation, PlanKind, Run, Schedule, SimError, Simulated, Window,
};
use opentide_connectors::backtest::cache::{Cache, MemoryCache, NoCache};
use opentide_connectors::backtest::exec::{ExecError, ExecInput, Simulator, execute_with};
use opentide_connectors::backtest::plan::{Phase, Plan, PlannedQuery, PlannedRequest};
use opentide_connectors::backtest::{
    Bin, Bins, BinsRequest, Invocation, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceRequest,
};
use opentide_connectors::connector::TimeWindow;
use opentide_connectors::error::ConnectorError;
use opentide_core::LanguageId;
use support::backtest::{Fake, Rig};

fn ts(text: &str) -> Timestamp {
    text.parse().unwrap()
}

/// 2026-11-20 to 2026-12-04: 14 days.
fn window() -> Window {
    Window::ending_before(ts("2026-12-04T01:00:00Z"), 14)
}

fn limits(concurrency: u32, per_minute: Option<u32>, max_rows: u64) -> Limits {
    Limits {
        max_span: Duration::from_hours(24),
        max_rows,
        native_chunk: None,
        concurrency,
        per_minute,
        request_timeout: Duration::from_secs(60),
    }
}

fn extracted() -> Extracted {
    Extracted {
        schedule: Schedule::Streaming {
            delay: Duration::ZERO,
            clock: Clock::Event,
        },
        model: AlertModel::default(),
        retention: None,
        source_note: None,
        unverified: Vec::new(),
        not_counted: None,
        append_search: None,
    }
}

/// One alert per row inside a run's read span, on the day of the row.
fn per_row(
    _: &AlertModel,
    runs: &[Run],
    rows: &[Observation],
    window: &Window,
) -> Result<Simulated, SimError> {
    let first = window.from.as_second().div_euclid(86_400);
    let mut daily = vec![0u32; window.days() as usize];
    let mut alerts = Vec::new();
    let reads = |row: &Observation| {
        if runs.is_empty() {
            return 1;
        }
        runs.iter()
            .filter(|run| run.read_from <= row.at && row.at < run.read_to)
            .count()
    };
    for row in rows {
        let day = usize::try_from(row.at.as_second().div_euclid(86_400) - first);
        for _ in 0..reads(row) {
            if let Some(slot) = day.as_ref().ok().and_then(|day| daily.get_mut(*day)) {
                *slot += 1;
                alerts.push(Alert::new(row.at));
            }
        }
    }
    Ok(Simulated {
        alerts,
        daily: Daily::new(daily),
        ..Simulated::default()
    })
}

fn rows_request(from: &str, to: &str) -> RowsRequest {
    RowsRequest {
        text: format!("T | where X // {from}"),
        language: LanguageId::Kql,
        span: TimeWindow {
            start: ts(from),
            end: ts(to),
        },
        columns: Vec::new(),
        chunk_hint: None,
        clock: Clock::Event,
    }
}

fn rows_query(from: &str, to: &str, run: Option<(usize, usize)>) -> PlannedQuery {
    PlannedQuery {
        request: PlannedRequest::Rows(rows_request(from, to)),
        label: None,
        run,
    }
}

fn source_query() -> PlannedQuery {
    PlannedQuery {
        request: PlannedRequest::Source(SourceRequest {
            language: LanguageId::Kql,
            filter: SourceFilter::new(["SecurityEvent"], "SecurityEvent | count"),
            span: TimeWindow {
                start: window().from,
                end: window().to,
            },
        }),
        label: None,
        run: None,
    }
}

fn plan(kind: PlanKind, fidelity: Fidelity, queries: Vec<PlannedQuery>) -> Plan {
    Plan {
        kind,
        fidelity,
        phases: vec![Phase {
            anchor: Duration::ZERO,
            runs: Vec::new(),
            population: 0,
        }],
        queries,
        required: TimeWindow {
            start: window().from,
            end: window().to,
        },
        notes: Vec::new(),
        fallback: None,
    }
}

/// Daily runs of the window, each reading its own day.
fn daily_runs(days: u32) -> Vec<Run> {
    (0..days)
        .map(|day| {
            let from = window()
                .from
                .checked_add(Duration::from_hours(24 * u64::from(day)))
                .unwrap();
            Run {
                t: from.checked_add(Duration::from_hours(24)).unwrap(),
                read_from: from,
                read_to: from.checked_add(Duration::from_hours(24)).unwrap(),
            }
        })
        .collect()
}

fn row_at(text: &str) -> Observation {
    Observation::new(ts(text))
}

fn run_all(
    fake: &Fake,
    rig: &Rig,
    plan: &Plan,
    budget: Option<Duration>,
    cache: &dyn Cache,
) -> Result<Measurement, ExecError> {
    run_with(fake, rig, plan, budget, cache, &per_row)
}

fn run_with(
    fake: &Fake,
    rig: &Rig,
    plan: &Plan,
    budget: Option<Duration>,
    cache: &dyn Cache,
    simulator: &Simulator<'_>,
) -> Result<Measurement, ExecError> {
    let extracted = extracted();
    let window = window();
    let input = ExecInput {
        extracted: &extracted,
        window: &window,
        budget,
        cache,
    };
    tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(execute_with(fake, rig.cx(), plan, input, simulator))
}

fn ok_rows(rows: &[&str]) -> Rows {
    Rows {
        observations: rows.iter().map(|at| row_at(at)).collect(),
        ..Rows::default()
    }
}

fn fake_of(rows: &'static [&'static str]) -> Fake {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(move |_, _| Ok(ok_rows(rows)));
    fake.source = Box::new(|_, _| {
        Ok(SourceEvents {
            events: 1_840_233,
            partial: false,
        })
    });
    fake
}

const THREE_DAYS: &[&str] = &[
    "2026-11-21T10:00:00Z",
    "2026-11-21T11:00:00Z",
    "2026-11-23T09:00:00Z",
];

// ---- the four plans ---------------------------------------------------

#[test]
fn a_folded_plan_sends_one_query_and_counts_the_rows_by_day_with_data_presence() {
    let fake = fake_of(THREE_DAYS);
    let rig = Rig::new("folded-one");
    let mut folded = plan(
        PlanKind::Folded,
        Fidelity::Replayed,
        vec![
            rows_query("2026-11-20T00:00:00Z", "2026-12-04T00:00:00Z", None),
            source_query(),
        ],
    );
    folded.phases[0].runs = daily_runs(14);
    let measured = run_all(&fake, &rig, &folded, None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 3);
    assert_eq!(measured.daily.as_slice()[1], 2);
    assert_eq!(measured.daily.as_slice()[3], 1);
    assert_eq!(measured.daily.len(), 14);
    assert_eq!(measured.source_events, Some(1_840_233));
    assert_eq!(measured.queries_sent, 2);
    assert_eq!(fake.calls(), (1, 0, 1, 0));
    assert_eq!(measured.plan, Some(PlanKind::Folded));
    assert_eq!(measured.fidelity, Some(Fidelity::Replayed));
    assert_eq!(measured.lower_bound, []);
    assert_eq!(measured.notes, []);
    assert_eq!(measured.window, window());
    assert_eq!(measured.schedule_summary.unwrap().runs, 14);
}

#[test]
fn a_run_by_run_plan_sends_each_runs_query_and_counts_a_row_of_overlapping_runs_once_per_run() {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|n, _| {
        Ok(match n {
            0 => ok_rows(&["2026-11-20T10:00:00Z"]),
            _ => ok_rows(&["2026-11-21T10:00:00Z", "2026-11-21T11:00:00Z"]),
        })
    });
    let rig = Rig::new("per-run");
    let mut per_run = plan(
        PlanKind::RunByRun,
        Fidelity::Replayed,
        vec![
            rows_query("2026-11-20T00:00:00Z", "2026-11-21T00:00:00Z", Some((0, 0))),
            rows_query("2026-11-21T00:00:00Z", "2026-11-22T00:00:00Z", Some((0, 1))),
        ],
    );
    per_run.phases[0].runs = daily_runs(2);
    let measured = run_all(&fake, &rig, &per_run, None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 3);
    assert_eq!(measured.daily.as_slice()[..2], [1, 2]);
    assert_eq!(measured.queries_sent, 2);
    assert_eq!(measured.plan, Some(PlanKind::RunByRun));
    assert_eq!(measured.source_events, None);
}

#[test]
fn runs_whose_spans_overlap_do_not_double_count_the_rows_both_read() {
    // Two runs read the same hour; each query returns the row once.
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|_, _| Ok(ok_rows(&["2026-11-21T12:00:00Z"])));
    let rig = Rig::new("overlap");
    let mut per_run = plan(
        PlanKind::RunByRun,
        Fidelity::Replayed,
        vec![
            rows_query("2026-11-21T00:00:00Z", "2026-11-22T00:00:00Z", Some((0, 0))),
            rows_query("2026-11-21T00:00:00Z", "2026-11-22T00:00:00Z", Some((0, 1))),
        ],
    );
    let run = daily_runs(2)[1];
    per_run.phases[0].runs = vec![run, run];
    let measured = run_all(&fake, &rig, &per_run, None, &NoCache).unwrap();
    // Read once by each of the two runs: 2 alerts, not 4.
    assert_eq!(measured.alerts, 2);
}

#[test]
fn an_estimate_is_one_search_with_the_streaming_note() {
    let fake = fake_of(THREE_DAYS);
    let rig = Rig::new("estimate");
    let estimate = plan(
        PlanKind::Estimate,
        Fidelity::Estimated,
        vec![rows_query(
            "2026-11-20T00:00:00Z",
            "2026-12-04T00:00:00Z",
            None,
        )],
    );
    let measured = run_all(&fake, &rig, &estimate, None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 3);
    assert_eq!(measured.notes, [Note::Streaming]);
    assert_eq!(measured.fidelity, Some(Fidelity::Estimated));
    assert_eq!(measured.queries_sent, 1);
}

#[test]
fn counts_of_a_count_query_become_rows_per_bin() {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.bins = Box::new(|_, _| {
        Ok(Bins {
            bins: vec![Bin {
                start: ts("2026-11-22T00:00:00Z"),
                count: 4,
                group: Vec::new(),
            }],
            ..Bins::default()
        })
    });
    let rig = Rig::new("bins");
    let bins = plan(
        PlanKind::Estimate,
        Fidelity::Estimated,
        vec![PlannedQuery {
            request: PlannedRequest::Bins(BinsRequest {
                text: "T | summarize count() by bin(TimeGenerated, 5m)".into(),
                language: LanguageId::Kql,
                span: TimeWindow {
                    start: window().from,
                    end: window().to,
                },
                columns: Vec::new(),
                chunk_hint: None,
                bin: Duration::from_mins(5),
                clock: Clock::Event,
            }),
            label: None,
            run: None,
        }],
    );
    let measured = run_all(&fake, &rig, &bins, None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 4);
    assert_eq!(measured.daily.as_slice()[2], 4);
    assert_eq!(fake.calls(), (0, 1, 0, 0));
}

fn native_plan(chunks: u32) -> Plan {
    let queries = (0..chunks)
        .map(|chunk| PlannedQuery {
            request: PlannedRequest::Native(NativeRequest {
                compiled: Json::Str("rule".into()),
                window: TimeWindow {
                    start: window().from,
                    end: window().to,
                },
                invocation: Invocation { chunk, of: chunks },
            }),
            label: None,
            run: None,
        })
        .collect();
    plan(PlanKind::Native, Fidelity::Native, queries)
}

fn native_fake(answer: fn(usize) -> NativeAlerts) -> Fake {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.native = Box::new(move |n, _| Ok(answer(n)));
    fake
}

#[test]
fn a_native_plan_buckets_the_vendors_alerts_by_utc_day_and_drops_those_outside_the_window() {
    let fake = native_fake(|_| NativeAlerts {
        alerts: vec![
            Alert::new(ts("2026-11-19T23:59:59Z")),
            Alert::new(ts("2026-11-20T00:00:00Z")),
            Alert::new(ts("2026-11-20T23:59:59Z")),
            Alert::new(ts("2026-11-21T00:00:00Z")),
            Alert::new(ts("2026-12-03T23:59:59Z")),
            Alert::new(ts("2026-12-04T00:00:00Z")),
        ],
        ..NativeAlerts::default()
    });
    let rig = Rig::new("native-days");
    let measured = run_all(&fake, &rig, &native_plan(1), None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 4);
    assert_eq!(measured.daily.len(), 14);
    assert_eq!(measured.daily.as_slice()[0], 2);
    assert_eq!(measured.daily.as_slice()[1], 1);
    assert_eq!(measured.daily.as_slice()[13], 1);
    assert_eq!(measured.plan, Some(PlanKind::Native));
    assert_eq!(measured.fidelity, Some(Fidelity::Native));
    assert_eq!(measured.lower_bound, []);
}

#[test]
fn a_native_plan_carries_aborted_truncated_and_state_resets() {
    let fake = native_fake(|n| NativeAlerts {
        aborted: n == 1,
        truncated: n == 2,
        state_resets: if n == 0 {
            vec![ts("2026-11-21T00:00:00Z")]
        } else {
            Vec::new()
        },
        ..NativeAlerts::default()
    });
    let rig = Rig::new("native-flags");
    let measured = run_all(&fake, &rig, &native_plan(3), None, &NoCache).unwrap();
    assert_eq!(
        measured.lower_bound,
        [LowerBound::Truncated, LowerBound::Aborted]
    );
    assert_eq!(measured.notes, [Note::StateReset]);
    assert_eq!(measured.queries_sent, 3);
}

#[test]
fn a_native_plan_with_no_flag_has_no_lower_bound_and_no_note() {
    let fake = native_fake(|_| NativeAlerts::default());
    let rig = Rig::new("native-clean");
    let measured = run_all(&fake, &rig, &native_plan(1), None, &NoCache).unwrap();
    assert_eq!((measured.lower_bound.len(), measured.notes.len()), (0, 0));
}

// ---- lower bounds -----------------------------------------------------

fn folded_one(runs: u32) -> Plan {
    let mut folded = plan(
        PlanKind::Folded,
        Fidelity::Replayed,
        vec![rows_query(
            "2026-11-20T00:00:00Z",
            "2026-12-04T00:00:00Z",
            None,
        )],
    );
    folded.phases[0].runs = daily_runs(runs);
    folded
}

#[test]
fn an_answer_with_exactly_the_cap_is_truncated_and_one_fewer_is_not() {
    for (rows, truncated) in [(2usize, false), (3, true)] {
        let mut fake = Fake::new(limits(5, None, 3));
        fake.rows = Box::new(move |_, _| {
            Ok(Rows {
                observations: (0..rows).map(|_| row_at("2026-11-21T10:00:00Z")).collect(),
                ..Rows::default()
            })
        });
        let rig = Rig::new(&format!("cap-{rows}"));
        let measured = run_all(&fake, &rig, &folded_one(14), None, &NoCache).unwrap();
        assert_eq!(
            measured.lower_bound,
            if truncated {
                vec![LowerBound::Truncated]
            } else {
                vec![]
            },
            "{rows} rows under a cap of 3"
        );
    }
}

#[test]
fn a_backtester_that_says_truncated_or_partial_is_believed() {
    for (truncated, partial, expected) in [
        (true, false, vec![LowerBound::Truncated]),
        (false, true, vec![LowerBound::Partial]),
        (true, true, vec![LowerBound::Truncated, LowerBound::Partial]),
    ] {
        let mut fake = Fake::new(limits(5, None, 500_000));
        fake.rows = Box::new(move |_, _| {
            Ok(Rows {
                truncated,
                partial,
                ..ok_rows(&["2026-11-21T10:00:00Z"])
            })
        });
        let rig = Rig::new(&format!("flags-{truncated}-{partial}"));
        let measured = run_all(&fake, &rig, &folded_one(14), None, &NoCache).unwrap();
        assert_eq!(measured.lower_bound, expected);
        assert_eq!(measured.alerts, 1, "the rows that came are counted");
    }
}

fn two_chunks() -> Plan {
    let mut chunked = plan(
        PlanKind::Folded,
        Fidelity::Replayed,
        vec![
            rows_query("2026-11-20T00:00:00Z", "2026-11-27T00:00:00Z", None),
            rows_query("2026-11-27T00:00:00Z", "2026-12-04T00:00:00Z", None),
        ],
    );
    chunked.phases[0].runs = daily_runs(14);
    chunked
}

#[test]
fn a_timeout_between_two_chunks_keeps_the_first_chunks_counts_and_marks_the_rest_timed_out() {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.delay = Duration::from_secs(40);
    fake.rows = Box::new(|n, _| {
        Ok(ok_rows(&[
            ["2026-11-21T10:00:00Z", "2026-11-28T10:00:00Z"][n]
        ]))
    });
    let rig = Rig::new("timeout-between");
    let measured = run_all(
        &fake,
        &rig,
        &two_chunks(),
        Some(Duration::from_secs(60)),
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.alerts, 1, "the finished chunk is kept");
    assert_eq!(measured.lower_bound, [LowerBound::TimedOut]);
    assert_eq!(measured.queries_sent, 2, "the second was sent, and cut off");
    assert_eq!(fake.most_in_flight.load(Ordering::SeqCst), 1);
}

#[test]
fn a_budget_that_is_enough_leaves_no_lower_bound_and_a_budget_of_none_never_expires() {
    for budget in [Some(Duration::from_secs(81)), None] {
        let mut fake = Fake::new(limits(1, None, 500_000));
        fake.delay = Duration::from_secs(40);
        fake.rows = Box::new(|n, _| {
            Ok(ok_rows(&[
                ["2026-11-21T10:00:00Z", "2026-11-28T10:00:00Z"][n]
            ]))
        });
        let rig = Rig::new(&format!("budget-{budget:?}"));
        let measured = run_all(&fake, &rig, &two_chunks(), budget, &NoCache).unwrap();
        assert_eq!(measured.alerts, 2, "{budget:?}");
        assert_eq!(measured.lower_bound, [], "{budget:?}");
    }
}

#[test]
fn a_budget_of_zero_sends_nothing_and_is_timed_out() {
    let fake = fake_of(THREE_DAYS);
    let rig = Rig::new("budget-zero");
    let measured = run_all(&fake, &rig, &folded_one(14), Some(Duration::ZERO), &NoCache).unwrap();
    assert_eq!(fake.total(), 0);
    assert_eq!(measured.queries_sent, 0);
    assert_eq!(measured.alerts, 0);
    assert_eq!(measured.lower_bound, [LowerBound::TimedOut]);
}

#[test]
fn a_query_that_outlives_the_tenants_timeout_is_timed_out_and_the_others_still_count() {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|n, _| {
        if n == 0 {
            Err(ConnectorError::Timeout {
                platform: "sentinel".into(),
                tenant: "t".into(),
                address: "https://x".into(),
                seconds: 30,
            })
        } else {
            Ok(ok_rows(&["2026-11-28T10:00:00Z"]))
        }
    });
    let rig = Rig::new("query-timeout");
    let measured = run_all(&fake, &rig, &two_chunks(), None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 1);
    assert_eq!(measured.lower_bound, [LowerBound::TimedOut]);
    assert_eq!(measured.queries_sent, 2);
}

fn status_429() -> ConnectorError {
    ConnectorError::inconclusive("microsoft_defender", "t", 429, "rate limited", None)
}

#[test]
fn a_spent_quota_stops_sending_and_returns_what_finished() {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|n, _| {
        if n == 0 {
            Ok(ok_rows(&["2026-11-21T10:00:00Z"]))
        } else {
            Err(status_429())
        }
    });
    let rig = Rig::new("quota");
    let mut three = two_chunks();
    three.queries.push(rows_query(
        "2026-11-20T00:00:00Z",
        "2026-11-21T00:00:00Z",
        None,
    ));
    let measured = run_all(&fake, &rig, &three, None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 1);
    assert_eq!(measured.lower_bound, [LowerBound::QuotaExhausted]);
    assert_eq!(fake.total(), 2, "nothing is sent after the quota is spent");
}

// ---- a tenant that fails ----------------------------------------------

fn unreachable() -> ConnectorError {
    ConnectorError::Unreachable {
        platform: "sentinel".into(),
        tenant: "t".into(),
        address: "https://x".into(),
        reason: "connection refused".into(),
    }
}

fn four_chunks() -> Plan {
    let mut four = two_chunks();
    four.queries.push(rows_query(
        "2026-11-20T00:00:00Z",
        "2026-11-21T00:00:00Z",
        None,
    ));
    four.queries.push(rows_query(
        "2026-11-21T00:00:00Z",
        "2026-11-22T00:00:00Z",
        None,
    ));
    four
}

#[test]
fn no_request_follows_the_one_that_found_the_tenant_down() {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|n, _| {
        if n == 1 {
            Err(unreachable())
        } else {
            Ok(ok_rows(&[]))
        }
    });
    let rig = Rig::new("down-after-one");
    let error = run_all(&fake, &rig, &four_chunks(), None, &NoCache).unwrap_err();
    assert!(matches!(
        error,
        ExecError::Connector(ConnectorError::Unreachable { .. })
    ));
    assert_eq!(error.reason(), "network");
    assert_eq!(fake.total(), 2, "the third and fourth are never sent");
}

#[test]
fn each_failure_class_has_a_fixed_reason() {
    let cases: [(ConnectorError, &str); 5] = [
        (
            ConnectorError::authentication("sentinel", "t", "refused"),
            "credentials",
        ),
        (
            ConnectorError::MissingCredential {
                platform: "sentinel".into(),
                tenant: "t".into(),
                key: "client_secret".into(),
                variable: "SENTINEL_SECRET".into(),
            },
            "credentials",
        ),
        (unreachable(), "network"),
        (
            ConnectorError::inconclusive(
                "sentinel",
                "t",
                503,
                "Service Unavailable",
                Some("body".into()),
            ),
            "server_error",
        ),
        (
            ConnectorError::Crashed {
                platform: "sentinel".into(),
                tenant: "t".into(),
                message: "boom".into(),
            },
            "crashed",
        ),
    ];
    for (error, reason) in cases {
        assert_eq!(ExecError::Connector(error).reason(), reason);
    }
}

#[test]
fn a_rejected_query_is_not_an_unreachable_tenant() {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|n, _| {
        if n == 0 {
            Err(ConnectorError::refused(
                "sentinel",
                "t",
                "Failed to resolve table",
                Some("Foo".into()),
            ))
        } else {
            Ok(ok_rows(&[]))
        }
    });
    let rig = Rig::new("rejected");
    let error = run_all(&fake, &rig, &two_chunks(), None, &NoCache).unwrap_err();
    assert!(matches!(error, ExecError::Rejected(_)));
    assert_eq!(error.reason(), "query_rejected");
    assert_eq!(fake.total(), 1);
}

#[test]
fn a_tenant_that_fails_does_not_stop_another() {
    let mut down = Fake::new(limits(1, None, 500_000));
    down.rows = Box::new(|_, _| Err(unreachable()));
    let up = fake_of(THREE_DAYS);
    let (bad, good) = (Rig::new("isolated-down"), Rig::new("isolated-up"));
    assert!(run_all(&down, &bad, &folded_one(14), None, &NoCache).is_err());
    let measured = run_all(&up, &good, &folded_one(14), None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 3);
}

// ---- concurrency, pace, cancellation -----------------------------------

fn many(count: usize) -> Plan {
    let mut many = two_chunks();
    many.queries = (0..count)
        .map(|_| rows_query("2026-11-20T00:00:00Z", "2026-11-21T00:00:00Z", None))
        .collect();
    many
}

#[test]
fn no_more_requests_are_in_flight_than_the_platforms_concurrency_and_that_many_are() {
    for concurrency in [1u32, 2, 5] {
        let mut fake = Fake::new(limits(concurrency, None, 500_000));
        fake.delay = Duration::from_secs(1);
        fake.rows = Box::new(|_, _| Ok(ok_rows(&[])));
        let rig = Rig::new(&format!("concurrency-{concurrency}"));
        run_all(&fake, &rig, &many(8), None, &NoCache).unwrap();
        assert_eq!(
            fake.most_in_flight.load(Ordering::SeqCst),
            concurrency as usize
        );
        assert_eq!(fake.total(), 8);
    }
}

#[test]
fn a_per_minute_pace_holds_the_next_request_back_for_the_window() {
    let mut fake = Fake::new(limits(5, Some(2), 500_000));
    fake.rows = Box::new(|_, _| Ok(ok_rows(&[])));
    let rig = Rig::new("pace");
    run_all(&fake, &rig, &many(3), None, &NoCache).unwrap();
    let began = fake.began.lock().unwrap().clone();
    assert_eq!(began.len(), 3);
    assert!(began[1] - began[0] < Duration::from_secs(1));
    assert!(
        began[2] - began[0] >= Duration::from_secs(60),
        "the third waits for the first to leave the minute"
    );
}

#[test]
fn a_cancelled_run_sends_nothing_and_a_cancelled_search_in_flight_is_dropped() {
    let fake = fake_of(THREE_DAYS);
    let rig = Rig::new("cancel-before");
    rig.cancel.cancel();
    let error = run_all(&fake, &rig, &folded_one(14), None, &NoCache).unwrap_err();
    assert!(matches!(error, ExecError::Cancelled));
    assert_eq!(fake.total(), 0);

    let mut slow = Fake::new(limits(1, None, 500_000));
    slow.delay = Duration::from_secs(600);
    slow.rows = Box::new(|_, _| Ok(ok_rows(&[])));
    let rig = Rig::new("cancel-during");
    let extracted = extracted();
    let window = window();
    let plan = two_chunks();
    let input = ExecInput {
        extracted: &extracted,
        window: &window,
        budget: None,
        cache: &NoCache,
    };
    let result = tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(async {
            let cancel = rig.cancel.clone();
            let canceller = async move {
                tokio::time::sleep(Duration::from_secs(10)).await;
                cancel.cancel();
            };
            let (result, ()) = tokio::join!(
                execute_with(&slow, rig.cx(), &plan, input, &per_row),
                canceller
            );
            result
        });
    assert!(matches!(result, Err(ExecError::Cancelled)));
    assert_eq!(slow.total(), 1, "the second chunk is never sent");
    assert_eq!(slow.most_in_flight.load(Ordering::SeqCst), 1);
}

// ---- the self-check ----------------------------------------------------

/// A folded plan whose self-check re-sends its first three days.
fn checked_plan() -> Plan {
    let mut checked = folded_one(14);
    for run in 0..3usize {
        let day = u32::try_from(run).unwrap();
        let from = window()
            .from
            .checked_add(Duration::from_hours(24 * u64::from(day)))
            .unwrap();
        let to = from.checked_add(Duration::from_hours(24)).unwrap();
        checked.queries.push(rows_query(
            &from.to_string(),
            &to.to_string(),
            Some((0, run)),
        ));
    }
    checked
}

#[test]
fn a_self_check_that_agrees_leaves_the_replay_replayed() {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|n, request| {
        Ok(if n == 0 {
            ok_rows(THREE_DAYS)
        } else {
            // The run's own rows are the folded ones inside its span.
            Rows {
                observations: THREE_DAYS
                    .iter()
                    .map(|at| row_at(at))
                    .filter(|row| request.span.start <= row.at && row.at < request.span.end)
                    .collect(),
                ..Rows::default()
            }
        })
    });
    let rig = Rig::new("check-agrees");
    let measured = run_all(&fake, &rig, &checked_plan(), None, &NoCache).unwrap();
    assert_eq!(measured.fidelity, Some(Fidelity::Replayed));
    assert_eq!(measured.notes, []);
    assert_eq!(measured.alerts, 3);
    assert_eq!(measured.queries_sent, 4);
}

#[test]
fn a_self_check_that_disagrees_downgrades_to_estimated_with_the_note() {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|n, _| {
        Ok(if n == 0 {
            ok_rows(THREE_DAYS)
        } else {
            // One run, sent alone, sees a row the folded query did not return.
            ok_rows(&[
                "2026-11-21T10:00:00Z",
                "2026-11-21T11:00:00Z",
                "2026-11-21T12:00:00Z",
            ])
        })
    });
    let rig = Rig::new("check-disagrees");
    let measured = run_all(&fake, &rig, &checked_plan(), None, &NoCache).unwrap();
    assert_eq!(measured.fidelity, Some(Fidelity::Estimated));
    assert_eq!(measured.notes, [Note::SelfCheckMismatch]);
}

#[test]
fn only_the_first_three_checked_runs_are_compared() {
    // A fourth check that would disagree is not read.
    let mut plan = checked_plan();
    let from = window()
        .from
        .checked_add(Duration::from_hours(24 * 3))
        .unwrap();
    let to = from.checked_add(Duration::from_hours(24)).unwrap();
    plan.queries
        .push(rows_query(&from.to_string(), &to.to_string(), Some((0, 3))));
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|n, request| {
        Ok(if n == 0 {
            ok_rows(&[])
        } else if request.span.start == ts("2026-11-23T00:00:00Z") {
            ok_rows(&["2026-11-23T10:00:00Z"])
        } else {
            ok_rows(&[])
        })
    });
    let rig = Rig::new("check-four");
    let measured = run_all(&fake, &rig, &plan, None, &NoCache).unwrap();
    assert_eq!(measured.notes, []);
    assert_eq!(measured.fidelity, Some(Fidelity::Replayed));
}

#[test]
fn a_mismatch_on_the_third_checked_run_is_found() {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|n, request| {
        Ok(
            if n != 0 && request.span.start == ts("2026-11-22T00:00:00Z") {
                ok_rows(&["2026-11-22T10:00:00Z"])
            } else {
                ok_rows(&[])
            },
        )
    });
    let rig = Rig::new("check-third");
    let measured = run_all(&fake, &rig, &checked_plan(), None, &NoCache).unwrap();
    assert_eq!(measured.notes, [Note::SelfCheckMismatch]);
}

#[test]
fn a_self_check_of_truncated_rows_is_not_a_mismatch() {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|n, _| {
        Ok(if n == 0 {
            Rows {
                truncated: true,
                ..ok_rows(&[])
            }
        } else {
            ok_rows(&["2026-11-21T10:00:00Z"])
        })
    });
    let rig = Rig::new("check-truncated");
    let measured = run_all(&fake, &rig, &checked_plan(), None, &NoCache).unwrap();
    assert_eq!(measured.lower_bound, [LowerBound::Truncated]);
    assert_eq!(measured.notes, []);
    assert_eq!(measured.fidelity, Some(Fidelity::Replayed));
}

// ---- the effective window ----------------------------------------------

#[test]
fn a_window_longer_than_the_retention_is_clipped_to_where_the_data_begins() {
    let now = Timestamp::now();
    let long = Window::ending_before(now, 14);
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.retention = Some(Duration::from_hours(24 * 5));
    fake.rows = Box::new(|_, _| Ok(ok_rows(&[])));
    let rig = Rig::new("clipped");
    let mut folded = plan(
        PlanKind::Folded,
        Fidelity::Replayed,
        vec![rows_query(
            "2026-11-20T00:00:00Z",
            "2026-12-04T00:00:00Z",
            None,
        )],
    );
    folded.phases[0].runs = (0..14)
        .map(|day| {
            let from = long
                .from
                .checked_add(Duration::from_hours(24 * day))
                .unwrap();
            Run {
                t: from.checked_add(Duration::from_hours(24)).unwrap(),
                read_from: from,
                read_to: from.checked_add(Duration::from_hours(24)).unwrap(),
            }
        })
        .collect();
    let extracted = extracted();
    let input = ExecInput {
        extracted: &extracted,
        window: &long,
        budget: None,
        cache: &NoCache,
    };
    let measured = tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(execute_with(&fake, rig.cx(), &folded, input, &per_row))
        .unwrap();
    assert!(measured.window.from > long.from);
    assert_eq!(measured.window.to, long.to);
    assert!(measured.window.whole_days() <= 5);
    assert_eq!(measured.notes, [Note::Clipped]);
    assert_eq!(measured.lower_bound, [], "clipped is not a lower bound");
    assert_eq!(measured.daily.len(), measured.window.days() as usize);
}

// ---- the cache ---------------------------------------------------------

#[test]
fn a_measurement_is_cached_and_a_second_execution_sends_nothing() {
    let fake = fake_of(THREE_DAYS);
    let cache = MemoryCache::new();
    let rig = Rig::new("cache-hit");
    let folded = folded_one(14);
    let first = run_all(&fake, &rig, &folded, None, &cache).unwrap();
    assert_eq!(first.queries_sent, 1);
    assert_eq!(cache.len(), 1);
    let second = run_all(&fake, &rig, &folded, None, &cache).unwrap();
    assert_eq!(fake.total(), 1);
    assert_eq!(second.queries_sent, 0);
    assert_eq!(second.alerts, first.alerts);
}

#[test]
fn another_query_text_another_tenant_or_another_window_is_a_miss() {
    let fake = fake_of(THREE_DAYS);
    let cache = MemoryCache::new();
    let rig = Rig::new("cache-miss");
    let folded = folded_one(14);
    run_all(&fake, &rig, &folded, None, &cache).unwrap();

    let mut other_text = folded_one(14);
    if let PlannedRequest::Rows(rows) = &mut other_text.queries[0].request {
        rows.text.push('x');
    }
    run_all(&fake, &rig, &other_text, None, &cache).unwrap();
    assert_eq!(fake.total(), 2);

    run_all(&fake, &Rig::new("cache-miss-other"), &folded, None, &cache).unwrap();
    assert_eq!(fake.total(), 3);
    assert_eq!(cache.len(), 3);
}

#[test]
fn a_result_cut_short_is_not_cached() {
    let fake = fake_of(THREE_DAYS);
    let cache = MemoryCache::new();
    let rig = Rig::new("cache-cut");
    let cut = run_all(&fake, &rig, &folded_one(14), Some(Duration::ZERO), &cache).unwrap();
    assert_eq!(cut.lower_bound, [LowerBound::TimedOut]);
    assert!(cache.is_empty());
    let mut partial = Fake::new(limits(5, None, 500_000));
    partial.rows = Box::new(|_, _| {
        Ok(Rows {
            partial: true,
            ..Rows::default()
        })
    });
    run_all(
        &partial,
        &Rig::new("cache-partial"),
        &folded_one(14),
        None,
        &cache,
    )
    .unwrap();
    assert!(cache.is_empty());
}

#[test]
fn a_truncated_result_is_cached_because_the_next_run_would_truncate_alike() {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|_, _| {
        Ok(Rows {
            truncated: true,
            ..Rows::default()
        })
    });
    let cache = MemoryCache::new();
    run_all(
        &fake,
        &Rig::new("cache-truncated"),
        &folded_one(14),
        None,
        &cache,
    )
    .unwrap();
    assert_eq!(cache.len(), 1);
}

#[test]
fn the_key_holds_the_alert_model() {
    let fake = fake_of(THREE_DAYS);
    let cache = MemoryCache::new();
    let rig = Rig::new("cache-model");
    let folded = folded_one(14);
    run_all(&fake, &rig, &folded, None, &cache).unwrap();
    let mut other = extracted();
    other.model.group_by = vec!["Account".into()];
    let window = window();
    let input = ExecInput {
        extracted: &other,
        window: &window,
        budget: None,
        cache: &cache,
    };
    tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(execute_with(&fake, rig.cx(), &folded, input, &per_row))
        .unwrap();
    assert_eq!(fake.total(), 2);
    assert_eq!(cache.len(), 2);
}

#[test]
fn the_simulators_failure_is_the_executors() {
    let fake = fake_of(THREE_DAYS);
    let rig = Rig::new("sim-fails");
    let failing = |_: &AlertModel, _: &[Run], _: &[Observation], _: &Window| {
        Err(SimError::NotModelled(
            opentide_compile::backtest::NotModelled::new("simulate::x"),
        ))
    };
    let error = run_with(&fake, &rig, &folded_one(14), None, &NoCache, &failing).unwrap_err();
    assert_eq!(
        error.to_string(),
        "simulate::x is not modelled yet (backtest epic #3632)"
    );
    assert_eq!(error.reason(), "simulator");
}

// ---- a sample of the runs, and the fallback ----------------------------

/// A run at six in the morning of day `day` of the window, reading the hour
/// before.
fn morning_run(day: u64) -> Run {
    let t = window()
        .from
        .checked_add(Duration::from_hours(24 * day + 6))
        .unwrap();
    Run {
        t,
        read_from: t.checked_sub(Duration::from_hours(1)).unwrap(),
        read_to: t,
    }
}

/// One alert per row a run reads, raised at the run's time, as the platform
/// does.
fn at_run_time(
    _: &AlertModel,
    runs: &[Run],
    rows: &[Observation],
    window: &Window,
) -> Result<Simulated, SimError> {
    let first = window.from.as_second().div_euclid(86_400);
    let mut daily = vec![0u32; window.days() as usize];
    let mut alerts = Vec::new();
    for run in runs {
        for row in rows {
            if run.read_from <= row.at && row.at < run.read_to {
                let day = usize::try_from(run.t.as_second().div_euclid(86_400) - first).unwrap();
                daily[day] += 1;
                alerts.push(Alert::new(run.t));
            }
        }
    }
    Ok(Simulated {
        alerts,
        daily: Daily::new(daily),
        ..Simulated::default()
    })
}

fn sampled_plan() -> Plan {
    let runs: Vec<Run> = (0..14).map(morning_run).collect();
    let queries = runs
        .iter()
        .enumerate()
        .map(|(day, run)| {
            rows_query(
                &run.read_from.to_string(),
                &run.read_to.to_string(),
                Some((0, day)),
            )
        })
        .collect();
    let mut sampled = plan(PlanKind::RunByRun, Fidelity::Replayed, queries);
    sampled.phases[0].runs = runs;
    // Four runs a day in the window; one of them was sampled.
    sampled.phases[0].population = 56;
    sampled.notes = vec![Note::Sampled];
    sampled
}

/// The run of a day answers `day % 3` rows.
fn sampled_fake() -> Fake {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|_, request| {
        let day = (request.span.start - window().from).as_secs() / 86_400;
        let rows = usize::try_from(day % 3).unwrap();
        Ok(Rows {
            observations: (0..rows)
                .map(|_| {
                    Observation::new(
                        request
                            .span
                            .end
                            .checked_sub(Duration::from_mins(30))
                            .unwrap(),
                    )
                })
                .collect(),
            ..Rows::default()
        })
    });
    fake
}

#[test]
fn a_sample_of_the_runs_is_extrapolated_with_its_interval_and_is_estimated() {
    let rig = Rig::new("sampled");
    let measured = run_with(
        &sampled_fake(),
        &rig,
        &sampled_plan(),
        None,
        &NoCache,
        &at_run_time,
    )
    .unwrap();
    // Each day: 4 runs, one sampled with `day % 3` alerts.
    let strata: Vec<Stratum> = (0..14u32)
        .map(|day| Stratum {
            population: 4,
            sampled: vec![day % 3],
        })
        .collect();
    let expected = extrapolate(&strata);
    assert_eq!(measured.daily, expected.daily);
    assert_eq!(measured.daily.as_slice()[..4], [0, 4, 8, 0]);
    assert_eq!(measured.alerts, 52);
    assert_eq!(measured.interval, Some(expected.interval));
    assert_eq!(measured.notes, [Note::Sampled]);
    assert_eq!(measured.fidelity, Some(Fidelity::Estimated));
    assert_eq!(measured.queries_sent, 14);
}

#[test]
fn runs_that_were_not_sampled_have_no_interval() {
    let rig = Rig::new("not-sampled");
    let mut whole = sampled_plan();
    whole.phases[0].population = 14;
    whole.notes = Vec::new();
    let measured = run_with(&sampled_fake(), &rig, &whole, None, &NoCache, &at_run_time).unwrap();
    assert_eq!(measured.interval, None);
    assert_eq!(measured.notes, []);
    assert_eq!(measured.fidelity, Some(Fidelity::Replayed));
    assert_eq!(measured.alerts, 13);
}

fn with_fallback(fallback: Plan) -> Plan {
    let mut folded = checked_plan();
    folded.fallback = Some(Box::new(fallback));
    folded
}

fn two_run_fallback() -> Plan {
    let runs: Vec<Run> = (0..2).map(morning_run).collect();
    let queries = runs
        .iter()
        .enumerate()
        .map(|(day, run)| {
            rows_query(
                &run.read_from.to_string(),
                &run.read_to.to_string(),
                Some((0, day)),
            )
        })
        .collect();
    let mut fallback = plan(PlanKind::RunByRun, Fidelity::Replayed, queries);
    fallback.phases[0].runs = runs;
    fallback.phases[0].population = 2;
    fallback
}

/// The folded query (the first) and the checks disagree; the fallback's own
/// queries answer one row a run.
fn disagreeing_fake() -> Fake {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|n, request| {
        Ok(match n {
            0 => ok_rows(&[]),
            1..=3 => ok_rows(&["2026-11-20T10:00:00Z"]),
            _ => Rows {
                observations: vec![Observation::new(
                    request
                        .span
                        .end
                        .checked_sub(Duration::from_mins(30))
                        .unwrap(),
                )],
                ..Rows::default()
            },
        })
    });
    fake
}

#[test]
fn a_mismatch_with_a_fallback_measures_the_rule_run_by_run() {
    let rig = Rig::new("fallback-used");
    let fake = disagreeing_fake();
    let measured = run_with(
        &fake,
        &rig,
        &with_fallback(two_run_fallback()),
        None,
        &NoCache,
        &at_run_time,
    )
    .unwrap();
    assert_eq!(measured.plan, Some(PlanKind::RunByRun));
    assert_eq!(measured.alerts, 2, "the fallback's counts, one a run");
    assert_eq!(measured.notes, [Note::SelfCheckMismatch]);
    assert_eq!(measured.fidelity, Some(Fidelity::Replayed));
    assert_eq!(
        measured.queries_sent, 6,
        "the folded replay, its three checks, the fallback's two"
    );
    assert_eq!(measured.lower_bound, []);
}

#[test]
fn a_sampled_fallback_is_estimated_with_both_notes() {
    let rig = Rig::new("fallback-sampled");
    let mut fallback = two_run_fallback();
    fallback.phases[0].population = 8;
    fallback.notes = vec![Note::Sampled];
    let measured = run_with(
        &disagreeing_fake(),
        &rig,
        &with_fallback(fallback),
        None,
        &NoCache,
        &at_run_time,
    )
    .unwrap();
    assert_eq!(measured.notes, [Note::Sampled, Note::SelfCheckMismatch]);
    assert_eq!(measured.fidelity, Some(Fidelity::Estimated));
    assert!(measured.interval.is_some());
}

#[test]
fn a_fallback_is_not_run_when_the_self_check_agrees() {
    let rig = Rig::new("fallback-unused");
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|_, _| Ok(ok_rows(&[])));
    let measured = run_with(
        &fake,
        &rig,
        &with_fallback(two_run_fallback()),
        None,
        &NoCache,
        &per_row,
    )
    .unwrap();
    assert_eq!(measured.plan, Some(PlanKind::Folded));
    assert_eq!(measured.notes, []);
    assert_eq!(measured.queries_sent, 4);
    assert_eq!(fake.total(), 4);
}

#[test]
fn a_fallback_that_the_tenant_fails_is_the_tenants_failure() {
    let rig = Rig::new("fallback-fails");
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|n, _| match n {
        0 => Ok(ok_rows(&[])),
        1..=3 => Ok(ok_rows(&["2026-11-20T10:00:00Z"])),
        _ => Err(unreachable()),
    });
    let error = run_with(
        &fake,
        &rig,
        &with_fallback(two_run_fallback()),
        None,
        &NoCache,
        &per_row,
    )
    .unwrap_err();
    assert!(matches!(error, ExecError::Connector(_)));
    assert_eq!(fake.total(), 5, "no request follows the failed one");
}

// ---- the real simulator -------------------------------------------------

/// `execute` is `execute_with` and the simulator of `opentide-compile`: one
/// row in each of two runs' spans is one alert each, on their days.
#[test]
fn execute_runs_the_real_simulator() {
    use opentide_connectors::backtest::exec::execute;
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|_, _| {
        Ok(Rows {
            observations: vec![
                Observation::new(
                    morning_run(1)
                        .t
                        .checked_sub(Duration::from_mins(30))
                        .unwrap(),
                ),
                Observation::new(
                    morning_run(3)
                        .t
                        .checked_sub(Duration::from_mins(30))
                        .unwrap(),
                ),
            ],
            ..Rows::default()
        })
    });
    let rig = Rig::new("real-simulator");
    let mut folded = folded_one(0);
    folded.phases[0].runs = (0..14).map(morning_run).collect();
    folded.phases[0].population = 14;
    let (extracted, window) = (extracted(), window());
    let input = ExecInput {
        extracted: &extracted,
        window: &window,
        budget: None,
        cache: &NoCache,
    };
    let measured = tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(execute(&fake, rig.cx(), &folded, input))
        .unwrap();
    assert_eq!(measured.alerts, 2);
    assert_eq!(measured.daily.as_slice()[..5], [0, 1, 0, 1, 0]);
}

// ---- the transport's timeout -------------------------------------------

mod transport {
    use opentide_connectors::backtest::exec::http_settings;
    use opentide_connectors::runtime::block_on;
    use opentide_connectors::transport::Method;
    use opentide_connectors::{Environment, HttpClient, HttpSettings, TenantLabel};
    use tokio_util::sync::CancellationToken;
    use wiremock::matchers::method;
    use wiremock::{Mock, MockServer, ResponseTemplate};

    use super::{Duration, limits};

    /// The status of a `GET` the server answers after `delay`, from a client
    /// built on `settings`, the request asking to wait `wait`: `None` when the
    /// client gave up.
    fn get_after(settings: &HttpSettings, delay: Duration, wait: Duration) -> Option<u16> {
        let runtime = tokio::runtime::Runtime::new().unwrap();
        let server = runtime.block_on(async {
            let server = MockServer::start().await;
            Mock::given(method("GET"))
                .respond_with(ResponseTemplate::new(200).set_delay(delay))
                .mount(&server)
                .await;
            server
        });
        let client = HttpClient::new(
            &TenantLabel::new("sentinel", "slow"),
            settings,
            &Environment::default(),
            None,
        )
        .unwrap();
        let request = client
            .request(Method::GET, &server.uri())
            .timeout(wait)
            .build()
            .unwrap();
        block_on(async {
            client
                .send(request, &CancellationToken::new())
                .await
                .ok()
                .map(|response| response.status().as_u16())
        })
        .unwrap()
    }

    fn short() -> HttpSettings {
        HttpSettings {
            timeout: Duration::from_millis(300),
            ..HttpSettings::default()
        }
    }

    #[test]
    fn a_request_that_waits_longer_than_the_tenants_timeout_is_cut_without_the_helper() {
        let slow = Duration::from_millis(900);
        assert_eq!(get_after(&short(), slow, Duration::from_secs(5)), None);
    }

    #[test]
    fn a_request_within_request_timeout_is_not_cut_with_it() {
        let mut platform = limits(1, None, 10);
        platform.request_timeout = Duration::from_secs(5);
        let settings = http_settings(&platform, &short());
        assert_eq!(settings.timeout, Duration::from_secs(5));
        let slow = Duration::from_millis(900);
        assert_eq!(
            get_after(&settings, slow, Duration::from_secs(5)),
            Some(200)
        );
    }

    #[test]
    fn a_tenant_timeout_longer_than_request_timeout_is_kept() {
        let mut platform = limits(1, None, 10);
        platform.request_timeout = Duration::from_secs(5);
        let long = HttpSettings {
            timeout: Duration::from_secs(60),
            ..HttpSettings::default()
        };
        assert_eq!(
            http_settings(&platform, &long).timeout,
            Duration::from_secs(60)
        );
    }
}
