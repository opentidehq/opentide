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
use opentide_compile::backtest::alert_model::{Comparator, Suppression, Trigger};
use opentide_compile::backtest::gate::{GateContext, grade};
use opentide_compile::backtest::sample::{Stratum, extrapolate};
use opentide_compile::backtest::{
    Alert, AlertModel, Clock, Daily, Extracted, Fidelity, LowerBound, Measurement, Note,
    Observation, PlanKind, ResolvedBudget, Run, Schedule, SimError, Simulated, Status, Window,
};
use opentide_connectors::backtest::cache::{Cache, MemoryCache, NoCache};
use opentide_connectors::backtest::exec::{
    ExecError, ExecInput, RetentionUnknown, Simulator, cached, execute_known, execute_with,
    read_retention,
};
use opentide_connectors::backtest::plan::{Phase, Plan, PlannedQuery, PlannedRequest, Warning};
use opentide_connectors::backtest::{
    Bin, Bins, BinsRequest, DayCount, Invocation, Limits, NativeAlerts, NativeRequest, Rows,
    RowsRequest, SourceEvents, SourceRequest, UnsupportedScope,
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
        scope: Vec::new(),
        reads_tenant_default: false,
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
        scope: Vec::new(),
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
            origin: opentide_connectors::backtest::SourceOrigin::Query,
            scope: Vec::new(),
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
            population_by_day: Vec::new(),
            folded_runs: Vec::new(),
        }],
        queries,
        required: TimeWindow {
            start: window().from,
            end: window().to,
        },
        notes: Vec::new(),
        fallback: None,
        runs: 0,
        effective: window(),
        retention_needed: Duration::ZERO,
        retention: None,
        chunks: Vec::new(),
        sample: None,
        self_check: Vec::new(),
        incomplete: false,
        warnings: Vec::new(),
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
    run_extracted(fake, rig, plan, budget, cache, simulator, &extracted())
}

fn run_extracted(
    fake: &Fake,
    rig: &Rig,
    plan: &Plan,
    budget: Option<Duration>,
    cache: &dyn Cache,
    simulator: &Simulator<'_>,
    extracted: &Extracted,
) -> Result<Measurement, ExecError> {
    let window = window();
    let input = ExecInput {
        now: Timestamp::now(),
        extracted,
        window: &window,
        budget,
        cache,
        samples: 0,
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
fn the_run_waits_for_what_the_backtester_left_running_before_it_returns() {
    // A cleanup a dropped request left (a historical job's delete) is waited
    // for once, after the measurement, and whatever the measurement says.
    let fake = fake_of(THREE_DAYS);
    let rig = Rig::new("settled");
    let mut folded = plan(
        PlanKind::Folded,
        Fidelity::Replayed,
        vec![
            rows_query("2026-11-20T00:00:00Z", "2026-12-04T00:00:00Z", None),
            source_query(),
        ],
    );
    folded.phases[0].runs = daily_runs(14);
    assert_eq!(fake.settled(), 0);
    run_all(&fake, &rig, &folded, None, &NoCache).unwrap();
    assert_eq!(fake.settled(), 1);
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

/// A span is half-open: a row that two adjacent chunks both returned is taken
/// once when the earlier chunk's span covers it, and summed, as rows only one
/// span covers are, when it is the instant that span ends at (the first chunk
/// returned it past its own end).
#[test]
fn a_row_at_the_end_of_an_earlier_chunk_is_not_read_by_it() {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|_, _| Ok(ok_rows(&["2026-11-26T23:59:59Z", "2026-11-27T00:00:00Z"])));
    let rig = Rig::new("chunk-end");
    let measured = run_all(&fake, &rig, &two_chunks(), None, &NoCache).unwrap();
    assert_eq!(measured.daily.as_slice()[6..8], [1, 2]);
    assert_eq!(measured.alerts, 3);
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
    let measured = run_all(&fake, &rig, &bins_plan(), None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 4);
    assert_eq!(measured.daily.as_slice()[2], 4);
    assert_eq!(fake.calls(), (0, 1, 0, 0));
}

/// An estimate that counts the window in bins of five minutes.
fn bins_plan() -> Plan {
    plan(
        PlanKind::Estimate,
        Fidelity::Estimated,
        vec![PlannedQuery {
            request: PlannedRequest::Bins(BinsRequest {
                scope: Vec::new(),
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
    )
}

/// A count answer is cut when it holds as many bins as the platform's row cap
/// (one fewer is whole), or when the backtester says it was truncated.
#[test]
fn a_count_answer_at_the_row_cap_or_said_truncated_is_truncated() {
    for (held, said, cut) in [(2u32, false, false), (3, false, true), (1, true, true)] {
        let mut fake = Fake::new(limits(5, None, 3));
        fake.bins = Box::new(move |_, _| {
            Ok(Bins {
                bins: (0..held)
                    .map(|bin| Bin {
                        start: ts("2026-11-22T00:00:00Z")
                            .checked_add(Duration::from_mins(5 * u64::from(bin)))
                            .unwrap(),
                        count: 1,
                        group: Vec::new(),
                    })
                    .collect(),
                truncated: said,
                ..Bins::default()
            })
        });
        let rig = Rig::new(&format!("bins-cap-{held}-{said}"));
        let measured = run_all(&fake, &rig, &bins_plan(), None, &NoCache).unwrap();
        assert_eq!(
            measured.alerts,
            u64::from(held),
            "{held} bins, truncated {said}"
        );
        assert_eq!(
            measured.lower_bound,
            if cut {
                vec![LowerBound::Truncated]
            } else {
                vec![]
            },
            "{held} bins under a cap of 3, truncated {said}"
        );
    }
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

/// A vendor that counts per UTC day (Elastic's `date_histogram`, #3703) adds its
/// counts to the days of the window: a count has no document cap, a day with 0
/// is a quiet day and adds nothing, and a day outside the window is not read.
#[test]
fn a_native_plan_adds_the_vendors_daily_counts_to_the_days_of_the_window() {
    let fake = native_fake(|_| NativeAlerts {
        counted: vec![
            DayCount {
                day: ts("2026-11-19T00:00:00Z"),
                alerts: 7,
            },
            DayCount {
                day: ts("2026-11-20T00:00:00Z"),
                alerts: 25_000,
            },
            DayCount {
                day: ts("2026-11-21T00:00:00Z"),
                alerts: 0,
            },
            DayCount {
                day: ts("2026-12-03T00:00:00Z"),
                alerts: 5,
            },
            DayCount {
                day: ts("2026-12-04T00:00:00Z"),
                alerts: 9,
            },
        ],
        ..NativeAlerts::default()
    });
    let rig = Rig::new("native-counted");
    let measured = run_all(&fake, &rig, &native_plan(1), None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 25_005);
    assert_eq!(measured.daily.len(), 14);
    assert_eq!(measured.daily.as_slice()[0], 25_000);
    assert_eq!(measured.daily.as_slice()[1], 0);
    assert_eq!(measured.daily.as_slice()[13], 5);
    // counted complete: no lower bound
    assert_eq!(measured.lower_bound, []);
}

/// Elastic answers one `DayCount` per call, and a day spans several calls (the
/// first takes six runs, and chunks cut at midnights): the counts of one day
/// add up, within an answer and across the chunks' answers.
#[test]
fn a_native_plan_adds_the_counts_of_one_day_across_answers_and_chunks() {
    let fake = native_fake(|_| NativeAlerts {
        counted: vec![
            DayCount {
                day: ts("2026-11-22T00:00:00Z"),
                alerts: 3,
            },
            DayCount {
                day: ts("2026-11-22T00:00:00Z"),
                alerts: 4,
            },
        ],
        ..NativeAlerts::default()
    });
    let rig = Rig::new("native-counted-sum");
    let measured = run_all(&fake, &rig, &two_native_chunks(), None, &NoCache).unwrap();
    // two chunks, each answering 3 and 4 for the day
    assert_eq!(measured.daily.as_slice()[2], 14);
    assert_eq!(measured.alerts, 14);
}

/// A count past what a day's `u32` holds saturates, and adds to the total only
/// what the day kept.
#[test]
fn a_native_days_count_saturates_at_what_a_day_can_hold() {
    let fake = native_fake(|_| NativeAlerts {
        counted: vec![
            DayCount {
                day: ts("2026-11-20T00:00:00Z"),
                alerts: u64::from(u32::MAX) + 10,
            },
            DayCount {
                day: ts("2026-11-20T00:00:00Z"),
                alerts: 5,
            },
        ],
        ..NativeAlerts::default()
    });
    let rig = Rig::new("native-counted-saturate");
    let measured = run_all(&fake, &rig, &native_plan(1), None, &NoCache).unwrap();
    assert_eq!(measured.daily.as_slice()[0], u32::MAX);
    assert_eq!(measured.alerts, u64::from(u32::MAX));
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

/// A cut read (`truncated`, or none) of a rule whose trigger is `comparator`.
fn measured_under(comparator: Option<Comparator>, cut: bool, name: &str) -> Measurement {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(move |_, _| {
        Ok(Rows {
            truncated: cut,
            ..ok_rows(&["2026-11-21T10:00:00Z"])
        })
    });
    let mut under = extracted();
    under.model.trigger = comparator.map(|comparator| Trigger {
        comparator,
        threshold: 3,
    });
    let rig = Rig::new(name);
    run_extracted(
        &fake,
        &rig,
        &folded_one(14),
        None,
        &NoCache,
        &per_row,
        &under,
    )
    .unwrap()
}

#[test]
fn a_cut_read_is_no_bound_under_lt_le_eq_and_ne_and_one_under_gt_ge_or_none() {
    for (comparator, bound) in [
        (Some(Comparator::Lt), false),
        (Some(Comparator::Le), false),
        (Some(Comparator::Eq), false),
        (Some(Comparator::Ne), false),
        (Some(Comparator::Gt), true),
        (Some(Comparator::Ge), true),
        (None, true),
    ] {
        let name = format!("cut-{comparator:?}");
        let cut = measured_under(comparator, true, &name);
        assert_eq!(cut.lower_bound, vec![LowerBound::Truncated], "{name}");
        assert_eq!(cut.is_lower_bound(), bound, "{name}");
        assert_eq!(cut.is_no_bound(), !bound, "{name}");
        let exact = measured_under(comparator, false, &format!("exact-{comparator:?}"));
        assert!(!exact.is_cut(), "{name}: a read that was not cut");
        assert!(!exact.is_no_bound() && !exact.is_lower_bound(), "{name}");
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

/// A native plan that runs out of time keeps every chunk that finished (#3837):
/// the days of the chunks not reached stay 0, and the result is a lower bound.
#[test]
fn a_native_timeout_keeps_the_finished_chunks_and_marks_the_rest_timed_out() {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.delay = Duration::from_secs(40);
    fake.native = Box::new(|n, _| {
        Ok(NativeAlerts {
            alerts: vec![Alert::new(ts([
                "2026-11-20T10:00:00Z",
                "2026-11-27T10:00:00Z",
                "2026-12-03T10:00:00Z",
            ][n]))],
            ..NativeAlerts::default()
        })
    });
    let rig = Rig::new("native-timeout");
    // Chunks take 40 s one at a time: two finish in 100 s, the third is cut off.
    let measured = run_all(
        &fake,
        &rig,
        &native_plan(3),
        Some(Duration::from_secs(100)),
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.alerts, 2, "the two finished chunks are kept");
    assert_eq!(measured.lower_bound, [LowerBound::TimedOut]);
    assert_eq!(measured.queries_sent, 3, "the third was sent, and cut off");
    let daily = measured.daily.as_slice();
    assert_eq!(daily.iter().map(|day| u64::from(*day)).sum::<u64>(), 2);
    assert_eq!(
        daily.last().copied(),
        Some(0),
        "the last day was not reached"
    );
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
            ConnectorError::authentication("sentinel", "t", None, "refused"),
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
                None,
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
fn a_per_minute_pace_holds_the_next_request_back_for_the_window_and_no_longer() {
    // The retention request takes one of the two places of the minute, so the
    // first query takes the other, and the second waits for the window.
    let mut fake = Fake::new(limits(5, Some(2), 500_000));
    fake.rows = Box::new(|_, _| Ok(ok_rows(&[])));
    let rig = Rig::new("pace");
    run_all(&fake, &rig, &many(3), None, &NoCache).unwrap();
    let began = fake.began.lock().unwrap().clone();
    assert_eq!(began.len(), 3);
    let (first, second) = (began[1] - began[0], began[2] - began[0]);
    assert!(
        first >= Duration::from_secs(60) && first < Duration::from_secs(61),
        "the second waits for the first to leave the minute, and no longer: {first:?}"
    );
    assert!(
        second < Duration::from_secs(61),
        "the third goes with it: {second:?}"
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
        now: Timestamp::now(),
        extracted: &extracted,
        window: &window,
        budget: None,
        cache: &NoCache,
        samples: 0,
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
        now: Timestamp::now(),
        extracted: &extracted,
        window: &long,
        budget: None,
        cache: &NoCache,
        samples: 0,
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

/// Rows read by the runs of the 25th and the 27th: one alert each per run (the
/// model is per run), raised on the runs' days, the 26th and the 28th.
const AFTER_THE_CLIP: &[&str] = &[
    "2026-11-25T10:00:00Z",
    "2026-11-25T11:00:00Z",
    "2026-11-27T09:00:00Z",
];

/// `folded_one`'s plan as the planner clips it when the tenant keeps the data
/// from `skipped` days into the window, run by the command's `execute_known`:
/// the measurement, and where the window begins.
fn measure_clipped(skipped: u64, rows: &'static [&'static str]) -> (Measurement, Timestamp) {
    let requested = window();
    let begins = requested
        .from
        .checked_add(Duration::from_hours(24 * skipped))
        .unwrap();
    let mut clipped = folded_one(14);
    clipped.effective = requested.effective(begins);
    clipped.notes = vec![Note::Clipped];
    clipped.phases[0].runs = daily_runs(14).split_off(usize::try_from(skipped).unwrap());
    // The tenant keeps the data from an hour before the first run's read.
    let kept = Timestamp::now().as_second() - begins.as_second() + 3600;
    let kept = Duration::from_secs(u64::try_from(kept).unwrap());
    clipped.retention = Some(kept);
    let fake = fake_of(rows);
    let extracted = extracted();
    let measured = on_paused_clock(execute_known(
        &fake,
        Rig::new("planner-clipped").cx(),
        &clipped,
        ExecInput {
            now: Timestamp::now(),
            extracted: &extracted,
            window: &requested,
            budget: None,
            cache: &NoCache,
            samples: 0,
        },
        Some(kept),
    ))
    .unwrap();
    assert_eq!(measured.window, clipped.effective, "the window planned");
    (measured, begins)
}

#[test]
fn a_plan_the_planner_clipped_is_measured_over_the_window_it_planned() {
    // The command plans with the tenant's retention, so the plan already holds
    // only the runs that have their data and says where its window starts; the
    // executor then finds that every run it was given has data. That is the
    // plan's window, not the requested one: the rate is over the days measured
    // (`specs/backtest.md`, The window), not over the days asked for.
    let (measured, begins) = measure_clipped(4, AFTER_THE_CLIP);
    assert_eq!(measured.window.from, begins);
    assert_eq!(measured.window.to, window().to);
    assert_eq!(measured.window.days(), 10);
    assert_eq!(measured.alerts, 2);
    assert_eq!(measured.daily.as_slice(), [0, 0, 1, 0, 1, 0, 0, 0, 0, 0]);
    assert_eq!(measured.daily.len(), measured.window.days() as usize);
    assert!(
        (measured.daily_mean() - 0.2).abs() < 1e-9,
        "over 10 days, not 14"
    );
}

#[test]
fn a_plan_clipped_to_two_days_is_incomplete_at_the_gate_not_within() {
    // Two whole days of data: under the 3 days of `MIN_EFFECTIVE_DAYS`, so
    // the result is `incomplete`, which the whole window hid as `within`.
    let (measured, _) = measure_clipped(12, &["2026-12-02T10:00:00Z"]);
    assert_eq!(measured.window.whole_days(), 2);
    assert_eq!(measured.daily.len(), 2);
    let graded = grade(
        &measured,
        &ResolvedBudget::bundled(),
        None,
        &GateContext::default(),
    );
    assert_eq!(graded.status, Status::Incomplete);
}

#[test]
fn a_native_plan_is_measured_over_the_planners_window_not_the_executors_clock() {
    // A native plan has no runs: the planner starts its window at where the
    // data begins plus the lead (`plan.effective`). The executor used to start
    // the days where the data begins, so a lead that crosses a midnight gave a
    // leading zero day and a mean over one day too many.
    let requested = window();
    let begins = ts("2026-11-22T23:30:00Z");
    let mut native = native_plan(1);
    native.effective = requested.effective(ts("2026-11-23T00:30:00Z"));
    native.notes = vec![Note::Clipped];
    let kept = Timestamp::now().as_second() - begins.as_second();
    native.retention = Some(Duration::from_secs(u64::try_from(kept).unwrap()));
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.native = Box::new(|_, _| {
        Ok(NativeAlerts {
            alerts: vec![Alert::new(ts("2026-11-23T10:00:00Z"))],
            ..NativeAlerts::default()
        })
    });
    let extracted = extracted();
    let measured = on_paused_clock(execute_known(
        &fake,
        Rig::new("native-planned").cx(),
        &native,
        ExecInput {
            now: Timestamp::now(),
            extracted: &extracted,
            window: &requested,
            budget: None,
            cache: &NoCache,
            samples: 0,
        },
        native.retention,
    ))
    .unwrap();
    assert_eq!(measured.window, native.effective);
    assert_eq!(measured.window.days(), 11, "11-23 to 12-03");
    assert_eq!(measured.daily.len(), 11);
    assert_eq!(measured.daily.as_slice()[0], 1, "no leading zero day");
    assert_eq!(measured.alerts, 1);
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

/// What the command looks up before it asks the tenant anything: the kept
/// measurement, as if nothing were sent; a miss, or one kept for fewer
/// samples than asked, is none.
#[test]
fn a_kept_measurement_is_found_without_a_request_and_a_miss_is_none() {
    let fake = fake_of(THREE_DAYS);
    let cache = MemoryCache::new();
    let rig = Rig::new("cache-lookup");
    let folded = folded_one(14);
    let extracted = extracted();
    let window = window();
    let input = |samples| ExecInput {
        now: Timestamp::now(),
        extracted: &extracted,
        window: &window,
        budget: None,
        cache: &cache,
        samples,
    };
    assert_eq!(cached(&fake, rig.cx(), &folded, &input(0)), None);
    let first = run_all(&fake, &rig, &folded, None, &cache).unwrap();
    assert_eq!(first.queries_sent, 1);
    assert_eq!(first.alerts, 3);
    let kept = cached(&fake, rig.cx(), &folded, &input(0)).unwrap();
    assert_eq!(
        kept,
        Measurement {
            queries_sent: 0,
            ..first
        }
    );
    assert_eq!(cached(&fake, rig.cx(), &folded, &input(2)), None);
    assert_eq!(fake.total(), 1);
}

/// The plan holds how far back its data starts *from now* (`retention_needed`,
/// and the same figure in a retention warning), which differs between two runs
/// of one UTC day. It is not what the measurement depends on, so it must not
/// be in the key: with it in, no run ever found an earlier one (Refs #3632).
#[test]
fn a_rerun_later_the_same_day_hits_the_cache() {
    let fake = fake_of(THREE_DAYS);
    let cache = MemoryCache::new();
    let rig = Rig::new("cache-clock");
    let kept = Duration::from_hours(20 * 24);
    let at = |extra: Duration| {
        let mut planned = folded_one(14);
        planned.retention_needed = Duration::from_hours(14 * 24 + 2) + extra;
        planned.warnings.push(Warning::RetentionExceeded {
            needed: planned.retention_needed,
            kept,
        });
        planned
    };
    let first = run_all(&fake, &rig, &at(Duration::ZERO), None, &cache).unwrap();
    assert_eq!(first.queries_sent, 1);
    let second = run_all(&fake, &rig, &at(Duration::from_mins(31)), None, &cache).unwrap();
    assert_eq!(
        second.queries_sent, 0,
        "a run later in the day found no cache"
    );
    assert_eq!(fake.total(), 1);
    assert_eq!(cache.len(), 1);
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
        now: Timestamp::now(),
        extracted: &other,
        window: &window,
        budget: None,
        cache: &cache,
        samples: 0,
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

/// The fallback measures the rule for it, so what it measured is kept once,
/// under the rule's own key, and found by the next run; never under the
/// fallback's plan as well.
#[test]
fn a_fallbacks_measurement_is_kept_under_the_rules_key_alone() {
    let rig = Rig::new("fallback-cached");
    let fake = disagreeing_fake();
    let cache = MemoryCache::new();
    let checked = with_fallback(two_run_fallback());
    let first = run_with(&fake, &rig, &checked, None, &cache, &at_run_time).unwrap();
    assert_eq!(first.notes, [Note::SelfCheckMismatch]);
    assert_eq!(cache.len(), 1);
    let again = run_with(&fake, &rig, &checked, None, &cache, &at_run_time).unwrap();
    assert_eq!(fake.total(), 6, "the second run sent nothing");
    assert_eq!(
        again,
        Measurement {
            queries_sent: 0,
            ..first
        }
    );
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
fn a_fallback_that_fails_leaves_the_folded_count_as_a_lower_bound() {
    let rig = Rig::new("fallback-fails");
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|n, _| match n {
        0 => Ok(ok_rows(&[])),
        1..=3 => Ok(ok_rows(&["2026-11-20T10:00:00Z"])),
        _ => Err(unreachable()),
    });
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
    assert_eq!(measured.lower_bound, [LowerBound::Partial]);
    assert_eq!(measured.notes, [Note::SelfCheckMismatch]);
    assert_eq!(measured.fidelity, Some(Fidelity::Estimated));
    assert_eq!(fake.total(), 5, "no request follows the failed one");
}

#[test]
fn a_fallback_cancelled_is_the_runs_cancellation() {
    let rig = Rig::new("fallback-cancelled");
    let mut fake = Fake::new(limits(1, None, 500_000));
    let cancel = rig.cancel.clone();
    fake.rows = Box::new(move |n, _| match n {
        0 => Ok(ok_rows(&[])),
        1..=3 => Ok(ok_rows(&["2026-11-20T10:00:00Z"])),
        _ => {
            cancel.cancel();
            Ok(ok_rows(&[]))
        }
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
    assert!(matches!(error, ExecError::Cancelled));
}

#[test]
fn a_fallback_that_runs_out_of_budget_keeps_the_folded_count() {
    let rig = Rig::new("fallback-budget");
    let mut fake = disagreeing_fake();
    fake.delay = Duration::from_secs(10);
    // The folded query and its three checks take 40 s; the fallback has 5.
    let measured = run_with(
        &fake,
        &rig,
        &with_fallback(two_run_fallback()),
        Some(Duration::from_secs(45)),
        &NoCache,
        &at_run_time,
    )
    .unwrap();
    assert_eq!(measured.plan, Some(PlanKind::Folded));
    assert_eq!(measured.notes, [Note::SelfCheckMismatch]);
    assert_eq!(measured.fidelity, Some(Fidelity::Estimated));
    assert_eq!(measured.lower_bound, [LowerBound::TimedOut]);
    assert_eq!(measured.queries_sent, 5, "the fallback's first was cut off");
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
        now: Timestamp::now(),
        extracted: &extracted,
        window: &window,
        budget: None,
        cache: &NoCache,
        samples: 0,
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
    use opentide_connectors::backtest::exec::read_timeout;
    use opentide_connectors::runtime::block_on;
    use opentide_connectors::transport::Method;
    use opentide_connectors::{Environment, HttpClient, HttpSettings, TenantLabel};
    use tokio_util::sync::CancellationToken;
    use wiremock::matchers::method;
    use wiremock::{Mock, MockServer, ResponseTemplate};

    use super::{Duration, limits};

    /// The status of a `GET` the server answers after `delay`, from a client
    /// built on `settings` (reading for `read` when it is given), the request
    /// asking to wait `wait`: `None` when the client gave up.
    fn get_after(
        settings: &HttpSettings,
        read: Option<Duration>,
        delay: Duration,
        wait: Duration,
    ) -> Option<u16> {
        let runtime = tokio::runtime::Runtime::new().unwrap();
        let server = runtime.block_on(async {
            let server = MockServer::start().await;
            Mock::given(method("GET"))
                .respond_with(ResponseTemplate::new(200).set_delay(delay))
                .mount(&server)
                .await;
            server
        });
        let label = TenantLabel::new("sentinel", "slow");
        let env = Environment::default();
        let client = match read {
            Some(read) => HttpClient::with_read_timeout(&label, settings, read, &env, None),
            None => HttpClient::new(&label, settings, &env, None),
        }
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
        assert_eq!(
            get_after(&short(), None, slow, Duration::from_secs(5)),
            None
        );
    }

    #[test]
    fn a_request_within_request_timeout_is_not_cut_with_it() {
        let mut platform = limits(1, None, 10);
        platform.request_timeout = Duration::from_secs(5);
        // the read side is raised; the connect timeout stays the tenant's own
        let read = read_timeout(&platform, &short());
        assert_eq!(read, Duration::from_secs(5));
        let slow = Duration::from_millis(900);
        assert_eq!(
            get_after(&short(), Some(read), slow, Duration::from_secs(5)),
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
        assert_eq!(read_timeout(&platform, &long), Duration::from_secs(60));
    }
}

// ---- the review's cases --------------------------------------------------

fn gateway(status: u16) -> ConnectorError {
    ConnectorError::Gateway {
        platform: "sentinel".into(),
        tenant: "t".into(),
        message: "gateway".into(),
        status,
    }
}

fn answer_unreadable() -> ConnectorError {
    ConnectorError::Answer {
        status: None,
        platform: "sentinel".into(),
        tenant: "t".into(),
        address: "https://x".into(),
        reason: "not JSON".into(),
    }
}

#[test]
fn a_folded_query_that_was_lost_is_not_a_self_check_mismatch_and_sends_no_fallback() {
    type Loss = fn() -> ConnectorError;
    let losses: [(&str, Loss); 4] = [
        ("504", || gateway(504)),
        ("408", || {
            ConnectorError::inconclusive("sentinel", "t", 408, "timeout", None)
        }),
        ("timeout", || ConnectorError::Timeout {
            platform: "sentinel".into(),
            tenant: "t".into(),
            address: "https://x".into(),
            seconds: 30,
        }),
        ("query timed out", || ConnectorError::QueryTimedOut {
            platform: "sentinel".into(),
            tenant: "t".into(),
            message: "slow".into(),
            detail: None,
            timeout: Duration::from_secs(30),
        }),
    ];
    for (name, loss) in losses {
        let mut fake = Fake::new(limits(1, None, 500_000));
        fake.rows = Box::new(move |n, _| {
            if n == 0 {
                Err(loss())
            } else {
                Ok(ok_rows(&["2026-11-20T10:00:00Z"]))
            }
        });
        let rig = Rig::new(&format!("lost-folded-{name}"));
        let measured = run_all(
            &fake,
            &rig,
            &with_fallback(two_run_fallback()),
            None,
            &NoCache,
        )
        .unwrap();
        assert_eq!(measured.lower_bound, [LowerBound::TimedOut], "{name}");
        assert_eq!(measured.notes, [], "{name}");
        assert_eq!(measured.plan, Some(PlanKind::Folded), "{name}");
        assert_eq!(
            fake.total(),
            4,
            "{name}: the folded query and its checks only"
        );
    }
}

#[test]
fn an_unreadable_answer_is_partial_and_not_an_unreachable_tenant() {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|n, _| {
        if n == 0 {
            Err(answer_unreadable())
        } else {
            Ok(ok_rows(&["2026-11-28T10:00:00Z"]))
        }
    });
    let rig = Rig::new("unreadable");
    let measured = run_all(&fake, &rig, &two_chunks(), None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 1);
    assert_eq!(measured.lower_bound, [LowerBound::Partial]);
    assert_eq!(fake.total(), 2);
}

#[test]
fn a_refused_credential_is_the_tenants_failure_with_the_credentials_reason() {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|_, _| Err(ConnectorError::authentication("sentinel", "t", None, "401")));
    let rig = Rig::new("refused-credential");
    let error = run_all(&fake, &rig, &two_chunks(), None, &NoCache).unwrap_err();
    assert!(matches!(error, ExecError::Connector(_)));
    assert_eq!(error.reason(), "credentials");
    assert_eq!(fake.total(), 1);
}

#[test]
fn a_refused_source_count_drops_source_events_and_keeps_the_replay() {
    let mut fake = fake_of(THREE_DAYS);
    fake.source = Box::new(|_, _| {
        Err(ConnectorError::refused(
            "sentinel",
            "t",
            None,
            "no such table",
            None,
        ))
    });
    let rig = Rig::new("refused-source");
    let mut folded = folded_one(14);
    folded.queries.push(source_query());
    let measured = run_all(&fake, &rig, &folded, None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 3);
    assert_eq!(measured.source_events, None);
    assert_eq!(measured.lower_bound, []);
}

#[test]
fn a_refused_self_check_run_is_skipped_and_the_others_still_check() {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|n, request| match n {
        0 => Ok(ok_rows(THREE_DAYS)),
        1 => Err(ConnectorError::refused(
            "sentinel",
            "t",
            None,
            "bad query",
            None,
        )),
        // The other checks read their own days of the folded rows.
        _ => Ok(Rows {
            observations: THREE_DAYS
                .iter()
                .map(|at| row_at(at))
                .filter(|row| request.span.start <= row.at && row.at < request.span.end)
                .collect(),
            ..Rows::default()
        }),
    });
    let rig = Rig::new("refused-check");
    let measured = run_all(&fake, &rig, &checked_plan(), None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 3);
    assert_eq!(measured.fidelity, Some(Fidelity::Replayed));
    assert_eq!(measured.notes, []);
    assert_eq!(fake.total(), 4);
}

#[test]
fn a_refused_self_check_run_does_not_hide_a_mismatch_in_another() {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|n, _| match n {
        0 => Ok(ok_rows(THREE_DAYS)),
        1 => Err(ConnectorError::refused(
            "sentinel",
            "t",
            None,
            "bad query",
            None,
        )),
        _ => Ok(Rows::default()),
    });
    let rig = Rig::new("refused-check-mismatch");
    let measured = run_all(&fake, &rig, &checked_plan(), None, &NoCache).unwrap();
    assert_eq!(measured.notes, [Note::SelfCheckMismatch]);
}

#[test]
fn the_error_class_does_not_depend_on_which_failure_arrives_first() {
    // Both are in flight together; the earlier query's failure is reported.
    for (first_is_down, expect_down) in [(true, true), (false, false)] {
        let mut fake = Fake::new(limits(5, None, 500_000));
        fake.rows = Box::new(move |n, _| {
            let down = Err(unreachable());
            let refused = Err(ConnectorError::refused("sentinel", "t", None, "bad", None));
            match (n, first_is_down) {
                (0, true) | (1, false) => down,
                _ => refused,
            }
        });
        let rig = Rig::new(&format!("race-{first_is_down}"));
        let error = run_all(&fake, &rig, &two_chunks(), None, &NoCache).unwrap_err();
        assert_eq!(matches!(error, ExecError::Connector(_)), expect_down);
        assert_eq!(matches!(error, ExecError::Rejected(_)), !expect_down);
    }
}

// ---- native chunks -------------------------------------------------------

fn two_native_chunks() -> Plan {
    let queries = [
        ("2026-11-20T00:00:00Z", "2026-11-27T00:00:00Z"),
        ("2026-11-27T00:00:00Z", "2026-12-04T00:00:00Z"),
    ]
    .iter()
    .enumerate()
    .map(|(chunk, (from, to))| PlannedQuery {
        request: PlannedRequest::Native(NativeRequest {
            compiled: Json::Str("rule".into()),
            window: TimeWindow {
                start: ts(from),
                end: ts(to),
            },
            invocation: Invocation {
                chunk: u32::try_from(chunk).unwrap(),
                of: 2,
            },
        }),
        label: None,
        run: None,
    })
    .collect();
    plan(PlanKind::Native, Fidelity::Native, queries)
}

#[test]
fn a_native_chunks_alerts_outside_its_own_window_are_not_counted_twice() {
    // Both chunks return the alert at the boundary; it belongs to the second.
    let fake = native_fake(|_| NativeAlerts {
        alerts: vec![Alert::new(ts("2026-11-27T00:00:00Z"))],
        ..NativeAlerts::default()
    });
    let rig = Rig::new("native-boundary");
    let measured = run_all(&fake, &rig, &two_native_chunks(), None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 1);
    assert_eq!(measured.daily.as_slice()[7], 1);
}

#[test]
fn a_native_chunk_keeps_its_last_instant_before_the_end_and_drops_the_end() {
    let fake = native_fake(|n| NativeAlerts {
        alerts: if n == 0 {
            vec![
                Alert::new(ts("2026-11-26T23:59:59Z")),
                Alert::new(ts("2026-11-19T23:59:59Z")),
            ]
        } else {
            Vec::new()
        },
        ..NativeAlerts::default()
    });
    let rig = Rig::new("native-edges");
    let measured = run_all(&fake, &rig, &two_native_chunks(), None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 1);
    assert_eq!(measured.daily.as_slice()[6], 1);
}

#[test]
fn an_aborted_native_result_is_not_cached_and_a_truncated_one_is() {
    let cache = MemoryCache::new();
    let aborted = native_fake(|_| NativeAlerts {
        aborted: true,
        ..NativeAlerts::default()
    });
    run_all(
        &aborted,
        &Rig::new("cache-aborted"),
        &native_plan(1),
        None,
        &cache,
    )
    .unwrap();
    assert!(cache.is_empty());
    let truncated = native_fake(|_| NativeAlerts {
        truncated: true,
        ..NativeAlerts::default()
    });
    run_all(
        &truncated,
        &Rig::new("cache-trunc-native"),
        &native_plan(1),
        None,
        &cache,
    )
    .unwrap();
    assert_eq!(cache.len(), 1);
}

// ---- --phases ------------------------------------------------------------

fn phase_of(runs: Vec<Run>) -> Phase {
    Phase {
        anchor: Duration::ZERO,
        population: u32::try_from(runs.len()).unwrap(),
        runs,
        population_by_day: Vec::new(),
        folded_runs: Vec::new(),
    }
}

/// Three runs that all read the third day: its one row counts three times.
fn crowded_runs() -> Vec<Run> {
    let from = ts("2026-11-23T00:00:00Z");
    let run = Run {
        t: from.checked_add(Duration::from_hours(12)).unwrap(),
        read_from: from,
        read_to: from.checked_add(Duration::from_hours(24)).unwrap(),
    };
    vec![run, run, run]
}

fn two_phases() -> Plan {
    let mut folded = folded_one(0);
    folded.phases = vec![phase_of(daily_runs(14)), phase_of(crowded_runs())];
    folded
}

#[test]
fn the_busiest_day_of_any_phase_is_kept_beside_the_phase_with_the_highest_mean() {
    // Phase 0: 3 alerts over 14 days, busiest day 2. Phase 1: 3 alerts, all
    // on one day, busiest day 3. The means are equal: the first stands.
    let fake = fake_of(THREE_DAYS);
    let flagged = |model: &AlertModel, runs: &[Run], rows: &[Observation], window: &Window| {
        let mut simulated = per_row(model, runs, rows, window)?;
        simulated.would_deactivate = runs.len() == 3;
        Ok(simulated)
    };
    let measured = run_with(
        &fake,
        &Rig::new("phases-peak"),
        &two_phases(),
        None,
        &NoCache,
        &flagged,
    )
    .unwrap();
    assert_eq!(measured.alerts, 3);
    assert_eq!(measured.daily_peak_of_this_anchor().unwrap().alerts, 2);
    let peak = measured.peak().unwrap();
    assert_eq!(peak.alerts, 3);
    assert_eq!(peak.date.to_string(), "2026-11-23");
    assert!(
        measured.would_deactivate,
        "a guardrail crossed at any anchor"
    );
}

#[test]
fn the_phase_with_the_highest_mean_gives_the_daily_counts_whatever_its_position() {
    let fake = fake_of(THREE_DAYS);
    let mut plan = two_phases();
    // Two copies of the daily runs read every row twice: the highest mean.
    let mut doubled = daily_runs(14);
    doubled.extend(daily_runs(14));
    plan.phases.push(phase_of(doubled));
    let measured = run_all(&fake, &Rig::new("phases-mean"), &plan, None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 6);
    assert_eq!(measured.daily.as_slice()[1], 4);
    // Its own busiest day is the busiest of all: nothing more to keep.
    assert_eq!(measured.phase_peak, None);
    assert_eq!(measured.peak().unwrap().alerts, 4);
}

#[test]
fn a_busier_day_of_an_earlier_phase_is_kept_over_a_later_quieter_one() {
    // Phase 0 and 2: busiest day 2; phase 1: 3, all on one day. The means are
    // equal: phase 0 is the measurement, and the busiest day is phase 1's,
    // not the last phase's.
    let fake = fake_of(THREE_DAYS);
    let mut plan = two_phases();
    plan.phases.push(phase_of(daily_runs(14)));
    let measured = run_all(&fake, &Rig::new("phases-busier"), &plan, None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 3);
    assert_eq!(measured.daily_peak_of_this_anchor().unwrap().alerts, 2);
    let peak = measured.phase_peak.unwrap();
    assert_eq!(peak.alerts, 3);
    assert_eq!(peak.date.to_string(), "2026-11-23");
    assert_eq!(measured.peak().unwrap().alerts, 3);
}

#[test]
fn one_phase_has_no_phase_peak() {
    let fake = fake_of(THREE_DAYS);
    let mut plan = folded_one(0);
    plan.phases = vec![phase_of(daily_runs(14))];
    let measured = run_all(&fake, &Rig::new("one-phase"), &plan, None, &NoCache).unwrap();
    assert_eq!(measured.phase_peak, None);
}

// ---- sampling: uneven days, zeros, the run count -------------------------

#[test]
fn a_sampled_day_takes_the_runs_the_plan_says_it_had() {
    let mut plan = sampled_plan();
    // Weekday-like: no runs on days 2 and 3, five on the others.
    let by_day: Vec<u32> = (0..14)
        .map(|day| if day == 2 || day == 3 { 0 } else { 5 })
        .collect();
    plan.phases[0].population = by_day.iter().sum();
    plan.phases[0].population_by_day = by_day.clone();
    let measured = run_with(
        &sampled_fake(),
        &Rig::new("uneven"),
        &plan,
        None,
        &NoCache,
        &at_run_time,
    )
    .unwrap();
    let strata: Vec<Stratum> = (0..14u32)
        .map(|day| Stratum {
            population: by_day[day as usize],
            sampled: vec![day % 3],
        })
        .collect();
    let expected = extrapolate(&strata);
    assert_eq!(measured.daily, expected.daily);
    assert_eq!(
        measured.daily.as_slice()[2],
        0,
        "a day with no runs has no alerts"
    );
    assert_eq!(measured.daily.as_slice()[1], 5);
    assert_eq!(measured.interval, Some(expected.interval));
    assert_eq!(
        measured.schedule_summary.unwrap().runs,
        60,
        "the runs, not the sample"
    );
}

#[test]
fn a_sample_with_no_alerts_still_has_an_upper_bound() {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|_, _| Ok(Rows::default()));
    let measured = run_with(
        &fake,
        &Rig::new("zeros"),
        &sampled_plan(),
        None,
        &NoCache,
        &at_run_time,
    )
    .unwrap();
    assert_eq!(measured.alerts, 0);
    let interval = measured.interval.unwrap();
    assert_eq!(interval.daily_mean.low, 0.0);
    // One run sampled of 4 a day, all 0: the rule of three, 12 a day.
    assert_eq!(interval.daily_peak.high, 12.0);
    assert_eq!(interval.daily_mean.high, 12.0 * 14f64.sqrt() / 14.0);
}

#[test]
fn a_sampled_guardrail_is_crossed_when_the_busiest_days_upper_bound_is() {
    use opentide_compile::backtest::Guardrail;
    let mut extracted = extracted();
    extracted.model.guardrail = Some(Guardrail {
        outcomes: 20,
        per: Duration::from_hours(24),
        verified: true,
    });
    let window = window();
    let run = |outcomes: u32, verified: bool| {
        let mut model = extracted.clone();
        model.model.guardrail = Some(Guardrail {
            outcomes,
            per: Duration::from_hours(24),
            verified,
        });
        let input = ExecInput {
            now: Timestamp::now(),
            extracted: &model,
            window: &window,
            budget: None,
            cache: &NoCache,
            samples: 0,
        };
        tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .start_paused(true)
            .build()
            .unwrap()
            .block_on(execute_with(
                &sampled_fake(),
                Rig::new(&format!("guardrail-{outcomes}-{verified}")).cx(),
                &sampled_plan(),
                input,
                &at_run_time,
            ))
            .unwrap()
            .would_deactivate
    };
    // The busiest day's point estimate is 8; its upper bound is well above.
    assert!(run(10, true));
    assert!(!run(10, false), "an unverified guardrail decides nothing");
    assert!(!run(1_000, true));
}

// ---- the cache key holds everything that changes an answer ---------------

/// Runs `plan` on `rig` against `extracted` and `max_rows` into `cache`, and
/// says whether it asked the backtester (a miss).
fn misses(
    cache: &MemoryCache,
    rig: &Rig,
    plan: &Plan,
    extracted: &Extracted,
    max_rows: u64,
) -> bool {
    let mut fake = Fake::new(limits(5, None, max_rows));
    fake.rows = Box::new(|_, _| Ok(ok_rows(THREE_DAYS)));
    let window = window();
    let input = ExecInput {
        now: Timestamp::now(),
        extracted,
        window: &window,
        budget: None,
        cache,
        samples: 0,
    };
    tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(execute_with(&fake, rig.cx(), plan, input, &per_row))
        .unwrap();
    fake.total() > 0
}

#[test]
fn a_change_to_any_part_of_what_is_asked_or_assumed_is_another_key() {
    let base_plan = folded_one(14);
    let base_extracted = extracted();
    let cache = MemoryCache::new();
    let rig = Rig::new("key-parts");
    assert!(misses(&cache, &rig, &base_plan, &base_extracted, 500_000));
    assert!(
        !misses(&cache, &rig, &base_plan, &base_extracted, 500_000),
        "the same inputs hit"
    );

    let mut span = folded_one(14);
    if let PlannedRequest::Rows(rows) = &mut span.queries[0].request {
        rows.span.end = ts("2026-12-03T00:00:00Z");
    }
    let mut columns = folded_one(14);
    if let PlannedRequest::Rows(rows) = &mut columns.queries[0].request {
        rows.columns = vec!["Account".into()];
    }
    let mut language = folded_one(14);
    if let PlannedRequest::Rows(rows) = &mut language.queries[0].request {
        rows.language = LanguageId::Spl;
    }
    let mut clock = folded_one(14);
    if let PlannedRequest::Rows(rows) = &mut clock.queries[0].request {
        rows.clock = Clock::Ingest;
    }
    let mut kind = folded_one(14);
    kind.kind = PlanKind::RunByRun;
    let mut runs = folded_one(14);
    runs.phases[0].runs.pop();
    let mut anchor = folded_one(14);
    anchor.phases[0].anchor = Duration::from_mins(7);
    let mut population = folded_one(14);
    population.phases[0].population = 99;
    let mut fallback = folded_one(14);
    fallback.fallback = Some(Box::new(two_run_fallback()));
    let mut notes = folded_one(14);
    notes.notes = vec![Note::TimeRelativeQuery];
    let mut label = folded_one(14);
    label.queries[0].label = Some("step-1".into());
    for (name, changed) in [
        ("span", span),
        ("columns", columns),
        ("language", language),
        ("clock", clock),
        ("plan kind", kind),
        ("runs", runs),
        ("anchor", anchor),
        ("population", population),
        ("fallback", fallback),
        ("notes", notes),
        ("label", label),
    ] {
        let cache = MemoryCache::new();
        let rig = Rig::new(&format!("key-{name}"));
        assert!(misses(&cache, &rig, &base_plan, &base_extracted, 500_000));
        assert!(
            misses(&cache, &rig, &changed, &base_extracted, 500_000),
            "a changed {name} is another key"
        );
    }
}

#[test]
fn a_change_to_the_schedule_alone_is_another_key() {
    let plan = folded_one(14);
    for (name, schedule) in [
        (
            "delay",
            Schedule::Streaming {
                delay: Duration::from_mins(5),
                clock: Clock::Event,
            },
        ),
        (
            "clock",
            Schedule::Streaming {
                delay: Duration::ZERO,
                clock: Clock::Ingest,
            },
        ),
        (
            "interval",
            Schedule::interval(
                Duration::from_hours(1),
                Duration::from_hours(1),
                Duration::ZERO,
                Clock::Event,
            ),
        ),
    ] {
        let cache = MemoryCache::new();
        let rig = Rig::new(&format!("key-schedule-{name}"));
        assert!(misses(&cache, &rig, &plan, &extracted(), 500_000));
        let mut changed = extracted();
        changed.schedule = schedule;
        assert!(
            misses(&cache, &rig, &plan, &changed, 500_000),
            "a changed {name} is another key"
        );
    }
    let mut retention = extracted();
    retention.retention = Some(Duration::from_hours(240));
    let cache = MemoryCache::new();
    let rig = Rig::new("key-retention");
    assert!(misses(&cache, &rig, &plan, &extracted(), 500_000));
    assert!(misses(&cache, &rig, &plan, &retention, 500_000));
}

#[test]
fn another_row_cap_or_another_platform_is_another_key() {
    let plan = folded_one(14);
    let cache = MemoryCache::new();
    let rig = Rig::new("key-cap");
    assert!(misses(&cache, &rig, &plan, &extracted(), 500_000));
    assert!(
        misses(&cache, &rig, &plan, &extracted(), 100_000),
        "max_rows decides truncation"
    );

    // One tenant name on two platforms.
    let cache = MemoryCache::new();
    assert!(misses(
        &cache,
        &Rig::on("sentinel", "prod-key"),
        &plan,
        &extracted(),
        500_000
    ));
    assert!(misses(
        &cache,
        &Rig::on("splunk", "prod-key"),
        &plan,
        &extracted(),
        500_000
    ));
    assert!(!misses(
        &cache,
        &Rig::on("splunk", "prod-key"),
        &plan,
        &extracted(),
        500_000
    ));
}

// ---- a sample's effective window ------------------------------------------

#[test]
fn a_sampled_window_starts_at_the_first_run_of_the_population_that_has_data() {
    let now = Timestamp::now();
    let long = Window::ending_before(now, 14);
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.retention = Some(Duration::from_hours(24 * 5));
    fake.rows = Box::new(|_, _| Ok(Rows::default()));
    let mut sampled = plan(
        PlanKind::RunByRun,
        Fidelity::Replayed,
        vec![rows_query(
            "2026-11-20T00:00:00Z",
            "2026-11-21T00:00:00Z",
            Some((0, 0)),
        )],
    );
    // One run sampled out of four a day, from the middle of the window to
    // its end (inside the data).
    let t = long.to.checked_sub(Duration::from_hours(30)).unwrap();
    sampled.phases[0].runs = vec![Run {
        t,
        read_from: t.checked_sub(Duration::from_hours(1)).unwrap(),
        read_to: t,
    }];
    sampled.phases[0].population = 56;
    sampled.phases[0].population_by_day = vec![4; 14];
    sampled.notes = vec![Note::Sampled];
    // The plan covers the window asked for, which ends before the real now (the
    // executor reads the clock for the tenant's retention). The fixture's
    // fixed window would, once now is more than 14 days past its end, leave
    // the data beginning after the whole plan, and the effective window would
    // start at its end rather than where the data begins.
    sampled.effective = long;
    sampled.required = TimeWindow {
        start: long.from,
        end: long.to,
    };
    let extracted = extracted();
    let input = ExecInput {
        now: Timestamp::now(),
        extracted: &extracted,
        window: &long,
        budget: None,
        cache: &NoCache,
        samples: 0,
    };
    let measured = tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(execute_with(
            &fake,
            Rig::new("sampled-clipped").cx(),
            &sampled,
            input,
            &per_row,
        ))
        .unwrap();
    // The data begins about five days before now, though the one run sampled
    // is a day and a half before the window's end.
    assert!(measured.window.from > long.from);
    assert!(measured.window.from < t);
    assert_eq!(measured.notes, [Note::Clipped, Note::Sampled]);
    assert_eq!(measured.daily.len(), measured.window.days() as usize);
    // Four runs a day, for the days of the effective window.
    assert_eq!(
        u64::from(measured.schedule_summary.unwrap().runs),
        4 * u64::from(measured.window.days())
    );
}

// ---- data presence ---------------------------------------------------------

fn source_fake(answers: &'static [(u64, bool)]) -> Fake {
    let mut fake = fake_of(THREE_DAYS);
    fake.source = Box::new(move |n, _| {
        let (events, partial) = answers[n];
        Ok(SourceEvents { events, partial })
    });
    fake
}

fn with_sources(count: usize) -> Plan {
    let mut folded = folded_one(14);
    for _ in 0..count {
        folded.queries.push(source_query());
    }
    folded
}

/// A count of the sources the rule's block names (Graylog's streams,
/// Elastic's index), as the planner asks it.
fn scope_source_query() -> PlannedQuery {
    let mut query = source_query();
    let PlannedRequest::Source(request) = &mut query.request else {
        unreachable!("a source query");
    };
    request.origin = opentide_connectors::backtest::SourceOrigin::Scope;
    request.scope = vec!["web-*".to_owned()];
    request.filter = SourceFilter::default();
    query
}

fn with_scope_source() -> Plan {
    let mut folded = folded_one(14);
    folded.queries.push(scope_source_query());
    folded
}

#[test]
fn a_scope_count_with_no_events_is_zero_for_a_backtester_that_reads_scope() {
    let mut fake = source_fake(&[(0, false)]);
    fake.counts_scope = true;
    let measured = run_all(
        &fake,
        &Rig::new("scope-zero"),
        &with_scope_source(),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, Some(0));
    assert_eq!(fake.calls().2, 1);
}

fn timeout() -> ConnectorError {
    ConnectorError::Timeout {
        platform: "elastic".into(),
        tenant: "t".into(),
        address: "https://x".into(),
        seconds: 30,
    }
}

#[test]
fn a_presence_count_that_times_out_leaves_the_alert_count_whole_and_the_presence_unknown() {
    let mut fake = source_fake(&[(5, false)]);
    fake.counts_scope = true;
    fake.source = Box::new(|_, _| Err(timeout()));
    let measured = run_all(
        &fake,
        &Rig::new("scope-timeout"),
        &with_scope_source(),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, None);
    // The searches all answered: the alerts are counted in full.
    assert_eq!(measured.lower_bound, []);
    assert_eq!(measured.alerts, 3);
    // The same for a count of the query's own source.
    let mut fake = source_fake(&[(5, false)]);
    fake.source = Box::new(|_, _| Err(timeout()));
    let measured = run_all(
        &fake,
        &Rig::new("query-source-timeout"),
        &with_sources(1),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, None);
    assert_eq!(measured.lower_bound, []);
}

#[test]
fn a_search_that_times_out_is_still_a_lower_bound_beside_a_presence_count() {
    let mut fake = source_fake(&[(5, false)]);
    fake.counts_scope = true;
    fake.rows = Box::new(|_, _| Err(timeout()));
    let measured = run_all(
        &fake,
        &Rig::new("rows-timeout-with-scope"),
        &with_scope_source(),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.lower_bound, [LowerBound::TimedOut]);
    // The presence count that answered is still read.
    assert_eq!(measured.source_events, Some(5));
}

/// A count of the tenant's default sources, as the planner asks it for a rule
/// that names none.
fn default_source_query() -> PlannedQuery {
    let mut query = scope_source_query();
    let PlannedRequest::Source(request) = &mut query.request else {
        unreachable!("a source query");
    };
    request.origin = opentide_connectors::backtest::SourceOrigin::TenantDefault;
    request.scope = Vec::new();
    query
}

fn with_default_source() -> Plan {
    let mut folded = folded_one(14);
    folded.queries.push(default_source_query());
    folded
}

#[test]
fn a_default_count_of_zero_is_zero_and_of_some_is_their_sum_for_a_backtester_that_reads_it() {
    for (answer, expected) in [((0, false), 0), ((9, false), 9)] {
        let mut fake = fake_of(THREE_DAYS);
        fake.counts_scope = true;
        fake.source = Box::new(move |_, request| {
            assert_eq!(
                request.origin,
                opentide_connectors::backtest::SourceOrigin::TenantDefault
            );
            Ok(SourceEvents {
                events: answer.0,
                partial: answer.1,
            })
        });
        let measured = run_all(
            &fake,
            &Rig::new("default-count"),
            &with_default_source(),
            None,
            &NoCache,
        )
        .unwrap();
        assert_eq!(measured.source_events, Some(expected));
        assert_eq!(fake.calls().2, 1);
    }
}

#[test]
fn a_default_count_is_not_sent_to_a_backtester_that_reads_no_default_and_stays_unknown() {
    let fake = source_fake(&[(0, false)]);
    assert!(!fake.counts_scope);
    let measured = run_all(
        &fake,
        &Rig::new("default-unserved"),
        &with_default_source(),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, None);
    assert_eq!(fake.calls().2, 0);
    assert_eq!(measured.alerts, 3);
}

#[test]
fn a_scope_count_with_events_is_their_sum() {
    let mut fake = source_fake(&[(12, false)]);
    fake.counts_scope = true;
    let measured = run_all(
        &fake,
        &Rig::new("scope-some"),
        &with_scope_source(),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, Some(12));
}

#[test]
fn a_scope_count_is_not_sent_to_a_backtester_that_reads_no_scope_and_stays_unknown() {
    // `source_fake` would answer 0 if it were asked: unknown, never 0.
    let fake = source_fake(&[(0, false)]);
    assert!(!fake.counts_scope);
    let measured = run_all(
        &fake,
        &Rig::new("scope-unserved"),
        &with_scope_source(),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, None);
    assert_eq!(fake.calls().2, 0);
    // The rest of the measurement is unaffected.
    assert_eq!(measured.alerts, 3);
}

#[test]
fn a_query_count_is_still_sent_to_a_backtester_that_reads_no_scope() {
    let fake = source_fake(&[(4, false)]);
    let measured = run_all(
        &fake,
        &Rig::new("query-source"),
        &with_sources(1),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, Some(4));
}

#[test]
fn a_partial_count_of_zero_is_unknown_and_never_no_data() {
    let fake = source_fake(&[(0, true)]);
    let measured = run_all(
        &fake,
        &Rig::new("source-cut-zero"),
        &with_sources(1),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, None);
}

#[test]
fn a_partial_count_above_zero_shows_data_is_present() {
    let fake = source_fake(&[(7, true)]);
    let measured = run_all(
        &fake,
        &Rig::new("source-cut-some"),
        &with_sources(1),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, Some(7));
}

#[test]
fn a_complete_count_of_zero_is_zero() {
    let fake = source_fake(&[(0, false)]);
    let measured = run_all(
        &fake,
        &Rig::new("source-zero"),
        &with_sources(1),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, Some(0));
}

#[test]
fn of_several_sources_one_cut_zero_beside_a_complete_zero_is_unknown_and_beside_events_is_their_sum()
 {
    let unknown = source_fake(&[(0, true), (0, false)]);
    let measured = run_all(
        &unknown,
        &Rig::new("source-two-zero"),
        &with_sources(2),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, None);
    let present = source_fake(&[(0, true), (5, false)]);
    let measured = run_all(
        &present,
        &Rig::new("source-two-some"),
        &with_sources(2),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, Some(5));
}

// ---- real gateway answers -------------------------------------------------

fn inconclusive(status: u16) -> ConnectorError {
    ConnectorError::inconclusive("elastic", "t", status, "answered", None)
}

/// A three-chunk native plan whose chunk 2 (index 1) fails with `error`.
fn chunk_two_fails(
    name: &str,
    error: fn() -> ConnectorError,
) -> (Result<Measurement, ExecError>, usize) {
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.native = Box::new(move |n, _| {
        if n == 1 {
            Err(error())
        } else {
            Ok(NativeAlerts {
                alerts: vec![Alert::new(ts("2026-11-21T10:00:00Z"))],
                ..NativeAlerts::default()
            })
        }
    });
    let mut three = native_plan(3);
    // Each chunk is asked its own window: all inside the plan's.
    for query in &mut three.queries {
        if let PlannedRequest::Native(request) = &mut query.request {
            request.window = TimeWindow {
                start: ts("2026-11-20T00:00:00Z"),
                end: ts("2026-12-04T00:00:00Z"),
            };
        }
    }
    let result = run_all(&fake, &Rig::on("elastic", name), &three, None, &NoCache);
    (result, fake.total())
}

#[test]
fn a_gateway_error_on_one_native_chunk_is_that_chunks_lower_bound_and_the_others_count() {
    for status in [502u16, 503, 504, 408] {
        let name = format!("native-gw-{status}");
        let (result, total) = match status {
            502 => chunk_two_fails(&name, || inconclusive(502)),
            503 => chunk_two_fails(&name, || inconclusive(503)),
            504 => chunk_two_fails(&name, || inconclusive(504)),
            _ => chunk_two_fails(&name, || inconclusive(408)),
        };
        let measured = result.unwrap();
        assert_eq!(measured.alerts, 2, "{status}: chunks 1 and 3 are kept");
        assert_eq!(measured.lower_bound, [LowerBound::TimedOut], "{status}");
        assert_eq!(total, 3, "{status}: chunk 3 is sent");
    }
}

#[test]
fn another_server_error_or_a_preview_with_warnings_is_partial_for_that_chunk_only() {
    for status in [500u16, 501, 599, 200] {
        let name = format!("native-5xx-{status}");
        let (result, total) = match status {
            500 => chunk_two_fails(&name, || inconclusive(500)),
            501 => chunk_two_fails(&name, || inconclusive(501)),
            599 => chunk_two_fails(&name, || inconclusive(599)),
            _ => chunk_two_fails(&name, || inconclusive(200)),
        };
        let measured = result.unwrap();
        assert_eq!(measured.alerts, 2, "{status}");
        assert_eq!(measured.lower_bound, [LowerBound::Partial], "{status}");
        assert_eq!(total, 3, "{status}");
    }
}

#[test]
fn a_429_is_still_the_quota_and_stops_the_sends() {
    let (result, total) = chunk_two_fails("native-429", || inconclusive(429));
    let measured = result.unwrap();
    assert_eq!(measured.alerts, 1);
    assert_eq!(measured.lower_bound, [LowerBound::QuotaExhausted]);
    assert_eq!(total, 2, "chunk 3 is not sent");
}

// ---- data presence, again --------------------------------------------------

#[test]
fn a_source_query_that_was_dropped_or_lost_leaves_data_presence_unsaid_even_beside_a_complete_zero()
{
    type Loss = fn() -> ConnectorError;
    let losses: [(&str, Loss); 3] = [
        ("refused", || {
            ConnectorError::refused("sentinel", "t", None, "no table", None)
        }),
        ("504", || inconclusive(504)),
        ("500", || inconclusive(500)),
    ];
    for (name, loss) in losses {
        let mut fake = fake_of(THREE_DAYS);
        fake.source = Box::new(move |n, _| {
            if n == 0 {
                Ok(SourceEvents {
                    events: 0,
                    partial: false,
                })
            } else {
                Err(loss())
            }
        });
        let measured = run_all(
            &fake,
            &Rig::new(&format!("source-lost-{name}")),
            &with_sources(2),
            None,
            &NoCache,
        )
        .unwrap();
        assert_eq!(measured.source_events, None, "{name}");
        assert_eq!(measured.alerts, 3, "{name}: the replay stands");
    }
}

#[test]
fn a_dropped_source_beside_events_still_shows_data_is_present() {
    let mut fake = fake_of(THREE_DAYS);
    fake.source = Box::new(|n, _| {
        if n == 0 {
            Ok(SourceEvents {
                events: 9,
                partial: false,
            })
        } else {
            Err(ConnectorError::refused(
                "sentinel", "t", None, "no table", None,
            ))
        }
    });
    let measured = run_all(
        &fake,
        &Rig::new("source-dropped-some"),
        &with_sources(2),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.source_events, Some(9));
}

// ---- retention is advisory ---------------------------------------------------

/// A backtester whose retention request answers `error`.
struct RetentionFails {
    inner: Fake,
    error: fn() -> ConnectorError,
}

impl opentide_connectors::backtest::Backtester for RetentionFails {
    fn limits(&self) -> Limits {
        self.inner.limits()
    }
    fn retention<'a>(
        &'a self,
        _cx: opentide_connectors::connector::TenantContext<'a>,
        _now: Timestamp,
        _sources: &'a [String],
    ) -> opentide_connectors::connector::BoxFuture<'a, Result<Option<Duration>, ConnectorError>>
    {
        Box::pin(async move { Err((self.error)()) })
    }
    fn rows<'a>(
        &'a self,
        cx: opentide_connectors::connector::TenantContext<'a>,
        request: &'a RowsRequest,
    ) -> opentide_connectors::connector::BoxFuture<'a, Result<Rows, ConnectorError>> {
        self.inner.rows(cx, request)
    }
    fn bins<'a>(
        &'a self,
        cx: opentide_connectors::connector::TenantContext<'a>,
        request: &'a BinsRequest,
    ) -> opentide_connectors::connector::BoxFuture<'a, Result<Bins, ConnectorError>> {
        self.inner.bins(cx, request)
    }
    fn source_events<'a>(
        &'a self,
        cx: opentide_connectors::connector::TenantContext<'a>,
        request: &'a SourceRequest,
    ) -> opentide_connectors::connector::BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
        self.inner.source_events(cx, request)
    }
    fn native<'a>(
        &'a self,
        cx: opentide_connectors::connector::TenantContext<'a>,
        request: &'a NativeRequest,
    ) -> opentide_connectors::connector::BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
        self.inner.native(cx, request)
    }
}

fn run_retention(name: &str, error: fn() -> ConnectorError) -> Result<Measurement, ExecError> {
    let backtester = RetentionFails {
        inner: fake_of(THREE_DAYS),
        error,
    };
    let extracted = extracted();
    let window = window();
    let input = ExecInput {
        now: Timestamp::now(),
        extracted: &extracted,
        window: &window,
        budget: None,
        cache: &NoCache,
        samples: 0,
    };
    let rig = Rig::new(name);
    tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(execute_with(
            &backtester,
            rig.cx(),
            &folded_one(14),
            input,
            &per_row,
        ))
}

#[test]
fn a_refused_or_lost_retention_request_means_no_clip_and_not_a_failed_run() {
    type Failure = fn() -> ConnectorError;
    let cases: [(&str, Failure); 3] = [
        ("refused", || {
            ConnectorError::refused("sentinel", "t", None, "no", None)
        }),
        ("504", || inconclusive(504)),
        ("500", || inconclusive(500)),
    ];
    for (name, error) in cases {
        let measured = run_retention(&format!("retention-{name}"), error).unwrap();
        assert_eq!(measured.alerts, 3, "{name}");
        assert_eq!(measured.window, window(), "{name}: not clipped");
        assert_eq!(measured.lower_bound, [], "{name}");
        // Said, not silent: a day before the data begins counts as quiet.
        assert_eq!(measured.notes, [Note::RetentionUnknown], "{name}");
        assert_eq!(
            measured.queries_sent, 1,
            "{name}: the retention request is not a search"
        );
    }
}

#[test]
fn a_refused_credential_on_the_retention_request_still_ends_the_run() {
    let error = run_retention("retention-auth", || {
        ConnectorError::authentication("sentinel", "t", None, "401")
    })
    .unwrap_err();
    assert_eq!(error.reason(), "credentials");
}

// ---- the fallback's sends --------------------------------------------------

#[test]
fn a_fallback_that_failed_still_counts_the_queries_it_sent() {
    let rig = Rig::new("fallback-sent");
    let mut fake = Fake::new(limits(1, None, 500_000));
    fake.rows = Box::new(|n, _| match n {
        0 => Ok(ok_rows(&[])),
        1..=3 => Ok(ok_rows(&["2026-11-20T10:00:00Z"])),
        // The fallback's first query is the one that fails.
        _ => Err(unreachable()),
    });
    let measured = run_with(
        &fake,
        &rig,
        &with_fallback(two_run_fallback()),
        None,
        &NoCache,
        &per_row,
    )
    .unwrap();
    assert_eq!(
        measured.queries_sent, 5,
        "the folded query, its checks, and the fallback's first"
    );
    assert_eq!(u32::try_from(fake.total()).unwrap(), measured.queries_sent);
}

// ---- the sources the rule names: `Backtester::scope` -------------------

const VIEW: &str = "#data_view:dv-1";

/// `plan` run with a rule whose block names `scope`.
fn run_scoped(
    fake: &Fake,
    rig: &Rig,
    plan: &Plan,
    scope: &[&str],
) -> Result<Measurement, ExecError> {
    run_scoped_with(fake, rig, plan, scope, &per_row)
}

fn run_scoped_with(
    fake: &Fake,
    rig: &Rig,
    plan: &Plan,
    scope: &[&str],
    simulator: &Simulator<'_>,
) -> Result<Measurement, ExecError> {
    let mut extracted = extracted();
    extracted.scope = scope.iter().map(|name| (*name).to_owned()).collect();
    let window = window();
    let input = ExecInput {
        now: Timestamp::now(),
        extracted: &extracted,
        window: &window,
        budget: None,
        cache: &NoCache,
        samples: 0,
    };
    tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(execute_with(fake, rig.cx(), plan, input, simulator))
}

fn folded_rows_plan() -> Plan {
    plan(
        PlanKind::Folded,
        Fidelity::Replayed,
        vec![
            rows_query("2026-11-20T00:00:00Z", "2026-12-04T00:00:00Z", None),
            source_query(),
        ],
    )
}

#[test]
fn a_scope_the_platform_cannot_replay_sends_no_search_and_is_unsupported() {
    for why in [
        UnsupportedScope::DataViewRuntimeFields,
        UnsupportedScope::DataViewUnreadable,
    ] {
        let mut fake = fake_of(THREE_DAYS);
        fake.scope = Box::new(move |_| Ok(Err(why)));
        let rig = Rig::new("scope-unsupported");
        let error = run_all_scoped(&fake, &rig, &[VIEW]).unwrap_err();
        // Neither `unreachable`'s `Rejected` nor the tenant's error: the status
        // is `unsupported`, with the reason's fixed word.
        assert!(
            matches!(&error, ExecError::Unsupported(found) if *found == why),
            "{error:?}"
        );
        assert_eq!(error.reason(), why.as_str());
        assert_eq!(error.to_string(), why.text());
        // Only the scope was asked: no retention, no search.
        assert_eq!(*fake.asked.lock().unwrap(), ["scope"]);
        assert_eq!(fake.total(), 0);
    }
}

fn run_all_scoped(fake: &Fake, rig: &Rig, scope: &[&str]) -> Result<Measurement, ExecError> {
    run_scoped(fake, rig, &folded_rows_plan(), scope)
}

#[test]
fn the_fixed_words_of_an_unsupported_scope_are_these() {
    assert_eq!(
        UnsupportedScope::DataViewUnreadable.as_str(),
        "data_view_unreadable"
    );
    assert_eq!(
        UnsupportedScope::DataViewRuntimeFields.as_str(),
        "data_view_runtime_fields"
    );
    assert_ne!(
        UnsupportedScope::DataViewUnreadable.text(),
        UnsupportedScope::DataViewRuntimeFields.text()
    );
}

#[test]
fn the_searches_carry_the_scope_the_platform_resolved() {
    let seen = std::sync::Arc::new(std::sync::Mutex::new(Vec::<Vec<String>>::new()));
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.scope = Box::new(|scope| {
        assert_eq!(scope, [VIEW]);
        Ok(Ok(vec!["logs-*".to_owned(), "b-*".to_owned()]))
    });
    let rows_seen = seen.clone();
    fake.rows = Box::new(move |_, request| {
        rows_seen.lock().unwrap().push(request.scope.clone());
        Ok(ok_rows(THREE_DAYS))
    });
    let source_seen = seen.clone();
    fake.source = Box::new(move |_, request| {
        source_seen.lock().unwrap().push(request.scope.clone());
        Ok(SourceEvents {
            events: 5,
            partial: false,
        })
    });
    let rig = Rig::new("scope-resolved");
    let measured = run_all_scoped(&fake, &rig, &[VIEW]).unwrap();
    assert_eq!(measured.alerts, 3);
    // Asked once, before the searches, and every request carries the result.
    assert_eq!(fake.asked.lock().unwrap().first().copied(), Some("scope"));
    assert_eq!(
        fake.asked
            .lock()
            .unwrap()
            .iter()
            .filter(|kind| **kind == "scope")
            .count(),
        1
    );
    let want = vec!["logs-*".to_owned(), "b-*".to_owned()];
    assert_eq!(*seen.lock().unwrap(), [want.clone(), want]);
}

#[test]
fn a_rule_that_names_no_scope_resolves_nothing() {
    let fake = fake_of(THREE_DAYS);
    let rig = Rig::new("scope-none");
    run_all_scoped(&fake, &rig, &[]).unwrap();
    assert!(!fake.asked.lock().unwrap().contains(&"scope"));
}

#[test]
fn a_native_plan_never_resolves_a_scope() {
    // The preview runs the rule as deployed, data view and all.
    let fake = native_fake(|_| NativeAlerts::default());
    let rig = Rig::new("scope-native");
    run_scoped(&fake, &rig, &native_plan(1), &[VIEW]).unwrap();
    assert!(!fake.asked.lock().unwrap().contains(&"scope"));
    assert_eq!(fake.calls().3, 1);
}

#[test]
fn a_tenants_error_resolving_the_scope_is_the_tenants_and_sends_no_search() {
    let mut fake = fake_of(THREE_DAYS);
    fake.scope = Box::new(|_| {
        Err(ConnectorError::MissingCredential {
            platform: "elastic".into(),
            tenant: "scope-credential".into(),
            key: "api_key".into(),
            variable: "ELASTIC_API_KEY".into(),
        })
    });
    let rig = Rig::new("scope-credential");
    let error = run_all_scoped(&fake, &rig, &[VIEW]).unwrap_err();
    assert!(
        matches!(
            &error,
            ExecError::Connector(ConnectorError::MissingCredential { .. })
        ),
        "{error:?}"
    );
    assert_eq!(*fake.asked.lock().unwrap(), ["scope"]);
}

/// A scope read that did not answer is mapped as a search that did not, and no
/// search goes without its sources.
#[test]
fn a_scope_read_that_did_not_answer_sends_no_search() {
    for (status, bound) in [
        (429, LowerBound::QuotaExhausted),
        (503, LowerBound::TimedOut),
        (504, LowerBound::TimedOut),
    ] {
        let mut fake = fake_of(THREE_DAYS);
        fake.scope = Box::new(move |_| Err(inconclusive(status)));
        let rig = Rig::new("scope-lost");
        let measured = run_all_scoped(&fake, &rig, &[VIEW]).unwrap();
        assert!(
            measured.lower_bound.contains(&bound),
            "{status}: {measured:?}"
        );
        assert_eq!(measured.queries_sent, 0, "{status}");
        assert_eq!(*fake.asked.lock().unwrap(), ["scope"], "{status}");
    }
    // A server error on the read is the tenant's, not a fact about the rule:
    // it halts the execution with the error, and nothing is searched.
    let mut fake = fake_of(THREE_DAYS);
    fake.scope = Box::new(|_| Err(inconclusive(500)));
    let rig = Rig::new("scope-server-error");
    let error = run_all_scoped(&fake, &rig, &[VIEW]).unwrap_err();
    assert!(
        matches!(
            &error,
            ExecError::Connector(ConnectorError::Inconclusive { status: 500, .. })
        ),
        "{error:?}"
    );
    assert_eq!(error.reason(), "server_error");
    assert_eq!(*fake.asked.lock().unwrap(), ["scope"]);
}

#[test]
fn the_scope_read_is_not_a_search_and_is_not_counted() {
    let mut fake = fake_of(THREE_DAYS);
    fake.scope = Box::new(|_| Ok(Ok(vec!["logs-*".to_owned()])));
    let rig = Rig::new("scope-not-counted");
    let measured = run_all_scoped(&fake, &rig, &[VIEW]).unwrap();
    // The folded plan's two searches (rows, source count): not the scope read.
    assert_eq!(measured.queries_sent, 2);
    assert_eq!(fake.asked.lock().unwrap().len(), 3);
}

#[test]
fn a_resolved_scope_reaches_a_bins_request_too() {
    let seen = std::sync::Arc::new(std::sync::Mutex::new(Vec::<Vec<String>>::new()));
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.scope = Box::new(|_| Ok(Ok(vec!["logs-*".to_owned()])));
    let recorded = seen.clone();
    fake.bins = Box::new(move |_, request| {
        recorded.lock().unwrap().push(request.scope.clone());
        Ok(Bins::default())
    });
    let rig = Rig::new("scope-bins");
    let bins = plan(
        PlanKind::Estimate,
        Fidelity::Estimated,
        vec![PlannedQuery {
            request: PlannedRequest::Bins(BinsRequest {
                scope: Vec::new(),
                text: "a:b".into(),
                language: LanguageId::Lucene,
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
    run_scoped(&fake, &rig, &bins, &[VIEW]).unwrap();
    assert_eq!(*seen.lock().unwrap(), [vec!["logs-*".to_owned()]]);
}

/// The self-check's fallback is the same execution: the sources are read once
/// and each of its searches carries them.
#[test]
fn the_fallback_reuses_the_resolved_scope_and_reads_it_once() {
    let seen = std::sync::Arc::new(std::sync::Mutex::new(Vec::<Vec<String>>::new()));
    let mut fake = disagreeing_fake();
    fake.scope = Box::new(|_| Ok(Ok(vec!["logs-*".to_owned()])));
    let inner = std::mem::replace(&mut fake.rows, Box::new(|_, _| unreachable!()));
    let recorded = seen.clone();
    fake.rows = Box::new(move |n, request| {
        recorded.lock().unwrap().push(request.scope.clone());
        inner(n, request)
    });
    let rig = Rig::new("scope-fallback");
    let measured = run_scoped_with(
        &fake,
        &rig,
        &with_fallback(two_run_fallback()),
        &[VIEW],
        &at_run_time,
    )
    .unwrap();
    assert_eq!(measured.plan, Some(PlanKind::RunByRun), "the fallback ran");
    assert_eq!(
        fake.asked
            .lock()
            .unwrap()
            .iter()
            .filter(|kind| **kind == "scope")
            .count(),
        1
    );
    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), 6, "{seen:?}");
    assert!(seen.iter().all(|scope| *scope == ["logs-*"]), "{seen:?}");
}

/// A scope read creates no job, so the executor's wait for what a backtester
/// left running finds nothing, and a failure of the read is never wrapped as
/// `JobMayRemain`.
#[test]
fn a_failed_scope_read_is_never_a_job_that_may_remain() {
    let mut fake = fake_of(THREE_DAYS);
    fake.scope = Box::new(|_| Err(inconclusive(500)));
    let rig = Rig::new("scope-no-job");
    let error = run_all_scoped(&fake, &rig, &[VIEW]).unwrap_err();
    assert!(!error.job_may_remain(), "{error:?}");
    assert!(matches!(error, ExecError::Connector(_)), "{error:?}");
    assert_eq!(fake.settled(), 1, "the run settled and found nothing");

    let mut fake = fake_of(THREE_DAYS);
    fake.scope = Box::new(|_| Ok(Err(UnsupportedScope::DataViewRuntimeFields)));
    let rig = Rig::new("scope-no-job-unsupported");
    let error = run_all_scoped(&fake, &rig, &[VIEW]).unwrap_err();
    assert!(!error.job_may_remain(), "{error:?}");
    assert!(matches!(error, ExecError::Unsupported(_)), "{error:?}");
}

/// Were a job's wrapper ever to form around it, the cause is still the
/// unsupported scope, and the reason the fixed word.
#[test]
fn the_cause_of_a_wrapped_unsupported_scope_is_the_scope() {
    let why = UnsupportedScope::DataViewUnreadable;
    let wrapped = ExecError::JobMayRemain {
        error: Box::new(ExecError::Unsupported(why)),
        jobs: vec!["a job".to_owned()],
    };
    assert!(wrapped.job_may_remain());
    assert!(matches!(wrapped.cause(), ExecError::Unsupported(found) if *found == why));
    assert_eq!(wrapped.reason(), why.as_str());
}

// ---- retention is read once, through the tenant's places ----------------------

fn on_paused_clock<T>(work: impl std::future::Future<Output = T>) -> T {
    tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(work)
}

/// `read_retention` sends one request and answers what the tenant said, and a
/// tenant that cannot say is `Ok(None)`.
#[test]
fn retention_is_read_with_one_request() {
    let mut fake = fake_of(THREE_DAYS);
    fake.retention = Some(Duration::from_hours(24 * 5));
    let rig = Rig::new("read-retention");
    let read = on_paused_clock(read_retention(&fake, rig.cx(), Timestamp::now(), None, &[]));
    assert_eq!(read, Ok(Some(Duration::from_hours(24 * 5))));
    assert_eq!(fake.retention_calls.load(Ordering::SeqCst), 1);
    let mut silent = fake_of(THREE_DAYS);
    silent.retention = None;
    let rig = Rig::new("read-retention-none");
    assert_eq!(
        on_paused_clock(read_retention(
            &silent,
            rig.cx(),
            Timestamp::now(),
            None,
            &[]
        )),
        Ok(None)
    );
}

/// A refused, lost or rate-limited request is `Err`: the retention is unknown
/// and the caller measures the rule all the same.
#[test]
fn a_retention_that_fails_is_unknown() {
    for (name, error) in [
        (
            "refused",
            (|| ConnectorError::refused("sentinel", "t", None, "no", None))
                as fn() -> ConnectorError,
        ),
        ("429", || inconclusive(429)),
        ("500", || inconclusive(500)),
    ] {
        let backtester = RetentionFails {
            inner: fake_of(THREE_DAYS),
            error,
        };
        let rig = Rig::new(&format!("read-retention-{name}"));
        assert_eq!(
            on_paused_clock(read_retention(
                &backtester,
                rig.cx(),
                Timestamp::now(),
                None,
                &[]
            )),
            Err(RetentionUnknown),
            "{name}"
        );
    }
}

/// A request that cannot go before the budget runs out is `Err`, not a hang.
#[test]
fn a_retention_read_after_the_deadline_is_not_sent() {
    let fake = fake_of(THREE_DAYS);
    let rig = Rig::new("read-retention-late");
    let read = on_paused_clock(read_retention(
        &fake,
        rig.cx(),
        Timestamp::now(),
        Some(Duration::ZERO),
        &[],
    ));
    assert_eq!(read, Err(RetentionUnknown));
    assert_eq!(fake.retention_calls.load(Ordering::SeqCst), 0);
}

/// With the retention given, the execution asks the tenant no retention
/// request of its own, and clips the window where the data begins as it does
/// with one it asked for.
#[test]
fn an_execution_given_the_retention_does_not_ask_again() {
    let extracted = extracted();
    let window = window();
    let input = || ExecInput {
        now: Timestamp::now(),
        extracted: &extracted,
        window: &window,
        budget: None,
        cache: &NoCache,
        samples: 0,
    };
    let asked = fake_of(THREE_DAYS);
    let rig = Rig::new("known-asked");
    let measured = on_paused_clock(execute_with(
        &asked,
        rig.cx(),
        &folded_one(14),
        input(),
        &per_row,
    ))
    .unwrap();
    assert_eq!(asked.retention_calls.load(Ordering::SeqCst), 1);

    let mut known = fake_of(THREE_DAYS);
    known.retention = Some(Duration::from_hours(24 * 5));
    let rig = Rig::new("known-given");
    let given = on_paused_clock(execute_known(
        &known,
        rig.cx(),
        &folded_one(14),
        input(),
        None,
    ))
    .unwrap();
    assert_eq!(known.retention_calls.load(Ordering::SeqCst), 0, "not asked");
    // Unknown, so not clipped, as with a tenant that cannot say.
    assert_eq!(given.window, measured.window);
    assert_eq!(given.queries_sent, measured.queries_sent);
    // A known retention clips the window like one the tenant answered.
    let rig = Rig::new("known-clip");
    let clipped = on_paused_clock(execute_known(
        &known,
        rig.cx(),
        &folded_one(14),
        input(),
        Some(Duration::from_hours(24 * 5)),
    ))
    .unwrap();
    assert_eq!(known.retention_calls.load(Ordering::SeqCst), 0);
    assert_ne!(clipped.window, window, "clipped to where the data begins");
}

/// The data starts the retention before the caller's `now`, whatever the clock
/// says: the same execution gives the same window on any day (#5006).
#[test]
fn the_retention_is_counted_back_from_the_callers_now() {
    let extracted = extracted();
    let window = window();
    // Data from 23:00 on 29 November: the first run that has its whole day of it
    // reads the 30th, and runs on 1 December.
    for (name, now, from) in [
        ("within", "2026-12-04T01:00:00Z", window.from),
        (
            "clipped",
            "2026-12-14T00:00:00Z",
            ts("2026-12-01T00:00:00Z"),
        ),
    ] {
        let mut fake = fake_of(THREE_DAYS);
        fake.retention = Some(Duration::from_hours(24 * 14 + 1));
        let rig = Rig::new("callers-now");
        let input = ExecInput {
            now: ts(now),
            extracted: &extracted,
            window: &window,
            budget: None,
            cache: &NoCache,
            samples: 0,
        };
        let measured = on_paused_clock(execute_with(
            &fake,
            rig.cx(),
            &folded_one(14),
            input,
            &per_row,
        ))
        .unwrap();
        assert_eq!(
            measured.window,
            Window {
                from,
                to: window.to
            },
            "{name}"
        );
    }
}

#[test]
fn a_retention_the_block_names_is_known_when_the_tenants_read_fails_and_says_nothing() {
    // A block that states its own retention (Defender's 30 days for its XDR
    // tables) has one whatever the tenant answers: the read that fails, or
    // that the command passes as `None`, is no reason to say it is unknown.
    let mut own = extracted();
    own.retention = Some(Duration::from_hours(24 * 3650));
    let window = window();
    let input = || ExecInput {
        now: Timestamp::now(),
        extracted: &own,
        window: &window,
        budget: None,
        cache: &NoCache,
        samples: 0,
    };
    let failing = RetentionFails {
        inner: fake_of(THREE_DAYS),
        error: || ConnectorError::refused("sentinel", "t", None, "no", None),
    };
    let asked = on_paused_clock(execute_with(
        &failing,
        Rig::new("own-retention-asked").cx(),
        &folded_one(14),
        input(),
        &per_row,
    ))
    .unwrap();
    assert_eq!(asked.notes, [], "the tenant refused, the block knows");
    let fake = fake_of(THREE_DAYS);
    let known = on_paused_clock(execute_known(
        &fake,
        Rig::new("own-retention-known").cx(),
        &folded_one(14),
        input(),
        None,
    ))
    .unwrap();
    assert_eq!(known.notes, [], "the command read nothing, the block knows");
}

/// `execute_known` of the folded plan with `retention` as the command reads it.
fn run_known(name: &str, retention: Option<Duration>) -> Measurement {
    let extracted = extracted();
    let window = window();
    let fake = fake_of(THREE_DAYS);
    on_paused_clock(execute_known(
        &fake,
        Rig::new(name).cx(),
        &folded_one(14),
        ExecInput {
            now: Timestamp::now(),
            extracted: &extracted,
            window: &window,
            budget: None,
            cache: &NoCache,
            samples: 0,
        },
        retention,
    ))
    .unwrap()
}

#[test]
fn a_retention_that_could_not_be_read_is_a_note_and_a_known_one_is_not() {
    // The command reads the retention before it executes: an unknown one is
    // `None`, whether the tenant refused it, answered it partly (Splunk's
    // `WARN` that `rest` ran on the local instance only) or cannot say.
    let unknown = run_known("retention-unknown", None);
    assert_eq!(unknown.notes, [Note::RetentionUnknown]);
    assert_eq!(unknown.window, window(), "nothing was clipped");
    assert_eq!(unknown.lower_bound, [], "a note, never a lower bound");
    let known = run_known("retention-known", Some(Duration::from_hours(24 * 3650)));
    assert_eq!(known.notes, []);
    // A tenant that is asked and says nothing is unknown too.
    let mut silent = fake_of(THREE_DAYS);
    silent.retention = None;
    let extracted = extracted();
    let window = window();
    let asked = on_paused_clock(execute_with(
        &silent,
        Rig::new("retention-silent").cx(),
        &folded_one(14),
        ExecInput {
            now: Timestamp::now(),
            extracted: &extracted,
            window: &window,
            budget: None,
            cache: &NoCache,
            samples: 0,
        },
        &per_row,
    ))
    .unwrap();
    assert_eq!(asked.notes, [Note::RetentionUnknown]);
}

// ---- --samples: the top grouping values ---------------------------------

/// One alert per row, keyed by the row's hour of the day: `h10`, `h11`.
fn keyed(
    model: &AlertModel,
    runs: &[Run],
    rows: &[Observation],
    window: &Window,
) -> Result<Simulated, SimError> {
    let mut simulated = per_row(model, runs, rows, window)?;
    for alert in &mut simulated.alerts {
        alert.key = vec![format!(
            "h{:02}",
            alert.at.as_second().div_euclid(3_600) % 24
        )];
    }
    Ok(simulated)
}

fn run_samples(
    fake: &Fake,
    rig: &Rig,
    plan: &Plan,
    cache: &dyn Cache,
    samples: u32,
) -> Measurement {
    let extracted = extracted();
    let window = window();
    let input = ExecInput {
        now: Timestamp::now(),
        extracted: &extracted,
        window: &window,
        budget: None,
        cache,
        samples,
    };
    tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(execute_with(fake, rig.cx(), plan, input, &keyed))
        .unwrap()
}

fn pairs(measured: &Measurement) -> Vec<(String, u64)> {
    measured
        .samples
        .iter()
        .map(|sample| (sample.key.join("/"), sample.alerts))
        .collect()
}

const GROUPED: &[&str] = &[
    "2026-11-21T10:00:00Z",
    "2026-11-22T10:00:00Z",
    "2026-11-23T10:00:00Z",
    "2026-11-21T09:00:00Z",
    "2026-11-22T09:00:00Z",
    "2026-11-21T11:00:00Z",
    "2026-11-21T08:00:00Z",
];

#[test]
fn the_folded_replay_returns_the_top_grouping_values_with_ties_broken_by_value() {
    let fake = fake_of(GROUPED);
    let rig = Rig::new("samples-folded");
    let measured = run_samples(&fake, &rig, &folded_one(14), &NoCache, 3);
    // h10 three alerts, h09 two, then h08 and h11 tie on one: h08 sorts first.
    assert_eq!(
        pairs(&measured),
        [("h10".into(), 3), ("h09".into(), 2), ("h08".into(), 1)]
    );
    assert_eq!(measured.samples_asked, 3);
    assert_eq!(measured.alerts, 7);
}

#[test]
fn a_run_by_run_plan_returns_the_same_tallies() {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.rows = Box::new(|n, _| {
        Ok(match n {
            0 => ok_rows(&["2026-11-20T10:00:00Z", "2026-11-20T09:00:00Z"]),
            _ => ok_rows(&["2026-11-21T10:00:00Z", "2026-11-21T11:00:00Z"]),
        })
    });
    let rig = Rig::new("samples-per-run");
    let mut per_run = plan(
        PlanKind::RunByRun,
        Fidelity::Replayed,
        vec![
            rows_query("2026-11-20T00:00:00Z", "2026-11-21T00:00:00Z", Some((0, 0))),
            rows_query("2026-11-21T00:00:00Z", "2026-11-22T00:00:00Z", Some((0, 1))),
        ],
    );
    per_run.phases[0].runs = daily_runs(2);
    let measured = run_samples(&fake, &rig, &per_run, &NoCache, 10);
    assert_eq!(
        pairs(&measured),
        [("h10".into(), 2), ("h09".into(), 1), ("h11".into(), 1)]
    );
}

#[test]
fn a_sampled_replay_keeps_no_grouping_values_however_many_were_asked() {
    // It saw only some of the runs: its keys would be the sample's, not the
    // tenant's.
    let rig = Rig::new("samples-sampled");
    let measured = run_samples(&sampled_fake(), &rig, &sampled_plan(), &NoCache, 5);
    assert_eq!(measured.samples, []);
    assert_eq!(measured.samples_asked, 5);
}

#[test]
fn no_samples_asked_means_none_kept() {
    let fake = fake_of(GROUPED);
    let rig = Rig::new("samples-none");
    let measured = run_samples(&fake, &rig, &folded_one(14), &NoCache, 0);
    assert_eq!(measured.samples, []);
    assert_eq!(measured.samples_asked, 0);
}

#[test]
fn a_cached_measurement_taken_without_samples_does_not_answer_a_samples_request() {
    let fake = fake_of(GROUPED);
    let cache = MemoryCache::new();
    let rig = Rig::new("samples-cache-miss");
    let folded = folded_one(14);
    let first = run_samples(&fake, &rig, &folded, &cache, 0);
    assert_eq!(first.samples, []);
    // A miss, not an empty list: the backtester is asked again.
    let second = run_samples(&fake, &rig, &folded, &cache, 2);
    assert_eq!(fake.total(), 2);
    assert_eq!(second.queries_sent, 1);
    assert_eq!(pairs(&second), [("h10".into(), 3), ("h09".into(), 2)]);
}

#[test]
fn a_cached_measurement_with_enough_samples_answers_a_smaller_request() {
    let fake = fake_of(GROUPED);
    let cache = MemoryCache::new();
    let rig = Rig::new("samples-cache-hit");
    let folded = folded_one(14);
    run_samples(&fake, &rig, &folded, &cache, 3);
    let smaller = run_samples(&fake, &rig, &folded, &cache, 1);
    assert_eq!(fake.total(), 1);
    assert_eq!(smaller.queries_sent, 0);
    assert_eq!(pairs(&smaller), [("h10".into(), 3)]);
    assert_eq!(smaller.samples_asked, 1);
    // And a request for more than was kept is a miss again.
    run_samples(&fake, &rig, &folded, &cache, 5);
    assert_eq!(fake.total(), 2);
    // A request for none drops the list.
    let none = run_samples(&fake, &rig, &folded, &cache, 0);
    assert_eq!(none.samples, []);
}

#[test]
fn a_complete_list_answers_a_larger_request_and_a_cut_one_does_not() {
    let fake = fake_of(GROUPED);
    let cache = MemoryCache::new();
    let rig = Rig::new("samples-complete");
    let folded = folded_one(14);
    // Asked for 10, the rows hold 4 keys: the list is complete.
    let first = run_samples(&fake, &rig, &folded, &cache, 10);
    assert_eq!(first.samples.len(), 4);
    let larger = run_samples(&fake, &rig, &folded, &cache, 20);
    assert_eq!(fake.total(), 1);
    assert_eq!(larger.queries_sent, 0);
    assert_eq!(larger.samples.len(), 4);
    // Asked for 2 of 4, the list was cut: it does not answer 3.
    let cut = MemoryCache::new();
    run_samples(&fake, &rig, &folded, &cut, 2);
    assert_eq!(fake.total(), 2);
    run_samples(&fake, &rig, &folded, &cut, 3);
    assert_eq!(fake.total(), 3);
}

#[test]
fn a_measurement_knows_whether_the_alert_model_groups() {
    let fake = fake_of(GROUPED);
    let rig = Rig::new("samples-grouped");
    assert!(!run_samples(&fake, &rig, &folded_one(14), &NoCache, 1).grouped);
    let mut grouped = extracted();
    grouped.model.group_by = vec!["Account".into()];
    let window = window();
    let input = ExecInput {
        now: Timestamp::now(),
        extracted: &grouped,
        window: &window,
        budget: None,
        cache: &NoCache,
        samples: 1,
    };
    let measured = tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(execute_with(
            &fake,
            rig.cx(),
            &folded_one(14),
            input,
            &keyed,
        ))
        .unwrap();
    assert!(measured.grouped);
}

#[test]
fn a_suppression_column_does_not_make_a_measurement_grouped() {
    // The alerts of a model whose only column is its suppression's (Splunk's
    // `trigger.throttling.fields`) carry no key, so `--samples` has none to give and
    // the command warns "not grouped by a column":
    // it must say so rather than read as grouped with an empty list.
    let fake = fake_of(GROUPED);
    let rig = Rig::new("samples-suppressed");
    let mut throttled = extracted();
    throttled.model.suppression = Some(Suppression {
        duration: Duration::from_hours(1),
        group_by: vec!["Account".into()],
    });
    assert_eq!(throttled.model.columns(), ["Account"]);
    let window = window();
    let measured = tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .start_paused(true)
        .build()
        .unwrap()
        .block_on(execute_with(
            &fake,
            rig.cx(),
            &folded_one(14),
            ExecInput {
                now: Timestamp::now(),
                extracted: &throttled,
                window: &window,
                budget: None,
                cache: &NoCache,
                samples: 1,
            },
            &keyed,
        ))
        .unwrap();
    assert!(!measured.grouped);
}

// ---- retention is asked for the rule's own sources ----------------------------

/// A source count over `names`.
fn source_over(names: &[&str]) -> PlannedQuery {
    let mut query = source_query();
    let PlannedRequest::Source(request) = &mut query.request else {
        unreachable!("a source query");
    };
    request.filter = SourceFilter::new(names.iter().copied(), "x | stats count");
    query
}

#[test]
fn the_retention_sources_are_the_plans_own_each_once_in_order() {
    use opentide_connectors::backtest::exec::retention_sources;
    // none: the plan reads no source the backtest can name
    assert!(retention_sources(&folded_one(14)).is_empty());
    let mut plan = folded_one(14);
    plan.queries.push(source_over(&["main", "web"]));
    plan.queries.push(source_over(&["web", "win"]));
    assert_eq!(retention_sources(&plan), ["main", "web", "win"]);
}

/// A platform whose block names the source (Graylog's `streams`, Elastic's
/// `index`) is asked for those names; a rule that reads the tenant's default
/// asks for the whole tenant's, and a query's own retention names win.
#[test]
fn a_block_scope_is_the_retention_source_and_the_tenants_default_is_not() {
    use opentide_connectors::backtest::SourceOrigin;
    use opentide_connectors::backtest::exec::retention_sources;
    let scoped = |origin: SourceOrigin, scope: &[&str], filter: SourceFilter| {
        let mut query = source_query();
        let PlannedRequest::Source(request) = &mut query.request else {
            unreachable!("a source query");
        };
        request.origin = origin;
        request.scope = scope.iter().map(|name| (*name).to_owned()).collect();
        request.filter = filter;
        query
    };
    let nothing = || SourceFilter::default().with_retention(None);
    let mut plan = folded_one(14);
    plan.queries
        .push(scoped(SourceOrigin::Scope, &["web", "auth"], nothing()));
    plan.queries
        .push(scoped(SourceOrigin::Scope, &["auth", "dns"], nothing()));
    assert_eq!(retention_sources(&plan), ["web", "auth", "dns"]);
    // The tenant's default names nothing: the whole tenant's.
    let mut plan = folded_one(14);
    plan.queries
        .push(scoped(SourceOrigin::TenantDefault, &[], nothing()));
    assert!(retention_sources(&plan).is_empty());
    // A scope that is empty names nothing either.
    let mut plan = folded_one(14);
    plan.queries
        .push(scoped(SourceOrigin::Scope, &[], nothing()));
    assert!(retention_sources(&plan).is_empty());
    // A scope beside a query that names its own sources is not what it
    // reads: no names, the whole tenant's.
    let mut plan = folded_one(14);
    plan.queries
        .push(scoped(SourceOrigin::Query, &["web"], nothing()));
    assert!(retention_sources(&plan).is_empty());
    // A query's own names beat the block's scope.
    let mut plan = folded_one(14);
    plan.queries.push(scoped(
        SourceOrigin::Scope,
        &["web"],
        SourceFilter::new(["main"], "x"),
    ));
    assert_eq!(retention_sources(&plan), ["main"]);
    // One query of two that names none leaves the whole tenant's.
    let mut plan = folded_one(14);
    plan.queries
        .push(scoped(SourceOrigin::Scope, &["web"], nothing()));
    plan.queries
        .push(scoped(SourceOrigin::TenantDefault, &[], nothing()));
    assert!(retention_sources(&plan).is_empty());
}

#[test]
fn a_query_with_no_retention_name_leaves_the_whole_tenants_retention() {
    use opentide_connectors::backtest::exec::retention_sources;
    let mut plan = folded_one(14);
    plan.queries.push(source_over(&["main"]));
    let mut by_sourcetype = source_over(&["syslog"]);
    let PlannedRequest::Source(request) = &mut by_sourcetype.request else {
        unreachable!("a source query");
    };
    request.filter = request.filter.clone().with_retention(None);
    plan.queries.push(by_sourcetype);
    // one query of two names no index: no index narrows the answer
    assert!(retention_sources(&plan).is_empty());
}

/// A correlation's sub-query that sends no source request reads something
/// the retention names do not cover; one whose own source request names them
/// is covered.
#[test]
fn a_sub_query_without_a_source_request_leaves_the_whole_tenants_retention() {
    use opentide_connectors::backtest::exec::retention_sources;
    let labelled = |mut query: PlannedQuery, label: &str| {
        query.label = Some(label.to_owned());
        query
    };
    let rows = || folded_one(14).queries.remove(0);
    let mut plan = folded_one(14);
    plan.queries = vec![labelled(source_over(&["main"]), "a"), labelled(rows(), "b")];
    assert!(retention_sources(&plan).is_empty());
    // The same sub-query with a source request of its own is covered.
    plan.queries = vec![labelled(source_over(&["main"]), "a"), labelled(rows(), "a")];
    assert_eq!(retention_sources(&plan), ["main"]);
}

/// The executor asks the tenant's retention for the sources of the plan, not
/// for the whole tenant.
#[test]
fn the_executor_asks_retention_for_the_plans_sources() {
    let mut plan = folded_one(14);
    plan.queries.push(source_over(&["main", "web"]));
    let mut fake = source_fake(&[(5, false)]);
    fake.retention = Some(Duration::from_hours(24 * 30));
    run_all(&fake, &Rig::new("retention-sources"), &plan, None, &NoCache).unwrap();
    assert_eq!(
        *fake.retention_asked.lock().unwrap(),
        vec![vec!["main".to_owned(), "web".to_owned()]]
    );
}

/// The notes of a 14-day folded run whose source count names `sources`, on a
/// tenant that keeps 5 days of everything but `long` (90 days).
fn notes_of_a_run_reading(sources: &[&str]) -> Vec<Note> {
    let now = Timestamp::now();
    let window = Window::ending_before(now, 14);
    let mut fake = source_fake(&[(5, false)]);
    fake.retention = Some(Duration::from_hours(24 * 5));
    fake.retention_by_source = vec![
        ("long".to_owned(), Duration::from_hours(24 * 90)),
        ("short".to_owned(), Duration::from_hours(24 * 5)),
    ];
    let mut folded = folded_one(14);
    if !sources.is_empty() {
        folded.queries.push(source_over(sources));
    }
    folded.phases[0].runs = (0..14)
        .map(|day| {
            let from = window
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
    let rig = Rig::new("clipped-by-sources");
    let input = ExecInput {
        now: Timestamp::now(),
        extracted: &extracted,
        window: &window,
        budget: None,
        cache: &NoCache,
        samples: 0,
    };
    on_paused_clock(execute_with(&fake, rig.cx(), &folded, input, &per_row))
        .unwrap()
        .notes
}

/// A rule that reads only a long-retention source is not `clipped` by a short
/// one; one that reads the short one, or none it can name, is.
#[test]
fn a_rule_reading_only_a_long_retention_source_is_not_clipped_by_a_short_one() {
    assert_eq!(notes_of_a_run_reading(&["long"]), []);
    assert_eq!(notes_of_a_run_reading(&["short"]), [Note::Clipped]);
    assert_eq!(notes_of_a_run_reading(&["long", "short"]), [Note::Clipped]);
    // no source it can name: the tenant's own (the shortest), as before
    assert_eq!(notes_of_a_run_reading(&[]), [Note::Clipped]);
}

// ---- a native plan the tenant forbids (spec 1.9) ------------------------

/// A native plan whose replay is `fallback`, the plan the rule has without the
/// platform's own engine.
fn native_with_replay(fallback: Option<Plan>) -> Plan {
    let mut native = native_plan(1);
    native.fallback = fallback.map(Box::new);
    native
}

fn forbidding(fake: &mut Fake) {
    fake.native = Box::new(|_, _| {
        Err(ConnectorError::forbidden(
            "elastic",
            "prod",
            "Elastic refused the credential for the rule preview on prod (HTTP 403)",
        ))
    });
}

#[test]
fn a_preview_the_tenant_forbids_is_replayed_where_the_rule_has_a_replay() {
    let mut fake = fake_of(THREE_DAYS);
    forbidding(&mut fake);
    let rig = Rig::new("forbidden-replay");
    let measured = run_all(
        &fake,
        &rig,
        &native_with_replay(Some(folded_one(14))),
        None,
        &NoCache,
    )
    .unwrap();
    // The replay's own answer, labelled as the replay it is.
    assert_eq!(measured.plan, Some(PlanKind::Folded));
    assert_eq!(measured.fidelity, Some(Fidelity::Replayed));
    assert_eq!(measured.alerts, 3);
    let (rows, _, _, native) = fake.calls();
    assert_eq!((rows, native), (1, 1), "the preview was tried once first");
}

/// The replay runs in what is left of `[backtest] timeout` once the forbidden
/// preview answered, not in a budget of its own: with 20 s left of a minute
/// after a 40 s refusal, a 40 s replay is timed out; with a minute left it is
/// whole.
#[test]
fn a_replay_after_a_forbidden_preview_has_only_the_rest_of_the_budget() {
    for (budget, timed_out) in [(60, true), (100, false)] {
        let mut fake = fake_of(THREE_DAYS);
        forbidding(&mut fake);
        fake.delay = Duration::from_secs(40);
        let rig = Rig::new(&format!("forbidden-replay-budget-{budget}"));
        let measured = run_all(
            &fake,
            &rig,
            &native_with_replay(Some(folded_one(14))),
            Some(Duration::from_secs(budget)),
            &NoCache,
        )
        .unwrap();
        assert_eq!(measured.plan, Some(PlanKind::Folded), "{budget} s");
        if timed_out {
            assert_eq!(measured.lower_bound, [LowerBound::TimedOut], "{budget} s");
            assert_eq!(measured.alerts, 0, "{budget} s");
        } else {
            assert_eq!(measured.lower_bound, [], "{budget} s");
            assert_eq!(measured.alerts, 3, "{budget} s");
        }
    }
}

#[test]
fn a_preview_the_tenant_forbids_for_a_rule_with_no_replay_is_unsupported_with_the_reason() {
    let mut fake = fake_of(THREE_DAYS);
    forbidding(&mut fake);
    fake.rows = Box::new(|_, _| {
        Err(ConnectorError::unsupported(
            "elastic",
            "prod",
            "Kibana KQL runs only inside Kibana: only a rule preview measures it (elastic 'prod')",
        ))
    });
    let rig = Rig::new("forbidden-no-replay");
    let error = run_all(
        &fake,
        &rig,
        &native_with_replay(Some(folded_one(14))),
        None,
        &NoCache,
    )
    .unwrap_err();
    assert!(matches!(error, ExecError::NoReplay(_)), "{error:?}");
    assert_eq!(error.reason(), "no_replay");
    let words = error.to_string();
    assert!(
        words.contains("refused the platform's own replay for this credential"),
        "{words}"
    );
    assert!(
        words.contains("Kibana KQL runs only inside Kibana"),
        "{words}"
    );
}

#[test]
fn a_credential_the_tenant_does_not_accept_is_not_replayed() {
    let mut fake = Fake::new(limits(5, None, 500_000));
    fake.native = Box::new(|_, _| {
        Err(ConnectorError::authentication(
            "elastic",
            "prod",
            None,
            "Elastic refused the credential for the rule preview on prod (HTTP 401)",
        ))
    });
    // `rows` and `source` are never asked: the fake panics on them.
    let rig = Rig::new("unauthorized-no-replay");
    let error = run_all(
        &fake,
        &rig,
        &native_with_replay(Some(folded_one(14))),
        None,
        &NoCache,
    )
    .unwrap_err();
    assert!(
        matches!(
            error,
            ExecError::Connector(ConnectorError::Authentication { .. })
        ),
        "{error:?}"
    );
    assert_eq!(error.reason(), "credentials");
}

#[test]
fn a_forbidden_preview_of_a_rule_the_planner_could_not_replay_is_unsupported_not_unreachable() {
    // The planner models no replay of the rule (`plan.fallback` is `None`): a
    // credential refused the preview has nothing to fall back on (spec 1.9).
    let mut fake = Fake::new(limits(5, None, 500_000));
    forbidding(&mut fake);
    let rig = Rig::new("forbidden-no-fallback");
    let error = run_all(&fake, &rig, &native_with_replay(None), None, &NoCache).unwrap_err();
    assert!(matches!(error, ExecError::NoReplay(_)), "{error:?}");
    assert_eq!(error.reason(), "no_replay");
    assert!(
        error.to_string().contains("the rule has no replay"),
        "{error}"
    );
}

#[test]
fn a_403_on_the_replay_itself_is_unreachable_and_the_replay_is_tried_once() {
    // The preview is refused and the replay is refused too: the credential is
    // the problem, not the rule. The fallback is tried once, never again.
    let mut fake = fake_of(THREE_DAYS);
    forbidding(&mut fake);
    fake.rows = Box::new(|_, _| {
        Err(ConnectorError::forbidden(
            "elastic",
            "prod",
            "Elastic refused the credential for the Lucene replay on prod (HTTP 403)",
        ))
    });
    let rig = Rig::new("forbidden-replay-forbidden");
    let error = run_all(
        &fake,
        &rig,
        &native_with_replay(Some(folded_one(14))),
        None,
        &NoCache,
    )
    .unwrap_err();
    assert!(
        matches!(
            error,
            ExecError::Connector(ConnectorError::Forbidden { .. })
        ),
        "{error:?}"
    );
    assert_eq!(error.reason(), "credentials");
    let (rows, _, _, native) = fake.calls();
    assert_eq!((rows, native), (1, 1), "the replay was tried once");
}

#[test]
fn a_403_on_the_retention_request_is_no_reason_to_replay() {
    // Only the preview's refusal falls back. The retention is asked with the
    // same credential and may be refused alone: the preview then runs, the
    // retention is unknown, and the rule is measured natively all the same.
    let mut fake = native_fake(|_| NativeAlerts {
        alerts: vec![Alert::new(ts("2026-11-21T10:00:00Z"))],
        ..NativeAlerts::default()
    });
    fake.retention_error = Some(|| {
        ConnectorError::forbidden(
            "elastic",
            "prod",
            "Elastic refused the credential for the data start on prod (HTTP 403)",
        )
    });
    let rig = Rig::new("forbidden-retention");
    let measured = run_all(
        &fake,
        &rig,
        &native_with_replay(Some(folded_one(14))),
        None,
        &NoCache,
    )
    .unwrap();
    assert_eq!(measured.plan, Some(PlanKind::Native));
    assert_eq!(measured.fidelity, Some(Fidelity::Native));
    assert!(
        measured.notes.contains(&Note::RetentionUnknown),
        "{:?}",
        measured.notes
    );
    let (rows, _, _, native) = fake.calls();
    assert_eq!((rows, native), (0, 1), "no replay was tried");
}

// ---- the run time -------------------------------------------------------

/// The rows of `fake`, each query having run for as many seconds as `seconds`
/// says for its number; none past its end.
fn timed(mut fake: Fake, seconds: &'static [u64]) -> Fake {
    let answer = fake.rows;
    fake.rows = Box::new(move |n, request| {
        Ok(Rows {
            run_time: seconds.get(n).copied().map(Duration::from_secs),
            ..answer(n, request)?
        })
    });
    fake
}

const fn seconds(count: u64) -> Option<Duration> {
    Some(Duration::from_secs(count))
}

/// One query over many runs of the rule is not a run of it: its time says
/// nothing of how long the rule takes on the tenant.
#[test]
fn a_folded_replay_has_no_run_time() {
    let fake = timed(fake_of(THREE_DAYS), &[90]);
    let rig = Rig::new("run-time-folded");
    let measured = run_all(&fake, &rig, &folded_one(14), None, &NoCache).unwrap();
    assert_eq!(measured.alerts, 3);
    assert_eq!(measured.slowest_run, None);
}

#[test]
fn the_slowest_of_the_runs_replayed_one_by_one_is_the_run_time() {
    let rig = Rig::new("run-time-runs");
    let fake = timed(sampled_fake(), &[3, 9, 4]);
    let measured = run_with(
        &fake,
        &rig,
        &two_run_fallback(),
        None,
        &NoCache,
        &at_run_time,
    )
    .unwrap();
    assert_eq!(measured.slowest_run, seconds(9));
}

#[test]
fn a_run_replayed_as_a_count_has_its_run_time_too() {
    for (run, expected) in [(Some((0, 0)), seconds(7)), (None, None)] {
        let mut fake = Fake::new(limits(5, None, 500_000));
        fake.bins = Box::new(|_, _| {
            Ok(Bins {
                run_time: seconds(7),
                ..Bins::default()
            })
        });
        let rig = Rig::new("run-time-bins");
        let rows = rows_request("2026-11-20T00:00:00Z", "2026-11-21T00:00:00Z");
        let mut counted = plan(
            PlanKind::RunByRun,
            Fidelity::Replayed,
            vec![PlannedQuery {
                request: PlannedRequest::Bins(BinsRequest {
                    scope: rows.scope,
                    text: rows.text,
                    language: rows.language,
                    span: rows.span,
                    columns: rows.columns,
                    chunk_hint: None,
                    bin: Duration::from_mins(5),
                    clock: Clock::Event,
                }),
                label: None,
                run,
            }],
        );
        counted.phases[0].runs = daily_runs(1);
        let measured = run_all(&fake, &rig, &counted, None, &NoCache).unwrap();
        assert_eq!(measured.slowest_run, expected, "{run:?}");
    }
}

#[test]
fn the_slowest_run_of_a_native_plan_is_the_longest_of_its_chunks() {
    let fake = native_fake(|n| NativeAlerts {
        slowest_run: [seconds(5), seconds(8), None][n],
        ..NativeAlerts::default()
    });
    let rig = Rig::new("run-time-native");
    let measured = run_all(&fake, &rig, &native_plan(3), None, &NoCache).unwrap();
    assert_eq!(measured.slowest_run, seconds(8));
}

/// A kept measurement ran nothing now, so a slow query is not reported from it.
#[test]
fn a_cached_measurement_has_no_run_time() {
    let rig = Rig::new("run-time-cached");
    let cache = MemoryCache::new();
    let fake = timed(sampled_fake(), &[3, 9]);
    let measure =
        || run_with(&fake, &rig, &two_run_fallback(), None, &cache, &at_run_time).unwrap();
    assert_eq!(measure().slowest_run, seconds(9));
    let kept = measure();
    assert_eq!(kept.queries_sent, 0);
    assert_eq!(kept.slowest_run, None);
}

/// The self-check's runs and the fallback's are all runs of the rule: the
/// slowest of either counts, the folded replay's (the first query) never.
#[test]
fn a_fallback_and_the_self_check_before_it_both_time_the_rule() {
    for (times, expected) in [(&[90, 1, 6, 2, 3, 4][..], 6), (&[90, 1, 2, 2, 3, 8][..], 8)] {
        let rig = Rig::new("run-time-fallback");
        let fake = timed(disagreeing_fake(), times);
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
        assert_eq!(measured.slowest_run, seconds(expected));
    }
}

#[test]
fn a_fallback_cut_short_still_times_the_run_it_finished() {
    let rig = Rig::new("run-time-cut");
    let mut fake = timed(disagreeing_fake(), &[90, 1, 1, 1, 6, 7]);
    fake.delay = Duration::from_secs(10);
    // The folded query and its three checks take 40 s; one run of the fallback
    // ends in the 15 left.
    let measured = run_with(
        &fake,
        &rig,
        &with_fallback(two_run_fallback()),
        Some(Duration::from_secs(55)),
        &NoCache,
        &at_run_time,
    )
    .unwrap();
    assert_eq!(measured.plan, Some(PlanKind::Folded));
    assert_eq!(measured.slowest_run, seconds(6));
}
