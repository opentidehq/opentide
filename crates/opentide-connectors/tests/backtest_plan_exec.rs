//! The planner into the executor (`plan::plan_with_runs` into `exec::execute`)
//! on one scripted backtester: what the plan says is sent is what the
//! executor reads, and the counts and the fidelity come out as the spec says.
//! The runs are scripted too (`Schedule::runs` is issue 04d's), and the
//! simulator is the real one.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use std::time::Duration;

use jiff::Timestamp;
use opentide_analysis::backtest::QueryShape;
use opentide_compile::Json;
use opentide_compile::backtest::gate::{GateContext, grade};
use opentide_compile::backtest::{
    AlertModel, Clock, Comparator, Extracted, Fidelity, Measurement, NotModelled, Note, PlanKind,
    Run, Runs, Schedule, Trigger, Unit, Window,
};
use opentide_compile::backtest::{ResolvedBudget, Status};
use opentide_connectors::backtest::cache::NoCache;
use opentide_connectors::backtest::exec::{ExecInput, execute, execute_known};
use opentide_connectors::backtest::plan::{LabeledText, Plan, PlanInput, plan_with_runs};
use opentide_connectors::backtest::{Bin, Bins, Limits, Rows, SourceEvents};
use opentide_core::LanguageId;
use support::backtest::{Fake, Rig};

const HOUR: Duration = Duration::from_hours(1);

fn ts(text: &str) -> Timestamp {
    text.parse().unwrap()
}

/// 2026-11-20 to 2026-12-04.
fn window() -> Window {
    Window::ending_before(ts("2026-12-04T01:00:00Z"), 14)
}

/// The rows the tenant holds: two on the second day, one on the fourth.
const ROWS: [&str; 3] = [
    "2026-11-21T10:15:00Z",
    "2026-11-21T11:20:00Z",
    "2026-11-23T09:30:00Z",
];

fn rows_in(rows: &[&str], start: Timestamp, end: Timestamp) -> Vec<Timestamp> {
    rows.iter()
        .map(|at| ts(at))
        .filter(|at| start <= *at && *at < end)
        .collect()
}

fn extracted() -> Extracted {
    Extracted {
        schedule: Schedule::interval(HOUR, HOUR, Duration::ZERO, Clock::Event),
        // One alert per result row: every row is read by exactly one run, so
        // the alerts of a day are its rows.
        model: AlertModel::new(Unit::PerResult),
        retention: None,
        source_note: None,
        unverified: Vec::new(),
        not_counted: None,
        append_search: None,
        scope: Vec::new(),
        reads_tenant_default: false,
    }
}

/// The hourly runs of the window, as `Schedule::runs` will give them.
fn runs(window: &Window, anchor: Duration) -> Result<Runs, NotModelled> {
    let every = i128::try_from(HOUR.as_nanos()).unwrap();
    let anchor = i128::try_from(anchor.as_nanos()).unwrap();
    let mut t = (window.from.as_nanosecond() - anchor).div_ceil_(every) * every + anchor;
    let mut all = Vec::new();
    while t < window.to.as_nanosecond() {
        all.push(Run::at(
            Timestamp::from_nanosecond(t).unwrap(),
            HOUR,
            Duration::ZERO,
        ));
        t += every;
    }
    Ok(Runs::new(all))
}

trait DivCeil {
    fn div_ceil_(self, by: Self) -> Self;
}

impl DivCeil for i128 {
    fn div_ceil_(self, by: i128) -> i128 {
        self.div_euclid(by) + i128::from(self.rem_euclid(by) != 0)
    }
}

fn fake() -> Fake {
    fake_holding(&ROWS)
}

/// A tenant that holds `rows`.
fn fake_holding(rows: &'static [&'static str]) -> Fake {
    let mut fake = Fake::new(Limits {
        max_span: Duration::from_hours(24),
        max_rows: 500_000,
        native_chunk: None,
        concurrency: 5,
        per_minute: None,
        request_timeout: Duration::from_secs(60),
    });
    // A search answers the rows its span holds; a count answers them per hour.
    fake.rows = Box::new(move |_, request| {
        Ok(Rows {
            observations: rows_in(rows, request.span.start, request.span.end)
                .into_iter()
                .map(opentide_compile::backtest::Observation::new)
                .collect(),
            ..Rows::default()
        })
    });
    fake.bins = Box::new(move |_, request| {
        let mut bins = Vec::new();
        let mut start = request.span.start;
        while start < request.span.end {
            let end = start.checked_add(request.bin).unwrap();
            let count = rows_in(rows, start, end).len() as u64;
            if count > 0 {
                bins.push(Bin {
                    start,
                    count,
                    group: Vec::new(),
                });
            }
            start = end;
        }
        Ok(Bins {
            bins,
            ..Bins::default()
        })
    });
    fake.source = Box::new(|_, _| {
        Ok(SourceEvents {
            events: 1_000,
            partial: false,
        })
    });
    fake
}

fn planned(shape: QueryShape, cap: u32, fake: &Fake) -> (Plan, Extracted) {
    let extracted = extracted();
    (planned_of(&extracted, shape, cap, fake, &runs), extracted)
}

/// The plan of `extracted`, whose runs are `runs`.
fn planned_of(
    extracted: &Extracted,
    shape: QueryShape,
    cap: u32,
    fake: &Fake,
    runs: &dyn Fn(&Window, Duration) -> Result<Runs, NotModelled>,
) -> Plan {
    let window = window();
    let queries = [LabeledText {
        label: None,
        text: "T | where X".into(),
    }];
    let input = PlanInput {
        extracted,
        queries: &queries,
        language: LanguageId::Kql,
        shape,
        compiled: &Json::Null,
        rule_uuid: "6f1c2a3e-0000-4000-8000-000000000001",
        window: &window,
        now: ts("2026-12-04T01:00:00Z"),
        limits: fake.limits,
        max_queries_per_rule: cap,
        phases: 1,
        retention: None,
        native_allowed: false,
    };
    plan_with_runs(&input, runs).unwrap()
}

fn measure(plan: &Plan, extracted: &Extracted, fake: &Fake) -> Measurement {
    let window = window();
    let rig = Rig::new("plan-exec");
    let input = ExecInput {
        now: Timestamp::now(),
        extracted,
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
        .block_on(execute(fake, rig.cx(), plan, input))
        .unwrap()
}

#[test]
fn a_folded_row_wise_rule_is_counted_exactly_and_is_not_estimated() {
    let fake = fake();
    let (plan, extracted) = planned(QueryShape::RowWise, 200, &fake);
    assert_eq!(plan.kind, PlanKind::Folded);
    // The runs the executor simulates are the plan's, not the three it checks.
    assert_eq!(plan.phases[0].runs.len(), 3);
    assert_eq!(plan.phases[0].folded_runs.len(), 336);

    let measured = measure(&plan, &extracted, &fake);
    assert_eq!(measured.alerts, 3);
    let mut expected = vec![0_u32; 14];
    expected[1] = 2;
    expected[3] = 1;
    assert_eq!(measured.daily.as_slice(), expected);
    assert_eq!(measured.fidelity, Some(Fidelity::Replayed));
    assert_eq!(measured.plan, Some(PlanKind::Folded));
    assert_eq!(measured.notes, []);
    assert_eq!(measured.lower_bound, []);
    assert_eq!(measured.interval, None);
    assert_eq!(measured.schedule_summary.unwrap().runs, 336);
    // One counted query per chunk, then the three runs of the self-check.
    let (rows, bins, ..) = fake.calls();
    assert_eq!((bins, rows), (15, 3));
}

#[test]
fn a_run_by_run_rule_replays_every_run_and_is_counted_exactly() {
    let fake = fake();
    let (plan, extracted) = planned(QueryShape::Aggregating, 1_000, &fake);
    assert_eq!(plan.kind, PlanKind::RunByRun);
    let measured = measure(&plan, &extracted, &fake);
    assert_eq!(measured.alerts, 3);
    assert_eq!(measured.daily.as_slice()[1], 2);
    assert_eq!(measured.daily.as_slice()[3], 1);
    assert_eq!(measured.fidelity, Some(Fidelity::Replayed));
    assert_eq!(measured.notes, []);
    assert_eq!(measured.interval, None);
    assert_eq!(fake.calls().0, 336);
}

#[test]
fn a_sampled_rule_is_extrapolated_with_an_interval_and_is_estimated() {
    let fake = fake();
    let (plan, extracted) = planned(QueryShape::Aggregating, 48, &fake);
    assert_eq!(plan.kind, PlanKind::RunByRun);
    assert!(plan.sample.is_some());
    let measured = measure(&plan, &extracted, &fake);
    assert_eq!(measured.fidelity, Some(Fidelity::Estimated));
    assert!(measured.notes.contains(&Note::Sampled));
    let interval = measured.interval.unwrap();
    assert!(interval.daily_peak.high >= interval.daily_peak.low);
    assert_eq!(fake.calls().0, 48);
    // A sample of 48 of 336 hourly runs misses most of the three rows: the
    // point estimate is a multiple of the days' runs, not the exact 3.
    assert_eq!(measured.daily.len(), 14);
}

/// The folded row-wise plan of the hourly rule when the tenant keeps `kept`
/// before the planner's `now` (2026-12-04T01:00:00Z): the planner's own window.
fn planned_kept(kept: Duration, fake: &Fake) -> (Plan, Extracted) {
    let extracted = extracted();
    let window = window();
    let queries = [LabeledText {
        label: None,
        text: "T | where X".into(),
    }];
    let input = PlanInput {
        extracted: &extracted,
        queries: &queries,
        language: LanguageId::Kql,
        shape: QueryShape::RowWise,
        compiled: &Json::Null,
        rule_uuid: "6f1c2a3e-0000-4000-8000-000000000001",
        window: &window,
        now: ts("2026-12-04T01:00:00Z"),
        limits: fake.limits,
        max_queries_per_rule: 200,
        phases: 1,
        retention: Some(kept),
        native_allowed: false,
    };
    (plan_with_runs(&input, &runs).unwrap(), extracted)
}

/// `plan` executed as the command does, with `kept` as the retention it read,
/// on a clock that is long after the planner's `now`.
fn measure_known(plan: &Plan, extracted: &Extracted, fake: &Fake, kept: Duration) -> Measurement {
    let window = window();
    let rig = Rig::new("plan-exec-known");
    let input = ExecInput {
        now: Timestamp::now(),
        extracted,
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
        .block_on(execute_known(fake, rig.cx(), plan, input, Some(kept)))
        .unwrap()
}

#[test]
fn a_clipped_plan_is_measured_over_its_first_runs_day_and_the_mean_counts_the_partial_day() {
    // The tenant keeps 13 days and 1 hour: the data begins 2026-11-21T00:00,
    // the first hourly run with its whole read span is at 01:00. The window is
    // from that run, its first day partial: 13 calendar days, 12 whole ones.
    let fake = fake();
    let kept = Duration::from_hours(13 * 24 + 1);
    let (plan, extracted) = planned_kept(kept, &fake);
    assert_eq!(plan.effective.from, ts("2026-11-21T01:00:00Z"));
    // The executor's clock is a year later than the planner's `now`: it would
    // drop every planned run if it clipped them itself, and the plan is the one.
    let measured = measure_known(&plan, &extracted, &fake, kept);
    assert_eq!(measured.window, plan.effective);
    assert_eq!(measured.window.days(), 13);
    assert_eq!(measured.window.whole_days(), 12);
    assert_eq!(measured.daily.len(), 13);
    assert_eq!(measured.alerts, 3);
    assert!(
        (measured.daily_mean() - 3.0 / 13.0).abs() < 1e-9,
        "the mean is over the 13 days of `daily`, not the 12 whole ones: {}",
        measured.daily_mean()
    );
    assert!(measured.notes.contains(&Note::Clipped));
}

#[test]
fn exactly_three_whole_days_is_within_and_just_under_is_incomplete_at_the_gate() {
    let fake = fake();
    let grade_of = |kept: Duration| {
        let (plan, extracted) = planned_kept(kept, &fake);
        let measured = measure_known(&plan, &extracted, &fake, kept);
        assert_eq!(measured.window, plan.effective);
        let status = grade(
            &measured,
            &ResolvedBudget::bundled(),
            None,
            &GateContext::default(),
        )
        .status;
        (measured.window.whole_days(), status)
    };
    // The first run is 2026-12-01T00:00:00Z, three days before the window's end.
    assert_eq!(
        grade_of(Duration::from_hours(3 * 24 + 2)),
        (3, Status::Within)
    );
    // One second less: the first hourly run is at 01:00, 2 days and 23 hours.
    assert_eq!(
        grade_of(Duration::from_hours(3 * 24 + 2) - Duration::from_secs(1)),
        (2, Status::Incomplete)
    );
}

/// A run whose read ends inside a bin, or that reads its end instant too, counts
/// the events of its read and no others (#5376): a bin that starts in the read
/// would bring in the events after its end.
#[test]
fn a_run_counts_only_the_events_of_its_read() {
    const MINUTE: Duration = Duration::from_secs(60);
    // Both events are in the ten minutes from 10:00.
    let fake = fake_holding(&["2026-11-21T10:02:00Z", "2026-11-21T10:08:00Z"]);
    let two = || AlertModel {
        trigger: Some(Trigger {
            comparator: Comparator::Ge,
            threshold: 2,
        }),
        ..AlertModel::new(Unit::PerRun)
    };
    let counted = |schedule: Schedule, model: AlertModel| {
        let mut rule = extracted();
        rule.schedule = schedule.clone();
        rule.model = model;
        let runs = move |window: &Window, anchor: Duration| schedule.runs(window, anchor);
        let plan = planned_of(&rule, QueryShape::RowWise, 200, &fake, &runs);
        assert_eq!(plan.kind, PlanKind::Folded);
        let measured = measure(&plan, &rule, &fake);
        assert_eq!(measured.lower_bound, []);
        measured.alerts
    };
    // Sentinel's 5 minutes of delay: 10:10 reads [09:50, 10:05), one event, and
    // 10:20 reads [10:00, 10:15), both. Only 10:20 raises an alert.
    let late = Schedule::interval(10 * MINUTE, 15 * MINUTE, 5 * MINUTE, Clock::Event);
    assert_eq!(counted(late, two()), 1);
    // Elastic's closed end: each event is in the read of one run, 10:10.
    let closed = Schedule::interval(10 * MINUTE, 10 * MINUTE, Duration::ZERO, Clock::Event)
        .with_end_inclusive();
    assert_eq!(counted(closed.clone(), two()), 1);
    assert_eq!(counted(closed, AlertModel::new(Unit::PerResult)), 2);
}
