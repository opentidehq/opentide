//! `opentide backtest`'s reports (#3648): the `--json` document, the table, the
//! Markdown and SARIF, rendered from `BacktestResult` values (the command that
//! produces them is #3647).
//!
//! The JSON document is held here as exact text, in key order, and by the
//! output schema; the table and the Markdown are held as exact text; SARIF is
//! validated against SARIF 2.1.0's own schema.

#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test: a fixture or a document that fails is a failure"
)]

use std::time::Duration;

use jiff::civil::date;
use opentide_cli::commands::backtest::render::{
    Format, Report, emit, sparkline::sparkline, summary,
};
use opentide_cli::commands::backtest::samples_missing;
use opentide_compile::backtest::{
    BacktestResult, Base, Breach, Daily, ExceptionRef, Fidelity, Level, LowerBound, Measurement,
    Note, Peak, PlanKind, Range, ResolvedBudget, RuleRef, Sample, SampleInterval, ScheduleSummary,
    SkipReason, Source, Status, Window,
};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::lint::slow_query::{Budget, Measured, SlowQuery};
use opentide_workspace::{Options, OsFs, RootOptions, Workspace};

fn window() -> Window {
    Window::new(
        "2026-11-20T00:00:00Z".parse().unwrap(),
        "2026-12-04T00:00:00Z".parse().unwrap(),
    )
    .unwrap()
}

const SPEC_DAILY: [u32; 14] = [38, 41, 29, 44, 40, 39, 97, 42, 35, 37, 31, 36, 33, 35];

/// A measurement of `daily` over the sample window, replayed.
fn measurement(daily: &[u32]) -> Measurement {
    let daily = Daily::new(daily.to_vec());
    Measurement {
        alerts: daily.total(),
        daily,
        source_events: Some(1_840_233),
        lower_bound: Vec::new(),
        non_monotone: false,
        notes: Vec::new(),
        interval: None,
        queries_sent: 2,
        fidelity: Some(Fidelity::Replayed),
        plan: Some(PlanKind::Folded),
        window: window(),
        schedule_summary: Some(ScheduleSummary {
            every: Some(Duration::from_hours(1)),
            lookback: Duration::from_hours(2),
            delay: Duration::from_mins(5),
            runs: 336,
        }),
        would_deactivate: false,
        phase_peak: None,
        samples: Vec::new(),
        samples_asked: 0,
        grouped: false,
        slowest_run: None,
    }
}

/// A measurement of nothing: no fidelity, as `unsupported` and `unreachable` have.
fn unmeasured() -> Measurement {
    Measurement {
        alerts: 0,
        daily: Daily::default(),
        source_events: None,
        lower_bound: Vec::new(),
        non_monotone: false,
        notes: Vec::new(),
        interval: None,
        queries_sent: 0,
        fidelity: None,
        plan: None,
        window: window(),
        schedule_summary: None,
        would_deactivate: false,
        phase_peak: None,
        samples: Vec::new(),
        samples_asked: 0,
        grouped: false,
        slowest_run: None,
    }
}

/// A budget of mean 5 and peak 25 with every level `error`, as the spec's sample.
fn budget() -> ResolvedBudget {
    ResolvedBudget {
        breach: Level::Error,
        unmeasured: Level::Error,
        estimated_breach: Level::Error,
        ..ResolvedBudget::bundled()
    }
}

/// The spec's sample result: over on the mean and the peak.
fn over() -> BacktestResult {
    BacktestResult {
        rule: RuleRef {
            uuid: "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40".into(),
            name: "Rare parent of rundll32".into(),
            path: "rules/rundll32_rare_parent.yaml".into(),
        },
        platform: PlatformId::Sentinel,
        tenant: "sentinel-prod".into(),
        measurement: measurement(&SPEC_DAILY),
        status: Status::Over,
        level: Level::Error,
        reason: None,
        base: Some(Base {
            daily_mean: 3.2,
            daily_peak: Peak {
                date: date(2026, 11, 26),
                alerts: 9,
            },
        }),
        budget: budget(),
        breaches: vec![Breach::DailyMean, Breach::DailyPeak],
        exception: None,
        samples: Vec::new(),
        cause: None,
        exclusions: None,
    }
}

/// A result with `status` at `level`, nothing breached, measured as `daily`.
fn plain(status: Status, level: Level, daily: &[u32]) -> BacktestResult {
    BacktestResult {
        status,
        level,
        measurement: measurement(daily),
        base: None,
        breaches: Vec::new(),
        ..over()
    }
}

fn report(results: Vec<BacktestResult>) -> Report {
    Report {
        window: window(),
        results,
        lints: Vec::new(),
        today: date(2026, 12, 13),
        max_exception_days: 90,
        secrets: Vec::new(),
        version: "1.2.3".into(),
    }
}

/// A result with `name` on `tenant`: the fields a name shows in.
fn named(name: &str, tenant: &str, status: Status, level: Level, daily: &[u32]) -> BacktestResult {
    let mut result = plain(status, level, daily);
    result.rule.name = name.into();
    result.tenant = tenant.into();
    result
}

fn json_of(results: &[BacktestResult]) -> serde_json::Value {
    serde_json::from_str(&emit(Format::Json, &report(results.to_vec()))).unwrap()
}

fn table_of(results: Vec<BacktestResult>) -> String {
    emit(Format::Table, &report(results))
}

fn markdown_of(results: Vec<BacktestResult>) -> String {
    emit(Format::Markdown, &report(results))
}

fn sarif_of(results: Vec<BacktestResult>) -> serde_json::Value {
    serde_json::from_str(&emit(Format::Sarif, &report(results))).unwrap()
}

const FLAT_14: [u32; 14] = [3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4, 3, 4];

// ---- JSON ----

/// The spec's sample document, key by key in order: compared as text, where a
/// parsed value would ignore the order.
#[test]
fn json_is_the_specs_document_in_its_key_order() {
    let text = emit(Format::Json, &report(vec![over()]));
    let parsed: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert!(text.ends_with("}\n") && !text.ends_with("\n\n"));
    // Key order is the contract: the serialised document, compared as text.
    let top = opentide_cli::json::Json::parse(&text).unwrap();
    let expected = concat!(
        r#"{"window":{"from":"2026-11-20T00:00:00Z","to":"2026-12-04T00:00:00Z","days":14},"#,
        r#""results":[{"rule":{"uuid":"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40","name":"Rare parent of rundll32","path":"rules/rundll32_rare_parent.yaml"},"#,
        r#""platform":"sentinel","tenant":"sentinel-prod","status":"over","level":"error","reason":null,"#,
        r#""fidelity":"replayed","plan":"folded","#,
        r#""window":{"from":"2026-11-20T00:00:00Z","to":"2026-12-04T00:00:00Z","days":14},"#,
        r#""schedule":{"every":"1h","lookback":"2h","delay":"5m","runs":336},"#,
        r#""alerts":577,"daily_mean":41.2,"daily_peak":{"date":"2026-11-26","alerts":97},"#,
        r#""daily":[38,41,29,44,40,39,97,42,35,37,31,36,33,35],"interval":null,"source_events":1840233,"#,
        r#""lower_bound":[],"notes":[],"queries_sent":2,"#,
        r#""base":{"daily_mean":3.2,"daily_peak":{"date":"2026-11-26","alerts":9}},"#,
        r#""budget":{"daily_mean":5,"daily_peak":25,"max_increase":null,"breach":"error","unmeasured":"error","estimated_breach":"error","grandfather":true,"#,
        r#""from":{"daily_mean":"[budget]","daily_peak":"[budget]","max_increase":"[budget]","breach":"[budget]","unmeasured":"as breach","estimated_breach":"as breach","grandfather":"[budget]"}},"#,
        r#""breaches":["daily_mean","daily_peak"],"exception":null}],"#,
        r#""summary":{"within":0,"over":1,"grandfathered":0,"excepted":0,"incomplete":0,"no_data":0,"unsupported":0,"unreachable":0,"would_deactivate":0,"skipped":0}}"#
    );
    assert_eq!(top.to_compact(), expected);
    // The optional keys follow `exception`, and `interval` and `exception` hold their order too.
    let mut full = over();
    full.measurement.interval = Some(SampleInterval {
        daily_mean: Range {
            low: 30.5,
            high: 52.0,
        },
        daily_peak: Range {
            low: 80.0,
            high: 120.0,
        },
    });
    full.exception = Some(ExceptionRef {
        name: "DET-1".into(),
        owner: "soc".into(),
        expires: date(2027, 1, 15),
    });
    full.samples = vec![Sample {
        key: vec!["h".into()],
        alerts: 2,
    }];
    full.cause = Some("why".into());
    let text = emit(Format::Json, &report(vec![full]));
    let compact = opentide_cli::json::Json::parse(&text).unwrap().to_compact();
    assert!(
        compact.contains(
            r#""interval":{"daily_mean":{"low":30.5,"high":52},"daily_peak":{"low":80,"high":120}}"#
        ),
        "{compact}"
    );
    assert!(compact.contains(r#""exception":{"name":"DET-1","owner":"soc","expires":"2027-01-15"},"samples":[{"key":["h"],"alerts":2}],"cause":"why"}"#), "{compact}");
    assert_eq!(
        parsed["window"],
        serde_json::json!({"from": "2026-11-20T00:00:00Z", "to": "2026-12-04T00:00:00Z", "days": 14})
    );
    assert_eq!(parsed["results"][0]["daily_mean"], serde_json::json!(41.2));
    assert_eq!(
        parsed["results"][0]["daily_peak"],
        serde_json::json!({"date": "2026-11-26", "alerts": 97})
    );
    assert_eq!(parsed["results"][0]["schedule"]["every"], "1h");
    assert_eq!(parsed["results"][0]["schedule"]["lookback"], "2h");
    assert_eq!(parsed["results"][0]["schedule"]["delay"], "5m");
    assert_eq!(
        parsed["results"][0]["breaches"],
        serde_json::json!(["daily_mean", "daily_peak"])
    );
}

#[test]
fn json_summary_counts_every_status_with_zeros() {
    let statuses = [
        (Status::Skipped, 3),
        (Status::Unreachable, 1),
        (Status::Unsupported, 2),
        (Status::WouldDeactivate, 1),
        (Status::Excepted, 1),
        (Status::Grandfathered, 2),
        (Status::Over, 1),
        (Status::Incomplete, 0),
        (Status::NoData, 4),
        (Status::Within, 5),
    ];
    let mut results = Vec::new();
    for (status, count) in statuses {
        for _ in 0..count {
            results.push(plain(status, Level::Off, &FLAT_14));
        }
    }
    let counts = summary(&results);
    assert_eq!(
        counts
            .iter()
            .map(|(status, count)| (status.name(), *count))
            .collect::<Vec<_>>(),
        [
            ("within", 5),
            ("over", 1),
            ("grandfathered", 2),
            ("excepted", 1),
            ("incomplete", 0),
            ("no_data", 4),
            ("unsupported", 2),
            ("unreachable", 1),
            ("would_deactivate", 1),
            ("skipped", 3),
        ]
    );
    let document = json_of(&results);
    assert_eq!(
        document["summary"],
        serde_json::json!({
            "within": 5, "over": 1, "grandfathered": 2, "excepted": 1, "incomplete": 0,
            "no_data": 4, "unsupported": 2, "unreachable": 1, "would_deactivate": 1, "skipped": 3
        })
    );
    assert_eq!(document["results"].as_array().unwrap().len(), 20);
}

#[test]
fn json_of_nothing_is_an_empty_list_and_an_all_zero_summary() {
    let document = json_of(&[]);
    assert_eq!(document["results"], serde_json::json!([]));
    assert_eq!(document["summary"]["within"], 0);
    assert_eq!(document["summary"]["skipped"], 0);
}

#[test]
fn json_lists_results_at_every_level_including_off() {
    let results: Vec<BacktestResult> = Level::ALL
        .iter()
        .map(|level| plain(Status::Within, *level, &FLAT_14))
        .collect();
    let document = json_of(&results);
    let levels: Vec<&str> = document["results"]
        .as_array()
        .unwrap()
        .iter()
        .map(|result| result["level"].as_str().unwrap())
        .collect();
    assert_eq!(levels, ["off", "info", "warning", "error"]);
}

#[test]
fn json_a_skipped_result_has_its_reason_and_no_measurement() {
    let mut result = plain(Status::Skipped, Level::Off, &[]);
    result.measurement = unmeasured();
    result.reason = Some(SkipReason::Unchanged);
    let document = json_of(&[result]);
    let item = &document["results"][0];
    assert_eq!(item["reason"], "unchanged");
    assert_eq!(item["fidelity"], serde_json::Value::Null);
    assert_eq!(item["plan"], serde_json::Value::Null);
    assert_eq!(item["schedule"], serde_json::Value::Null);
    assert_eq!(item["daily"], serde_json::json!([]));
}

#[test]
fn json_samples_a_lower_bound_a_sampled_interval_and_an_exception() {
    let mut result = over();
    result.measurement.lower_bound = vec![LowerBound::Truncated, LowerBound::TimedOut];
    result.measurement.notes = vec![Note::Sampled, Note::Clipped];
    result.measurement.fidelity = Some(Fidelity::Estimated);
    result.measurement.interval = Some(SampleInterval {
        daily_mean: Range {
            low: 30.5,
            high: 52.0,
        },
        daily_peak: Range {
            low: 80.0,
            high: 120.0,
        },
    });
    result.exception = Some(ExceptionRef {
        name: "DET-1432".into(),
        owner: "soc-detection".into(),
        expires: date(2027, 1, 15),
    });
    result.samples = vec![
        Sample {
            key: vec!["host-1".into(), "alice".into()],
            alerts: 212,
        },
        Sample {
            key: vec!["host-2".into()],
            alerts: 90,
        },
    ];
    let document = json_of(&[result]);
    let item = &document["results"][0];
    assert_eq!(
        item["lower_bound"],
        serde_json::json!(["truncated", "timed_out"])
    );
    assert_eq!(item["notes"], serde_json::json!(["sampled", "clipped"]));
    assert_eq!(item["fidelity"], "estimated");
    assert_eq!(
        item["interval"],
        serde_json::json!({"daily_mean": {"low": 30.5, "high": 52}, "daily_peak": {"low": 80, "high": 120}})
    );
    assert_eq!(
        item["exception"],
        serde_json::json!({"name": "DET-1432", "owner": "soc-detection", "expires": "2027-01-15"})
    );
    assert_eq!(
        item["samples"],
        serde_json::json!([
            {"key": ["host-1", "alice"], "alerts": 212},
            {"key": ["host-2"], "alerts": 90}
        ])
    );
}

#[test]
fn json_has_no_samples_key_unless_asked_for() {
    let document = json_of(&[over()]);
    assert!(document["results"][0].get("samples").is_none());
}

// ---- Table ----

/// The RFC's sample (section 7.2): 3.4 within, 41.2* over, and 0.0 no data.
#[test]
fn table_is_the_rfcs_sample() {
    // 48 alerts over 14 days: a mean of 3.4, a busiest day of 11.
    let within = named(
        "Suspicious LSASS access",
        "sentinel-prod",
        Status::Within,
        Level::Warning,
        &[3, 3, 3, 3, 3, 11, 3, 3, 3, 3, 3, 1, 3, 3],
    );
    let mut no_data = named(
        "Brute force against Entra ID",
        "sentinel-prod",
        Status::NoData,
        Level::Warning,
        &[0; 14],
    );
    no_data.base = Some(Base {
        daily_mean: 0.0,
        daily_peak: Peak {
            date: date(2026, 11, 20),
            alerts: 0,
        },
    });
    let text = table_of(vec![within, over(), no_data]);
    let expected = "\
rule                          tenant         status   alerts/day  peak  budget  base  fidelity
----------------------------  -------------  -------  ----------  ----  ------  ----  --------
Suspicious LSASS access       sentinel-prod  within          3.4    11  5 / 25   new  replayed
Rare parent of rundll32       sentinel-prod  over          41.2*   97*  5 / 25   3.2  replayed
Brute force against Entra ID  sentinel-prod  no_data         0.0     0  5 / 25   0.0  replayed

* over budget. Reproduce: opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 --tenant sentinel-prod --samples 5
";
    assert_eq!(text, expected);
}

/// Every status at every level: a row exactly when the level is above `off`.
#[test]
fn table_lists_each_of_ten_statuses_at_each_of_four_levels_only_above_off() {
    for status in Status::ALL.iter().copied() {
        for level in Level::ALL {
            let text = table_of(vec![plain(status, level, &FLAT_14)]);
            if level == Level::Off {
                assert_eq!(
                    text, "Nothing to report: 1 result at level off.\n",
                    "{status:?} at {level:?}"
                );
            } else {
                let lines: Vec<&str> = text.lines().collect();
                assert_eq!(lines.len(), 3, "{status:?} at {level:?}: {text}");
                assert!(
                    lines[2].contains(status.name()),
                    "{status:?} at {level:?}: {text}"
                );
            }
        }
    }
}

#[test]
fn table_of_results_all_at_off_says_so_in_the_plural() {
    let results = vec![
        plain(Status::Within, Level::Off, &FLAT_14),
        plain(Status::Skipped, Level::Off, &FLAT_14),
    ];
    assert_eq!(
        table_of(results),
        "Nothing to report: 2 results at level off.\n"
    );
    assert_eq!(
        table_of(Vec::new()),
        "Nothing to report: 0 results at level off.\n"
    );
}

#[test]
fn table_omits_off_results_and_keeps_the_others_in_order() {
    let text = table_of(vec![
        named("hidden", "t1", Status::Within, Level::Off, &FLAT_14),
        named("first", "t2", Status::NoData, Level::Warning, &[0; 14]),
        named("second", "t3", Status::Unsupported, Level::Info, &[]),
    ]);
    assert!(!text.contains("hidden"));
    let first = text.find("first").unwrap();
    let second = text.find("second").unwrap();
    assert!(first < second);
}

#[test]
fn table_marks_only_the_limit_that_was_breached() {
    let mut mean_only = over();
    mean_only.breaches = vec![Breach::DailyMean];
    let mut peak_only = over();
    peak_only.breaches = vec![Breach::DailyPeak];
    let rows = |result: BacktestResult| -> String {
        table_of(vec![result]).lines().nth(2).unwrap().to_owned()
    };
    let mean_row = rows(mean_only);
    assert!(mean_row.contains("41.2*"), "{mean_row}");
    assert!(!mean_row.contains("97*"), "{mean_row}");
    let peak_row = rows(peak_only);
    assert!(peak_row.contains("97*"), "{peak_row}");
    assert!(!peak_row.contains("41.2*"), "{peak_row}");
}

#[test]
fn table_marks_the_base_when_the_rise_over_it_was_the_breach() {
    let mut rise = plain(Status::Over, Level::Error, &FLAT_14);
    rise.base = Some(Base {
        daily_mean: 1.0,
        daily_peak: Peak {
            date: date(2026, 11, 20),
            alerts: 2,
        },
    });
    rise.budget.max_increase = Some(2.0);
    rise.breaches = vec![Breach::MaxIncrease];
    let text = table_of(vec![rise]);
    let row = text.lines().nth(2).unwrap();
    assert!(row.contains("1.0*"), "{row}");
    assert!(!row.contains("3.5*"), "{row}");
    assert!(text.contains("* over budget."), "{text}");
}

#[test]
fn table_has_no_footer_when_nothing_was_breached() {
    let text = table_of(vec![plain(Status::Within, Level::Warning, &FLAT_14)]);
    assert!(!text.contains('*'), "{text}");
    assert!(!text.contains("Reproduce"), "{text}");
}

#[test]
fn table_prints_dashes_for_a_result_nothing_was_measured_for() {
    let mut result = named("rule", "tenant", Status::Unreachable, Level::Error, &[]);
    result.measurement = unmeasured();
    let text = table_of(vec![result]);
    let row = text.lines().nth(2).unwrap();
    let cells: Vec<&str> = row
        .split("  ")
        .filter(|cell| !cell.trim().is_empty())
        .collect();
    assert_eq!(
        cells.iter().map(|cell| cell.trim()).collect::<Vec<_>>(),
        [
            "rule",
            "tenant",
            "unreachable",
            "-",
            "-",
            "5 / 25",
            "-",
            "-"
        ]
    );
}

#[test]
fn table_marks_a_lower_bound_with_at_least() {
    let mut result = plain(Status::Over, Level::Error, &SPEC_DAILY);
    result.measurement.lower_bound = vec![LowerBound::Truncated];
    result.breaches = vec![Breach::DailyMean];
    let text = table_of(vec![result]);
    assert!(text.contains("≥41.2*"), "{text}");
    assert!(text.contains("≥97"), "{text}");
}

/// A cut read of a rule whose trigger a cut can also meet: no bound at all.
fn cut_no_bound() -> BacktestResult {
    let mut result = plain(Status::Incomplete, Level::Error, &SPEC_DAILY);
    result.measurement.lower_bound = vec![LowerBound::Truncated];
    result.measurement.non_monotone = true;
    result
}

#[test]
fn table_does_not_mark_a_cut_read_of_a_non_monotone_rule_as_at_least() {
    let text = table_of(vec![cut_no_bound()]);
    assert!(!text.contains('≥'), "{text}");
    assert!(!text.contains("41.2*"), "{text}");
    assert!(text.contains("41.2"), "{text}");
    assert!(text.contains("incomplete"), "{text}");
}

#[test]
fn markdown_says_a_cut_read_of_a_non_monotone_rule_is_no_bound() {
    let text = markdown_of(vec![cut_no_bound()]);
    assert!(!text.contains("at least"), "{text}");
    assert!(!text.contains("Lower bound:"), "{text}");
    assert!(
        text.contains("- Cut read: the count may be too low or too high (truncated); it is no bound under this trigger\n"),
        "{text}"
    );
}

#[test]
fn sarif_says_at_least_of_a_lower_bound() {
    let mut result = over();
    result.measurement.lower_bound = vec![LowerBound::TimedOut];
    let sarif = sarif_of(vec![result]);
    let text = sarif["runs"][0]["results"][0]["message"]["text"]
        .as_str()
        .unwrap();
    assert!(
        text.contains(", at least 41.2 alerts a day on average"),
        "{text}"
    );
}

#[test]
fn markdown_names_the_fidelity_of_a_result_with_no_plan() {
    let mut result = over();
    result.measurement.plan = None;
    let text = markdown_of(vec![result]);
    assert!(
        text.contains("- Status: `over`, level `error`; replayed\n"),
        "{text}"
    );
}

#[test]
fn sarif_does_not_say_at_least_of_a_cut_read_of_a_non_monotone_rule() {
    let document = sarif_of(vec![cut_no_bound()]);
    let text = document.to_string();
    assert!(!text.contains("at least"), "{text}");
    assert!(text.contains("incomplete"), "{text}");
}

#[test]
fn table_prints_a_fractional_mean_budget_as_written() {
    let mut result = plain(Status::Within, Level::Warning, &FLAT_14);
    result.budget.daily_mean = 2.5;
    result.budget.daily_peak = 10;
    assert!(table_of(vec![result]).contains("2.5 / 10"));
}

#[test]
fn table_puts_a_new_rule_as_new_and_a_known_base_as_its_mean() {
    let new = plain(Status::Within, Level::Warning, &FLAT_14);
    assert!(
        table_of(vec![new])
            .lines()
            .nth(2)
            .unwrap()
            .contains(" new ")
    );
    let mut known = plain(Status::Within, Level::Warning, &FLAT_14);
    known.base = Some(Base {
        daily_mean: 3.2,
        daily_peak: Peak {
            date: date(2026, 11, 20),
            alerts: 9,
        },
    });
    let text = table_of(vec![known]);
    let row = text.lines().nth(2).unwrap();
    assert!(row.contains("3.2") && !row.contains("new"), "{row}");
}

#[test]
fn table_flattens_a_tenants_control_characters() {
    let result = named(
        "rule",
        "t\nenant\u{1b}[31m",
        Status::Within,
        Level::Warning,
        &FLAT_14,
    );
    let text = table_of(vec![result]);
    assert_eq!(text.lines().count(), 3, "{text:?}");
    assert!(!text.contains('\u{1b}'));
}

#[test]
fn table_samples_follow_the_table_for_the_results_that_have_them() {
    let mut noisy = over();
    noisy.samples = vec![
        Sample {
            key: vec!["host-1".into(), "alice".into()],
            alerts: 212,
        },
        Sample {
            key: vec!["host-2".into()],
            alerts: 3,
        },
    ];
    let quiet = named(
        "quiet rule",
        "other-tenant",
        Status::Within,
        Level::Warning,
        &FLAT_14,
    );
    let text = table_of(vec![noisy, quiet]);
    assert!(
        text.ends_with(
            "\nNoisiest entities, Rare parent of rundll32 on sentinel-prod:\n     212  host-1 / alice\n       3  host-2\n"
        ),
        "{text}"
    );
    assert_eq!(text.matches("Noisiest entities").count(), 1);
}

#[test]
fn table_has_no_samples_section_unless_asked_for() {
    assert!(!table_of(vec![over()]).contains("Noisiest"));
}

// ---- Markdown ----

#[test]
fn markdown_is_the_specs_report_for_its_sample_result() {
    let expected = "\
<!-- opentide-backtest -->

# opentide backtest: 1 error

Window: `2026-11-20T00:00:00Z` to `2026-12-04T00:00:00Z` (14 days), UTC.

## Errors

### `Rare parent of rundll32` on `sentinel-prod`

- Rule file: `rules/rundll32_rare_parent.yaml`
- Status: `over`, level `error`; replayed (`folded`)
- Breached: `daily_mean` 41.2 is over 5
- Breached: `daily_peak` 97 on 2026-11-26 is over 25
- Measured: 577 alerts over 14 days, a mean of 41.2 a day, busiest day 97 (2026-11-26).
- Per day, oldest first: `▄▄▃▄▄▄█▄▄▄▃▄▃▄`
- Base: a mean of 3.2 a day, busiest day 9 (2026-11-26)
- Budget: `daily_mean` 5 (`[budget]`), `daily_peak` 25 (`[budget]`), `breach` error (`[budget]`)
- Reproduce: `opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 --tenant sentinel-prod --samples 5`

```toml
# Over budget on sentinel-prod. To accept it, merge this into backtest.toml first:
[[exceptions]]
name = \"TODO-ticket\"
rule = \"9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40\"
tenants = [\"sentinel-prod\"]
daily_mean = 50                # measured 41.2, plus 20% headroom
daily_peak = 117               # measured 97, plus 20% headroom
reason = \"TODO\"
owner = \"TODO\"
expires = 2027-03-13           # today + 90 days
```
";
    assert_eq!(markdown_of(vec![over()]), expected);
}

#[test]
fn markdown_lists_errors_then_warnings_then_notes_and_leaves_off_out() {
    let text = markdown_of(vec![
        named("a-note", "t", Status::Unsupported, Level::Info, &[]),
        named("a-warning", "t", Status::NoData, Level::Warning, &[0; 14]),
        named("an-error", "t", Status::Incomplete, Level::Error, &FLAT_14),
        named("an-off", "t", Status::Within, Level::Off, &FLAT_14),
        named("another-error", "t", Status::Over, Level::Error, &FLAT_14),
    ]);
    let at = |needle: &str| {
        text.find(needle)
            .unwrap_or_else(|| panic!("{needle} in {text}"))
    };
    assert!(at("## Errors") < at("an-error"));
    assert!(at("an-error") < at("another-error"));
    assert!(at("another-error") < at("## Warnings"));
    assert!(at("## Warnings") < at("a-warning"));
    assert!(at("a-warning") < at("## Notes"));
    assert!(at("## Notes") < at("a-note"));
    assert!(!text.contains("an-off"));
    assert!(text.contains("# opentide backtest: 2 errors, 1 warning\n"));
}

#[test]
fn markdown_has_a_section_only_for_the_levels_present() {
    let warnings = markdown_of(vec![named(
        "w",
        "t",
        Status::NoData,
        Level::Warning,
        &[0; 14],
    )]);
    assert!(warnings.contains("## Warnings") && !warnings.contains("## Errors"));
    assert!(!warnings.contains("## Notes"));
    let notes = markdown_of(vec![named("n", "t", Status::Unsupported, Level::Info, &[])]);
    assert!(notes.contains("## Notes") && !notes.contains("## Warnings"));
    assert!(notes.contains("# opentide backtest: no errors or warnings\n"));
    let quiet = markdown_of(vec![plain(Status::Within, Level::Off, &FLAT_14)]);
    assert!(quiet.contains("# opentide backtest: within budget\n"));
    assert!(!quiet.contains("##"));
    let empty = markdown_of(Vec::new());
    assert!(empty.contains("# opentide backtest: no rules selected\n"));
    let mut skipped = plain(Status::Skipped, Level::Off, &[]);
    skipped.measurement = unmeasured();
    skipped.reason = Some(SkipReason::Unchanged);
    let nothing = markdown_of(vec![skipped.clone(), skipped]);
    assert!(
        nothing.contains("# opentide backtest: nothing to measure\n"),
        "{nothing}"
    );
}

#[test]
fn markdown_is_the_same_bytes_on_a_re_run_and_holds_no_time_but_the_window() {
    let one = markdown_of(vec![over()]);
    let two = markdown_of(vec![over()]);
    assert_eq!(one, two);
    assert!(one.starts_with("<!-- opentide-backtest -->\n"));
}

#[test]
fn markdown_keeps_pipes_backticks_and_multibyte_names_inside_code_spans() {
    let mut result = named(
        "a|b `c` é✓ ü",
        "tenant|`x`",
        Status::Over,
        Level::Error,
        &SPEC_DAILY,
    );
    result.rule.path = "rules/with `tick`|pipe.yaml".into();
    result.breaches = vec![Breach::DailyMean];
    let text = markdown_of(vec![result]);
    assert!(
        text.contains("### `` a\\|b `c` é✓ ü `` on `` tenant\\|`x` ``\n"),
        "{text}"
    );
    assert!(
        text.contains("- Rule file: `` rules/with `tick`\\|pipe.yaml ``\n"),
        "{text}"
    );
}

#[test]
fn markdown_never_holds_a_grouping_key() {
    let mut result = over();
    result.samples = vec![Sample {
        key: vec!["secret-host-7".into()],
        alerts: 212,
    }];
    let text = markdown_of(vec![result]);
    assert!(!text.contains("secret-host-7"));
    assert!(!text.contains("212"));
}

#[test]
fn markdown_gives_the_exception_block_to_an_over_result_and_to_no_other_status() {
    for status in Status::ALL.iter().copied() {
        let mut result = plain(status, Level::Error, &SPEC_DAILY);
        result.breaches = vec![Breach::DailyMean, Breach::DailyPeak];
        let text = markdown_of(vec![result]);
        assert_eq!(
            text.contains("[[exceptions]]"),
            status == Status::Over,
            "{status:?}: {text}"
        );
    }
}

#[test]
fn markdown_exception_covers_the_measured_values_with_headroom_rounded_up() {
    // 25 alerts a day, every day: a mean of 25 and a peak of 25 -> 30 and 30.
    let mut result = plain(Status::Over, Level::Error, &[25; 14]);
    result.breaches = vec![Breach::DailyMean];
    let text = markdown_of(vec![result]);
    assert!(
        text.contains("daily_mean = 30                # measured 25.0, plus 20% headroom\n"),
        "{text}"
    );
    assert!(
        text.contains("daily_peak = 30                # measured 25, plus 20% headroom\n"),
        "{text}"
    );
}

#[test]
fn markdown_exception_expires_at_today_plus_max_exception_days() {
    let mut run = report(vec![over()]);
    run.today = date(2026, 12, 13);
    run.max_exception_days = 1;
    assert!(
        emit(Format::Markdown, &run).contains("expires = 2026-12-14           # today + 1 days\n")
    );
    run.max_exception_days = 365;
    assert!(
        emit(Format::Markdown, &run)
            .contains("expires = 2027-12-13           # today + 365 days\n")
    );
    run.today = date(2028, 2, 28);
    run.max_exception_days = 1;
    assert!(emit(Format::Markdown, &run).contains("expires = 2028-02-29"));
}

#[test]
fn markdown_exception_of_a_sampled_result_covers_the_upper_bound_of_its_interval() {
    let mut result = over();
    result.measurement.fidelity = Some(Fidelity::Estimated);
    result.measurement.interval = Some(SampleInterval {
        daily_mean: Range {
            low: 30.0,
            high: 52.0,
        },
        daily_peak: Range {
            low: 80.0,
            high: 120.0,
        },
    });
    let text = markdown_of(vec![result]);
    assert!(text.contains("daily_mean = 63"), "{text}");
    assert!(text.contains("daily_peak = 144"), "{text}");
    assert!(text.contains("upper bound of the 90% interval"), "{text}");
}

#[test]
fn markdown_exception_peak_is_never_below_its_mean() {
    let mut result = over();
    result.measurement.interval = Some(SampleInterval {
        daily_mean: Range {
            low: 90.0,
            high: 100.0,
        },
        daily_peak: Range {
            low: 80.0,
            high: 90.0,
        },
    });
    let text = markdown_of(vec![result]);
    assert!(text.contains("daily_mean = 120 "), "{text}");
    assert!(text.contains("daily_peak = 120 "), "{text}");
}

#[test]
fn markdown_exception_for_a_rise_over_the_base_sets_max_increase() {
    let mut result = plain(Status::Over, Level::Error, &[10; 14]);
    result.base = Some(Base {
        daily_mean: 4.0,
        daily_peak: Peak {
            date: date(2026, 11, 20),
            alerts: 6,
        },
    });
    result.budget.daily_mean = 50.0;
    result.budget.daily_peak = 50;
    result.budget.max_increase = Some(2.0);
    result.breaches = vec![Breach::MaxIncrease];
    let text = markdown_of(vec![result]);
    assert!(text.contains("max_increase = 7.2"), "{text}");
    assert!(text.contains("measured +6.0 over the base"), "{text}");
    let without = markdown_of(vec![over()]);
    assert!(!without.contains("max_increase ="), "{without}");
}

#[test]
fn markdown_exception_escapes_a_tenant_in_toml_and_fences_around_backticks() {
    let mut result = over();
    result.tenant = "pro\"d\\`x```y".into();
    let text = markdown_of(vec![result]);
    assert!(
        text.contains("tenants = [\"pro\\\"d\\\\`x```y\"]"),
        "{text}"
    );
    assert!(text.contains("\n````toml\n"), "{text}");
    assert!(text.trim_end().ends_with("````"), "{text}");
}

#[test]
fn markdown_says_what_a_reader_should_know_of_a_result() {
    let mut result = plain(Status::Incomplete, Level::Warning, &FLAT_14);
    result.measurement.lower_bound = vec![LowerBound::Truncated, LowerBound::Partial];
    result.measurement.notes = vec![Note::Clipped, Note::Sampled];
    result.exception = Some(ExceptionRef {
        name: "DET-1432".into(),
        owner: "soc-detection".into(),
        expires: date(2027, 1, 15),
    });
    result.budget.from.insert(
        opentide_compile::backtest::Key::DailyMean,
        Source::Override("emea-splunk".into()),
    );
    let text = markdown_of(vec![result]);
    assert!(
        text.contains("- Lower bound: the count may be too low (truncated, partial)\n"),
        "{text}"
    );
    assert!(text.contains("- Notes: clipped, sampled\n"), "{text}");
    assert!(
        text.contains("- Exception: `DET-1432` (owner `soc-detection`, until 2027-01-15)\n"),
        "{text}"
    );
    assert!(
        text.contains("`daily_mean` 5 (`override emea-splunk`)"),
        "{text}"
    );
}

#[test]
fn markdown_says_at_least_for_a_lower_bound_breach() {
    let mut result = over();
    result.measurement.lower_bound = vec![LowerBound::TimedOut];
    let text = markdown_of(vec![result]);
    assert!(
        text.contains("`daily_mean` at least 41.2 is over 5"),
        "{text}"
    );
    assert!(
        text.contains("`daily_peak` at least 97 on 2026-11-26 is over 25"),
        "{text}"
    );
}

#[test]
fn markdown_names_why_an_unmeasured_result_was_not() {
    let mut result = named("rule", "tenant", Status::Unreachable, Level::Error, &[]);
    result.measurement = unmeasured();
    result.cause = Some("set SENTINEL_TENANT_ID\nand SENTINEL_CLIENT_SECRET".into());
    let text = markdown_of(vec![result]);
    assert!(
        text.contains(
            "- Not measured: set SENTINEL\\_TENANT\\_ID and SENTINEL\\_CLIENT\\_SECRET\n"
        ),
        "{text}"
    );
    assert!(!text.contains("- Measured:"), "{text}");
    assert!(!text.contains("Per day"), "{text}");
    assert!(!text.contains("- Base:"), "{text}");
}

#[test]
fn markdown_says_a_skipped_result_is_skipped_for_its_reason() {
    let mut result = named("rule", "tenant", Status::Skipped, Level::Info, &[]);
    result.measurement = unmeasured();
    result.reason = Some(SkipReason::Retired);
    assert!(markdown_of(vec![result]).contains("- Reason: `retired`\n"));
}

#[test]
fn markdown_counts_one_day_in_the_singular_and_a_new_rule_has_no_base() {
    let mut run = report(vec![plain(Status::Within, Level::Warning, &[2])]);
    run.window = Window::new(
        "2026-12-03T00:00:00Z".parse().unwrap(),
        "2026-12-04T00:00:00Z".parse().unwrap(),
    )
    .unwrap();
    let text = emit(Format::Markdown, &run);
    assert!(text.contains("(1 day), UTC."), "{text}");
    assert!(text.contains("over 1 day, a mean of 2.0 a day"), "{text}");
    assert!(text.contains("- Base: none measured"), "{text}");
}

#[test]
fn markdown_shows_a_ninety_day_sparkline_whole() {
    let days: Vec<u32> = (0..90).map(|day| day % 7).collect();
    let text = markdown_of(vec![plain(Status::Within, Level::Warning, &days)]);
    let line = text
        .lines()
        .find(|line| line.starts_with("- Per day"))
        .unwrap();
    assert_eq!(line.matches(|c: char| ('▁'..='█').contains(&c)).count(), 90);
    assert_eq!(sparkline(&days).chars().count(), 90);
}

// ---- SARIF ----

/// A result's `ruleIndex`.
fn rule_index(result: &serde_json::Value) -> usize {
    usize::try_from(result["ruleIndex"].as_u64().unwrap()).unwrap()
}

fn sarif_validator() -> jsonschema::Validator {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/sarif/sarif-schema-2.1.0.json");
    let schema: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    jsonschema::validator_for(&schema).expect("SARIF's own schema")
}

fn assert_valid_sarif(document: &serde_json::Value) {
    let errors: Vec<String> = sarif_validator()
        .iter_errors(document)
        .map(|error| format!("{error} at {}", error.instance_path()))
        .collect();
    assert!(errors.is_empty(), "{errors:#?}\n{document}");
}

#[test]
fn sarif_of_no_result_is_a_valid_empty_log() {
    let document = sarif_of(Vec::new());
    assert_valid_sarif(&document);
    assert_eq!(document["version"], "2.1.0");
    assert_eq!(document["runs"][0]["results"], serde_json::json!([]));
    assert_eq!(
        document["runs"][0]["tool"]["driver"]["rules"],
        serde_json::json!([])
    );
    assert_eq!(document["runs"][0]["tool"]["driver"]["name"], "opentide");
    assert_eq!(document["runs"][0]["tool"]["driver"]["version"], "1.2.3");
}

#[test]
fn sarif_of_one_over_result_is_on_the_rules_file_at_error() {
    let document = sarif_of(vec![over()]);
    assert_valid_sarif(&document);
    let results = document["runs"][0]["results"].as_array().unwrap();
    assert_eq!(results.len(), 1);
    let result = &results[0];
    assert_eq!(result["ruleId"], "backtest/daily_mean");
    assert_eq!(result["level"], "error");
    assert_eq!(
        result["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
        "rules/rundll32_rare_parent.yaml"
    );
    let text = result["message"]["text"].as_str().unwrap();
    assert!(
        text.contains("Rare parent of rundll32 on sentinel-prod"),
        "{text}"
    );
    assert!(text.contains("over daily_mean, daily_peak"), "{text}");
    assert_eq!(
        document["runs"][0]["tool"]["driver"]["rules"][rule_index(result)]["id"],
        "backtest/daily_mean"
    );
}

#[test]
fn sarif_of_two_results_has_one_per_result_and_each_rule_once() {
    let mut second = named(
        "Second rule",
        "sentinel-prod",
        Status::NoData,
        Level::Warning,
        &[0; 14],
    );
    second.rule.path = "rules/second.yaml".into();
    let mut third = named(
        "Third rule",
        "sentinel-dev",
        Status::NoData,
        Level::Warning,
        &[0; 14],
    );
    third.rule.path = "rules/second.yaml".into();
    let document = sarif_of(vec![over(), second, third]);
    assert_valid_sarif(&document);
    let run = &document["runs"][0];
    let results = run["results"].as_array().unwrap();
    assert_eq!(results.len(), 3);
    let ids: Vec<&str> = results
        .iter()
        .map(|r| r["ruleId"].as_str().unwrap())
        .collect();
    // Sorted by tenant: sentinel-dev first.
    assert_eq!(
        ids,
        [
            "backtest/no_data",
            "backtest/daily_mean",
            "backtest/no_data"
        ]
    );
    let rules: Vec<&str> = run["tool"]["driver"]["rules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|rule| rule["id"].as_str().unwrap())
        .collect();
    assert_eq!(rules, ["backtest/daily_mean", "backtest/no_data"]);
    for result in results {
        let index = rule_index(result);
        assert_eq!(
            run["tool"]["driver"]["rules"][index]["id"],
            result["ruleId"]
        );
    }
    let fingerprints: std::collections::BTreeSet<&str> = results
        .iter()
        .map(|r| {
            r["partialFingerprints"]["opentide/backtest/v1"]
                .as_str()
                .unwrap()
        })
        .collect();
    assert_eq!(fingerprints.len(), 3);
}

#[test]
fn sarif_maps_levels_and_leaves_off_out() {
    let document = sarif_of(vec![
        named("e", "t", Status::Over, Level::Error, &FLAT_14),
        named("w", "t", Status::NoData, Level::Warning, &FLAT_14),
        named("i", "t", Status::Unsupported, Level::Info, &[]),
        named("o", "t", Status::Within, Level::Off, &FLAT_14),
    ]);
    assert_valid_sarif(&document);
    let levels: Vec<(&str, &str)> = document["runs"][0]["results"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| (r["level"].as_str().unwrap(), r["ruleId"].as_str().unwrap()))
        .collect();
    assert_eq!(
        levels,
        [
            ("error", "backtest/over"),
            ("warning", "backtest/no_data"),
            ("note", "backtest/unsupported"),
        ]
    );
}

#[test]
fn sarif_names_the_first_breached_limit_and_falls_back_to_the_status() {
    let id = |breaches: Vec<Breach>| -> String {
        let mut result = plain(Status::Over, Level::Error, &FLAT_14);
        result.breaches = breaches;
        sarif_of(vec![result])["runs"][0]["results"][0]["ruleId"]
            .as_str()
            .unwrap()
            .to_owned()
    };
    assert_eq!(id(vec![Breach::DailyPeak]), "backtest/daily_peak");
    assert_eq!(
        id(vec![Breach::MaxIncrease, Breach::DailyMean]),
        "backtest/max_increase"
    );
    assert_eq!(id(Vec::new()), "backtest/over");
}

#[test]
fn sarif_percent_encodes_a_path_and_never_holds_a_grouping_key() {
    let mut result = over();
    result.rule.path = "rules/my rule#1.yaml".into();
    result.samples = vec![Sample {
        key: vec!["secret-host-7".into()],
        alerts: 212,
    }];
    let text = emit(Format::Sarif, &report(vec![result]));
    assert!(text.contains("rules/my%20rule%231.yaml"), "{text}");
    assert!(!text.contains("secret-host-7"));
    assert_valid_sarif(&serde_json::from_str(&text).unwrap());
}

// ---- Redaction ----

#[test]
fn every_format_masks_a_secret_in_what_it_prints_but_not_the_tenant() {
    let mut result = over();
    result.rule.name = "rule hunter22 name".into();
    result.rule.path = "rules/hunter22.yaml".into();
    result.cause = Some("token hunter22 refused".into());
    result.exception = Some(ExceptionRef {
        name: "hunter22-ticket".into(),
        owner: "owner-hunter22".into(),
        expires: date(2027, 1, 15),
    });
    result.samples = vec![Sample {
        key: vec!["host-hunter22".into()],
        alerts: 4,
    }];
    result.budget.from.insert(
        opentide_compile::backtest::Key::DailyMean,
        Source::Override("over-hunter22".into()),
    );
    result.tenant = "hunter22-tenant".into();
    let mut run = report(vec![result]);
    run.secrets = vec!["hunter22".into(), String::new()];
    for format in Format::ALL {
        let text = emit(format, &run);
        assert!(
            text.contains("hunter22-tenant"),
            "{format:?} keeps the tenant: {text}"
        );
        let without_tenant = text.replace("hunter22-tenant", "");
        assert!(
            !without_tenant.contains("hunter22"),
            "{format:?} leaks the secret: {without_tenant}"
        );
    }
    assert!(emit(Format::Json, &run).contains("rule *** name"));
    assert!(emit(Format::Table, &run).contains("***"));
    assert!(emit(Format::Markdown, &run).contains("token \\*\\*\\* refused"));
}

#[test]
fn a_report_without_secrets_prints_names_unchanged() {
    let text = emit(Format::Json, &report(vec![over()]));
    assert!(text.contains("Rare parent of rundll32"));
    assert!(!text.contains("***"));
}

// ---- Output schema ----

#[test]
fn json_document_validates_against_the_published_output_schema() {
    let schemas = opentide_cli::schemas::Schemas::load();
    let mut schema: serde_json::Value =
        serde_json::from_str(&schemas.output_schema("backtest").to_pretty(2)).unwrap();
    schema["$defs"] = serde_json::from_str(&schemas.defs().to_pretty(2)).unwrap();
    let validator = jsonschema::validator_for(&schema).expect("a valid schema");

    let mut sampled = over();
    sampled.measurement.interval = Some(SampleInterval {
        daily_mean: Range {
            low: 30.5,
            high: 52.0,
        },
        daily_peak: Range {
            low: 80.0,
            high: 120.0,
        },
    });
    sampled.measurement.lower_bound = vec![LowerBound::Aborted];
    sampled.measurement.notes = vec![Note::StateReset];
    sampled.exception = Some(ExceptionRef {
        name: "DET-1".into(),
        owner: "soc".into(),
        expires: date(2027, 1, 15),
    });
    sampled.samples = vec![Sample {
        key: vec!["a".into()],
        alerts: 1,
    }];
    let mut skipped = named("s", "t", Status::Skipped, Level::Off, &[]);
    skipped.measurement = unmeasured();
    skipped.reason = Some(SkipReason::Unchanged);
    let mut unreachable = named("u", "t", Status::Unreachable, Level::Error, &[]);
    unreachable.measurement = unmeasured();
    unreachable.cause = Some("set the variables".into());
    let results = vec![over(), sampled, skipped, unreachable, with_exclusions()];
    for document in [json_of(&results), json_of(&[]), json_of(&results[..1])] {
        let errors: Vec<String> = validator
            .iter_errors(&document)
            .map(|error| format!("{error} at {}", error.instance_path()))
            .collect();
        assert!(errors.is_empty(), "{errors:#?}");
    }
    // A known-bad document is refused: the schema is not vacuous.
    for bad in [
        serde_json::json!({}),
        serde_json::json!({"window": {}, "results": [], "summary": {}}),
        {
            let mut document = json_of(&results[..1]);
            document["results"][0]["status"] = serde_json::json!("fine");
            document
        },
        {
            let mut document = json_of(&results[..1]);
            document["results"][0]["daily_peak"] = serde_json::json!(97);
            document
        },
    ] {
        assert!(!validator.is_valid(&bad), "{bad}");
    }
}

#[test]
fn the_reproduce_command_quotes_a_tenant_that_needs_it() {
    let mut result = over();
    result.tenant = "my tenant's".into();
    let text = emit(Format::Table, &report(vec![result.clone()]));
    assert!(
        text.contains("--tenant \"my tenant's\" --samples 5"),
        "{text}"
    );
    let markdown = emit(Format::Markdown, &report(vec![result]));
    assert!(
        markdown.contains("--tenant \"my tenant's\" --samples 5"),
        "{markdown}"
    );
}

#[test]
fn markdown_names_a_rise_over_the_base_and_the_limit_it_broke() {
    let mut result = plain(Status::Over, Level::Error, &[10; 14]);
    result.base = Some(Base {
        daily_mean: 4.0,
        daily_peak: Peak {
            date: date(2026, 11, 20),
            alerts: 6,
        },
    });
    result.budget.daily_mean = 50.0;
    result.budget.daily_peak = 50;
    result.budget.max_increase = Some(2.5);
    result.breaches = vec![Breach::MaxIncrease];
    let text = markdown_of(vec![result]);
    assert!(
        text.contains(
            "- Breached: `max_increase`: the mean rose by 6.0 a day over the base, over 2.5\n"
        ),
        "{text}"
    );
    assert!(text.contains("`max_increase` 2.5 (`[budget]`)"), "{text}");
}

#[test]
fn markdown_leaves_the_budget_s_max_increase_out_when_it_is_not_checked() {
    let text = markdown_of(vec![over()]);
    assert!(!text.contains(
        "- Budget: `daily_mean` 5 (`[budget]`), `daily_peak` 25 (`[budget]`), `max_increase`"
    ));
    assert!(text.contains("`breach` error (`[budget]`)\n"));
}

#[test]
fn every_format_is_the_same_bytes_whatever_order_the_results_come_in() {
    let mut a = named("A", "tenant-b", Status::Over, Level::Error, &SPEC_DAILY);
    a.rule.uuid = "00000000-0000-4000-8000-000000000001".into();
    let mut b = named("B", "tenant-a", Status::NoData, Level::Warning, &[0; 14]);
    b.rule.uuid = "00000000-0000-4000-8000-000000000002".into();
    let mut c = named("C", "tenant-a", Status::NoData, Level::Warning, &[0; 14]);
    c.rule.uuid = "00000000-0000-4000-8000-000000000001".into();
    let mut d = named("D", "tenant-a", Status::Within, Level::Off, &FLAT_14);
    d.platform = PlatformId::Splunk;
    let forward = vec![a, b, c, d];
    let mut reversed = forward.clone();
    reversed.reverse();
    for format in Format::ALL {
        let one = emit(format, &report(forward.clone()));
        let two = emit(format, &report(reversed.clone()));
        assert_eq!(one, two, "{format:?}");
    }
    let table = emit(Format::Table, &report(reversed));
    let at = |name: &str| {
        table
            .find(&format!("\n{name} "))
            .unwrap_or_else(|| panic!("{name} in {table}"))
    };
    // Platform first (sentinel before splunk, which is off here), then tenant, then uuid.
    assert!(at("C") < at("B") && at("B") < at("A"), "{table}");
}

#[test]
fn markdown_escapes_a_cause_like_any_other_free_text() {
    let mut result = named("rule", "tenant", Status::Unreachable, Level::Error, &[]);
    result.measurement = unmeasured();
    result.cause = Some("set `X` <b>now</b> & ping @octocat [a](http://e)".into());
    let text = markdown_of(vec![result]);
    assert!(
        text.contains("- Not measured: set \\`X\\` &lt;b&gt;now&lt;/b&gt; &amp; ping @\u{200b}octocat \\[a\\](http://e)\n"),
        "{text}"
    );
}

#[test]
fn table_and_sarif_name_the_variables_to_set_for_an_unreachable_tenant() {
    let mut result = named("rule", "tenant", Status::Unreachable, Level::Error, &[]);
    result.measurement = unmeasured();
    result.cause = Some("set SENTINEL_CLIENT_SECRET".into());
    let table = table_of(vec![result.clone()]);
    assert!(
        table.ends_with("\nNot measured, rule on tenant: set SENTINEL_CLIENT_SECRET\n"),
        "{table}"
    );
    let sarif = sarif_of(vec![result]);
    let text = sarif["runs"][0]["results"][0]["message"]["text"]
        .as_str()
        .unwrap();
    assert!(
        text.contains("; not measured: set SENTINEL_CLIENT_SECRET;"),
        "{text}"
    );
}

#[test]
fn a_sarif_fingerprint_follows_rule_tenant_and_status_not_the_limit_and_has_a_region() {
    let fingerprint = |breaches: Vec<Breach>, status: Status, tenant: &str| -> String {
        let mut result = plain(status, Level::Error, &FLAT_14);
        result.breaches = breaches;
        result.tenant = tenant.into();
        sarif_of(vec![result])["runs"][0]["results"][0]["partialFingerprints"]["opentide/backtest/v1"]
            .as_str()
            .unwrap()
            .to_owned()
    };
    let mean = fingerprint(vec![Breach::DailyMean], Status::Over, "t");
    assert_eq!(
        mean,
        fingerprint(vec![Breach::DailyPeak], Status::Over, "t")
    );
    assert_ne!(
        mean,
        fingerprint(vec![Breach::DailyMean], Status::NoData, "t")
    );
    assert_ne!(
        mean,
        fingerprint(vec![Breach::DailyMean], Status::Over, "u")
    );
    let document = sarif_of(vec![over()]);
    assert_valid_sarif(&document);
    assert_eq!(
        document["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["region"],
        serde_json::json!({"startLine": 1})
    );
}

// ---- --samples: the warnings of a result with no keys ----

fn measured_with(plan: PlanKind, grouped: bool, sampled: bool) -> BacktestResult {
    let mut result = over();
    result.measurement.plan = Some(plan);
    result.measurement.grouped = grouped;
    if sampled {
        result.measurement.interval = Some(SampleInterval {
            daily_mean: Range {
                low: 1.0,
                high: 2.0,
            },
            daily_peak: Range {
                low: 1.0,
                high: 2.0,
            },
        });
    }
    result
}

#[test]
fn samples_missing_says_nothing_when_none_were_asked() {
    let ungrouped = measured_with(PlanKind::Folded, false, false);
    assert_eq!(samples_missing(0, &[ungrouped]), Vec::<String>::new());
}

#[test]
fn samples_missing_says_why_a_measured_result_has_no_keys() {
    let prefix = "--samples: no grouping keys for Rare parent of rundll32 on sentinel-prod: ";
    let why = |result| samples_missing(5, &[result]);
    assert_eq!(
        why(measured_with(PlanKind::Native, true, false)),
        [format!(
            "{prefix}the platform's own backtest returns no grouping keys"
        )]
    );
    assert_eq!(
        why(measured_with(PlanKind::Folded, true, true)),
        [format!(
            "{prefix}the result is extrapolated from a sample of runs"
        )]
    );
    assert_eq!(
        why(measured_with(PlanKind::Folded, false, false)),
        [format!(
            "{prefix}the rule's alerts are not grouped by a column"
        )]
    );
}

#[test]
fn a_grouped_rule_that_raised_no_alert_is_not_told_it_is_ungrouped() {
    assert_eq!(
        samples_missing(5, &[measured_with(PlanKind::Folded, true, false)]),
        Vec::<String>::new()
    );
}

#[test]
fn a_result_with_keys_or_nothing_measured_has_no_warning() {
    let mut with_keys = measured_with(PlanKind::Folded, true, false);
    with_keys.samples = vec![Sample {
        key: vec!["a".into()],
        alerts: 1,
    }];
    assert_eq!(samples_missing(5, &[with_keys]), Vec::<String>::new());
    // Skipped, unsupported or unreachable: nothing was measured.
    let mut skipped = over();
    skipped.measurement = unmeasured();
    assert_eq!(samples_missing(5, &[skipped]), Vec::<String>::new());
}

// ---- `--exclusions` ------------------------------------------------------

/// A result with an exclusion of each outcome.
fn with_exclusions() -> BacktestResult {
    use opentide_compile::backtest::exclusions::{Effect, Entry, Outcome};
    let effect = |name: &str, outcome, alerts_removed| Effect {
        entry: Entry {
            name: name.into(),
            source: "rule".into(),
            owner: format!("{SECRET_OWNER}-team"),
            expires: None,
        },
        outcome,
        alerts_removed,
        at_least: false,
        estimated: false,
        overlaps_with: Vec::new(),
        cause: None,
    };
    let mut result = plain(Status::Within, Level::Info, &[1, 1, 1]);
    result.exclusions = Some(vec![
        effect("one", Outcome::Removes, Some(1)),
        Effect {
            at_least: true,
            ..effect("cut", Outcome::Removes, Some(9))
        },
        Effect {
            estimated: true,
            ..effect("sampled", Outcome::Removes, Some(7))
        },
        effect("idle\nentry", Outcome::RemovesNothing, Some(0)),
        Effect {
            overlaps_with: vec!["b".into(), "c".into()],
            ..effect("a", Outcome::Overlaps, Some(0))
        },
        Effect {
            cause: Some("timed <out>".into()),
            ..effect("lost", Outcome::Unknown, None)
        },
    ]);
    result
}

/// What each exclusion removed prints in the table, the Markdown and the JSON,
/// with the entry's texts masked, flat and escaped; SARIF is the budget's alone.
#[test]
fn what_each_exclusion_removed_prints_in_all_but_sarif() {
    let mut report = report(vec![with_exclusions()]);
    report.secrets = vec![SECRET_OWNER.into()];
    let table = emit(Format::Table, &report);
    for line in [
        "  one: removed 1 alert\n",
        "  cut: removed at least 9 alerts\n",
        "  sampled: removed about 7 alerts\n",
        "  idle entry: removed nothing: a candidate for removal\n",
        "  a: removed nothing on its own, but overlaps with b, c: remove one, then measure again\n",
        "  lost: not known: timed <out>\n",
    ] {
        assert!(table.contains(line), "{line}: {table}");
    }
    let markdown = emit(Format::Markdown, &report);
    assert!(
        markdown.contains("- Exclusion `one`: removed 1 alert\n"),
        "{markdown}"
    );
    assert!(markdown.contains("overlaps with `b`, `c`"), "{markdown}");
    assert!(
        markdown.contains("not known: timed &lt;out&gt;"),
        "{markdown}"
    );
    let json = emit(Format::Json, &report);
    assert!(json.contains("\"outcome\": \"overlaps\""), "{json}");
    assert!(json.contains("***-team"), "{json}");
    assert!(!json.contains(SECRET_OWNER), "{json}");
    assert!(!emit(Format::Sarif, &report).contains("overlaps with"));
}

const SECRET_OWNER: &str = "hunter2-value";

// ---- slow queries ----

/// The findings of runs of 2 minutes over a budget of 30 seconds, made as the
/// command makes them: one a `(name, tenant)`, at the level `level`.
fn slow(level: &str, runs: &[(&str, &str)]) -> Vec<SlowQuery> {
    let dir = tempfile::tempdir().unwrap();
    let configurations = dir.path().join(".opentide/configurations");
    std::fs::create_dir_all(&configurations).unwrap();
    std::fs::write(
        configurations.join("lint.toml"),
        format!("[queries]\nmax_runtime = \"30s\"\n\n[codes]\nquery_slow_measured = \"{level}\"\n"),
    )
    .unwrap();
    let workspace = Workspace::open(
        std::sync::Arc::new(OsFs),
        Options {
            roots: RootOptions {
                repo: Some(dir.path().to_path_buf()),
                cwd: dir.path().to_path_buf(),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let budget = Budget::of(&workspace, None).unwrap();
    runs.iter()
        .map(|(name, tenant)| {
            budget
                .finding(&Measured {
                    path: "objects/rules/a rule.yaml".into(),
                    line: Some(12),
                    uuid: Some("00000000-0000-4000-8000-000000000001".into()),
                    name: (*name).into(),
                    platform: "sentinel".into(),
                    in_block: true,
                    tenant: (*tenant).into(),
                    run_time: Duration::from_mins(2),
                })
                .unwrap()
        })
        .collect()
}

fn slow_report(results: Vec<BacktestResult>, lints: Vec<SlowQuery>) -> Report {
    Report {
        lints,
        ..report(results)
    }
}

const SLOW: &str = "The query ran for 2m, over the `max_runtime` of 30s";

#[test]
fn json_lists_the_slow_queries_last_and_only_when_there_is_one() {
    let fast: serde_json::Value = json_of(&[over()]);
    assert_eq!(fast.get("lints"), None);
    let lints = slow("warning", &[("b", "z"), ("b", "a")]);
    let text = emit(Format::Json, &slow_report(vec![over()], lints));
    let document: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert!(text.find("\"summary\"") < text.find("\"lints\""));
    let lints = document["lints"].as_array().unwrap();
    // Ordered by tenant, whatever order they were found in.
    assert_eq!(lints[0]["tenant"], "a");
    assert_eq!(lints[1]["tenant"], "z");
    assert_eq!(lints[0]["code"], "query_slow_measured");
    assert_eq!(lints[0]["severity"], "warning");
    assert_eq!(lints[0]["message"], SLOW);
    assert_eq!(lints[0]["path"], "objects/rules/a rule.yaml");
    assert_eq!(lints[0]["yaml_line"], 11);
    assert_eq!(lints[0]["run_time_ms"], 120_000);
    assert_eq!(lints[0]["max_runtime_ms"], 30_000);
    assert_eq!(document["summary"], fast["summary"]);

    let schemas = opentide_cli::schemas::Schemas::load();
    let mut schema: serde_json::Value =
        serde_json::from_str(&schemas.output_schema("backtest").to_pretty(2)).unwrap();
    schema["$defs"] = serde_json::from_str(&schemas.defs().to_pretty(2)).unwrap();
    let validator = jsonschema::validator_for(&schema).expect("a valid schema");
    assert!(validator.is_valid(&document));
}

#[test]
fn table_lists_the_slow_queries_under_the_results_and_without_any() {
    let lints = slow("advisory", &[("Encoded\nPowerShell", "soc")]);
    let line = format!("\nSlow queries:\n  Encoded PowerShell on soc: {SLOW} (advisory)\n");
    let shown = emit(Format::Table, &slow_report(vec![over()], lints.clone()));
    assert_eq!(shown, table_of(vec![over()]) + &line);
    let off = plain(Status::Within, Level::Off, &FLAT_14);
    let shown = emit(Format::Table, &slow_report(vec![off], lints));
    assert_eq!(
        shown,
        format!("Nothing to report: 1 result at level off.\n{line}")
    );
}

#[test]
fn markdown_has_a_section_of_the_slow_queries() {
    let lints = slow("error", &[("A `rule`", "soc"), ("B", "lab")]);
    let shown = emit(Format::Markdown, &slow_report(vec![over()], lints));
    let section = format!(
        "\n## Slow queries\n\n\
         - `B` on `lab`, level `error`: {SLOW}. Rule file: `objects/rules/a rule.yaml`\n\
         - `` A `rule` `` on `soc`, level `error`: {SLOW}. Rule file: `objects/rules/a rule.yaml`\n"
    );
    assert_eq!(shown, markdown_of(vec![over()]) + &section);
}

#[test]
fn sarif_has_a_result_for_each_slow_query_at_its_level() {
    let plain_log = sarif_of(vec![over()]);
    for (level, sarif, property) in [
        ("error", "error", None),
        ("warning", "warning", None),
        ("advisory", "note", Some("advisory")),
        ("info", "note", None),
    ] {
        let lints = slow(level, &[("R", "soc"), ("R", "lab")]);
        let log: serde_json::Value =
            serde_json::from_str(&emit(Format::Sarif, &slow_report(vec![over()], lints))).unwrap();
        assert_valid_sarif(&log);
        let results = log["runs"][0]["results"].as_array().unwrap();
        assert_eq!(results.len(), 3, "{level}");
        assert_eq!(
            results[0]["ruleId"],
            plain_log["runs"][0]["results"][0]["ruleId"]
        );
        let found = &results[1];
        assert_eq!(found["ruleId"], "query_slow_measured");
        assert_eq!(
            log["runs"][0]["tool"]["driver"]["rules"][rule_index(found)]["id"],
            "query_slow_measured"
        );
        assert_eq!(found["level"], sarif, "{level}");
        assert_eq!(
            found["properties"]
                .get("opentide.level")
                .and_then(|l| l.as_str()),
            property,
            "{level}"
        );
        assert_eq!(found["message"]["text"], format!("R on lab: {SLOW}"));
        let place = &found["locations"][0]["physicalLocation"];
        assert_eq!(
            place["artifactLocation"]["uri"],
            "objects/rules/a%20rule.yaml"
        );
        assert_eq!(place["region"]["startLine"], 12);
        // One alert a tenant, told apart by its fingerprint.
        assert_ne!(
            found["partialFingerprints"],
            results[2]["partialFingerprints"]
        );
    }
}

#[test]
fn a_slow_query_is_masked_in_every_format() {
    for format in [Format::Table, Format::Json, Format::Markdown, Format::Sarif] {
        let mut lints = slow("warning", &[("rule hunter2", "soc")]);
        lints[0].finding.entry.path = "rules/hunter2.yaml".into();
        lints[0].finding.entry.uuid = Some("hunter2".into());
        let shown = emit(
            format,
            &Report {
                secrets: vec![String::new(), "hunter2".into()],
                ..slow_report(vec![over()], lints)
            },
        );
        assert!(shown.contains(SLOW), "{shown}");
        assert!(!shown.contains("hunter2"), "{shown}");
    }
}
