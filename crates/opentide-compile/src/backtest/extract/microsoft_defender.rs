//! Microsoft Defender: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms; RFC 0023 A.2).
//!
//! `schedule.frequency` is `NRT` (streaming), or `<n>H` or `<n>D`. The lookback
//! is `schedule.lookback` when the block sets it (beta); else, for a query that
//! reads a Defender XDR table, the fixed one for the frequency (1H to 4h, 3H to
//! 12h, 12H to 48h, 24H to 30d: what deploy sends, and Defender applies
//! itself); else one frequency back. The service prefilters on
//! `ingestion_time()`.
//!
//! One alert per result (`alert.grouping = alert_per_event`, the default), or
//! one per run with the beta `single_alert`. The cap of 150 alerts per run and
//! the deduplication of runs that see the same entities are unverified (RFC
//! 0023 question 13): they are modelled off and listed in
//! [`Extracted::unverified`].

use std::time::Duration;

use opentide_lower::alert::{Alert, Cap, Schedule as Timing, Setting, Unit as Of, When};
use opentide_lower::form::Unknown;
use opentide_lower::words::PastCap;
use opentide_schema::objects::platform::microsoft_defender::{
    Duration as DefenderDuration,
    required_columns::{DEFENDER_XDR_LOOKBACKS, reads_defender_xdr},
};

use super::{Extracted, Read, Unsupported};
use crate::Json;
use crate::backtest::level::Level;
use crate::backtest::schedule::Clock;
#[cfg(test)]
use crate::backtest::{
    alert_model::{AlertModel, Unit},
    schedule::Schedule,
};

/// What Defender keeps of the data a rule over Defender XDR tables reads (RFC
/// 0023 A.2: 30 days, 90 with an eligible licence).
const XDR_RETENTION: Duration = Duration::from_hours(30 * 24);

/// The schedule and alert model of `block`, a Microsoft Defender rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (not read: Defender's schedule is the block's).
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
    let _ = tenant_setup;
    let schedule = block.get("schedule");
    let frequency = text(schedule, "frequency")
        .ok_or_else(|| Unsupported::Kind("schedule.frequency is required".to_owned()))?;
    let frequency_read = DefenderDuration::parse(frequency).ok_or_else(|| {
        Unsupported::Kind(format!(
            "schedule.frequency {frequency:?} is not NRT, <n>H or <n>D"
        ))
    })?;

    let query = block.get("query").and_then(Json::as_str);
    let shape = query.and_then(opentide_kql::shape::shape);
    let reads_xdr = query.is_some_and(reads_defender_xdr);
    let mut unverified = Vec::new();

    let timing = if frequency_read == DefenderDuration::NearRealTime {
        Timing::new(When::Stream, None)
    } else {
        let every = span(frequency_read, "schedule.frequency", frequency)?;
        let lookback = if let Some(lookback) = text(schedule_of(block), "lookback") {
            let read = DefenderDuration::parse(lookback)
                .filter(|read| *read != DefenderDuration::NearRealTime)
                .ok_or_else(|| {
                    Unsupported::Kind(format!(
                        "schedule.lookback {lookback:?} is not <n>H or <n>D"
                    ))
                })?;
            Setting::rule(span(read, "schedule.lookback", lookback)?)
        } else if reads_xdr
            && let Some(hours) = frequency_read.hours().and_then(fixed_lookback_hours)
        {
            Setting::engine(Duration::from_hours(hours))
        } else {
            if shape.is_none() {
                unverified.push(
                    "the query could not be read, so it is taken to read Microsoft Sentinel \
                     data only and each run reads one frequency back"
                        .to_owned(),
                );
            }
            Setting::default(every)
        };
        Timing::new(When::Every(Setting::rule(every)), Some(lookback))
    };

    let single = block
        .get("alert")
        .and_then(|alert| alert.get("grouping"))
        .and_then(Json::as_str);
    let unit = match single {
        None | Some("alert_per_event") => Of::Row,
        Some("single_alert") => Of::Run,
        Some(other) => {
            return Err(Unsupported::Kind(format!(
                "alert.grouping {other:?} is neither alert_per_event nor single_alert"
            )));
        }
    };
    let mut alert = Alert::new(timing, unit);
    if alert.unit == Of::Row {
        alert.cap = Some(Cap {
            n: Setting::Open(
                Unknown::new(
                    "microsoft_defender::alerts_per_run",
                    "Microsoft documents a cap of 150 alerts for a run, and what becomes of the \
                     results past it is not confirmed on a tenant.",
                ),
                None,
            ),
            past: PastCap::Drop,
        });
        unverified.push(
            "a run is modelled as raising an alert for every result: a cap of 150 alerts per run \
             is not modelled (unverified, RFC 0023 question 13)"
                .to_owned(),
        );
    }
    unverified.push(
        "runs that see the same entities are modelled as raising an alert each: deduplication by \
         entity is not modelled (unverified, RFC 0023 question 13)"
            .to_owned(),
    );

    let level = Level::new(alert, Clock::Ingest);
    Ok(Read {
        extracted: Extracted {
            schedule: level.schedule(),
            model: level.model(),
            retention: reads_xdr.then_some(XDR_RETENTION),
            source_note: shape.and_then(|shape| tables_note(&shape.tables)),
            unverified,
            not_counted: None,
            append_search: None,
            scope: Vec::new(),
            reads_tenant_default: false,
        },
        level,
    })
}

/// The block's `schedule` object.
fn schedule_of(block: &Json) -> Option<&Json> {
    block.get("schedule")
}

/// A non-empty string at `key` of `object`.
fn text<'a>(object: Option<&'a Json>, key: &str) -> Option<&'a str> {
    object
        .and_then(|object| object.get(key))
        .and_then(Json::as_str)
        .filter(|text| !text.is_empty())
}

/// `duration` as a span of time, for `path`'s value `written`.
fn span(duration: DefenderDuration, path: &str, written: &str) -> Result<Duration, Unsupported> {
    duration
        .hours()
        .and_then(|hours| hours.checked_mul(3600))
        .map(Duration::from_secs)
        .ok_or_else(|| Unsupported::Kind(format!("{path} {written:?} is too long")))
}

/// The lookback Defender fixes for a rule over Defender XDR data that runs
/// every `frequency_hours`, in hours; `None` for a frequency it fixes none for.
fn fixed_lookback_hours(frequency_hours: u64) -> Option<u64> {
    DEFENDER_XDR_LOOKBACKS
        .iter()
        .find(|(every, _)| *every == frequency_hours)
        .map(|(_, lookback)| *lookback)
}

/// The tables the query reads, in order of first mention.
fn tables_note<T>(tables: &[(String, T)]) -> Option<String> {
    let mut names: Vec<&str> = Vec::new();
    for (table, _) in tables {
        if !names.contains(&table.as_str()) {
            names.push(table);
        }
    }
    (!names.is_empty()).then(|| format!("the query reads {}", names.join(", ")))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
        read(block, tenant_setup).map(|read| read.extracted)
    }

    const HOUR: Duration = Duration::from_hours(1);
    const DAY: Duration = Duration::from_hours(24);

    /// A query over a Defender XDR table, and one over Microsoft Sentinel data
    /// only.
    const XDR: &str = "DeviceProcessEvents | where FileName == 'x.exe'";
    const SENTINEL: &str = "SecurityEvent | where EventID == 4625";

    fn run(query: &str, schedule: &str, alert: &str) -> Result<Extracted, Unsupported> {
        let block = format!(r#"{{"query":"{query}","schedule":{schedule}{alert}}}"#);
        extract(&Json::parse(&block).unwrap(), &Json::Null)
    }

    fn interval(frequency: &str, query: &str) -> Schedule {
        run(query, &format!(r#"{{"frequency":"{frequency}"}}"#), "")
            .unwrap()
            .schedule
    }

    fn kind(result: Result<Extracted, Unsupported>) -> String {
        match result {
            Err(Unsupported::Kind(text)) => text,
            other => panic!("expected Unsupported::Kind, got {other:?}"),
        }
    }

    #[test]
    fn nrt_is_streaming_on_the_ingest_clock() {
        assert_eq!(
            interval("NRT", XDR),
            Schedule::Streaming {
                delay: Duration::ZERO,
                clock: Clock::Ingest
            }
        );
    }

    /// Each frequency Defender fixes a lookback for, over a Defender XDR
    /// table: 1H to 4h, 3H to 12h, 12H to 48h, 24H to 30d.
    #[test]
    fn a_defender_xdr_query_reads_the_fixed_lookback_for_its_frequency() {
        for (frequency, every, lookback) in [
            ("1H", HOUR, 4 * HOUR),
            ("3H", 3 * HOUR, 12 * HOUR),
            ("12H", 12 * HOUR, 48 * HOUR),
            ("24H", DAY, 30 * DAY),
            ("1D", DAY, 30 * DAY),
        ] {
            assert_eq!(
                interval(frequency, XDR),
                Schedule::interval(every, lookback, Duration::ZERO, Clock::Ingest),
                "{frequency}"
            );
        }
    }

    /// A query over Sentinel data only sets its own: one frequency back.
    #[test]
    fn a_query_over_sentinel_data_reads_one_frequency_back() {
        for (frequency, every) in [("1H", HOUR), ("3H", 3 * HOUR), ("24H", DAY), ("1D", DAY)] {
            assert_eq!(
                interval(frequency, SENTINEL),
                Schedule::interval(every, every, Duration::ZERO, Clock::Ingest),
                "{frequency}"
            );
        }
    }

    /// A frequency Defender fixes no lookback for reads one frequency back,
    /// whatever the query reads.
    #[test]
    fn another_frequency_reads_one_frequency_back() {
        for (frequency, every) in [("2H", 2 * HOUR), ("6H", 6 * HOUR), ("2D", 2 * DAY)] {
            assert_eq!(
                interval(frequency, XDR),
                Schedule::interval(every, every, Duration::ZERO, Clock::Ingest),
                "{frequency}"
            );
        }
    }

    #[test]
    fn a_stated_lookback_wins_over_the_fixed_one() {
        let got = run(XDR, r#"{"frequency":"1H","lookback":"2D"}"#, "").unwrap();
        assert_eq!(
            got.schedule,
            Schedule::interval(HOUR, 2 * DAY, Duration::ZERO, Clock::Ingest)
        );
        let got = run(SENTINEL, r#"{"frequency":"3H","lookback":"6H"}"#, "").unwrap();
        assert_eq!(got.schedule.lookback(), 6 * HOUR);
        // A lookback equal to the frequency, and 30 days, the beta's bound.
        let got = run(SENTINEL, r#"{"frequency":"1H","lookback":"1H"}"#, "").unwrap();
        assert_eq!(got.schedule.lookback(), HOUR);
        let got = run(SENTINEL, r#"{"frequency":"1H","lookback":"720H"}"#, "").unwrap();
        assert_eq!(got.schedule.lookback(), 30 * DAY);
    }

    /// `validate` judges a lookback shorter than the frequency; the schedule
    /// is as written.
    #[test]
    fn a_lookback_shorter_than_the_frequency_is_returned_as_written() {
        let got = run(XDR, r#"{"frequency":"12H","lookback":"1H"}"#, "").unwrap();
        assert_eq!(got.schedule.every(), Some(12 * HOUR));
        assert_eq!(got.schedule.lookback(), HOUR);
    }

    /// An `IdentityInfo` or `let` alias is not a Defender XDR table: the
    /// reading is the parse's.
    #[test]
    fn identity_info_and_an_alias_are_not_defender_xdr_tables() {
        assert_eq!(interval("1H", "IdentityInfo | take 1").lookback(), HOUR);
        assert_eq!(
            interval(
                "1H",
                "let DeviceEvents = datatable(a:string)[]; DeviceEvents"
            )
            .lookback(),
            HOUR
        );
        assert_eq!(
            interval("1H", "union SecurityEvent, DeviceNetworkEvents").lookback(),
            4 * HOUR
        );
    }

    #[test]
    fn a_missing_or_unreadable_schedule_is_unsupported_naming_the_field() {
        assert_eq!(kind(run(XDR, r"{}", "")), "schedule.frequency is required");
        assert_eq!(
            kind(run(XDR, r#"{"frequency":""}"#, "")),
            "schedule.frequency is required"
        );
        for bad in ["1h", "PT1H", "0H", "01H", "H", "1W"] {
            assert_eq!(
                kind(run(XDR, &format!(r#"{{"frequency":"{bad}"}}"#), "")),
                format!("schedule.frequency {bad:?} is not NRT, <n>H or <n>D"),
                "{bad}"
            );
        }
        for bad in ["NRT", "1h", "0D"] {
            assert_eq!(
                kind(run(
                    XDR,
                    &format!(r#"{{"frequency":"1H","lookback":"{bad}"}}"#),
                    ""
                )),
                format!("schedule.lookback {bad:?} is not <n>H or <n>D"),
                "{bad}"
            );
        }
        assert_eq!(
            kind(extract(&Json::parse("{}").unwrap(), &Json::Null)),
            "schedule.frequency is required"
        );
    }

    /// A count whose seconds overflow is refused, not wrapped.
    #[test]
    fn a_frequency_too_long_to_count_in_seconds_is_unsupported() {
        let count = u64::MAX / 3600 + 1;
        assert_eq!(
            kind(run(XDR, &format!(r#"{{"frequency":"{count}H"}}"#), "")),
            format!("schedule.frequency \"{count}H\" is too long")
        );
        let count = u64::MAX / 3600;
        assert_eq!(
            interval(&format!("{count}H"), SENTINEL).every(),
            Some(Duration::from_secs(count * 3600))
        );
        // `<n>D` that overflows hours.
        let days = u64::MAX / 24 + 1;
        assert_eq!(
            kind(run(XDR, &format!(r#"{{"frequency":"{days}D"}}"#), "")),
            format!("schedule.frequency \"{days}D\" is too long")
        );
    }

    #[test]
    fn one_alert_per_result_by_default_and_per_event() {
        for alert in [
            "",
            r#","alert":{"grouping":"alert_per_event"}"#,
            r#","alert":{}"#,
        ] {
            let got = run(XDR, r#"{"frequency":"1H"}"#, alert).unwrap();
            assert_eq!(got.model, AlertModel::new(Unit::PerResult), "{alert}");
        }
    }

    #[test]
    fn single_alert_is_one_alert_per_run() {
        let got = run(
            XDR,
            r#"{"frequency":"1H"}"#,
            r#","alert":{"grouping":"single_alert"}"#,
        )
        .unwrap();
        assert_eq!(got.model, AlertModel::new(Unit::PerRun));
        // The cap and entity dedup are modelled off whatever the grouping.
        assert_eq!(got.model.cap, None);
        assert_eq!(got.model.dedup, crate::backtest::Dedup::None);
    }

    #[test]
    fn an_unknown_grouping_is_unsupported() {
        assert_eq!(
            kind(run(
                XDR,
                r#"{"frequency":"1H"}"#,
                r#","alert":{"grouping":"alertPerEvent"}"#
            )),
            "alert.grouping \"alertPerEvent\" is neither alert_per_event nor single_alert"
        );
    }

    /// The unverified list: the cap only where a run can raise several
    /// alerts; the entity dedup always.
    #[test]
    fn the_unverified_behaviours_are_listed_and_modelled_off() {
        const CAP: &str = "a run is modelled as raising an alert for every result: a cap of 150 alerts per run is not modelled (unverified, RFC 0023 question 13)";
        const DEDUP: &str = "runs that see the same entities are modelled as raising an alert each: deduplication by entity is not modelled (unverified, RFC 0023 question 13)";
        let per_event = run(XDR, r#"{"frequency":"1H"}"#, "").unwrap();
        assert_eq!(per_event.unverified, [CAP, DEDUP]);
        let single = run(
            XDR,
            r#"{"frequency":"1H"}"#,
            r#","alert":{"grouping":"single_alert"}"#,
        )
        .unwrap();
        assert_eq!(single.unverified, [DEDUP]);
        assert_eq!(single.not_counted, None);
    }

    /// A query that does not parse is taken to read Sentinel data only, and
    /// the plan says so.
    #[test]
    fn an_unreadable_query_falls_to_one_frequency_back_and_says_so() {
        let got = run("DeviceEvents |||| where (", r#"{"frequency":"1H"}"#, "").unwrap();
        assert_eq!(got.schedule.lookback(), HOUR);
        assert_eq!(got.unverified.len(), 3);
        assert!(got.unverified[0].starts_with("the query could not be read"));
        // A readable query, or a stated lookback, needs no such note.
        let got = run(SENTINEL, r#"{"frequency":"1H"}"#, "").unwrap();
        assert_eq!(got.unverified.len(), 2);
        let got = run(
            "DeviceEvents |||| where (",
            r#"{"frequency":"1H","lookback":"2H"}"#,
            "",
        )
        .unwrap();
        assert_eq!(got.unverified.len(), 2);
        assert_eq!(got.schedule.lookback(), 2 * HOUR);
    }

    #[test]
    fn the_retention_is_30_days_for_a_defender_xdr_query_only() {
        let retention = |frequency: &str, query: &str| {
            run(query, &format!(r#"{{"frequency":"{frequency}"}}"#), "")
                .unwrap()
                .retention
        };
        assert_eq!(retention("1H", XDR), Some(30 * DAY));
        assert_eq!(retention("NRT", XDR), Some(30 * DAY));
        assert_eq!(retention("1H", SENTINEL), None);
        assert_eq!(retention("NRT", SENTINEL), None);
    }

    #[test]
    fn the_source_is_the_tables_the_query_reads() {
        let got = run(
            "DeviceProcessEvents | join (DeviceNetworkEvents) on DeviceId | union DeviceProcessEvents",
            r#"{"frequency":"1H"}"#,
            "",
        )
        .unwrap();
        assert_eq!(
            got.source_note.as_deref(),
            Some("the query reads DeviceProcessEvents, DeviceNetworkEvents")
        );
        let got = run("print 1", r#"{"frequency":"1H"}"#, "").unwrap();
        assert_eq!(got.source_note, None);
    }

    /// Nothing indexes into text: a multi-byte query and tenant.
    #[test]
    fn a_multi_byte_query_and_tenant_setup_are_read_whole() {
        let block = Json::parse(
            r#"{"query":"DeviceEvents | where Name == 'é日本語'","schedule":{"frequency":"1H"}}"#,
        )
        .unwrap();
        let setup = Json::parse(r#"{"name":"テナント"}"#).unwrap();
        let got = extract(&block, &setup).unwrap();
        assert_eq!(got.schedule.lookback(), 4 * HOUR);
    }
}
