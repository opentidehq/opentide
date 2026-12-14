//! Carbon Black Cloud: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms; RFC 0023 A.11).
//!
//! A watchlist's query IOC is evaluated continuously (every 5 minutes over a
//! rolling hour, and not retroactive), on the event's time: a streaming
//! schedule, one candidate alert per matching event. The alert store groups
//! the hits of one threat into one alert, so the model deduplicates by
//! `threat_id`; the grouping is unverified for watchlist alerts (RFC 0023
//! question 14) and is listed in [`Extracted::unverified`]. Raw watchlist hits
//! do not count, and the alert is what is modelled. The platform keeps 30 days
//! of events.

use std::time::Duration;

use super::{Extracted, Unsupported};
use crate::Json;
use crate::backtest::alert_model::{AlertModel, Dedup, Unit};
use crate::backtest::schedule::{Clock, Schedule};

/// How long Carbon Black Cloud keeps the events a process search reads (A.11).
const RETENTION: Duration = Duration::from_hours(30 * 24);

/// The column a Carbon Black Cloud alert is grouped by.
const GROUP: &str = "threat_id";

/// The schedule and alert model of `block`, a Carbon Black Cloud watchlist
/// report's block as `modifiers::rule_for_tenant` returns it for a tenant, with
/// that tenant's `setup` (not read: the watchlist's window is the platform's).
pub(super) fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
    let _ = tenant_setup;
    let mut model = AlertModel::new(Unit::PerEvent);
    model.dedup = Dedup::ByColumns(vec![GROUP.to_owned()]);
    let watchlist = block
        .get("watchlist")
        .and_then(Json::as_str)
        .filter(|name| !name.trim().is_empty());
    Ok(Extracted {
        schedule: Schedule::Streaming {
            delay: Duration::ZERO,
            clock: Clock::Event,
        },
        model,
        retention: Some(RETENTION),
        source_note: watchlist.map(|name| format!("the watchlist {name:?}")),
        unverified: vec![
            "alerts are grouped by threat_id, one per distinct process_guid of a report (not \
             confirmed for watchlist alerts, RFC 0023 question 14)"
                .to_owned(),
            "the watchlist evaluates every 5 minutes over a rolling hour and is not \
             retroactive; the model has one candidate alert per matching event"
                .to_owned(),
        ],
        not_counted: None,
        append_search: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(block: &Json) -> Extracted {
        extract(block, &Json::Null).unwrap()
    }

    fn block(watchlist: Json) -> Json {
        Json::Object([("watchlist".to_owned(), watchlist)].into_iter().collect())
    }

    #[test]
    fn a_watchlist_is_named_and_a_blank_or_missing_one_is_not() {
        assert_eq!(
            run(&block(Json::str("Tide"))).source_note.as_deref(),
            Some("the watchlist \"Tide\"")
        );
        for watchlist in [Json::str(""), Json::str("  "), Json::Null, Json::Int(3)] {
            assert_eq!(run(&block(watchlist)).source_note, None);
        }
        assert_eq!(run(&Json::Null).source_note, None);
    }

    #[test]
    fn an_alert_is_one_per_threat_over_thirty_days_of_events() {
        let extracted = run(&Json::Null);
        assert_eq!(
            extracted.model.dedup,
            Dedup::ByColumns(vec!["threat_id".into()])
        );
        assert_eq!(extracted.model.unit, Unit::PerEvent);
        assert_eq!(extracted.retention, Some(Duration::from_hours(720)));
        assert_eq!(extracted.unverified.len(), 2);
        assert_eq!(
            extracted.schedule,
            Schedule::Streaming {
                delay: Duration::ZERO,
                clock: Clock::Event
            }
        );
    }
}
