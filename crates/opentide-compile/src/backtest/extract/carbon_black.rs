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

use opentide_lower::alert::{Dedup as Same, Unit as Of, When};
use vstd::prelude::*;

use super::{Extracted, Read, Unsupported, plain_alert, plain_schedule};
use crate::Json;
use crate::backtest::level::Level;
use crate::backtest::schedule::Clock;
#[cfg(test)]
use crate::backtest::{
    alert_model::{Dedup, Unit},
    schedule::Schedule,
};
use crate::carbon_black::watchlist;

pub mod meaning;

/// How long Carbon Black Cloud keeps the events a process search reads (A.11).
const RETENTION: Duration = Duration::from_hours(30 * 24);

/// The column a Carbon Black Cloud alert is grouped by.
#[verus_verify]
const GROUP: &str = "threat_id";

/// The schedule and alert model of `block`, a Carbon Black Cloud watchlist
/// report's block as `modifiers::rule_for_tenant` returns it for a tenant, with
/// that tenant's `setup` (its `watchlist` is the default of a block that names
/// none, read by the function deploy uses).
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
    let level = level();
    let own = block
        .get("watchlist")
        .and_then(Json::as_str)
        .map(str::to_owned);
    let watchlist = watchlist(own.as_ref(), tenant_setup.get("watchlist"));
    Ok(Read {
        extracted: Extracted {
            schedule: level.schedule(),
            model: level.model(),
            retention: Some(RETENTION),
            source_note: (!watchlist.is_empty()).then(|| format!("the watchlist {watchlist:?}")),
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
            scope: Vec::new(),
            reads_tenant_default: false,
        },
        level,
    })
}

/// The alert level of a watchlist rule, the same for every block.
#[verus_spec(level => ensures meaning::says(level))]
pub(super) fn level() -> Level {
    let mut alert = plain_alert(plain_schedule(When::Stream, None), Of::Event);
    let by = vec![GROUP.to_owned()];
    proof! { assert(by.deep_view() =~= seq!["threat_id"@]); }
    alert.dedup = Some(Same::Columns(by, None));
    Level::new(alert, Clock::Event)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
        read(block, tenant_setup).map(|read| read.extracted)
    }

    fn run(block: &Json) -> Extracted {
        extract(block, &Json::Null).unwrap()
    }

    fn block(watchlist: Json) -> Json {
        Json::Object([("watchlist".to_owned(), watchlist)].into_iter().collect())
    }

    fn with_setup(block: &Json, setup: &Json) -> Extracted {
        extract(block, setup).unwrap()
    }

    #[test]
    fn a_watchlist_is_the_blocks_else_the_tenants_else_none() {
        let tenant = Json::Object(
            [("watchlist".to_owned(), Json::str("Tenant défaut 😀"))]
                .into_iter()
                .collect(),
        );
        // The block's own wins, multi-byte text as it is.
        assert_eq!(
            with_setup(&block(Json::str("Règles é")), &tenant)
                .source_note
                .as_deref(),
            Some("the watchlist \"Règles é\"")
        );
        // A block with none, or a blank one, takes the tenant's.
        for own in [Json::Null, Json::str(""), Json::Int(3)] {
            assert_eq!(
                with_setup(&block(own), &tenant).source_note.as_deref(),
                Some("the watchlist \"Tenant défaut 😀\"")
            );
        }
        assert_eq!(
            with_setup(&Json::Null, &tenant).source_note.as_deref(),
            Some("the watchlist \"Tenant défaut 😀\"")
        );
        // Neither: none. A blank tenant value is none too.
        assert_eq!(run(&block(Json::str(""))).source_note, None);
        assert_eq!(run(&Json::Null).source_note, None);
        let blank = Json::Object(
            [("watchlist".to_owned(), Json::str(""))]
                .into_iter()
                .collect(),
        );
        assert_eq!(with_setup(&Json::Null, &blank).source_note, None);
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
