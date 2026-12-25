//! SentinelOne: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms; RFC 0023 A.7).
//!
//! STAR rules are real-time: a streaming schedule on the event's time, one
//! candidate alert per matching event (`condition.type = "Single Event"`), or,
//! for `"Correlation"`, one per entity whose sub-query matches meet
//! `matches_required` within `time_window`, in list order when `match_in_order`.
//! `condition.cool_off` stops a repeat alert for a while. Its upper bound and
//! its scope are not documented, and the console's member for it is
//! `coolOffSettings` (opentide#3599), so it is read from the block's own
//! `cool_off` key and never from the vendor's member.
//!
//! Retention (Deep Visibility, 14 days by default) is the tenant's choice, so
//! none is stated.

use std::time::Duration;

use opentide_lower::alert::{
    Alert, Schedule as Timing, Setting, Stops, Suppression as Quiet, Unit as Of, When,
};
use opentide_schema::objects::platform::sentinel_one::window_minutes;

use super::unsupported::SENTINEL_ONE_MATCH_COUNTS;
use super::{Extracted, Read, Unsupported, bounded, no_key};
use crate::Json;
#[cfg(test)]
use crate::backtest::alert_model::Suppression;
use crate::backtest::alert_model::{Correlation, Unit};
use crate::backtest::level::Level;
use crate::backtest::schedule::Clock;

/// The schedule and alert model of `block`, a SentinelOne STAR rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (not read).
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
    let _ = tenant_setup;
    let condition = block
        .get("condition")
        .ok_or_else(|| Unsupported::Kind("condition is required".to_owned()))?;
    let kind = condition
        .get("type")
        .and_then(Json::as_str)
        .ok_or_else(|| Unsupported::Kind("condition.type is required".to_owned()))?;
    let mut unverified = Vec::new();
    // A correlation is a sequence in the rule's query: each row of it is an alert.
    let mut alert = Alert::new(Timing::new(When::Stream, None), Of::Event);
    let mut correlation_read = None;

    // The entity a cool-off is counted for, where the condition names one.
    let mut entity = None;
    match kind {
        "Single Event" => {}
        "Correlation" => {
            let correlation = condition
                .get("correlation")
                .filter(|value| !value.is_null())
                .ok_or_else(|| {
                    Unsupported::Kind("condition.correlation is required for a Correlation".into())
                })?;
            let (read, name) = correlation_of(correlation)?;
            correlation_read = Some(read);
            alert.unit = Of::Row;
            entity = Some(name);
        }
        other => {
            return Err(Unsupported::Kind(format!(
                "condition.type {other:?} is not Single Event or Correlation"
            )));
        }
    }

    // Null and `""` are no cool-off, as deploy reads it (`typed::set`).
    let cool_off = condition
        .get("cool_off")
        .filter(|value| !value.is_null() && value.as_str() != Some(""));
    if let Some(value) = cool_off {
        let text = value.as_str().ok_or_else(|| {
            Unsupported::Kind("condition.cool_off is not a duration in minutes or hours".to_owned())
        })?;
        let duration = span("condition.cool_off", text)?;
        alert.suppression = Some(Quiet {
            lasts: Setting::rule(duration),
            by: entity.iter().cloned().collect(),
            missing_key: Err(no_key("sentinel_one", "SentinelOne")),
            stops: Stops::Alert,
        });
        unverified.push(match &entity {
            Some(entity) => format!(
                "cool_off is modelled per {entity}: its scope is not documented (deploy sends it \
                 as it is written, opentide#3599)"
            ),
            None => "cool_off is modelled for the whole rule: its scope is not documented (deploy \
                     sends it as it is written, opentide#3599)"
                .to_owned(),
        });
    }

    let level = Level::new(alert, Clock::Event);
    let mut model = level.model();
    if correlation_read.is_some() {
        // The simulator correlates the sub-queries' matches itself, each event a
        // candidate, and keys them on `group_by`: an entity's matches correlate
        // with its own and no other's.
        model.unit = Unit::PerEvent;
        model.group_by = entity.into_iter().collect();
        model.correlation = correlation_read;
    }
    Ok(Read {
        extracted: Extracted {
            schedule: level.schedule(),
            model,
            retention: None,
            source_note: None,
            unverified,
            not_counted: None,
            append_search: None,
            scope: Vec::new(),
            reads_tenant_default: false,
        },
        level,
    })
}

/// A span `30m` or `2h`, as deploy reads it, and no longer than the epoch's
/// bound ([`bounded`]).
fn span(path: &str, text: &str) -> Result<Duration, Unsupported> {
    window_minutes(text)
        .and_then(|minutes| u128::try_from(minutes).ok())
        .and_then(|minutes| bounded(minutes * 60))
        .ok_or_else(|| {
            Unsupported::Kind(format!(
                "{path} {text:?} is not a duration in minutes (30m) or hours (2h), or is too long"
            ))
        })
}

/// A correlation, and the entity it correlates on.
fn correlation_of(correlation: &Json) -> Result<(Correlation, String), Unsupported> {
    let entity = correlation
        .get("entity")
        .and_then(Json::as_str)
        .filter(|entity| !entity.trim().is_empty())
        .ok_or_else(|| Unsupported::Kind("condition.correlation.entity is required".to_owned()))?;
    let ordered = correlation
        .get("match_in_order")
        .and_then(Json::as_bool)
        .ok_or_else(|| {
            Unsupported::Kind("condition.correlation.match_in_order is required".to_owned())
        })?;
    let window = correlation
        .get("time_window")
        .and_then(Json::as_str)
        .ok_or_else(|| {
            Unsupported::Kind("condition.correlation.time_window is required".to_owned())
        })?;
    let within = span("condition.correlation.time_window", window)?;
    let sub_queries = correlation
        .get("sub_queries")
        .and_then(Json::as_array)
        .filter(|list| !list.is_empty())
        .ok_or_else(|| {
            Unsupported::Kind("condition.correlation.sub_queries is required".to_owned())
        })?;
    let mut required = Vec::new();
    for (index, sub_query) in sub_queries.iter().enumerate() {
        let count = sub_query
            .get("matches_required")
            .and_then(Json::as_u64)
            .filter(|count| *count > 0)
            .and_then(|count| u32::try_from(count).ok())
            .ok_or_else(|| {
                Unsupported::Kind(format!(
                    "condition.correlation.sub_queries[{index}].matches_required is not a positive \
                     whole number"
                ))
            })?;
        required.push(count);
    }
    // The model holds one count for the correlation: the largest under-counts
    // a sub-query that needs fewer, the smallest over-counts one that needs
    // more, so sub-queries that differ are not backtested.
    let most = required.iter().copied().max().unwrap_or(1);
    if required.iter().any(|count| *count != most) {
        return Err(Unsupported::Kind(SENTINEL_ONE_MATCH_COUNTS.to_owned()));
    }
    let labels = (1..=sub_queries.len())
        .map(|number| format!("sub_query_{number}"))
        .collect();
    Ok((
        Correlation {
            labels,
            within,
            matches_required: most,
            ordered,
        },
        entity.to_owned(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
        read(block, tenant_setup).map(|read| read.extracted)
    }

    fn run(block: &str) -> Result<Extracted, Unsupported> {
        let loaded = opentide_schema::node::load_bytes(block.as_bytes()).unwrap();
        extract(&Json::from_node(loaded.root_node().unwrap()), &Json::Null)
    }

    fn kind(result: Result<Extracted, Unsupported>) -> String {
        match result {
            Err(Unsupported::Kind(text)) => text,
            other => panic!("expected Unsupported::Kind, got {other:?}"),
        }
    }

    fn correlation(body: &str) -> String {
        format!("condition:\n  type: Correlation\n  correlation:\n{body}")
    }

    const GOOD: &str = "    entity: host\n    match_in_order: true\n    time_window: 1h\n    sub_queries:\n      - query: q\n        matches_required: 2\n";

    #[test]
    fn a_block_needs_a_condition_with_a_type() {
        assert_eq!(kind(run("details: {}\n")), "condition is required");
        assert_eq!(kind(run("condition: {}\n")), "condition.type is required");
        assert_eq!(
            kind(run("condition:\n  type: Other\n")),
            "condition.type \"Other\" is not Single Event or Correlation"
        );
    }

    #[test]
    fn a_correlation_needs_each_of_its_parts() {
        assert_eq!(
            kind(run("condition:\n  type: Correlation\n")),
            "condition.correlation is required for a Correlation"
        );
        let without = |key: &str| {
            GOOD.lines()
                .filter(|line| !line.trim_start().starts_with(key))
                .collect::<Vec<_>>()
                .join("\n")
                + "\n"
        };
        assert_eq!(
            kind(run(&correlation(&without("entity:")))),
            "condition.correlation.entity is required"
        );
        assert_eq!(
            kind(run(&correlation(&without("match_in_order:")))),
            "condition.correlation.match_in_order is required"
        );
        assert_eq!(
            kind(run(&correlation(&without("time_window:")))),
            "condition.correlation.time_window is required"
        );
    }

    #[test]
    fn a_time_window_is_minutes_or_hours() {
        for (text, seconds) in [("1m", 60), ("90m", 5400), ("1h", 3600), ("48h", 172_800)] {
            let extracted = run(&correlation(&GOOD.replace("1h", text))).unwrap();
            assert_eq!(
                extracted.model.correlation.unwrap().within,
                Duration::from_secs(seconds),
                "{text}"
            );
        }
        for text in ["30s", "0m", "-5m", "x"] {
            assert_eq!(
                kind(run(&correlation(&GOOD.replace("1h", text)))),
                format!(
                    "condition.correlation.time_window \"{text}\" is not a duration in minutes (30m) or hours (2h), or is too long"
                ),
                "{text}"
            );
        }
    }

    #[test]
    fn a_sub_query_needs_a_positive_whole_count() {
        for count in ["0", "-1", "1.5", "x"] {
            assert_eq!(
                kind(run(&correlation(&GOOD.replace(
                    "matches_required: 2",
                    &format!("matches_required: {count}")
                )))),
                "condition.correlation.sub_queries[0].matches_required is not a positive whole number",
                "{count}"
            );
        }
        let second = GOOD.to_owned() + "      - query: r\n        matches_required: 0\n";
        assert_eq!(
            kind(run(&correlation(&second))),
            "condition.correlation.sub_queries[1].matches_required is not a positive whole number"
        );
        let extracted = run(&correlation(
            &GOOD.replace("matches_required: 2", "matches_required: 1"),
        ))
        .unwrap();
        assert_eq!(extracted.model.correlation.unwrap().matches_required, 1);
    }

    #[test]
    fn equal_counts_are_one_count_and_different_ones_are_unsupported() {
        let same = GOOD.to_owned() + "      - query: r\n        matches_required: 2\n";
        let extracted = run(&correlation(&same)).unwrap();
        assert_eq!(extracted.model.correlation.unwrap().matches_required, 2);
        assert!(extracted.unverified.is_empty());
        // The larger first and the smaller first: neither is held at one.
        let other = GOOD.to_owned() + "      - query: r\n        matches_required: 3\n";
        assert_eq!(
            kind(run(&correlation(&other))),
            crate::backtest::extract::unsupported::SENTINEL_ONE_MATCH_COUNTS
        );
        let smaller = GOOD.to_owned() + "      - query: r\n        matches_required: 1\n";
        assert_eq!(
            kind(run(&correlation(&smaller))),
            crate::backtest::extract::unsupported::SENTINEL_ONE_MATCH_COUNTS
        );
    }

    #[test]
    fn the_entity_keys_a_correlation_and_a_single_event_has_none() {
        let correlated = run(&correlation(GOOD)).unwrap();
        assert_eq!(correlated.model.group_by, ["host"]);
        let single = run("condition:\n  type: Single Event\n").unwrap();
        assert_eq!(single.model.group_by, Vec::<String>::new());
        // Multi-byte text is the entity as written, in the group and the cool-off.
        let block = correlation(&GOOD.replace("host", "hôte-東京😀")) + "  cool_off: 30m\n";
        let extracted = run(&block).unwrap();
        assert_eq!(extracted.model.group_by, ["hôte-東京😀"]);
        assert_eq!(
            extracted.model.suppression.unwrap().group_by,
            ["hôte-東京😀"]
        );
    }

    #[test]
    fn a_span_is_bounded_and_digits_are_ascii() {
        use crate::backtest::extract::MAX_SPAN_SECONDS;
        let largest = MAX_SPAN_SECONDS / 60;
        let within = |text: &str| {
            run(&correlation(&GOOD.replace("1h", text)))
                .map(|extracted| extracted.model.correlation.unwrap().within)
        };
        assert_eq!(
            within(&format!("{largest}m")).unwrap(),
            Duration::from_secs(u64::try_from(largest * 60).unwrap())
        );
        for text in [
            format!("{}m", largest + 1),
            "99999999999999999m".to_owned(),
            "99999999999999999h".to_owned(),
            "３０m".to_owned(),
        ] {
            assert!(
                matches!(within(&text), Err(Unsupported::Kind(ref why)) if why.contains(&format!("{text:?}"))),
                "{text}: {:?}",
                within(&text)
            );
        }
        let single = |text: &str| {
            run(&format!(
                "condition:\n  type: Single Event\n  cool_off: \"{text}\"\n"
            ))
        };
        assert!(single(&format!("{largest}m")).is_ok());
        assert!(single(&format!("{}m", largest + 1)).is_err());
        assert!(single("３０m").is_err());
        // `""` is no cool-off, as deploy reads it.
        assert_eq!(single("").unwrap().model.suppression, None);
    }

    #[test]
    fn a_cool_off_is_minutes_or_hours_and_a_null_is_none() {
        let single =
            |cool_off: &str| format!("condition:\n  type: Single Event\n  cool_off: {cool_off}\n");
        for (text, seconds) in [("1m", 60), ("45m", 2700), ("1h", 3600), ("24h", 86_400)] {
            assert_eq!(
                run(&single(text)).unwrap().model.suppression,
                Some(Suppression {
                    duration: Duration::from_secs(seconds),
                    group_by: Vec::new()
                }),
                "{text}"
            );
        }
        assert_eq!(run(&single("null")).unwrap().model.suppression, None);
        for text in ["30s", "0m", "-1h", "soon"] {
            assert_eq!(
                kind(run(&single(text))),
                format!(
                    "condition.cool_off \"{text}\" is not a duration in minutes (30m) or hours (2h), or is too long"
                ),
                "{text}"
            );
        }
        assert_eq!(
            kind(run(&single("30"))),
            "condition.cool_off is not a duration in minutes or hours"
        );
    }

    #[test]
    fn the_unit_is_one_alert_per_event_for_both_kinds() {
        let single = run("condition:\n  type: Single Event\n").unwrap();
        assert_eq!(single.model.unit, Unit::PerEvent);
        assert_eq!(single.model.correlation, None);
        let correlated = run(&correlation(GOOD)).unwrap();
        assert_eq!(correlated.model.unit, Unit::PerEvent);
        assert_eq!(correlated.model.suppression, None);
    }
}
