//! What a Microsoft Sentinel rule's block says of its alert level, ghost only.
//!
//! Written from the specifications, `specs/platforms/sentinel-1.0.md`
//! ("sentinel" below), `specs/backtest.md` and `specs/mir.md`, with the
//! sentence at each definition. It names no function of the code it judges, so
//! that the proof in [`super`] is not a copy of it.
//!
//! Each reader of a part gives `None` where the block says nothing that can be
//! read, so [`says`] and [`refused`] cannot both hold.
//!
//! What an alert shows (`payload`) is not here: `shown.rs` reads it.

#[cfg(verus_keep_ghost)]
use opentide_core::duration::iso8601_spec;
#[cfg(verus_keep_ghost)]
use opentide_core::json::{at, text_of, under, whole_of};
#[cfg(verus_keep_ghost)]
use opentide_lower::alert::{Count, Setting, Stops, Unit, When};
#[cfg(verus_keep_ghost)]
use opentide_lower::form::From as Who;
#[cfg(verus_keep_ghost)]
use opentide_lower::words::{PastCap, TriggerOp};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::{nanos, trimmed};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::Json;
#[cfg(verus_keep_ghost)]
use crate::backtest::level::Level;
#[cfg(verus_keep_ghost)]
use crate::backtest::schedule::Clock;

verus! {

/// sentinel, Requirements: "`scheduling.nrt: true` MUST deploy an NRT rule and
/// MUST NOT require `frequency`, `lookback`, or `trigger`."
pub open spec fn near_real_time(block: Json) -> bool {
    under(at(block, "scheduling"@), "nrt"@) == Some(Json::Bool(true))
}

/// sentinel, Durations: "ISO 8601 is the documented form of every Sentinel
/// duration", "Shorthand is also accepted", "whole weeks, days, hours,
/// minutes, and seconds". The grammar is the one proved in
/// `opentide_core::duration`, with weeks, any case and the shorthand, of a text
/// without the blanks around it. The longest taken is opentide's own bound,
/// 999,999,999 days and a day less a second.
pub open spec fn seconds(text: Seq<char>) -> Option<u64> {
    match iso8601_spec(true, true, true, 86_399_999_999_999, trimmed(text)) {
        Ok(seconds) => Some(seconds),
        Err(_) => None,
    }
}

/// The seconds of a duration that the block writes; a value that is no string,
/// or a blank one, is none.
pub open spec fn written(value: Option<Json>) -> Option<u64> {
    match text_of(value) {
        Some(text) => seconds(text),
        None => None,
    }
}

/// How often the rule runs, how far back a run reads and how long before the
/// run its window ends, in seconds.
///
/// backtest, Schedules and runs: "Sentinel scheduled | `scheduling.frequency`
/// (5m–14d) | `scheduling.lookback` (5m–14d, ≥ frequency) | 5m, built in" and
/// "Sentinel NRT (`scheduling.nrt`) | 1m | 1m | 2m". sentinel, Requirements:
/// "Deploy of a non-NRT rule MUST fail when `scheduling.frequency` or
/// `scheduling.lookback` is missing." The bounds are `validate`'s to report.
pub open spec fn times(block: Json) -> Option<(u64, u64, u64)> {
    if near_real_time(block) {
        Some((60, 60, 120))
    } else {
        match (
            written(under(at(block, "scheduling"@), "frequency"@)),
            written(under(at(block, "scheduling"@), "lookback"@)),
        ) {
            (Some(every), Some(lookback)) => Some((every, lookback, 300)),
            _ => None,
        }
    }
}

/// A length of time of so many seconds, set by `who`.
pub open spec fn is_time(of: Setting<core::time::Duration>, seconds: u64, who: Who) -> bool {
    of matches Setting::Is(length, from) && from == who && nanos(length) == seconds * 1_000_000_000
}

/// sentinel, `grouping`: "`SingleAlert` groups events into one alert.
/// `AlertPerResult` emits one alert per row." and "Deploy MUST fail when
/// `grouping` is missing".
pub open spec fn unit(block: Json) -> Option<Unit> {
    let event = text_of(under(at(block, "grouping"@), "event"@));
    if event == Some("SingleAlert"@) {
        Some(Unit::Run)
    } else if event == Some("AlertPerResult"@) {
        Some(Unit::Row)
    } else {
        None
    }
}

/// The names of a scheduled rule's trigger operator: Microsoft's
/// `triggerOperator`, which sentinel calls "Sentinel trigger operator".
pub open spec fn operator(name: Seq<char>) -> Option<TriggerOp> {
    if name == "GreaterThan"@ {
        Some(TriggerOp::Gt)
    } else if name == "LessThan"@ {
        Some(TriggerOp::Lt)
    } else if name == "Equal"@ {
        Some(TriggerOp::Eq)
    } else if name == "NotEqual"@ {
        Some(TriggerOp::Ne)
    } else {
        None
    }
}

/// What the number of a run's results has to be; `Some(None)` where the block
/// says no more than "some".
///
/// sentinel, `trigger`: "Result threshold. Ignored when `scheduling.nrt` is
/// true.", with `operator` and `threshold` both required. A number of results
/// is a whole number from 0.
pub open spec fn trigger(block: Json) -> Option<Option<(TriggerOp, int)>> {
    if near_real_time(block) {
        Some(None)
    } else {
        match at(block, "trigger"@) {
            None | Some(Json::Null) => Some(None),
            Some(of) => match (text_of(at(of, "operator"@)), whole_of(at(of, "threshold"@))) {
                (Some(name), Some(count)) => match operator(name) {
                    Some(op) => if 0 <= count <= i64::MAX {
                        Some(Some((op, count)))
                    } else {
                        None
                    },
                    None => None,
                },
                _ => None,
            },
        }
    }
}

/// How long no other alert follows one, in seconds; `Some(None)` where one may.
///
/// sentinel, `alert.suppression`: "`false` disables suppression [...]. A
/// duration, ISO 8601 or shorthand, enables suppression for that long. Boolean
/// `true` fails deploy." Its default is `false`.
pub open spec fn suppression(block: Json) -> Option<Option<u64>> {
    match under(at(block, "alert"@), "suppression"@) {
        None | Some(Json::Null) | Some(Json::Bool(false)) => Some(None),
        Some(Json::Str(text)) => match seconds(text@) {
            Some(lasts) => Some(Some(lasts)),
            None => None,
        },
        _ => None,
    }
}

/// The alert level that the block says.
pub open spec fn says(block: Json, level: Level) -> bool {
    let alert = level.alert;
    let timing = alert.schedule;
    // Who states how often and how far back: the block, or for an NRT rule the
    // platform.
    let who = if near_real_time(block) {
        Who::Engine
    } else {
        Who::Rule
    };
    &&& times(block) matches Some((every, lookback, delay)) && {
        &&& timing.when matches When::Every(period) && is_time(period, every, who)
        &&& timing.lookback matches Some(back) && is_time(back, lookback, who)
        &&& timing.delay matches Some(late) && is_time(late, delay, Who::Engine)
    }
    // backtest's table: the event's time (`TimeGenerated`), and for an NRT
    // rule the time of ingestion.
    &&& level.clock == if near_real_time(block) {
        Clock::Ingest
    } else {
        Clock::Event
    }
    // Nothing else of a schedule is Sentinel's.
    &&& timing.snap is None
    &&& timing.edges is None
    &&& timing.reruns@.len() == 0
    &&& timing.begins is None
    &&& timing.ends is None
    &&& unit(block) == Some(alert.unit)
    &&& trigger(block) matches Some(wanted) && match wanted {
        Some((op, count)) => alert.trigger == Some(
            (op, Setting::Is(Count(count as u64), Who::Rule)),
        ),
        None => alert.trigger is None,
    }
    // backtest, The alert model: "`AlertPerResult`: one per row, capped at 150
    // with the 150th a summary (NRT: 30)". mir, `cap`: the one more alert holds
    // the whole result (`all`, "Sentinel's") "and is not counted in n".
    &&& match alert.unit {
        Unit::Row => alert.cap matches Some(cap) && cap.n == Setting::Is(
            if near_real_time(block) {
                29u32
            } else {
                149u32
            },
            Who::Engine,
        ) && cap.past == PastCap::All,
        _ => alert.cap is None,
    }
    // backtest: "`alert.suppression` stops the whole rule for its duration
    // after an alert."
    &&& suppression(block) matches Some(quiet) && match quiet {
        Some(lasts) => alert.suppression matches Some(of) && is_time(of.lasts, lasts, Who::Rule)
            && of.by@.len() == 0 && of.stops == Stops::Alert,
        None => alert.suppression is None,
    }
    // backtest: "No cross-run dedup: overlapping lookbacks raise duplicates."
    &&& alert.dedup is None
    &&& alert.consumes is None
    &&& alert.active@.len() == 0
    &&& alert.guardrails@.len() == 0
    // All of the rule is in its alert level.
    &&& level.missing@.len() == 0
}

/// Whether the block has no alert level: one of its parts cannot be read.
pub open spec fn refused(block: Json) -> bool {
    ||| times(block) is None
    ||| unit(block) is None
    ||| trigger(block) is None
    ||| suppression(block) is None
}

/// No block is both read and refused.
pub proof fn lemma_read_or_refused(block: Json, level: Level)
    requires
        says(block, level),
    ensures
        !refused(block),
{
}

} // verus!
