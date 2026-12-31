//! What a platform's block says of its alert level, ghost only: the platforms'
//! meanings by their identifier, and what more than one of them says.
//!
//! Each platform's own is `<platform>/meaning.rs`, written from the
//! specifications and naming no function of the code (`sentinel/meaning.rs` is
//! the pattern). What an alert shows (`payload`) is in none of them: `shown.rs`
//! reads it.

#[cfg(verus_keep_ghost)]
use opentide_lower::alert::{Unit, When};
#[cfg(verus_keep_ghost)]
use opentide_schema::platforms::PlatformId;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{carbon_black, harfanglab, sentinel, sysdig};
#[cfg(verus_keep_ghost)]
use crate::Json;
#[cfg(verus_keep_ghost)]
use crate::backtest::level::Level;
#[cfg(verus_keep_ghost)]
use crate::backtest::schedule::Clock;

verus! {

/// Each event is held to the rule as it arrives, on its own time, and one that
/// matches is an alert of its own: no window, no trigger, no cap, no
/// suppression.
///
/// specs/mir.md, "The alert level": "`{"stream": true, ...}`: a run at the
/// arrival of each event of its sources", and the unit "`event`, the rows that
/// the same events stand behind". Whether an alert is like an earlier one
/// (`dedup`) is each platform's to say.
pub open spec fn each_event(level: Level) -> bool {
    let alert = level.alert;
    let timing = alert.schedule;
    &&& timing.when is Stream
    &&& timing.lookback is None
    &&& timing.delay is None
    &&& timing.snap is None
    &&& timing.edges is None
    &&& timing.reruns@.len() == 0
    &&& timing.begins is None
    &&& timing.ends is None
    &&& level.clock == Clock::Event
    &&& alert.unit == Unit::Event
    &&& alert.active@.len() == 0
    &&& alert.trigger is None
    &&& alert.cap is None
    &&& alert.consumes is None
    &&& alert.suppression is None
    &&& alert.guardrails@.len() == 0
}

/// What the `platform` block of a rule says its alert level is. A platform that
/// is not proved yet claims nothing (`true`; #5252).
pub open spec fn says(platform: PlatformId, block: Json, level: Level) -> bool {
    match platform {
        PlatformId::Sentinel => sentinel::meaning::says(block, level),
        PlatformId::CarbonBlackCloud => carbon_black::meaning::says(level),
        PlatformId::Harfanglab => harfanglab::meaning::says(block, level),
        PlatformId::Sysdig => sysdig::meaning::says(level),
        // specs/backtest.md: "YARA scans files", which have no events.
        PlatformId::Bitdefender => false,
        _ => true,
    }
}

/// When the `platform` block of a rule has no alert level. A platform that is
/// not proved yet may refuse any block (`true`; #5252).
pub open spec fn refused(platform: PlatformId, block: Json) -> bool {
    match platform {
        PlatformId::Sentinel => sentinel::meaning::refused(block),
        PlatformId::Harfanglab => harfanglab::meaning::refused(block),
        PlatformId::CarbonBlackCloud | PlatformId::Sysdig => false,
        _ => true,
    }
}

} // verus!
