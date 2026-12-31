//! What a Carbon Black Cloud block says of its alert level, ghost only
//! (`sentinel/meaning.rs` is the pattern). The block has no part of it: every
//! watchlist query runs alike.

#[cfg(verus_keep_ghost)]
use opentide_lower::alert::Dedup;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::backtest::extract::meaning::each_event;
#[cfg(verus_keep_ghost)]
use crate::backtest::level::Level;

verus! {

/// specs/backtest.md, Schedules and runs: "SentinelOne, Carbon Black |
/// streaming | — | — | event". The alert model: "Alerts grouped by `threat_id`
/// (unverified) over distinct `process_guid` per report", with no time after
/// which the group is another alert.
pub open spec fn says(level: Level) -> bool {
    &&& each_event(level)
    &&& level.alert.dedup matches Some(Dedup::Columns(by, lasts)) && by.deep_view() == seq![
        "threat_id"@,
    ] && lasts is None
    &&& level.missing@.len() == 0
}

} // verus!
