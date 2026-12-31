//! What a Sysdig block says of its alert level, ghost only
//! (`sentinel/meaning.rs` is the pattern). The block has no part of it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::backtest::extract::meaning::each_event;
#[cfg(verus_keep_ghost)]
use crate::backtest::level::Level;

verus! {

/// specs/backtest.md: "Falco runs on syscalls that are not stored": the agent
/// holds each event to the rule as it happens. Falco's engine stops at the first
/// rule that matches, which no alert level can say, so one thing of the rule is
/// named as missing.
pub open spec fn says(level: Level) -> bool {
    &&& each_event(level)
    &&& level.alert.dedup is None
    &&& level.missing@.len() == 1
}

} // verus!
