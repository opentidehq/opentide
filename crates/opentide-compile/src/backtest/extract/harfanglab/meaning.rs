//! What a HarfangLab block says of its alert level, ghost only
//! (`sentinel/meaning.rs` is the pattern).

#[cfg(verus_keep_ghost)]
use opentide_core::json::at;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::Json;
#[cfg(verus_keep_ghost)]
use crate::backtest::extract::meaning::each_event;
#[cfg(verus_keep_ghost)]
use crate::backtest::level::Level;

verus! {

/// Whether the block's rule reads events. specs/platforms/harfanglab-1.0.md:
/// "A block MUST NOT carry both `sigma` and `yara`", `sigma` a "Behavioural
/// rule" and `yara` a "File or memory scan rule"; RFC 0045: "YARA reads bytes
/// and not events, and is outside the MIR."
pub open spec fn sigma(block: Json) -> bool {
    at(block, "sigma"@) matches Some(rule) && !(rule is Null)
}

/// specs/backtest.md: "Sigma and YARA run on the agent": the agent holds each
/// event to a Sigma rule as it happens.
pub open spec fn says(block: Json, level: Level) -> bool {
    &&& sigma(block)
    &&& each_event(level)
    &&& level.alert.dedup is None
    &&& level.missing@.len() == 0
}

/// Only a Sigma rule has an alert level.
pub open spec fn refused(block: Json) -> bool {
    !sigma(block)
}

} // verus!
