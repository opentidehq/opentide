//! HarfangLab has no backtest: Sigma and YARA run on the agent (`specs/backtest.md`, Platforms).
//! Its rules are `unsupported`, never a count. Issue 04c holds the tests.

use super::{Read, Unsupported, on_the_agent, outside};
use crate::Json;
use crate::backtest::level::Level;
use opentide_schema::platforms::PlatformId;
use vstd::prelude::*;

pub mod meaning;

/// The alert level of a Sigma rule: the agent raises an alert for each event.
#[verus_spec(r =>
    ensures
        r matches Ok(level) ==> meaning::says(*block, level),
        r is Err ==> meaning::refused(*block),
)]
pub(super) fn level(block: &Json) -> Result<Level, Unsupported> {
    let sigma = match block.get("sigma") {
        Some(sigma) => !sigma.is_null(),
        None => false,
    };
    if sigma {
        Ok(on_the_agent())
    } else {
        Err(outside())
    }
}

/// Always [`Unsupported::Platform`]: there is nothing to replay.
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
    let _ = (block, tenant_setup);
    Err(Unsupported::Platform(PlatformId::Harfanglab))
}
