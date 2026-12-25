//! HarfangLab has no backtest: Sigma and YARA run on the agent (`specs/backtest.md`, Platforms).
//! Its rules are `unsupported`, never a count. Issue 04c holds the tests.

use super::{Read, Unsupported, on_the_agent, outside};
use crate::Json;
use crate::backtest::level::Level;
use opentide_schema::platforms::PlatformId;

/// The alert level of a Sigma rule: the agent raises an alert for each event.
pub(super) fn level(block: &Json) -> Result<Level, Unsupported> {
    if block.get("sigma").is_some_and(|sigma| !sigma.is_null()) {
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
