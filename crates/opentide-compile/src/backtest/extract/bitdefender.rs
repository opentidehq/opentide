//! Bitdefender GravityZone has no backtest: there are no raw events by default; YARA scans files (`specs/backtest.md`, Platforms).
//! Its rules are `unsupported`, never a count. Issue 04c holds the tests.

use super::{Extracted, Unsupported};
use crate::Json;
use opentide_schema::platforms::PlatformId;

/// Always [`Unsupported::Platform`]: there is nothing to replay.
pub(super) fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
    let _ = (block, tenant_setup);
    Err(Unsupported::Platform(PlatformId::Bitdefender))
}
