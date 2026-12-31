//! Sysdig Secure has no backtest: Falco runs on syscalls that are not stored (`specs/backtest.md`, Platforms).
//! Its rules are `unsupported`, never a count. Issue 04c holds the tests.

use super::{Read, Unsupported, on_the_agent};
use crate::Json;
use crate::backtest::level::Level;
use opentide_schema::platforms::PlatformId;
use vstd::prelude::*;

pub mod meaning;

/// The alert level of a rule: the agent raises an alert for each event.
#[verus_spec(level => ensures meaning::says(level))]
pub(super) fn level() -> Level {
    let mut level = on_the_agent();
    level.missing.push(
        "whether a rule before this one took the event: Falco stops at the first that matches, and \
         Sysdig does not say what its agent does"
            .to_owned(),
    );
    level
}

/// Always [`Unsupported::Platform`]: there is nothing to replay.
pub(super) fn read(block: &Json, tenant_setup: &Json) -> Result<Read, Unsupported> {
    let _ = (block, tenant_setup);
    Err(Unsupported::Platform(PlatformId::Sysdig))
}
