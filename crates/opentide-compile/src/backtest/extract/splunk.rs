//! Splunk Enterprise Security: the schedule and the alert model of a block
//! (`specs/backtest.md`, Schedules and runs and Platforms). Issue 04a fills it.

use super::{Extracted, Unsupported};
use crate::Json;
use crate::backtest::NotModelled;

/// The schedule and alert model of `block`, a Splunk Enterprise Security rule's block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup`.
///
/// Not modelled yet: issue 04a fills it.
pub(super) fn extract(block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported> {
    let _ = (block, tenant_setup);
    Err(Unsupported::NotModelled(NotModelled::new(
        "extract::splunk",
    )))
}
