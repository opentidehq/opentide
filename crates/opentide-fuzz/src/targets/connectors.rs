//! The platform connectors: what the tenants answer (#2779), and, beside it,
//! what #2780 adds.

mod answers;
mod fake;

use crate::Target;

/// The connector targets.
pub const TARGETS: &[Target] = &[Target {
    name: "answers",
    format: 1,
    run: answers::answers,
}];
