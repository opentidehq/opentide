//! The platform connectors: what the tenants answer (#2779), and, beside it,
//! what #2780 adds.

#[cfg(feature = "paused-clock")]
mod answers;
#[cfg(feature = "paused-clock")]
mod capture;
#[cfg(feature = "paused-clock")]
mod fake;

use crate::Target;

/// The connector targets.
pub const TARGETS: &[Target] = &[
    // Runs the connectors on tokio's paused clock: the `paused-clock` feature.
    #[cfg(feature = "paused-clock")]
    Target {
        name: "answers",
        format: 1,
        run: answers::answers,
    },
];
