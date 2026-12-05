//! The platform connectors: what the tenants answer (#2779), the rules they
//! list, what `share` and the credentials read (#2780).

use crate::Target;

#[cfg(feature = "paused-clock")]
mod answers;
#[cfg(feature = "paused-clock")]
mod capture;
mod credentials;
mod extract;
#[cfg(feature = "paused-clock")]
mod fake;
mod share;
mod values;

/// The connector targets.
pub const TARGETS: &[Target] = &[
    extract::TARGET,
    share::TARGET,
    credentials::TARGET,
    // Runs the connectors on tokio's paused clock: the `paused-clock` feature.
    #[cfg(feature = "paused-clock")]
    Target {
        name: "answers",
        format: 1,
        run: answers::answers,
    },
];
