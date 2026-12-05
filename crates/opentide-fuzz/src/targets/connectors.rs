//! The platform connectors: what the tenants answer (#2779), the rules they
//! list, what `share` and the credentials read (#2780).

use crate::Target;

mod credentials;
mod extract;
mod share;
mod values;

/// The connector targets.
pub const TARGETS: &[Target] = &[extract::TARGET, share::TARGET, credentials::TARGET];
