//! Rapid7 SIEM: no request is sent yet. The HTTP connector is #5161, so the
//! platform is registered with no capability; its requests are compiled by
//! `opentide_compile::rapid7`.
//!
//! Verus: out of scope (rule 5): a name, and nothing computed.

use crate::connector::Platform;

/// The Rapid7 SIEM connector.
#[derive(Debug, Default)]
pub struct Rapid7;

impl Platform for Rapid7 {
    fn id(&self) -> &'static str {
        "rapid7"
    }
}
