//! The `core` target: one facet of the core crate a run, picked by the first
//! byte of the input.
//!
//! | Byte % 7 | Facet |
//! |---|---|
//! | 0 | [`Json`](opentide_core::json::Json) ([`super::json`]) |
//! | 1 | `text` and `text_bound` ([`super::text`]) |
//! | 2 | `ids` ([`super::ids`]) |
//! | 3 | `duration` ([`super::durations`]) |
//! | 4 | positions and UTF-16 ([`super::positions`]) |
//! | 5 | the node tree's builder ([`super::builder`]) |
//! | 6 | `Workspace::from_files` ([`super::sdk`]) |

use arbitrary::Unstructured;

/// The facets, in the order the first byte picks them.
pub const FACETS: u8 = 7;

/// The `core` target.
pub fn core(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match u.arbitrary::<u8>()? % FACETS {
        0 => super::json::run(u),
        1 => super::text::run(u),
        2 => super::ids::run(u),
        3 => super::durations::run(u),
        4 => super::positions::run(u),
        5 => super::builder::run(u),
        _ => super::sdk::run(u),
    }
}
