//! Saved state, promotion, the query rewriters and the generated docs
//! (#2776): the four surfaces that rewrite a text or a file and must write
//! back what they read. Each is a module of its own, named by its target.

mod docs;
mod page_structure;
mod promotion;
mod rewriters;
mod saved_state;

use crate::Target;

/// The targets of this module: `state`, `promotion`, `rewriters`, `docs`.
pub const TARGETS: &[Target] = &[
    Target {
        name: "state",
        format: 1,
        run: saved_state::state,
    },
    Target {
        name: "promotion",
        format: 1,
        run: promotion::promotion,
    },
    Target {
        name: "rewriters",
        format: 1,
        run: rewriters::rewriters,
    },
    Target {
        name: "docs",
        format: 1,
        run: docs::docs,
    },
];
