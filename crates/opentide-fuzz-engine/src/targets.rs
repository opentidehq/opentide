//! The targets the engine can run, by name: `opentide_fuzz::all()`.
//!
//! The harness crate holds them, instrumented as the engine's crate cannot be (its
//! hooks would call themselves), including the built-in `magic` that `cargo xtask fuzz
//! smoke` solves.

use crate::engine::RunFn;

/// Every target's name and function.
#[must_use]
pub fn all() -> Vec<(&'static str, RunFn)> {
    opentide_fuzz::all()
        .iter()
        .map(|target| (target.name, target.run))
        .collect()
}

/// The target called `name`.
#[must_use]
pub fn find(name: &str) -> Option<RunFn> {
    opentide_fuzz::find(name).map(|target| target.run)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn targets_are_found_by_name() {
        assert!(find("magic").is_some());
        assert!(find("kql").is_some());
        assert!(find("nope").is_none());
        assert_eq!(all().len(), opentide_fuzz::all().len());
    }
}
