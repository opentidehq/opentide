//! opentide's fuzz targets as plain functions (#2759, #2760).
//!
//! A [`Target`] is a name, an input [`format`](Target::format) and a function
//! over [`arbitrary::Unstructured`]: it reads what it needs from the bytes
//! and runs the code under test, and a panic is the failure. Nothing here
//! knows how the bytes are produced, so two drivers run the same function:
//! nextest replays every saved input and runs [arbtest](random) on each
//! (`tests/replay.rs`), and the engine of #2761 (`cargo xtask fuzz`) hands it
//! its own bytes.
//!
//! [`all`] lists every target, [`find`] looks one up by name. The targets are
//! grouped by what they exercise in [`targets`]; [`saved`] finds the inputs
//! kept for a target, and [`random`] runs one on seeded random bytes.
//! `README.md` says how to add a target.

use std::sync::OnceLock;

use arbitrary::Unstructured;

pub mod dictionary;
pub mod expected;
pub mod generate;
pub mod global;
pub mod input;
pub mod known;
pub mod oracles;
pub mod random;
pub mod saved;
pub mod targets;

/// One fuzz target.
#[derive(Clone, Copy, Debug)]
pub struct Target {
    /// The target's name: its directories (`seeds/<name>/`,
    /// `regressions/<name>/`), its replay tests (`<name>_saved`,
    /// `<name>_random`) and its class in `xtask/fuzz.toml`. Lower case, no spaces.
    pub name: &'static str,
    /// The version of how `run` reads its bytes. A change to that (a field
    /// moved, a byte's meaning changed) bumps it, and converts the target's
    /// saved inputs in the same change: bytes saved under another format
    /// would exercise something else.
    pub format: u32,
    /// Reads its input from the bytes and runs the code under test. A panic
    /// is a failure; the `Err` of an input too short or malformed for the
    /// target is not.
    pub run: fn(&mut Unstructured<'_>) -> arbitrary::Result<()>,
}

impl Target {
    /// Runs the target on `u`, holding [`global::GLOBAL_STATE`]: the one path
    /// the replay and the random runs take.
    ///
    /// # Errors
    /// The target's own: an input too short or malformed for it.
    pub fn call(&self, u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        self.call_after(u, || {})
    }

    /// [`Target::call`], with `started` called once the lock is held and the
    /// target is about to run: a time limit starts there, so the wait for
    /// another target is not charged to this input.
    ///
    /// # Errors
    /// The target's own, as [`Target::call`]'s.
    pub fn call_after(
        &self,
        u: &mut Unstructured<'_>,
        started: impl FnOnce(),
    ) -> arbitrary::Result<()> {
        let _held = global::hold(self.name);
        started();
        (self.run)(u)
    }
}

/// Every target, the areas' in [`targets`] concatenated, in a fixed order.
pub fn all() -> &'static [Target] {
    static ALL: OnceLock<Vec<Target>> = OnceLock::new();
    ALL.get_or_init(|| {
        [
            targets::builtin::TARGETS,
            targets::lang::TARGETS,
            targets::lower::TARGETS,
            targets::tide::TARGETS,
            targets::tide::objects::TARGETS,
            targets::tide::workspace::TARGETS,
            targets::tide::state_rewriters::TARGETS,
            targets::lsp::TARGETS,
            targets::cli::TARGETS,
            targets::connectors::TARGETS,
            targets::core::TARGETS,
            targets::parse::TARGETS,
        ]
        .concat()
    })
}

/// `text` with `/` for every `\`: a path as text, spelt one way on every
/// platform. A path an in-memory filesystem lists, or one the code under test
/// puts in a message, has the platform's separator; the expectation of a test
/// and the pages' places (`/ws/docs/rules/a.md`) are written with `/`.
#[must_use]
pub(crate) fn slashes(text: &str) -> String {
    text.replace('\\', "/")
}

/// The target called `name`.
pub fn find(name: &str) -> Option<&'static Target> {
    all().iter().find(|target| target.name == name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_path_is_spelt_with_forward_slashes() {
        assert_eq!(
            slashes(r"\ws\objects/rules\a.yaml"),
            "/ws/objects/rules/a.yaml"
        );
        assert_eq!(slashes("/ws/objects"), "/ws/objects");
    }

    #[test]
    fn the_names_are_unique_and_plain() {
        let mut names: Vec<&str> = all().iter().map(|target| target.name).collect();
        let count = names.len();
        names.sort_unstable();
        names.dedup();
        assert_eq!(names.len(), count, "a name is used twice");
        for name in names {
            assert!(
                !name.is_empty()
                    && name
                        .bytes()
                        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_'),
                "{name:?}: a name is lower case letters, digits and `_`"
            );
        }
    }

    #[test]
    fn every_target_starts_at_format_one_or_later() {
        assert!(all().iter().all(|target| target.format >= 1));
    }

    #[test]
    fn find_returns_the_target_by_name() {
        let target = find("kql").expect("the kql target");
        assert_eq!(target.name, "kql");
        assert!(find("no-such-target").is_none());
    }
}
