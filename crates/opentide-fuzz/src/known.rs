//! A bug found and not yet fixed (`known.toml`), and a fault class the random
//! runs tolerate until it is (#2767).
//!
//! A `[[known]]` row is one input that fails; the replay expects it to. A
//! `[[class]]` row is the class of fault such an input shows, named by the code
//! of the check or diagnostic that fires. While the bug is open, a target's
//! random runs and its saved seeds would fail on it again and again, so an
//! oracle asks [`tolerated`] before it fails: a class row says "this target, this
//! code, is known" and the run goes on. The known inputs stay strict, so the
//! class is still reproduced, and a class with no known input reproducing it is
//! an error (`tests/replay.rs`): the fix removes both rows.
//!
//! Strictness is not a process-global: a [`Scope`] on the thread that runs the
//! target says which target runs and whether it is strict. The replay opens
//! one with `strict` for each known input and each regression, and the random
//! runs open a tolerant one. With no scope open nothing is tolerated: the
//! the tests of each check, and any other caller, are strict.

use std::cell::Cell;
use std::sync::OnceLock;

use serde::Deserialize;

use crate::saved::crate_dir;

/// One class of fault a target is known to show: a row of `known.toml`'s
/// `[[class]]`.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Class {
    /// The target that shows it.
    pub target: String,
    /// What fires: the name of a check (`lossless`, `ranges_valid`) or a
    /// diagnostic code. A panic message that contains it is the class.
    pub code: String,
    /// The issue that tracks the bug.
    pub issue: u64,
    /// Why the random runs may go on past it, in a sentence.
    pub reason: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ClassFile {
    // The rows of `[[known]]` are read by `saved::parse_known`.
    #[serde(default)]
    #[expect(dead_code, reason = "read by saved::parse_known")]
    known: Vec<toml::Value>,
    #[serde(default)]
    class: Vec<Class>,
}

/// Reads the `[[class]]` rows of a `known.toml`.
///
/// # Errors
/// The parse error.
pub fn parse_classes(text: &str) -> Result<Vec<Class>, toml::de::Error> {
    toml::from_str::<ClassFile>(text).map(|file| file.class)
}

/// The `[[class]]` rows of this crate's `known.toml`.
///
/// # Panics
/// When the file does not parse.
pub fn classes() -> &'static [Class] {
    static CLASSES: OnceLock<Vec<Class>> = OnceLock::new();
    CLASSES.get_or_init(|| {
        let path = crate_dir().join("known.toml");
        let text = std::fs::read_to_string(&path).unwrap_or_default();
        parse_classes(&text).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
    })
}

thread_local! {
    /// The target the thread is running, and whether it is strict.
    static SCOPE: Cell<Option<(&'static str, bool)>> = const { Cell::new(None) };
}

/// While it lives, this thread runs `target`, strictly or not. Dropping it
/// restores the scope before.
#[must_use = "the scope ends when it is dropped"]
pub struct Scope(Option<(&'static str, bool)>);

impl Scope {
    /// Runs `target` from here on; with `strict`, nothing is tolerated.
    pub fn enter(target: &'static str, strict: bool) -> Self {
        Self(SCOPE.replace(Some((target, strict))))
    }
}

impl Drop for Scope {
    fn drop(&mut self) {
        SCOPE.set(self.0);
    }
}

/// Whether this thread's scope is strict. Outside any scope: not (the
/// scope's absence is for [`tolerated_here`] to refuse).
fn strict() -> bool {
    SCOPE.get().is_some_and(|(_, strict)| strict)
}

/// Whether a failure with `code` of `target` is a known class to tolerate: a
/// `[[class]]` row names it, and the thread's scope is not strict.
#[must_use]
pub fn tolerated(target: &str, code: &str) -> bool {
    tolerated_in(classes(), target, code)
}

/// [`tolerated`] against `rows`, for a test that holds rows of its own.
#[must_use]
pub fn tolerated_in(rows: &[Class], target: &str, code: &str) -> bool {
    !strict()
        && rows
            .iter()
            .any(|class| class.target == target && class.code == code)
}

/// [`tolerated`] for the target the thread's scope runs. Outside a scope:
/// never.
#[must_use]
pub fn tolerated_here(code: &str) -> bool {
    tolerated_here_in(classes(), code)
}

/// [`tolerated_here`] against `rows`.
#[must_use]
pub fn tolerated_here_in(rows: &[Class], code: &str) -> bool {
    SCOPE
        .get()
        .is_some_and(|(target, _)| tolerated_in(rows, target, code))
}

/// Fails with `message` unless `code` is a tolerated class of the running
/// target: what an oracle calls where it would `panic!`. The caller returns
/// after it, as a tolerated failure goes on.
///
/// # Panics
/// Unless the class is tolerated.
pub fn fail(code: &str, message: &str) {
    if tolerated_here(code) {
        return;
    }
    panic!("{message}");
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = r#"
[[known]]
target = "kql"
input = "known/kql/a"
issue = 7

[[class]]
target = "kql"
code = "lossless"
issue = 7
reason = "the tree drops a byte"
"#;

    #[test]
    fn class_rows_read_beside_known_rows_and_unknown_keys_are_refused() {
        let rows = parse_classes(TEXT).unwrap_or_default();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].code, "lossless");
        assert_eq!(parse_classes("").unwrap_or_default(), []);
        assert!(parse_classes("[[class]]\ntarget = \"kql\"\n").is_err());
        assert!(
            parse_classes(
                "[[class]]\ntarget = \"kql\"\ncode = \"x\"\nissue = 1\nreason = \"r\"\nwhy = 2\n"
            )
            .is_err()
        );
        assert!(crate::saved::parse_known(TEXT).is_ok());
    }

    #[test]
    fn a_class_is_tolerated_by_target_and_code_only() {
        let rows = parse_classes(TEXT).unwrap_or_default();
        assert!(tolerated_in(&rows, "kql", "lossless"));
        assert!(!tolerated_in(&rows, "kql", "ranges_valid"));
        assert!(!tolerated_in(&rows, "spl", "lossless"));
        let _strict = Scope::enter("kql", true);
        assert!(!tolerated_in(&rows, "kql", "lossless"), "strict: none");
    }

    #[test]
    fn the_running_target_decides_what_here_means() {
        let rows = parse_classes(TEXT).unwrap_or_default();
        assert!(!tolerated_here_in(&rows, "lossless"), "no scope: strict");
        let _kql = Scope::enter("kql", false);
        assert!(tolerated_here_in(&rows, "lossless"));
        assert!(!tolerated_here_in(&rows, "ranges_valid"));
        let _spl = Scope::enter("spl", false);
        assert!(!tolerated_here_in(&rows, "lossless"), "another target");
    }

    #[test]
    fn nothing_is_tolerated_outside_a_scope_and_a_strict_scope_restores() {
        // The real known.toml has no class today; whatever it holds, with no
        // scope `tolerated_here` is false.
        assert!(!tolerated_here("lossless"));
        {
            let _outer = Scope::enter("kql", false);
            assert!(!strict());
            {
                let _inner = Scope::enter("kql", true);
                assert!(strict());
                assert!(!tolerated("kql", "anything"));
            }
            assert!(!strict());
        }
        assert!(SCOPE.get().is_none());
        assert!(!tolerated_here("lossless"));
    }

    #[test]
    #[should_panic(expected = "a message")]
    fn fail_panics_when_the_class_is_not_tolerated() {
        fail("no-such-code", "a message");
    }

    #[test]
    fn the_scopes_of_two_threads_do_not_meet() {
        let _strict = Scope::enter("kql", true);
        let other = std::thread::spawn(|| (strict(), SCOPE.get().is_none()))
            .join()
            .unwrap_or_default();
        assert_eq!(other, (false, true));
        assert!(strict());
    }
}
