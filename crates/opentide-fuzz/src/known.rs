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
//! tests of each check, and any other caller, are strict.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::sync::{Mutex, OnceLock};

use serde::Deserialize;

use crate::saved::crate_dir;

/// One class of fault a target is known to show: a row of `known.toml`'s
/// `[[class]]`.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Class {
    /// The target that shows it.
    pub target: String,
    /// What fires: the name of a check (`lossless`, `ranges_valid`), the code a
    /// target passes to `known::fail`. A panic message that contains it is the
    /// class.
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
    known: Vec<serde::de::IgnoredAny>,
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
    // A unit test gives its thread rows of its own: the real file may have none.
    #[cfg(test)]
    if let Some(rows) = TEST_CLASSES.with_borrow(|rows| *rows) {
        return rows;
    }
    static CLASSES: OnceLock<Vec<Class>> = OnceLock::new();
    CLASSES.get_or_init(|| {
        let path = crate_dir().join("known.toml");
        let text = std::fs::read_to_string(&path).unwrap_or_default();
        parse_classes(&text).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
    })
}

#[cfg(test)]
thread_local! {
    /// The rows [`classes`] answers on this thread, for a test (`with_classes`).
    static TEST_CLASSES: RefCell<Option<&'static [Class]>> = const { RefCell::new(None) };
}

thread_local! {
    /// The scopes open on this thread, innermost last, each with its id.
    static SCOPES: RefCell<Vec<(u64, &'static str, bool)>> = const { RefCell::new(Vec::new()) };
    static NEXT_ID: Cell<u64> = const { Cell::new(0) };
}

/// While it lives, this thread runs `target`, strictly or not. Dropping it
/// closes it, whatever order scopes are dropped in: the thread's scope is the
/// innermost one still open.
#[must_use = "the scope ends when it is dropped"]
pub struct Scope(u64);

impl Scope {
    /// Runs `target` from here on; with `strict`, nothing is tolerated.
    pub fn enter(target: &'static str, strict: bool) -> Self {
        let id = NEXT_ID.replace(NEXT_ID.get() + 1);
        SCOPES.with_borrow_mut(|scopes| scopes.push((id, target, strict)));
        Self(id)
    }
}

impl Drop for Scope {
    fn drop(&mut self) {
        SCOPES.with_borrow_mut(|scopes| scopes.retain(|(id, ..)| *id != self.0));
    }
}

/// The innermost open scope: the target and whether it is strict.
fn current() -> Option<(&'static str, bool)> {
    SCOPES.with_borrow(|scopes| scopes.last().map(|(_, target, strict)| (*target, *strict)))
}

/// Whether this thread's scope is strict. Outside any scope: not (the
/// scope's absence is for [`tolerated_here`] to refuse).
fn strict() -> bool {
    current().is_some_and(|(_, strict)| strict)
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
    current().is_some_and(|(target, _)| tolerated_in(rows, target, code))
}

/// Fails with `message` unless `code` is a tolerated class of the running
/// target: what an oracle calls where it would `panic!`. The caller returns
/// after it, as a tolerated failure goes on.
///
/// A tolerated failure leaves a line on stderr, so a log shows how often a
/// class row hides its fault (the row hides every failure of its code, not
/// only the known input's).
///
/// # Panics
/// Unless the class is tolerated.
pub fn fail(code: &str, message: &str) {
    fail_in(classes(), code, message);
}

/// How many failures each (target, code) has had tolerated in this process.
fn tolerated_counts() -> &'static Mutex<BTreeMap<(String, String), u64>> {
    static COUNTS: OnceLock<Mutex<BTreeMap<(String, String), u64>>> = OnceLock::new();
    COUNTS.get_or_init(|| Mutex::new(BTreeMap::new()))
}

/// Counts one tolerated failure and returns how many there have been. A count
/// is a log, never a verdict: it decides nothing a target does.
fn count(target: &str, code: &str) -> u64 {
    let mut counts = tolerated_counts()
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let n = counts
        .entry((target.to_owned(), code.to_owned()))
        .or_insert(0);
    *n += 1;
    *n
}

/// How many failures of `code` of `target` were tolerated so far.
#[must_use]
pub fn tolerated_count(target: &str, code: &str) -> u64 {
    tolerated_counts()
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .get(&(target.to_owned(), code.to_owned()))
        .copied()
        .unwrap_or(0)
}

/// Prints, for each class of `target` that hid a failure, how many it hid: the
/// summary at the end of a random run or a replay, so a log shows how often a
/// class row stood between a run and its fault. Prints nothing when none did.
pub fn report(target: &str) -> usize {
    let mut said = 0;
    report_in(classes(), target, &mut |line| {
        said += 1;
        eprintln!("{line}");
    });
    said
}

/// [`report`] against `rows`, each line given to `say`.
pub fn report_in(rows: &[Class], target: &str, say: &mut dyn FnMut(String)) {
    for class in rows.iter().filter(|class| class.target == target) {
        let n = tolerated_count(target, &class.code);
        if n > 0 {
            say(format!(
                "{target}: {n} `{}` failures tolerated (known, issue #{}): {}",
                class.code, class.issue, class.reason
            ));
        }
    }
}

/// [`fail`] against `rows`.
///
/// # Panics
/// Unless the class is tolerated.
pub fn fail_in(rows: &[Class], code: &str, message: &str) {
    fail_noting(rows, code, message, &mut |line| eprintln!("{line}"));
}

/// [`fail_in`], the line it shows for the first tolerated failure of a class
/// given to `say`.
///
/// # Panics
/// Unless the class is tolerated.
pub fn fail_noting(rows: &[Class], code: &str, message: &str, say: &mut dyn FnMut(String)) {
    if tolerated_here_in(rows, code) {
        let target = current().map_or("", |(target, _)| target);
        // The first of each class is shown whole; [`report`] counts the rest.
        if count(target, code) == 1 {
            say(format!(
                "{target}: tolerated a known `{code}` failure: {message}"
            ));
        }
        return;
    }
    panic!("[{code}] {message}");
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Runs `f` with `rows` as this thread's `known.toml` classes.
    fn with_classes<T>(rows: Vec<Class>, f: impl FnOnce() -> T) -> T {
        TEST_CLASSES.with_borrow_mut(|slot| *slot = Some(Vec::leak(rows)));
        let out = f();
        TEST_CLASSES.with_borrow_mut(|slot| *slot = None);
        out
    }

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
        assert!(current().is_none());
        assert!(!tolerated_here("lossless"));
    }

    #[test]
    fn scopes_close_in_any_order() {
        let a = Scope::enter("kql", false);
        let b = Scope::enter("spl", true);
        drop(a);
        assert_eq!(
            current(),
            Some(("spl", true)),
            "the inner one is still open"
        );
        drop(b);
        assert_eq!(current(), None);
        let outer = Scope::enter("kql", false);
        {
            let _inner = Scope::enter("spl", true);
        }
        assert_eq!(current(), Some(("kql", false)));
        drop(outer);
        assert_eq!(current(), None);
    }

    #[test]
    fn fail_returns_on_a_tolerated_class_and_panics_on_the_others() {
        let rows = parse_classes(TEXT).unwrap_or_default();
        let _kql = Scope::enter("kql", false);
        // The class: returns (and says so on stderr), and is counted.
        let before = tolerated_count("kql", "lossless");
        fail_in(&rows, "lossless", "the tree dropped a byte");
        fail_in(&rows, "lossless", "and again");
        assert_eq!(tolerated_count("kql", "lossless"), before + 2);
        // Another code, another target's class, or a strict scope: panics.
        let panics = |code: &str| {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                fail_in(&rows, code, "boom");
            }))
            .is_err()
        };
        assert!(panics("ranges_valid"));
        let _strict = Scope::enter("kql", true);
        assert!(panics("lossless"));
    }

    #[test]
    #[should_panic(expected = "a message")]
    fn fail_panics_when_the_class_is_not_tolerated() {
        fail("no-such-code", "a message");
    }

    #[test]
    fn the_scopes_of_two_threads_do_not_meet() {
        let _strict = Scope::enter("kql", true);
        let other = std::thread::spawn(|| (strict(), current().is_none()))
            .join()
            .unwrap_or_default();
        assert_eq!(other, (false, true));
        assert!(strict());
    }

    fn class(target: &str, code: &str, issue: u64) -> Class {
        Class {
            target: target.into(),
            code: code.into(),
            issue,
            reason: format!("why {code}"),
        }
    }

    #[test]
    fn the_first_tolerated_failure_of_a_class_is_shown_whole_and_the_rest_counted() {
        let rows = [class("noting-probe", "lossless", 5)];
        let _scope = Scope::enter("noting-probe", false);
        let mut lines = Vec::new();
        fail_noting(&rows, "lossless", "first", &mut |line| lines.push(line));
        assert_eq!(
            lines,
            ["noting-probe: tolerated a known `lossless` failure: first"]
        );
        fail_noting(&rows, "lossless", "second", &mut |line| lines.push(line));
        fail_noting(&rows, "lossless", "third", &mut |line| lines.push(line));
        assert_eq!(lines.len(), 1, "only the first of a class is shown");
        assert_eq!(tolerated_count("noting-probe", "lossless"), 3);
        // Another class of the same target has a first of its own.
        let rows = [
            class("noting-probe", "lossless", 5),
            class("noting-probe", "ranges_valid", 6),
        ];
        fail_noting(&rows, "ranges_valid", "other", &mut |line| lines.push(line));
        assert_eq!(lines.len(), 2);
    }

    #[test]
    #[should_panic(expected = "[lossless] a failure nobody tolerates")]
    fn a_class_that_is_not_tolerated_panics() {
        fail_in(&[], "lossless", "a failure nobody tolerates");
    }

    #[test]
    fn the_report_names_each_class_that_hid_a_failure_of_the_target() {
        let rows = [
            class("report-probe", "lossless", 5),
            class("report-probe", "ranges_valid", 6),
            class("report-other", "lossless", 7),
        ];
        let say = |target: &str| {
            let mut lines = Vec::new();
            report_in(&rows, target, &mut |line| lines.push(line));
            lines
        };
        // Nothing hidden yet: nothing said, though the rows are there.
        assert_eq!(say("report-probe"), Vec::<String>::new());
        let _scope = Scope::enter("report-probe", false);
        fail_noting(&rows, "lossless", "a", &mut |_| {});
        assert_eq!(
            say("report-probe"),
            ["report-probe: 1 `lossless` failures tolerated (known, issue #5): why lossless"]
        );
        fail_noting(&rows, "lossless", "b", &mut |_| {});
        fail_noting(&rows, "ranges_valid", "c", &mut |_| {});
        assert_eq!(
            say("report-probe"),
            [
                "report-probe: 2 `lossless` failures tolerated (known, issue #5): why lossless",
                "report-probe: 1 `ranges_valid` failures tolerated (known, issue #6): why ranges_valid",
            ]
        );
        // A row of another target is not this target's.
        assert_eq!(say("report-other"), Vec::<String>::new());
    }

    #[test]
    fn a_class_row_of_known_toml_tolerates_its_target_and_code_and_nothing_else() {
        let rows = vec![class("wired-probe", "lossless", 3)];
        with_classes(rows, || {
            assert_eq!(classes().len(), 1);
            assert!(tolerated("wired-probe", "lossless"));
            assert!(!tolerated("wired-probe", "ranges_valid"));
            assert!(!tolerated("other-probe", "lossless"));
            // Outside a scope nothing is tolerated here; in the target's scope its class is.
            assert!(!tolerated_here("lossless"));
            let scope = Scope::enter("wired-probe", false);
            assert!(tolerated_here("lossless"));
            assert!(!tolerated_here("ranges_valid"));
            // A failure of the class goes on and is counted; one of another class panics.
            fail("lossless", "first");
            assert_eq!(report("wired-probe"), 1);
            assert_eq!(report("other-probe"), 0);
            let panicked = std::panic::catch_unwind(|| fail("ranges_valid", "not a class"));
            assert!(panicked.is_err());
            drop(scope);
            let _strict = Scope::enter("wired-probe", true);
            assert!(
                !tolerated("wired-probe", "lossless"),
                "a strict scope tolerates none"
            );
            assert!(!tolerated_here("lossless"));
        });
        // Without rows of its own the thread sees the file's: none in this crate.
        assert_eq!(
            classes(),
            parse_classes(
                &std::fs::read_to_string(crate_dir().join("known.toml")).unwrap_or_default()
            )
            .unwrap()
            .as_slice()
        );
    }
}
