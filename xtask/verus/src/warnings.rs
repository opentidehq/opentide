//! The warnings of a proof run (#6103): counted by crate, and held to none. Each is printed once,
//! but for the solver's, which are printed as they come.
//!
//! `-D warnings` does not do it: it refuses what rustc warns of and lets what Verus's own pass
//! says go by, and no option refuses the note on a trigger that Verus chose itself. So the driver
//! reads what the run prints. A place is a message at a file, line and column; a run prints many
//! of them several times. What cargo says of no crate and no place (its network, a manifest key it
//! does not know) is shown and not held.
//!
//! The solver warns too, of a trigger it can't use and drops (`WARNING: (12,4): 'if' cannot be used
//! in patterns.`). It names no file and no crate, only a line of what Verus sent it. So its place
//! is that line, near the module that Verus named last, and counts for [`SOLVER`], not for a crate.
//! The module is a hint: modules are proved side by side, and the definition with the trigger may
//! be another module's.
//!
//! [`Reader`] takes the output line by line, says which lines to show, and keeps the places.
//! [`judge`] holds each crate to none, but for the crates that `xtask/verus.toml`'s `[warnings]`
//! still gives a number.

use crate::pin::{Pin, Warnings};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;

/// What Verus says of a quantifier whose trigger it chose with low confidence: a note, counted
/// as a warning is. Its other notes say how far a run is, or belong to one of these.
const CHOSE_TRIGGERS: &str = "automatically chose triggers";

/// Whose places the solver's warnings are: a run may prove several crates, and neither the solver
/// nor what stands before its warning says which one it read.
const SOLVER: &str = "the solver's input";

/// How Verus names the module it proves.
const VERIFYING: &str = "note: verifying module ";

/// What is added where a number that is wrong fails nothing yet.
const NOT_ENFORCED: &str = " (printed only: [warnings] enforce is false)";

/// One warning at one place.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    /// The file, from the workspace's root.
    pub file: String,
    /// Its line, from 1.
    pub line: usize,
    /// Its column, from 1.
    pub column: usize,
    /// What is said there.
    pub message: String,
}

/// The places with a warning, by the crate whose file it is, or [`SOLVER`].
pub type Places = BTreeMap<String, BTreeSet<Place>>;

/// Reads a run's messages as they come.
#[derive(Debug)]
pub struct Reader {
    /// The workspace's root, with the separator after it.
    root: String,
    /// The message being read, line by line as it came.
    open: Vec<String>,
    /// The messages shown, each with its place: one said again can show other lines of its file.
    shown: BTreeSet<Place>,
    /// Whether the message that ended last was left out, and the blank line after it is too.
    dropped: bool,
    places: Places,
    /// The crates cargo says were compiled with warnings.
    warned: BTreeSet<String>,
    /// The module that Verus named last.
    module: String,
}

impl Reader {
    /// A reader of what a run in the workspace at `root` prints.
    pub fn new(root: &Path) -> Self {
        Self {
            root: format!("{}/", root.display()),
            open: Vec::new(),
            shown: BTreeSet::new(),
            dropped: false,
            places: Places::new(),
            warned: BTreeSet::new(),
            module: String::new(),
        }
    }

    /// Takes the next line; returns the lines to show now. A message is shown whole, when it ends.
    pub fn line(&mut self, line: &str) -> Vec<String> {
        let text = plain(line);
        let mut show = Vec::new();
        if text.trim().is_empty() {
            show.extend(self.close());
            if !std::mem::take(&mut self.dropped) {
                show.push(line.to_owned());
            }
            return show;
        }
        if let Some(name) = warned_crate(&text) {
            show.extend(self.close());
            self.warned.insert(name.to_owned());
            self.dropped = false;
            show.push(line.to_owned());
            return show;
        }
        if let Some(module) = text.strip_prefix(VERIFYING) {
            let module = module.split([',', ' ']).next().unwrap_or(module);
            module.clone_into(&mut self.module);
        } else if let Some((line, column, said)) = solver(&text) {
            self.places
                .entry(SOLVER.to_owned())
                .or_default()
                .insert(Place {
                    file: format!("near module {}", self.module),
                    line,
                    column,
                    message: format!("the solver drops a trigger: {said}"),
                });
        }
        // A `note:` below the lines of a message is a part of it. Cargo's own messages end with no
        // blank line: Verus's note on a trigger, and cargo's progress, never belong to one.
        let starts = starts(&text, "warning")
            || starts(&text, "error")
            || (starts(&text, "note") && (self.open.len() < 2 || text.contains(CHOSE_TRIGGERS)));
        if starts || is_progress(&text) {
            show.extend(self.close());
        }
        self.dropped = false;
        if starts || !self.open.is_empty() {
            self.open.push(line.to_owned());
        } else {
            show.push(line.to_owned());
        }
        show
    }

    /// Ends the message being read: its lines, unless they were shown before.
    fn close(&mut self) -> Vec<String> {
        let lines = std::mem::take(&mut self.open);
        let texts: Vec<String> = lines.iter().map(|line| plain(line)).collect();
        let Some((first, rest)) = texts.split_first() else {
            return lines;
        };
        let Some((kind, message)) = first.split_once(": ") else {
            return lines;
        };
        let Some((file, line, column)) = rest.iter().find_map(|line| place(line)) else {
            return lines;
        };
        if kind.starts_with("error") {
            return lines;
        }
        let file = file.strip_prefix(self.root.as_str()).unwrap_or(file);
        let place = Place {
            file: file.to_owned(),
            line,
            column,
            message: message.to_owned(),
        };
        // A file outside the workspace is not ours to change: cargo's own settings, say.
        if (kind.starts_with("warning") || message.starts_with(CHOSE_TRIGGERS))
            && !file.starts_with('/')
        {
            self.places
                .entry(crate_of(file).unwrap_or(file).to_owned())
                .or_default()
                .insert(place.clone());
        }
        if self.shown.insert(place) {
            lines
        } else {
            self.dropped = true;
            Vec::new()
        }
    }

    /// The end of the output: the lines still to show, and the places read. A crate that cargo
    /// says has warnings, and of which no place was read, has one without a place: it does not
    /// pass for a crate with none.
    pub fn finish(mut self) -> (Vec<String>, Places) {
        let show = self.close();
        for name in self.warned {
            self.places.entry(name.clone()).or_insert_with(|| {
                BTreeSet::from([Place {
                    file: name,
                    line: 0,
                    column: 0,
                    message: "cargo says that it has warnings, and none was read with its place"
                        .to_owned(),
                }])
            });
        }
        (show, self.places)
    }
}

/// `line` without the escape sequences that colour it.
fn plain(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    while let Some((before, after)) = rest.split_once("\u{1b}[") {
        out.push_str(before);
        rest = after
            .find(|c: char| c.is_ascii_alphabetic())
            .map_or("", |end| after.get(end + 1..).unwrap_or_default());
    }
    out.push_str(rest);
    out
}

/// Whether `text` begins a message of `kind`: `warning: ..`, or with its code, `warning[E1]: ..`.
fn starts(text: &str, kind: &str) -> bool {
    text.strip_prefix(kind)
        .is_some_and(|rest| rest.starts_with(": ") || rest.starts_with('['))
}

/// Whether `text` is cargo's progress: `   Compiling x` or `    Finished x`, the verb up to the
/// twelfth column. Verus indents the second line of a message too (`         Use curly braces`).
fn is_progress(text: &str) -> bool {
    text.split_at_checked(12).is_some_and(|(verb, rest)| {
        let verb = verb.trim_start();
        rest.starts_with(' ')
            && verb.starts_with(|c: char| c.is_ascii_uppercase())
            && (verb.ends_with("ing") || verb.ends_with("ed"))
    })
}

/// The place and the text of a warning of the solver: `WARNING: (12,4): x`.
fn solver(text: &str) -> Option<(usize, usize, &str)> {
    let (at, said) = text.strip_prefix("WARNING: (")?.split_once("): ")?;
    let (line, column) = at.split_once(',')?;
    Some((line.parse().ok()?, column.parse().ok()?, said))
}

/// The crate of cargo's ``warning: `x` (lib) generated 3 warnings``.
fn warned_crate(text: &str) -> Option<&str> {
    let (name, rest) = text.strip_prefix("warning: `")?.split_once("` (")?;
    rest.contains(") generated ").then_some(name)
}

/// The place that an arrow names: `  --> crates/x/src/a.rs:12:9`.
fn place(text: &str) -> Option<(&str, usize, usize)> {
    let at = text.trim_start().strip_prefix("--> ")?;
    let (at, column) = at.rsplit_once(':')?;
    let (file, line) = at.rsplit_once(':')?;
    Some((file, line.parse().ok()?, column.parse().ok()?))
}

/// The crate whose folder under `crates/` holds `file`.
fn crate_of(file: &str) -> Option<&str> {
    file.strip_prefix("crates/")?
        .split('/')
        .next()
        .filter(|name| !name.is_empty())
}

/// What is said of each crate with warnings, and whether the run passes.
///
/// A crate has none. One with a number in `[warnings.left]` has no more than it, and, when
/// `whole` holds it (it was proved, and not in parts), no fewer: a number that falls is written
/// down, so that it cannot rise again unseen. A part, and a crate that was only compiled, prints
/// some of its crate's. While `[warnings] enforce` is `false`, those crates' numbers and the
/// places of [`SOLVER`] are printed and fail nothing.
pub fn judge(places: &Places, allowed: &Warnings, whole: &[&str]) -> (String, bool) {
    let mut out = String::new();
    let mut passed = true;
    let none = BTreeSet::new();
    let names: BTreeSet<&str> = places
        .keys()
        .map(String::as_str)
        .chain(whole.iter().copied())
        .collect();
    for name in names {
        let found = places.get(name).unwrap_or(&none);
        let count = found.len();
        let Some(&left) = allowed.left.get(name) else {
            if count > 0 {
                let held = name != SOLVER || allowed.enforce;
                passed &= !held;
                let _ = writeln!(
                    out,
                    "verify: {name} has {}, and may have none: change the code rather than allow it \
                     (.agents/skills/verus/SKILL.md, section 3){}",
                    counted(count),
                    if held { "" } else { NOT_ENFORCED }
                );
                for place in found {
                    let _ = writeln!(
                        out,
                        "  {}:{}:{}: {}",
                        place.file, place.line, place.column, place.message
                    );
                }
            }
            continue;
        };
        let wrong = match count.cmp(&left) {
            Ordering::Greater => Some(("more", "the number only goes down")),
            Ordering::Less if whole.contains(&name) => Some((
                "fewer",
                "write the new number there, or remove the line at none",
            )),
            Ordering::Less | Ordering::Equal => None,
        };
        let _ = write!(
            out,
            "verify: {name} has {}; xtask/verus.toml's [warnings.left] has {left}",
            counted(count)
        );
        if let Some((side, advice)) = wrong {
            let _ = write!(out, ", and this is {side}: {advice}");
            if allowed.enforce {
                passed = false;
            } else {
                out.push_str(NOT_ENFORCED);
            }
        }
        out.push('\n');
    }
    (out, passed)
}

/// `count` places, in words.
fn counted(count: usize) -> String {
    if count == 1 {
        "1 place with a warning".to_owned()
    } else {
        format!("{count} places with a warning")
    }
}

/// What is wrong with the `[warnings]` table itself.
pub fn check(pin: &Pin) -> Vec<String> {
    let mut problems = Vec::new();
    for (name, &left) in &pin.warnings.left {
        if !pin.crates.verified.contains(name) {
            problems.push(format!(
                "[warnings.left] names {name}, which is no verified crate"
            ));
        } else if left == 0 {
            problems.push(format!(
                "[warnings.left] gives {name} 0: remove the line, so that a warning there fails"
            ));
        }
    }
    problems
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What `cargo verus focus` 0.2026.11.29 prints, in its parts.
    const MACRO: &str = "\
warning: unused macro definition: `letters`
  --> crates/opentide-semantics/src/defaults.rs:20:14
   |
20 | macro_rules! letters {
   |              ^^^^^^^
   |
   = note: `#[warn(unused_macros)]` (part of `#[warn(unused)]`) on by default

";
    const TRIGGERS: &str = "\
note: automatically chose triggers for this expression:
   --> crates/opentide-core/src/re2/strict.rs:912:9
    |
912 |         assert forall|m: int| 0 <= m < v@.len() implies flag_char(v@[m]) by {
    |         ^^^^^^

note:   trigger 1 of 1:
   --> crates/opentide-core/src/re2/strict.rs:912:67
    |
912 |         assert forall|m: int| 0 <= m < v@.len() implies flag_char(v@[m]) by {
    |                                                                   ^^^^^

note: Verus printed one or more automatically chosen quantifier triggers
      because it had low confidence in the chosen triggers.
   --> crates/opentide-core/src/re2/strict.rs:912:9
    |
912 |         assert forall|m: int| 0 <= m < v@.len() implies flag_char(v@[m]) by {
    |         ^^^^^^

";
    /// A note of the message's own, and what cargo prints after it with no blank line between.
    const PRIVATE: &str = "\
warning: type `Kept` is more private than the item `cut_asked`
  --> crates/opentide-lower/src/spl/words.rs:2117:1
   |
2117 | pub fn cut_asked() -> Kept {
   | ^^^^^^^^^^^^^^^^^^^^^^^^^^ function `cut_asked` is reachable at visibility `pub`
   |
note: but type `Kept` is only usable at visibility `pub(crate)`
  --> crates/opentide-lower/src/spl/words.rs:90:1
warning: unused dependency `tracing`
  --> crates/opentide-analysis/Cargo.toml:23:1
   |
23 | tracing.workspace = true
   | ^^^^^^^
help: consider removing the dependency on `tracing`
warning: `opentide-analysis` (manifest) generated 1 warning
";

    /// What is shown of `text`, and the places read.
    fn read(text: &str) -> (String, Places) {
        let mut reader = Reader::new(Path::new("/w"));
        let mut shown: Vec<String> = text.lines().flat_map(|line| reader.line(line)).collect();
        let (rest, places) = reader.finish();
        shown.extend(rest);
        (shown.join("\n") + "\n", places)
    }

    fn at(file: &str, line: usize, column: usize, message: &str) -> Place {
        Place {
            file: file.to_owned(),
            line,
            column,
            message: message.to_owned(),
        }
    }

    fn numbers(enforce: bool, left: &[(&str, usize)]) -> Warnings {
        Warnings {
            enforce,
            left: left.iter().map(|&(name, n)| (name.to_owned(), n)).collect(),
        }
    }

    /// `count` places of the crate `name`.
    fn places(name: &str, count: usize) -> Places {
        let found = (1..=count).map(|line| at("crates/x/src/a.rs", line, 1, "said"));
        Places::from([(name.to_owned(), found.collect())])
    }

    #[test]
    fn a_warning_and_a_chosen_trigger_are_each_a_place_of_their_crate() {
        let (shown, places) = read(&format!("{MACRO}{TRIGGERS}{PRIVATE}"));
        assert_eq!(shown, format!("{MACRO}{TRIGGERS}{PRIVATE}"));
        let expected = [
            (
                "opentide-analysis",
                at(
                    "crates/opentide-analysis/Cargo.toml",
                    23,
                    1,
                    "unused dependency `tracing`",
                ),
            ),
            (
                "opentide-core",
                at(
                    "crates/opentide-core/src/re2/strict.rs",
                    912,
                    9,
                    "automatically chose triggers for this expression:",
                ),
            ),
            (
                "opentide-lower",
                at(
                    "crates/opentide-lower/src/spl/words.rs",
                    2117,
                    1,
                    "type `Kept` is more private than the item `cut_asked`",
                ),
            ),
            (
                "opentide-semantics",
                at(
                    "crates/opentide-semantics/src/defaults.rs",
                    20,
                    14,
                    "unused macro definition: `letters`",
                ),
            ),
        ];
        let expected: Places = expected
            .into_iter()
            .map(|(name, place)| (name.to_owned(), BTreeSet::from([place])))
            .collect();
        assert_eq!(places, expected);
    }

    #[test]
    fn a_place_said_again_is_shown_and_counted_once() {
        let moved = MACRO.replace("defaults.rs:20", "defaults.rs:21");
        // Verus warns of each field of an enum at the enum, and shows the lines up to the field.
        let longer = MACRO.replace("   = note", "...\n25 |     other\n   = note");
        let (shown, places) = read(&format!("{MACRO}{longer}{moved}{MACRO}    Finished\n"));
        assert_eq!(shown, format!("{MACRO}{moved}    Finished\n"));
        assert_eq!(places["opentide-semantics"].len(), 2);
    }

    #[test]
    fn a_trigger_that_the_solver_drops_is_a_place_of_no_crate() {
        // Cargo starts crates side by side: the one it named last is not the one being proved.
        let text = "\
   Compiling opentide-lower v1.5.2 (/w/crates/opentide-lower)
    Checking opentide-mir v1.5.2 (/w/crates/opentide-mir)
note: verifying module kql::applied

WARNING: (77206,8): 'if' cannot be used in patterns.
WARNING: (77206,8): 'if' cannot be used in patterns.
note: verifying module kql::applied_plan, function opentide_lower::kql::applied_plan::lemma_a

WARNING: (77206,8): 'if' cannot be used in patterns.
    Finished `dev` profile
";
        let (shown, places) = read(text);
        assert_eq!(shown, text);
        let place = |module: &str| Place {
            file: format!("near module {module}"),
            line: 77206,
            column: 8,
            message: "the solver drops a trigger: 'if' cannot be used in patterns.".to_owned(),
        };
        let expected = BTreeSet::from([place("kql::applied"), place("kql::applied_plan")]);
        assert_eq!(places, Places::from([(SOLVER.to_owned(), expected)]));

        let mut allowed = Warnings {
            enforce: false,
            left: BTreeMap::new(),
        };
        let (said, passed) = judge(&places, &allowed, &["opentide-lower"]);
        assert!(passed);
        assert!(said.contains("the solver's input has 2 places with a warning"));
        assert!(said.contains("printed only"));
        assert!(said.contains("near module kql::applied:77206:8: the solver drops a trigger"));
        allowed.enforce = true;
        let (said, passed) = judge(&places, &allowed, &["opentide-lower"]);
        assert!(!passed);
        assert!(!said.contains("printed only"));
    }

    #[test]
    fn colours_change_no_count() {
        let coloured = MACRO
            .replace(
                "warning: unused",
                "\u{1b}[1m\u{1b}[33mwarning\u{1b}[0m\u{1b}[1m: unused",
            )
            .replace("  --> ", "  \u{1b}[1m\u{1b}[94m--> \u{1b}[0m");
        assert!(coloured.contains('\u{1b}'));
        let (shown, places) = read(&format!("{coloured}{MACRO}"));
        assert_eq!(shown, coloured);
        assert_eq!(places, read(MACRO).1);
    }

    #[test]
    fn what_is_no_warning_of_the_workspace_is_shown_and_not_counted() {
        // How far Verus is, twice; an error, twice; cargo's network and settings.
        let text = "\
    Checking opentide-core v1.5.2 (/w/crates/opentide-core)
note: verifying module re2

note: verifying module re2

error: postcondition not satisfied
  --> crates/opentide-core/src/a.rs:3:1

error: postcondition not satisfied
  --> crates/opentide-core/src/a.rs:3:1

note: function body check has been running for 2 seconds
  --> crates/opentide-core/src/a.rs:3:1

warning: spurious network error (3 tries remaining)
warning: unused key
  --> /root/.cargo/config.toml:1:1

";
        assert_eq!(read(text), (text.to_owned(), Places::new()));
    }

    #[test]
    fn a_message_with_no_blank_line_after_it_takes_nothing_of_the_next() {
        let network = "warning: spurious network error (3 tries remaining)\n";
        let checking = "    Checking opentide-core v1.5.2 (/w/crates/opentide-core)\n";
        let slow = "note: function body check has been running for 2 seconds\n  \
                    --> crates/opentide-core/src/a.rs:3:1\n\n";
        for text in [
            format!("{network}{slow}"),
            format!("{network}{checking}{slow}"),
        ] {
            assert_eq!(read(&text), (text.clone(), Places::new()));
        }
        // Progress is shown at once.
        let mut reader = Reader::new(Path::new("/w"));
        assert!(reader.line(network.trim_end()).is_empty());
        assert_eq!(reader.line(checking.trim_end()).len(), 2);
        // A note on a trigger right after cargo's warning is a place of its own.
        let cargo = "warning: unused dependency `tracing`\n  \
                     --> crates/opentide-mir/Cargo.toml:23:1\nhelp: consider removing it\n";
        let (shown, places) = read(&format!("{cargo}{TRIGGERS}"));
        assert_eq!(shown, format!("{cargo}{TRIGGERS}"));
        let names: Vec<_> = places.keys().map(String::as_str).collect();
        assert_eq!(names, ["opentide-core", "opentide-mir"]);
    }

    #[test]
    fn a_message_of_two_lines_keeps_its_place() {
        let text = "\
warning: Outdated syntax for broadcast use.
         Use curly braces for multiple uses.
  --> crates/opentide-lower/src/esql/among.rs:51:1
   |
51 | broadcast use super::fits::lemma_extends_refl, super::fits::lemma_extends_trans;
   | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

";
        let (shown, places) = read(text);
        assert_eq!(shown, text);
        assert_eq!(places["opentide-lower"].len(), 1);
    }

    #[test]
    fn a_place_written_from_the_root_of_the_disk_is_the_workspaces_all_the_same() {
        let whole = MACRO.replace("--> crates/", "--> /w/crates/");
        assert_eq!(read(&whole), (whole.clone(), read(MACRO).1));
    }

    #[test]
    fn a_crate_with_a_warning_of_no_place_does_not_pass_for_one_with_none() {
        let text = "\
warning: a message with no place

warning: `opentide-core` (lib) generated 1 warning
";
        let (shown, places) = read(text);
        assert_eq!(shown, text);
        assert_eq!(places["opentide-core"].len(), 1);
        let (said, passed) = judge(&places, &numbers(false, &[]), &["opentide-core"]);
        assert!(!passed, "{said}");
        // The same line after a place of the crate adds none.
        let after = TRIGGERS.to_owned() + "warning: `opentide-core` (lib) generated 1 warning\n";
        assert_eq!(read(&after).1, read(TRIGGERS).1);
    }

    #[test]
    fn a_crate_with_no_number_has_no_warning() {
        for enforce in [false, true] {
            let allowed = numbers(enforce, &[("lower", 2)]);
            let (said, passed) = judge(&places("core", 1), &allowed, &["core"]);
            assert!(!passed);
            assert_eq!(
                said,
                "verify: core has 1 place with a warning, and may have none: change the code rather \
                 than allow it (.agents/skills/verus/SKILL.md, section 3)\n  \
                 crates/x/src/a.rs:1:1: said\n"
            );
            // Also where it was only compiled.
            assert!(!judge(&places("core", 1), &allowed, &[]).1);
            assert_eq!(
                judge(&Places::new(), &allowed, &["core"]),
                (String::new(), true)
            );
        }
    }

    #[test]
    fn a_crate_with_a_number_is_held_to_it() {
        // (places, proved whole, what is said after the numbers, whether it holds)
        for (count, whole, side, holds) in [
            (2, true, "", true),
            (2, false, "", true),
            (3, true, ", and this is more", false),
            (3, false, ", and this is more", false),
            (1, true, ", and this is fewer", false),
            (0, true, ", and this is fewer", false),
            (1, false, "", true),
        ] {
            let proved: &[&str] = if whole { &["lower"] } else { &[] };
            let found = places("lower", count);
            let (said, passed) = judge(&found, &numbers(true, &[("lower", 2)]), proved);
            assert_eq!(passed, holds, "{count} {whole}: {said}");
            assert!(said.contains("[warnings.left] has 2"), "{said}");
            assert!(said.contains(side), "{said}");
            assert_eq!(said.contains("and this is"), !holds, "{said}");
            assert!(!said.contains("printed only"), "{said}");
            let (said, passed) = judge(&found, &numbers(false, &[("lower", 2)]), proved);
            assert!(passed, "only printed: {said}");
            assert_eq!(said.contains("printed only"), !holds, "{said}");
        }
    }

    #[test]
    fn the_numbers_are_of_verified_crates_and_above_none() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap();
        let mut pin = Pin::read(root).unwrap();
        assert_eq!(check(&pin), Vec::<String>::new());
        pin.warnings = numbers(false, &[("opentide-core", 0), ("nowhere", 3)]);
        let problems = check(&pin);
        assert_eq!(problems.len(), 2, "{problems:?}");
        assert!(problems[0].contains("nowhere, which is no verified crate"));
        assert!(problems[1].contains("gives opentide-core 0: remove the line"));
    }
}
