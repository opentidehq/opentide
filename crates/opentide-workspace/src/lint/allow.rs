//! The findings of a run that an allow comment accepts
//! (`specs/linting.md`, "Allow comments"), and what is wrong with the comments
//! themselves.
//!
//! What a comment says and covers is `opentide_schema::configuration::allow`'s;
//! this module gives it the findings of each file, and the lints that ran.
//!
//! Verus: out of scope (rule 3): which findings are allowed is `split`'s of
//! that module, which is proved.

use std::path::Path;

use opentide_schema::configuration::allow::{Allow, Fault, Found, judge};
use opentide_schema::configuration::level::Level;
use opentide_schema::configuration::lints::{CATALOGUE, Entry, Judged};
use serde::{Serialize, Serializer};

use super::{Draft, Judge, LintCheck, LintFinding, LintQueryCheck, Record};
use crate::fs::FileSystem;
use crate::validate::annotate::Sources;

/// A finding that a comment allows.
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub struct AllowedFinding {
    /// The finding, as it would have been reported.
    pub finding: LintFinding,
    /// The comment's reason.
    pub reason: String,
    /// The comment's line, from 1.
    pub comment_line: usize,
}

impl Serialize for AllowedFinding {
    // unproved(library): serde writes the fields
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        #[derive(Serialize)]
        struct Written<'a> {
            #[serde(flatten)]
            finding: &'a LintFinding,
            reason: &'a str,
            comment_line: usize,
        }
        Written {
            finding: &self.finding,
            reason: &self.reason,
            comment_line: self.comment_line,
        }
        .serialize(serializer)
    }
}

/// The findings of a run, those that a comment allows apart.
#[derive(Debug, Default)]
pub(super) struct Settled {
    /// The findings reported, those of the comments last.
    pub(super) findings: Vec<LintFinding>,
    /// The findings allowed.
    pub(super) allowed: Vec<AllowedFinding>,
}

/// Whether a run of `checks` looks for the lint called `code` with what it has
/// at hand: the file and its query. `level` gives the lint's level on a
/// platform's block, or on the whole object, for a note when it is asked for
/// one: a lint that is off was not looked for.
///
/// A lint that needs anything else (the declared tables, a tenant) may have
/// been skipped, so it is never said to have run. Nor is one that reads the
/// query where `rejected` says that the engine found an error: most lints do
/// not judge such a query.
// unproved(library): the lint is looked up in the catalogue, an `IndexMap`
pub(super) fn looks_for(
    checks: &[LintCheck],
    code: &str,
    platform: Option<&str>,
    level: impl Fn(Option<&str>, bool) -> Option<Level>,
    rejected: impl FnOnce() -> bool,
) -> bool {
    let at_hand = |lint: &&Entry| {
        lint.needs
            .iter()
            .all(|need| matches!(need.as_str(), "rule" | "query"))
    };
    let Some(lint) = CATALOGUE.lint(code).filter(at_hand) else {
        return false;
    };
    let platform = platform.filter(|_| lint.judged == Judged::Block);
    // The queries check leaves an error to `validate`.
    let of_validate = lint.check == LintCheck::Queries.name() && lint.level == Level::Error;
    lint.is_reported()
        && !of_validate
        && LintCheck::parse(&lint.check).is_some_and(|check| checks.contains(&check))
        && [false, true]
            .into_iter()
            .any(|note| level(platform, note).is_some_and(|level| level != Level::Off))
        && !(lint.needs.iter().any(|need| need == "query") && rejected())
}

/// Takes the findings that a comment allows out of `findings`, and adds those
/// about the comments of `records`, the files the run reports on, when the run has the `rules` check.
// unproved(library): the findings are grouped by the path of their file; which are allowed is
// `opentide_schema::configuration::allow::split`'s, which is proved
pub(super) fn settle(
    fs: &dyn FileSystem,
    target: &Path,
    findings: Vec<LintFinding>,
    records: &[&Record],
    checks: &[LintCheck],
    rule: &Judge<'_>,
    query_check: Option<&dyn LintQueryCheck>,
) -> Settled {
    let mut by: Vec<Option<(String, usize)>> = vec![None; findings.len()];
    let mut sources = Sources::files(fs);
    let mut faults: Vec<LintFinding> = Vec::new();
    for record in records.iter().filter(|record| !record.comments.is_empty()) {
        // Where `--fix` left the file.
        let path = findings
            .iter()
            .find(|finding| {
                finding.is_fixed() && finding.entry.from.as_ref() == Some(&record.relative)
            })
            .map_or(record.relative.as_str(), LintFinding::path);
        let (places, own): (Vec<usize>, Vec<Found<'_>>) = findings
            .iter()
            .enumerate()
            .filter(|(_, finding)| finding.path() == path)
            .map(|(at, finding)| {
                let found = Found {
                    code: finding.code(),
                    line: finding.entry.line,
                    allow: finding.allow,
                };
                (at, found)
            })
            .unzip();
        // Asked only of a file with a comment that nothing answers to.
        let rejected = std::cell::OnceCell::new();
        let rejects = || {
            query_check
                .zip(record.text.as_deref())
                .is_some_and(|(check, text)| check.rejects(&record.path, text))
        };
        let judged = judge(&record.comments, &own, |code, comment| {
            (!record.nested || code == super::codes::NESTED)
                && looks_for(
                    checks,
                    code,
                    comment.platform.as_deref(),
                    |platform, note| rule.level(code, platform, note, &record.facts),
                    || *rejected.get_or_init(rejects),
                )
        });
        for (at, comment) in places.into_iter().zip(judged.allowed) {
            by[at] = comment
                .and_then(|comment| record.comments.get(comment))
                .map(|comment| (comment.reason.clone(), comment.line));
        }
        if checks.contains(&LintCheck::Rules) {
            for fault in judged.faults {
                let comment = &record.comments[fault.comment];
                let mut draft = fault_draft(record, comment, fault);
                path.clone_into(&mut draft.path);
                if rule.draft(&mut draft, &record.facts) {
                    faults.push(draft.finish(target, &mut sources));
                }
            }
        }
    }
    let mut settled = Settled::default();
    for (finding, by) in findings.into_iter().zip(by) {
        match by {
            None => settled.findings.push(finding),
            Some((reason, comment_line)) => settled.allowed.push(AllowedFinding {
                finding,
                reason,
                comment_line,
            }),
        }
    }
    settled.findings.extend(faults);
    settled
}

/// The finding for `fault`, at its comment.
// unproved(no-decision): the fields of the fault, copied into a draft
fn fault_draft(record: &Record, comment: &Allow, fault: Fault) -> Draft {
    let mut draft = Draft::new(
        record,
        fault.message,
        fault.code,
        None,
        Some(comment.line - 1),
    );
    draft.help = Some(fault.help);
    draft.line = Some(comment.line);
    draft.column = Some(comment.column);
    draft.end_column = Some(comment.end_column);
    draft
}
