//! Findings on the workspace: a lint the catalogue judges for the `workspace`
//! is reported once, with the places it was found (`specs/linting.md`, "The
//! file"). An unknown table is one: the fix is to declare it, once.
//!
//! A check gives such a finding a [`Subject`] and returns it for every place.
//! The run judges each place on its own block, takes out the ones a comment
//! allows, and [`fold`] makes one finding of the places that are left. Which of
//! them gives it its level is [`level::highest`]'s, which is proved.

use std::collections::HashSet;

use indexmap::IndexMap;
use opentide_schema::configuration::level::{self, Level};
use serde::Serialize;

use super::LintFinding;
use super::levels::block_platform;

/// What a finding on the workspace is about. The findings of one code and one
/// key are one finding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Subject {
    /// The table, the query, or whatever the places share.
    pub key: String,
    /// The fewest places that make a finding: one for a table, two for a copy.
    pub needs: usize,
}

/// One place of a finding on the workspace: a platform block of an object, or
/// the object, where the finding is on no block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct Place {
    /// The file, relative to the workspace, `/` separated.
    pub path: String,
    /// The object's UUID, when the file has one.
    pub uuid: Option<String>,
    /// The block's platform.
    pub platform: Option<String>,
    /// The field, key by key.
    pub field_path: Vec<String>,
    /// Where it starts, from 1.
    pub line: Option<usize>,
    /// The column it starts at, from 1.
    pub column: Option<usize>,
    /// Where it ends, from 1.
    pub end_line: Option<usize>,
    /// The column after its end, from 1.
    pub end_column: Option<usize>,
}

impl Place {
    /// The place `finding` was found at.
    // unproved(pending #5360)
    fn of(finding: &LintFinding) -> Self {
        let entry = &finding.entry;
        Self {
            path: entry.path.clone(),
            uuid: entry.uuid.clone(),
            platform: block_platform(&entry.field_path).map(str::to_owned),
            field_path: entry.field_path.clone(),
            line: entry.line,
            column: entry.column,
            end_line: entry.end_line,
            end_column: entry.end_column,
        }
    }

    /// The place as a code frame names it: `rules/a.yaml:4:9`.
    // unproved(pending #5360)
    fn shown(&self) -> String {
        let mut text = self.path.clone();
        for number in [self.line, self.column].into_iter().flatten() {
            text.push_str(&format!(":{number}"));
        }
        text
    }
}

/// How many other places a code frame names before it counts the rest.
const SHOWN_PLACES: usize = 3;

/// A finding at one place, and where it is among the run's findings: nowhere for
/// one in a file the run does not report on.
type Found = (LintFinding, Option<usize>);

/// `findings` with one finding for each code and key in place of those that have
/// a [`Subject`]: where the one it is shown at was, with its places in the order
/// of their files. `elsewhere` are the places in the files the run does not
/// report on. A block that is met twice is one place. None of them is off, or
/// allowed.
// unproved(pending #5360)
pub(super) fn fold(findings: Vec<LintFinding>, elsewhere: Vec<LintFinding>) -> Vec<LintFinding> {
    let (shared, mut out): (Vec<_>, Vec<_>) = findings
        .into_iter()
        .enumerate()
        .partition(|(_, finding)| finding.subject.is_some());
    let shared = shared.into_iter().map(|(at, finding)| (finding, Some(at)));
    let elsewhere = elsewhere.into_iter().map(|finding| (finding, None));
    let mut places: Vec<Found> = shared.chain(elsewhere).collect();
    // A narrowed run reads the files it reports on first: the order is the same
    // as a whole run's.
    places.sort_by(|(a, _), (b, _)| a.entry.path.cmp(&b.entry.path));
    let mut subjects: IndexMap<(String, String), Vec<Found>> = IndexMap::new();
    let mut met: HashSet<(String, String, String, Option<String>)> = HashSet::new();
    for (finding, at) in places {
        let Some(subject) = &finding.subject else {
            continue;
        };
        let entry = &finding.entry;
        let (code, key) = (entry.code.clone(), subject.key.clone());
        let block = block_platform(&entry.field_path).map(str::to_owned);
        if met.insert((code.clone(), key.clone(), entry.path.clone(), block)) {
            subjects.entry((code, key)).or_default().push((finding, at));
        }
    }
    out.extend(
        subjects
            .into_iter()
            .filter_map(|((_, key), places)| one(key, places)),
    );
    out.sort_by_key(|(at, _)| *at);
    out.into_iter().map(|(_, finding)| finding).collect()
}

/// The finding `places` make together: the first one in a file the run reports
/// on, at the highest of their levels, with every place. With it, where that one
/// is among the run's findings.
// unproved(pending #5360)
fn one(key: String, mut places: Vec<Found>) -> Option<(usize, LintFinding)> {
    let needs = places
        .iter()
        .filter_map(|(finding, _)| finding.subject.as_ref())
        .map(|subject| subject.needs)
        .max()?;
    let levels: Vec<Level> = places
        .iter()
        .filter_map(|(finding, _)| Level::parse(finding.severity()))
        .collect();
    let (highest, _) = places.get(level::highest(&levels, needs)?)?;
    let (severity, from) = (highest.diagnostic.severity, highest.level_from.clone());
    let mut selected = places.iter().enumerate();
    let (shown, at) = selected.find_map(|(shown, (_, at))| Some((shown, (*at)?)))?;
    let all: Vec<Place> = places
        .iter()
        .map(|(finding, _)| Place::of(finding))
        .collect();
    let (mut finding, _) = places.remove(shown);
    finding.set_level(severity, from);
    let mut others = all.iter().enumerate().filter(|(at, _)| *at != shown);
    let mut also: Vec<String> = others
        .by_ref()
        .take(SHOWN_PLACES)
        .map(|(_, place)| place.shown())
        .collect();
    match others.count() {
        0 => {}
        1 => also.push("1 more place".to_owned()),
        more => also.push(format!("{more} more places")),
    }
    let notes = also.into_iter().map(|place| ("also".to_owned(), place));
    finding.diagnostic.notes.extend(notes);
    finding.diagnostic.subject = Some(key);
    finding.diagnostic.also = places
        .into_iter()
        .map(|(place, _)| place.diagnostic)
        .collect();
    finding.places = all;
    Some((at, finding))
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use serde_json::{Value, json};

    use super::*;
    use crate::diagnostic::{Diagnostic, Severity};

    /// A place of the fixture, as the queries check's finding there.
    fn finding(place: &Value, needs: usize) -> LintFinding {
        let text = |key: &str| place[key].as_str().unwrap();
        let path = text("path");
        let severity = match text("level") {
            "error" => Severity::Error,
            "warning" => Severity::Warning,
            _ => Severity::Info,
        };
        let mut found = Diagnostic::new("kql_unknown_table", severity, "unknown")
            .file(path)
            .at(["configurations", text("platform"), "query"]);
        found.line = usize::try_from(place["line"].as_u64().unwrap()).ok();
        LintFinding::from_engine(path, None, found).about(Subject {
            key: text("key").to_owned(),
            needs,
        })
    }

    /// The report keeps its order: a finding on the workspace stands where the
    /// place it is shown at stood.
    #[test]
    fn a_shared_finding_keeps_the_place_of_the_one_it_is_shown_at() {
        let shared = |path: &str| {
            let place = json!({"path": path, "platform": "sentinel", "line": 1, "key": "X", "level": "info"});
            finding(&place, 1)
        };
        let own = |path: &str| LintFinding {
            subject: None,
            ..shared(path)
        };
        let folded = fold(
            vec![own("c"), shared("b"), own("d"), shared("a"), own("e")],
            vec![],
        );
        let order: Vec<&str> = folded.iter().map(LintFinding::path).collect();
        assert_eq!(order, ["c", "d", "a", "e"]);
    }

    /// The specifications repository's cases (`fixtures/linting/workspace/`).
    #[test]
    fn the_specs_places_fold_into_the_findings_it_expects() {
        let file = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../opentide-schema/tests/fixtures/linting/workspace/places.json");
        let spec: Value = serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
        let cases = spec["cases"].as_array().unwrap();
        assert_eq!(cases.len(), 7);
        for case in cases {
            let needs = usize::try_from(case["needs"].as_u64().unwrap()).unwrap();
            let (selected, elsewhere): (Vec<_>, Vec<_>) = case["found"]
                .as_array()
                .unwrap()
                .iter()
                .partition(|place| place["selected"] == true);
            let all = |places: Vec<&Value>| -> Vec<LintFinding> {
                places.into_iter().map(|at| finding(at, needs)).collect()
            };
            let folded: Vec<Value> = fold(all(selected), all(elsewhere))
                .iter()
                .map(|found| {
                    let places = found.places.iter().map(|at| json!([at.path, at.line]));
                    json!({
                        "key": found.diagnostic.subject,
                        "path": found.path(),
                        "level": found.severity(),
                        "places": places.collect::<Vec<_>>(),
                    })
                })
                .collect();
            assert_eq!(json!(folded), case["expect"], "{}", case["name"]);
        }
    }
}
