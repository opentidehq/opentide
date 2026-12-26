//! The module of a query with its exclusions (`specs/mir.md`, "Lowering"; #4741).
//!
//! The exclusion compiler that deploy calls writes the entries into the query, and a
//! language lowers what it wrote as it lowers any query, so an entry means what the
//! platform makes of it. What is left to do is here, on the module: the text that was
//! lowered is not the author's. [`named`] gives the author's parts their places in the
//! author's query, and gives what an entry adds the entry's name in place of one.
//!
//! It changes no meaning. Places, `via` and the `from` of a filter have none, and the
//! one filter that a language of expressions makes of `(Q) AND NOT (E)` becomes two:
//! the rows of `Q`, and of these the ones `E` does not hold for. That is the same
//! rows, for a filter keeps those whose test is true, and `all` is true when each of
//! its parts is. It is done only where the entries' part cannot fail the run, since
//! the second filter does not read the rows that the first one drops.
//!
//! Verus: out of scope (rule 4): it rebuilds a module's JSON, which `Checked` then
//! checks; every place is computed by `opentide_core::stitched::place`, proved

use opentide_core::ByteSpan;
use opentide_core::stitched::{Piece, Place, Whose, place};
use opentide_mir::{Checked, Kind as Is, Problem};

use crate::form::{Json, copy, int, list, object, text};
use crate::session::{LeftOut, Lowered};

mod filters;
#[cfg(verus_keep_ghost)]
mod noted;
#[cfg(verus_keep_ghost)]
mod related;
#[cfg(verus_keep_ghost)]
mod rows;

pub use filters::{excepted, filtered};

/// An exclusion, as `via` names it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    /// Its name.
    pub name: String,
    /// Its home: `rule`, or `workspace` for one of `exclusions.toml`.
    pub home: String,
}

/// Whose each part of a compiled query is.
#[derive(Debug, Clone, Copy)]
pub struct Added<'a> {
    /// The pieces of the query that was lowered.
    pub pieces: &'a [Piece],
    /// The exclusions, by the numbers the pieces have for them.
    pub entries: &'a [Entry],
}

/// A query's module that names its exclusions.
pub struct Named {
    /// The module, its places in the author's query. What it does not have of the
    /// query is the author's too.
    pub lowered: Lowered,
    /// What it does not have of an exclusion: the entry's name, and why.
    pub left_out: Vec<(String, &'static str)>,
}

/// What a part of the module is a part of.
enum Of {
    /// The author's query, or something around all of it: its place there.
    Query(usize, usize),
    /// One exclusion.
    Entry(usize),
    /// What joins these exclusions to the query, and nothing of the query.
    Entries(Vec<usize>),
}

impl Of {
    /// The exclusions, when it is of nothing else.
    fn entries(self) -> Option<Vec<usize>> {
        match self {
            Self::Query(..) => None,
            Self::Entry(n) => Some(vec![n]),
            Self::Entries(all) => Some(all),
        }
    }
}

/// The module `lowered` of a query that `added` describes, with each exclusion by
/// its name and every place in the author's query.
///
/// # Errors
///
/// When the module does not check: a bug here, never the query's.
pub fn named(lowered: Lowered, added: &Added<'_>) -> Result<Named, String> {
    let mut draft = copy(lowered.module.json());
    added.split(&mut draft);
    added.rename(&mut draft, false);
    let module = Checked::of(draft).map_err(|problems| unchecked(&problems))?;
    let mut of_query = Vec::new();
    let mut of_entries = Vec::new();
    for LeftOut { at, because } in lowered.left_out {
        match added.owner(at.start, at.end) {
            Of::Query(start, end) => of_query.push(LeftOut {
                at: ByteSpan::new(start, end),
                because,
            }),
            of => of_entries.extend(
                of.entries()
                    .into_iter()
                    .flatten()
                    .filter_map(|n| Some((added.entries.get(n)?.name.clone(), because))),
            ),
        }
    }
    Ok(Named {
        lowered: Lowered {
            module,
            left_out: of_query,
            gave_up: lowered.gave_up,
            mended: lowered.mended,
            as_drafted: false,
            unread: lowered.unread,
        },
        left_out: of_entries,
    })
}

impl Added<'_> {
    /// Whose the bytes from `start` to `end` of the compiled query are.
    fn owner(&self, start: usize, end: usize) -> Of {
        match place(self.pieces, start, end) {
            Place::Query(from, to) => return Of::Query(from, to),
            Place::Entry(n) => return Of::Entry(n),
            Place::Across => {}
        }
        // From the first byte of the query it has to the last.
        let mut of_query: Option<(usize, usize)> = None;
        let mut of_entries = Vec::new();
        for piece in self.pieces {
            let (from, to) = (start.max(piece.start), end.min(piece.end));
            if from >= to {
                continue;
            }
            match (piece.of, place(self.pieces, from, to)) {
                (Whose::Entry(n), _) if !of_entries.contains(&n) => of_entries.push(n),
                (Whose::Query(_), Place::Query(from, to)) => {
                    of_query = Some(of_query.map_or((from, to), |(first, _)| (first, to)));
                }
                _ => {}
            }
        }
        match of_query {
            Some((from, to)) => Of::Query(from, to),
            // The words that join the entries are of all of them.
            None if of_entries.is_empty() => Of::Entries((0..self.entries.len()).collect()),
            None => Of::Entries(of_entries),
        }
    }

    /// Whose a part is, when it has a place.
    fn of(&self, part: &Json) -> Option<Of> {
        let (start, end) = span(find(part, "at")?)?;
        Some(self.owner(start, end))
    }

    /// The exclusions that a part with a place is of, when it is of nothing else.
    fn entries_of(&self, part: &Json) -> Option<Vec<usize>> {
        self.of(part)?.entries()
    }

    /// Makes two filters of each one that holds a test of the query and one of its
    /// exclusions.
    fn split(&self, part: &mut Json) {
        match &mut part.kind {
            Is::List(all) => all.iter_mut().for_each(|one| self.split(one)),
            Is::Object(members) => {
                for (name, one) in members.iter_mut() {
                    if !is_data(name) {
                        self.split(one);
                    }
                }
                if let Some(two) = self.two_filters(part) {
                    *part = two;
                }
            }
            _ => {}
        }
    }

    fn two_filters(&self, part: &Json) -> Option<Json> {
        if !is_filter(part) {
            return None;
        }
        let Is::List(tests) = &find(find(part, "where")?, "all")?.kind else {
            return None;
        };
        let (excluded, asked): (Vec<&Json>, Vec<&Json>) = tests
            .iter()
            .partition(|test| self.entries_of(test).is_some());
        if excluded.is_empty() || asked.is_empty() || excluded.iter().any(|test| may_stop(test)) {
            return None;
        }
        let over = |tests: &[&Json]| match tests {
            [one] => copy(one),
            many => {
                let mut all = vec![("all", list(many.iter().map(|test| copy(test)).collect()))];
                all.extend(hull(many).map(|at| ("at", at)));
                object(all)
            }
        };
        let mut inner = copy(part);
        if let Is::Object(members) = &mut inner.kind {
            for (name, value) in members {
                if name == "where" {
                    *value = over(&asked);
                }
            }
        }
        let mut outer = vec![
            ("node", text("filter")),
            ("input", inner),
            ("where", over(&excluded)),
        ];
        outer.extend(hull(&excluded).map(|at| ("at", at)));
        Some(object(outer))
    }

    /// Gives each part its place in the author's query, or, to a node and to the
    /// whole of what one exclusion gives, the exclusion's name. `inside` is whether a
    /// part around this one has that name already.
    fn rename(&self, part: &mut Json, inside: bool) {
        let filters = is_filter(part);
        let is_node = find(part, "node").is_some();
        let mut of = self.of(part);
        // A filter without a place is where its test is.
        if of.is_none() && filters {
            of = find(part, "where")
                .and_then(|test| self.of(test))
                .filter(|of| !matches!(of, Of::Query(..)));
        }
        let named = match &of {
            Some(Of::Entry(n)) if !inside => vec![*n],
            Some(Of::Entries(all)) if is_node && !inside => all.clone(),
            _ => Vec::new(),
        };
        let inside = inside || (!is_node && !named.is_empty());
        match &mut part.kind {
            Is::List(all) => all.iter_mut().for_each(|one| self.rename(one, inside)),
            Is::Object(members) => {
                for (name, one) in members.iter_mut() {
                    if name == "via" {
                        self.renamed_via(one, inside);
                    } else if name != "at" && !is_data(name) {
                        self.rename(one, inside);
                    }
                }
                match of {
                    None => {}
                    Some(Of::Query(start, end)) => {
                        for (name, one) in members {
                            if name == "at" {
                                *one = spanned(start, end);
                            }
                        }
                    }
                    Some(_) => {
                        members.retain(|(name, _)| name != "at");
                        // One within an exclusion's test (a lookup) is a part of it.
                        let whole = filters && !named.is_empty();
                        if whole && !members.iter().any(|(name, _)| name == "from") {
                            members.push(("from".to_owned(), text("rule")));
                        }
                        self.put_via(members, &named);
                    }
                }
            }
            _ => {}
        }
    }

    /// The expansions of a part: a name that an exclusion calls comes after the
    /// exclusion's own.
    fn renamed_via(&self, via: &mut Json, inside: bool) {
        let Is::List(steps) = &mut via.kind else {
            return;
        };
        let mut callers = Vec::new();
        for step in steps.iter_mut() {
            let of = self.of(step);
            let Is::Object(members) = &mut step.kind else {
                continue;
            };
            match of {
                None => {}
                Some(Of::Query(start, end)) => {
                    for (name, one) in members {
                        if name == "at" {
                            *one = spanned(start, end);
                        }
                    }
                }
                Some(of) => {
                    members.retain(|(name, _)| name != "at");
                    for n in of.entries().into_iter().flatten() {
                        if !callers.contains(&n) {
                            callers.push(n);
                        }
                    }
                }
            }
        }
        if !inside {
            self.put_first(steps, &callers);
        }
    }

    /// Puts the exclusions `of` first in the `via` of a part.
    fn put_via(&self, members: &mut Vec<(String, Json)>, of: &[usize]) {
        if let Some((_, via)) = members.iter_mut().find(|(name, _)| name == "via") {
            if let Is::List(steps) = &mut via.kind {
                self.put_first(steps, of);
            }
            return;
        }
        let mut steps = Vec::new();
        self.put_first(&mut steps, of);
        if !steps.is_empty() {
            members.push(("via".to_owned(), list(steps)));
        }
    }

    fn put_first(&self, steps: &mut Vec<Json>, of: &[usize]) {
        let new: Vec<Json> = of
            .iter()
            .filter_map(|n| self.entries.get(*n))
            .map(|entry| (format!("exclusion::{}", entry.name), &entry.home))
            .filter(|(name, _)| {
                !steps
                    .iter()
                    .any(|step| matches!(find(step, "name"), Some(of) if is_text(of, name)))
            })
            .map(|(name, home)| object(vec![("name", text(&name)), ("definition", text(home))]))
            .collect();
        steps.splice(0..0, new);
    }
}

/// What a module that does not check says.
fn unchecked(problems: &[Problem]) -> String {
    problems.first().map_or_else(
        || "it is not well formed".to_owned(),
        |one| format!("{} {}", one.says, one.name.as_deref().unwrap_or_default()),
    )
}

/// Whether what is under this key is data, in which `at` is no place.
fn is_data(name: &str) -> bool {
    matches!(name, "const" | "example" | "empty")
}

fn find<'j>(part: &'j Json, key: &str) -> Option<&'j Json> {
    let Is::Object(members) = &part.kind else {
        return None;
    };
    members
        .iter()
        .find_map(|(name, of)| (name == key).then_some(of))
}

fn is_text(of: &Json, text: &str) -> bool {
    matches!(&of.kind, Is::Str(is) if is == text)
}

fn is_filter(part: &Json) -> bool {
    find(part, "node").is_some_and(|node| is_text(node, "filter"))
}

/// A place, when that is what this is.
fn span(at: &Json) -> Option<(usize, usize)> {
    let Is::List(ends) = &at.kind else {
        return None;
    };
    match ends.as_slice() {
        [
            Json {
                kind: Is::Int(start),
                ..
            },
            Json {
                kind: Is::Int(end), ..
            },
        ] => Some((usize::try_from(*start).ok()?, usize::try_from(*end).ok()?)),
        _ => None,
    }
}

fn spanned(start: usize, end: usize) -> Json {
    let end_of = |at: usize| int(i64::try_from(at).unwrap_or(i64::MAX));
    list(vec![end_of(start), end_of(end)])
}

/// From where the first of some parts starts to where the last one ends.
fn hull(parts: &[&Json]) -> Option<Json> {
    let spans: Vec<(usize, usize)> = parts
        .iter()
        .filter_map(|part| span(find(part, "at")?))
        .collect();
    let start = spans.iter().map(|(start, _)| *start).min()?;
    let end = spans.iter().map(|(_, end)| *end).max()?;
    Some(spanned(start, end))
}

/// Whether a test may fail the run or drop the row by itself: it has a box
/// that may fail in a way other than to give nothing, or an option that says so
/// (`on_fail: error`, `past: fail`), alone or as one that an open value may have.
fn may_stop(part: &Json) -> bool {
    match &part.kind {
        Is::Str(option) => matches!(option.as_str(), "error" | "fail" | "drop"),
        Is::List(all) => all.iter().any(may_stop),
        Is::Object(members) => members.iter().any(|(name, of)| match name.as_str() {
            "box" => find(part, "on_failure").is_none(),
            // Names and texts of the query, not options.
            "field" | "param" | "name" | "written" | "reason" | "id" | "via" => false,
            name => !is_data(name) && may_stop(of),
        }),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The module of `a AND NOT b`, `b` an entry's that reads its field as a number.
    fn module(on_fail: &str) -> String {
        let query = br#"{"mir":"1.0","language":"test","profile":"test/1","plans":{"main":{
            "node":"filter","input":{"node":"source","name":"events"},"where":{"all":[
                {"test":{"field":"a"},"op":"eq","values":[{"const":1}],"missing":false,"at":[1,2]},
                {"not":{"test":{"call":"cast","args":[{"field":"b"}],"to":"int","on_fail":"ON"},
                    "op":"eq","values":[{"const":2}],"missing":false,"at":[10,11]},"at":[5,12]}
            ],"at":[0,12]}}},"alert":null}"#;
        let query = String::from_utf8_lossy(query).replace("ON", on_fail);
        let piece = |start, end, of| Piece { start, end, of };
        let added = Added {
            pieces: &[piece(1, 2, Whose::Query(0)), piece(10, 11, Whose::Entry(0))],
            entries: &[Entry {
                name: "e".to_owned(),
                home: "rule".to_owned(),
            }],
        };
        let lowered = Lowered {
            module: opentide_mir::read(&query).unwrap(),
            left_out: vec![
                LeftOut {
                    at: ByteSpan::new(1, 2),
                    because: "the query's",
                },
                LeftOut {
                    at: ByteSpan::new(10, 11),
                    because: "the entry's",
                },
            ],
            gave_up: None,
            mended: Vec::new(),
            as_drafted: true,
            unread: Vec::new(),
        };
        let named = named(lowered, &added).unwrap();
        assert_eq!(named.left_out, [("e".to_owned(), "the entry's")]);
        assert_eq!(named.lowered.left_out.len(), 1);
        assert_eq!(named.lowered.left_out[0].at, ByteSpan::new(0, 1));
        named.lowered.module.write()
    }

    /// A test that can fail the run is not moved behind the query's, which would keep
    /// rows from it.
    #[test]
    fn a_filter_is_split_only_when_no_part_can_fail_the_run() {
        let split = module("missing");
        assert_eq!(split.matches("\"node\":\"filter\"").count(), 2, "{split}");
        assert_eq!(split.matches("\"from\":\"rule\"").count(), 1, "{split}");
        let whole = module("error");
        assert_eq!(whole.matches("\"node\":\"filter\"").count(), 1, "{whole}");
        for module in [split, whole] {
            assert!(module.contains("exclusion::e"), "{module}");
            assert!(!module.contains("[10,11]"), "{module}");
        }
    }
}
