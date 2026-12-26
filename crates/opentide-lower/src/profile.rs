//! A language's profile (`specs/mir.md`, "Profiles"): its lowering written down
//! as data, one row for each operator, function and option of its catalogue,
//! with what the row rests on.
//!
//! A row whose lowering is one expression holds it, as the JSON of a module
//! with holes for the arguments, so that what a function means is read and
//! reviewed in one line, and changed without code:
//!
//! ```toml
//! [[row]]
//! of = "function"
//! names = ["tolower"]
//! term = '{"call": "lower", "args": [{"arg": 0}], "case": "simple"}'
//! status = "measured"
//! source = "https://learn.microsoft.com/kusto/query/tolower-function"
//! ```
//!
//! `takes` and `gives` name the types of its arguments and of its answer, in the
//! language's words, and `absent` what a function of one argument gives without
//! it. The holes are `{"arg": n}`, an argument; `{"args": n}` in a list, the
//! arguments from there on; `{"test": n}` alone, an argument as a predicate; and
//! `{"bare": n}`, the value of an argument that must be a constant, such as the
//! width of a `bin`.
//!
//! What is proved: a row's expression comes out with each argument where the row
//! asks for it ([`Row::fill`], in [`crate::fill`]). What the rows say of vendors
//! is data: a test holds each to the specification's checker. That the row a
//! lowering looks up is the one its text writes is not proved yet
//! ([#5358](https://github.com/opentidehq/opentide/issues/5358)), and the proofs
//! of the languages that use rows (#5237) need it.

use std::collections::HashMap;
use std::fmt;

use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use serde::Deserialize;
use vstd::prelude::*;

use crate::fill::fill_row;
#[cfg(verus_keep_ghost)]
use crate::fill::row_gives;
pub use crate::fill::{Absent, Asks, Given, Template, asks, fill};
use crate::form::{Argument, Boxed, Json, Unknown, Why, object, under};
use crate::words::{Depends, OnFailure, Repeats};

/// The ten questions every profile answers, in the specification's order.
pub const QUESTIONS: [&str; 10] = [
    "letter case",
    "missing",
    "lists",
    "conversion",
    "order",
    "limits",
    "time",
    "empty input",
    "words",
    "fields",
];

/// What a row rests on.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    /// The vendor says so.
    Documented,
    /// The vendor's own engine was asked.
    Measured,
    /// Nobody says, and what differs is an open value or a box.
    Open,
}

/// What an entry of a catalogue lowers to.
#[verus_verify]
pub enum Lowers {
    /// A term, with holes.
    Term(Template),
    /// A predicate, with holes.
    Test(Template),
    /// Something the language's code makes; the text says what.
    Code(String),
    /// A box.
    Box(Signature),
    /// Nothing: it changes no alert. The text says why.
    Nothing(String),
}

/// What is known of a box's answer.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Signature {
    why: String,
    reads: Option<String>,
    same_answer: Option<String>,
    on_failure: Option<String>,
}

#[verus_verify]
impl Signature {
    #[rustfmt::skip]
    verus! {

/// Whether the row says that its arguments alone decide the answer, the same
/// way each time.
pub closed spec fn of_arguments(self) -> bool {
    &&& self.reads is Some && self.reads->Some_0@ == "args"@
    &&& self.same_answer is Some && self.same_answer->Some_0@ == "always"@
}

} // verus!
}

/// One row.
#[verus_verify]
pub struct Row {
    /// What its entry lowers to.
    pub lowers: Lowers,
    /// The types it takes its arguments as, in the language's words. The last
    /// is that of every argument after it.
    pub takes: Vec<String>,
    /// The type of what it gives.
    pub gives: Option<String>,
    /// For a term of one argument that it reads several times: what it gives
    /// where that is missing.
    pub absent: Option<Absent>,
    /// What it rests on.
    pub status: Status,
    /// Where that is said, or what was measured.
    pub source: String,
}

/// One of the ten answers.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Answer {
    /// Which question.
    pub to: String,
    /// The answer.
    pub says: String,
    /// What it rests on.
    pub status: Status,
    /// Where that is said.
    pub source: String,
}

/// A profile.
#[verus_verify(external_body)]
pub struct Profile {
    /// Its name, as a module gives it: `kql/1`.
    pub name: String,
    /// The language's.
    pub language: String,
    /// The answers to the ten questions.
    pub answers: Vec<Answer>,
    rows: HashMap<(String, String), Row>,
    open: HashMap<String, String>,
}

/// What is wrong with a profile's text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Wrong(pub String);

impl fmt::Display for Wrong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Wrong {}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Written {
    profile: String,
    language: String,
    #[serde(default)]
    answer: Vec<Answer>,
    #[serde(default)]
    open: Vec<WrittenOpen>,
    #[serde(default)]
    row: Vec<WrittenRow>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WrittenOpen {
    name: String,
    reason: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WrittenRow {
    of: String,
    names: Vec<String>,
    #[serde(default)]
    takes: Vec<String>,
    gives: Option<String>,
    absent: Option<Absent>,
    term: Option<String>,
    test: Option<String>,
    code: Option<String>,
    #[serde(rename = "box")]
    boxed: Option<Signature>,
    nothing: Option<String>,
    status: Status,
    source: String,
}

impl WrittenRow {
    // unproved(pending #5358): a profile's text and the look-up of its rows
    fn lowers(&self) -> Result<Lowers, Wrong> {
        let template = |of: &String| {
            Template::read(of).map_err(|at| {
                Wrong(format!(
                    "{:?}: no JSON at character {at} of `{of}`",
                    self.names
                ))
            })
        };
        let mut all = Vec::new();
        if let Some(of) = &self.term {
            all.push(Lowers::Term(template(of)?));
        }
        if let Some(of) = &self.test {
            if self.absent.is_some() {
                return Err(Wrong(format!(
                    "{:?}: `absent` is what a term gives, and this is a test",
                    self.names
                )));
            }
            all.push(Lowers::Test(template(of)?));
        }
        all.extend(self.code.clone().map(Lowers::Code));
        all.extend(self.boxed.clone().map(Lowers::Box));
        all.extend(self.nothing.clone().map(Lowers::Nothing));
        match (all.pop(), all.is_empty()) {
            (Some(one), true) => Ok(one),
            _ => Err(Wrong(format!(
                "{:?}: a row has one of `term`, `test`, `code`, `box` and `nothing`",
                self.names
            ))),
        }
    }
}

#[verus_verify]
impl Profile {
    /// Its name, as a module gives it.
    #[must_use]
    #[verus_verify(external_body)]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The name of its language.
    #[must_use]
    #[verus_verify(external_body)]
    pub fn language(&self) -> &str {
        &self.language
    }

    #[rustfmt::skip]
    verus! {

/// The row that a profile has for an entry of a catalogue.
pub uninterp spec fn row_at(self, of: Seq<char>, name: Seq<char>) -> Option<Row>;

} // verus!

    /// The row of an entry of a catalogue.
    #[must_use]
    // unproved(library): the rows are in a `HashMap` of pairs of texts
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            match r {
                Some(row) => self.row_at(of@, name@) == Some(*row),
                None => self.row_at(of@, name@) is None,
            },
    )]
    pub fn row(&self, of: &str, name: &str) -> Option<&Row> {
        self.rows.get(&(of.to_owned(), name.to_owned()))
    }
}

impl Profile {
    /// The profile some texts write, the first of which names it.
    ///
    /// # Errors
    ///
    /// What is wrong with one of them.
    pub fn read(texts: &[&str]) -> Result<Self, Wrong> {
        let mut profile: Option<Self> = None;
        for text in texts {
            let written: Written = toml::from_str(text).map_err(|e| Wrong(e.to_string()))?;
            let into = profile.get_or_insert_with(|| Self {
                name: written.profile.clone(),
                language: written.language.clone(),
                answers: Vec::new(),
                rows: HashMap::new(),
                open: HashMap::new(),
            });
            if into.name != written.profile || into.language != written.language {
                return Err(Wrong(format!(
                    "`{}` and `{}` are two profiles",
                    into.name, written.profile
                )));
            }
            into.answers.extend(written.answer);
            for open in written.open {
                if into.open.insert(open.name.clone(), open.reason).is_some() {
                    return Err(Wrong(format!("two open values are `{}`", open.name)));
                }
            }
            for row in written.row {
                for name in &row.names {
                    let made = Row {
                        lowers: row.lowers()?,
                        takes: row.takes.clone(),
                        gives: row.gives.clone(),
                        absent: row.absent,
                        status: row.status,
                        source: row.source.clone(),
                    };
                    let key = (row.of.clone(), name.clone());
                    if into.rows.insert(key, made).is_some() {
                        return Err(Wrong(format!("two rows are of `{name}` ({})", row.of)));
                    }
                }
            }
        }
        profile.ok_or_else(|| Wrong("no text".to_owned()))
    }

    /// Every row, with what it is of.
    pub fn rows(&self) -> impl Iterator<Item = (&str, &str, &Row)> {
        self.rows
            .iter()
            .map(|((of, name), row)| (of.as_str(), name.as_str(), row))
    }

    /// Why a value is open. A name the profile does not have says so in its
    /// reason, and a test of each language finds it.
    #[must_use]
    pub fn unknown(&self, name: &str) -> Unknown {
        Unknown {
            id: format!("{}:{name}", self.language),
            reason: self.open.get(name).map_or_else(
                || format!("The profile {} has no open value `{name}`.", self.name),
                Clone::clone,
            ),
        }
    }

    /// The names of the open values it has.
    pub fn open_values(&self) -> impl Iterator<Item = &str> {
        self.open.keys().map(String::as_str)
    }
}

#[verus_verify]
impl Signature {
    /// The box of a call.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.name@ == name@,
            r.args == args,
            self.of_arguments() <==> r.reads == Some(Depends::Args) && r.same_answer == Some(
                Repeats::Always,
            ),
    )]
    pub fn of(&self, name: &str, args: Vec<Argument>) -> Boxed {
        // The prover takes no `match` on string literals.
        let why = if self.why == "closed" {
            Why::Closed
        } else if self.why == "dynamic" {
            Why::Dynamic
        } else if self.why == "unresolved" {
            Why::Unresolved
        } else {
            Why::Unsupported
        };
        let mut of = Boxed::new(name, why, args);
        // The prover reads no guard that compares a `&String` with a text.
        of.reads = match &self.reads {
            Some(reads) => {
                if reads.as_str() == "args" {
                    Some(Depends::Args)
                } else if reads.as_str() == "group" {
                    Some(Depends::Group)
                } else if reads.as_str() == "table" {
                    Some(Depends::Table)
                } else {
                    None
                }
            }
            None => None,
        };
        of.same_answer = match &self.same_answer {
            Some(same) => {
                if same.as_str() == "always" {
                    Some(Repeats::Always)
                } else if same.as_str() == "run" {
                    Some(Repeats::Run)
                } else {
                    None
                }
            }
            None => None,
        };
        of.on_failure = match &self.on_failure {
            Some(failure) if failure == "missing" => Some(OnFailure::Missing),
            Some(failure) if failure == "drop" => Some(OnFailure::Drop),
            Some(failure) if failure == "fail" => Some(OnFailure::Fail),
            _ => None,
        };
        of
    }
}

impl Signature {
    /// What it says that no box has, which would otherwise be taken for the
    /// worst case.
    #[must_use]
    pub fn unread(&self) -> Option<&str> {
        let one_of = |value: Option<&'_ String>, words: &[&str]| {
            value.is_none_or(|value| words.contains(&value.as_str()))
        };
        if !one_of(
            Some(&self.why),
            &["closed", "dynamic", "unresolved", "unsupported"],
        ) {
            return Some("why");
        }
        if !one_of(self.reads.as_ref(), &["args", "group", "table", "outside"]) {
            return Some("reads");
        }
        if !one_of(self.same_answer.as_ref(), &["always", "run", "never"]) {
            return Some("same_answer");
        }
        if !one_of(self.on_failure.as_ref(), &["missing", "drop", "fail"]) {
            return Some("on_failure");
        }
        None
    }
}

#[verus_verify]
impl Row {
    /// Its expression with its holes filled; `None` where it has none, or where
    /// [`fill`] gives none. Where the row says what it gives without its one
    /// argument, and that is large and read several times, it is written once.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r matches Some(j) ==> match self.lowers {
                Lowers::Term(t) => row_gives(t, self.absent, given@, json(j)),
                Lowers::Test(t) => row_gives(t, None, given@, json(j)),
                _ => false,
            },
    )]
    pub fn fill(&self, given: &[Given]) -> Option<Json> {
        match &self.lowers {
            Lowers::Term(template) => fill_row(template, self.absent, given),
            Lowers::Test(template) => fill(template, given),
            _ => None,
        }
    }
}

/// A module around an expression, for a check of a row by itself.
#[must_use]
pub fn around(profile: &Profile, lowers: &Lowers, filled: Json) -> Json {
    let source = object(vec![
        ("node", crate::form::text("source")),
        ("name", crate::form::text("T")),
    ]);
    let plan = match lowers {
        Lowers::Test(_) => object(vec![
            ("node", crate::form::text("filter")),
            ("input", source),
            ("where", filled),
        ]),
        _ => object(vec![
            ("node", crate::form::text("map")),
            ("input", source),
            (
                "set",
                crate::form::list(vec![crate::form::list(vec![
                    crate::form::text("x"),
                    filled,
                ])]),
            ),
        ]),
    };
    object(vec![
        ("mir", crate::form::text("1.0")),
        ("language", crate::form::text(&profile.language)),
        ("profile", crate::form::text(&profile.name)),
        ("plans", object(vec![("main", plan)])),
        (
            "alert",
            Json {
                at: 0,
                kind: Is::Null,
            },
        ),
    ])
}

/// Whether an expression has an open value whose name a profile does not have.
#[must_use]
pub fn unnamed_open(profile: &Profile, of: &Json) -> Option<String> {
    if under(of, "open").is_some()
        && let Some(Is::Str(id)) = under(of, "id").map(|id| &id.kind)
    {
        let known = id
            .strip_prefix(&format!("{}:", profile.language))
            .is_some_and(|name| profile.open.contains_key(name));
        if !known {
            return Some(id.clone());
        }
    }
    match &of.kind {
        Is::List(items) => items.iter().find_map(|item| unnamed_open(profile, item)),
        Is::Object(members) => members
            .iter()
            .find_map(|(_, item)| unnamed_open(profile, item)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_row_is_found_by_its_catalogue_and_name() {
        let yaral = crate::yaral::profile().unwrap();
        assert!(yaral.row("function", "re.regex").is_some());
        assert!(yaral.row("function", "no.such").is_none());
        assert!(yaral.row("no-catalogue", "re.regex").is_none());
    }
}
