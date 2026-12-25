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
//! Verus: out of scope (rule 3): what the profiles say of vendors is data; a
//! test holds every row to the specification's checker

use std::collections::HashMap;
use std::fmt;

use opentide_mir::{Kind as Is, read_text};
use serde::Deserialize;
use vstd::prelude::*;

use crate::form::{
    Argument, Boxed, Json, Predicate, Term, Unknown, Value as _, Why, copy, object, under,
};
use crate::words::{Depends, OnFailure, Repeats};

/// The most parts one expression may have: a function whose row names an
/// argument twice doubles it, and thirty of them nested would not fit a
/// machine. What is larger is a box.
const MOST_PARTS: usize = 50_000;

/// The largest argument that a row may write several times. A larger one is
/// written once, with a name.
const MOST_COPIED: usize = 24;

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
pub enum Lowers {
    /// A term, with holes.
    Term(Json),
    /// A predicate, with holes.
    Test(Json),
    /// Something the language's code makes; the text says what.
    Code(String),
    /// A box.
    Box(Signature),
    /// Nothing: it changes no alert. The text says why.
    Nothing(String),
}

/// What is known of a box's answer.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Signature {
    why: String,
    reads: Option<String>,
    same_answer: Option<String>,
    on_failure: Option<String>,
}

/// What a function of one argument gives without one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Absent {
    /// Nothing.
    Missing,
    /// `""`.
    Empty,
}

/// One row.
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
    fn lowers(&self) -> Result<Lowers, Wrong> {
        let template = |of: &String| {
            read_text(of).map_err(|at| {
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

    /// The row of an entry of a catalogue.
    #[must_use]
    pub fn row(&self, of: &str, name: &str) -> Option<&Row> {
        self.rows.get(&(of.to_owned(), name.to_owned()))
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

impl Signature {
    /// The box of a call.
    #[must_use]
    pub fn of(&self, name: &str, args: Vec<Argument>) -> Boxed {
        let why = match self.why.as_str() {
            "closed" => Why::Closed,
            "dynamic" => Why::Dynamic,
            "unresolved" => Why::Unresolved,
            _ => Why::Unsupported,
        };
        let mut of = Boxed::new(name, why, args);
        of.reads = match self.reads.as_deref() {
            Some("args") => Some(Depends::Args),
            Some("group") => Some(Depends::Group),
            Some("table") => Some(Depends::Table),
            _ => None,
        };
        of.same_answer = match self.same_answer.as_deref() {
            Some("always") => Some(Repeats::Always),
            Some("run") => Some(Repeats::Run),
            _ => None,
        };
        of.on_failure = match self.on_failure.as_deref() {
            Some("missing") => Some(OnFailure::Missing),
            Some("drop") => Some(OnFailure::Drop),
            Some("fail") => Some(OnFailure::Fail),
            _ => None,
        };
        of
    }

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

/// An argument, for the holes of a row.
pub struct Given {
    /// Its value.
    pub term: Term,
    /// It as a predicate, where a row asks for one.
    pub test: Option<Predicate>,
}

impl Row {
    /// Its expression with its holes filled; `None` where it has none, or where
    /// [`fill`] gives none.
    ///
    /// Where the row says what it gives without its one argument, and that is
    /// large and read several times, the argument is written once: as the one
    /// element of a list, over which the expression is mapped. Conversions
    /// inside conversions would else double with each.
    #[must_use]
    pub fn fill(&self, given: &[Given]) -> Option<Json> {
        let (Lowers::Term(template) | Lowers::Test(template)) = &self.lowers else {
            return None;
        };
        let (Some(absent), [one]) = (self.absent, given) else {
            return fill(template, given);
        };
        if parts(one.term.draft()) <= MOST_COPIED || holes(template) < 2 {
            return fill(template, given);
        }
        let body = fill(
            template,
            &[Given {
                term: Term::element(ELEMENT),
                test: None,
            }],
        )?;
        let each = Term::call("list", vec![one.term.again()]);
        let mapped = Term::call("list_map", vec![each])
            .with("as", ELEMENT)
            .with("do", body);
        let of = Term::call(
            "get",
            vec![mapped, Term::constant(crate::form::Constant::Int(0))],
        );
        Some(
            match absent {
                Absent::Missing => of,
                Absent::Empty => Term::call("coalesce", vec![of, Term::text("")]),
            }
            .json(),
        )
    }
}

/// The name of an argument that is written once.
const ELEMENT: &str = "it";

fn holes(template: &Json) -> usize {
    match (hole(template), &template.kind) {
        (Some(_), _) => 1,
        (None, Is::List(items)) => items.iter().map(holes).sum(),
        (None, Is::Object(members)) => members.iter().map(|(_, item)| holes(item)).sum(),
        _ => 0,
    }
}

/// The largest argument a row reads as a predicate or as a value, and whether it
/// reads all: what a caller must give.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Asks {
    /// The arguments it reads as predicates.
    pub tests: Vec<usize>,
    /// How many it reads by their number.
    pub least: usize,
    /// Whether it reads the rest as well.
    pub rest: bool,
}

/// What a row's expression asks for.
#[must_use]
pub fn asks(template: &Json) -> Asks {
    let mut of = Asks::default();
    ask(template, &mut of);
    of
}

fn ask(template: &Json, of: &mut Asks) {
    match hole(template) {
        Some(Hole::Term(n) | Hole::Bare(n)) => of.least = of.least.max(n + 1),
        Some(Hole::Test(n)) => {
            of.least = of.least.max(n + 1);
            of.tests.push(n);
        }
        Some(Hole::Rest(_)) => of.rest = true,
        None => match &template.kind {
            Is::List(items) => items.iter().for_each(|item| ask(item, of)),
            Is::Object(members) => members.iter().for_each(|(_, item)| ask(item, of)),
            _ => {}
        },
    }
}

enum Hole {
    Term(usize),
    Test(usize),
    Bare(usize),
    Rest(usize),
}

fn hole(of: &Json) -> Option<Hole> {
    let Is::Object(members) = &of.kind else {
        return None;
    };
    let [(name, value)] = members.as_slice() else {
        return None;
    };
    let Is::Int(n) = value.kind else {
        return None;
    };
    let n = usize::try_from(n).ok()?;
    match name.as_str() {
        "arg" => Some(Hole::Term(n)),
        "test" => Some(Hole::Test(n)),
        "bare" => Some(Hole::Bare(n)),
        "args" => Some(Hole::Rest(n)),
        _ => None,
    }
}

/// A row's expression with its holes filled. `None` where an argument it needs
/// is not given, one is given that it does not read, one is no constant where
/// that is asked for, or where the whole is too large.
#[must_use]
pub fn fill(template: &Json, given: &[Given]) -> Option<Json> {
    let asks = asks(template);
    if given.len() > asks.least && !asks.rest {
        return None;
    }
    let mut room = MOST_PARTS;
    filled(template, given, &mut room)
}

fn filled(template: &Json, given: &[Given], room: &mut usize) -> Option<Json> {
    match hole(template) {
        Some(Hole::Term(n)) => return taken(given.get(n)?.term.draft(), room),
        Some(Hole::Test(n)) => return taken(given.get(n)?.test.as_ref()?.draft(), room),
        Some(Hole::Bare(n)) => {
            let (value, _) = given.get(n)?.term.as_constant()?;
            return taken(value, room);
        }
        Some(Hole::Rest(_)) | None => {}
    }
    *room = room.checked_sub(1)?;
    let kind = match &template.kind {
        Is::List(items) => {
            let mut all = Vec::with_capacity(items.len());
            for item in items {
                if let Some(Hole::Rest(from)) = hole(item) {
                    for one in given.iter().skip(from) {
                        all.push(taken(one.term.draft(), room)?);
                    }
                } else {
                    all.push(filled(item, given, room)?);
                }
            }
            Is::List(all)
        }
        Is::Object(members) => {
            let mut all = Vec::with_capacity(members.len());
            for (name, item) in members {
                all.push((name.clone(), filled(item, given, room)?));
            }
            Is::Object(all)
        }
        _ => return Some(copy(template)),
    };
    Some(Json { at: 0, kind })
}

fn taken(of: &Json, room: &mut usize) -> Option<Json> {
    *room = room.checked_sub(parts(of))?;
    Some(copy(of))
}

/// How many values a value holds, with itself.
fn parts(of: &Json) -> usize {
    match &of.kind {
        Is::List(items) => 1 + items.iter().map(parts).sum::<usize>(),
        Is::Object(members) => 1 + members.iter().map(|(_, v)| parts(v)).sum::<usize>(),
        _ => 1,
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
