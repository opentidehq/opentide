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
//! What is proved: [`Profile::read`] reads what its texts write together
//! (`profile_of`) and refuses only texts that write no profile; [`Profile::row`]
//! finds the row written under a kind and a name (`lemma_written_row`); and a
//! row's expression comes out with each argument where the row asks for it
//! ([`Row::fill`], in [`crate::fill`]). Trusted: what the TOML library reads in
//! a text (`written_in`). What the rows say of vendors is data: a test holds
//! each to the specification's checker.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use std::fmt;

use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_mir::{DEEPEST, json};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::depth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use serde::Deserialize;
use vstd::hash_map::StringHashMap;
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
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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
#[verus_verify]
pub struct Profile {
    /// Its name, as a module gives it: `kql/1`.
    pub name: String,
    /// The language's.
    pub language: String,
    /// The answers to the ten questions.
    pub answers: Vec<Answer>,
    table: Table,
}

/// What a profile looks up.
#[verus_verify]
struct Table {
    rows: Rows,
    /// The reason of each open value.
    open: StringHashMap<String>,
    /// Their names, as they are written.
    open_names: Vec<String>,
}

/// A profile as far as its texts are read.
#[verus_verify]
struct Reading {
    name: String,
    language: String,
    answers: Vec<Answer>,
    table: Table,
}

/// A row under one of its names.
#[verus_verify]
struct Entry {
    of: String,
    name: String,
    row: Row,
    /// The place of the entry before this one that has the same name.
    before: Option<usize>,
}

/// The rows, found by name. A name is of few kinds, so the entries of one name
/// are few: the last is looked up, and each leads to the one before it.
#[verus_verify]
struct Rows {
    /// As they are written.
    entries: Vec<Entry>,
    /// The place of the last entry of each name.
    last: StringHashMap<usize>,
}

/// What is wrong with a profile's text.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Wrong(pub String);

impl fmt::Display for Wrong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Wrong {}

#[verus_verify]
impl Wrong {
    /// The parts, one after another.
    // unproved(no-promise): the wording of an error stays free
    #[verus_spec]
    fn joined(parts: &[&str]) -> Self {
        let mut all = String::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            all.push_str(parts[i]);
            i += 1;
        }
        Self(all)
    }

    /// What is wrong with the row of some names.
    #[verus_verify(external_body)]
    fn of_row(names: &[String], what: &str) -> Self {
        Self(format!("{names:?}: {what}"))
    }
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WrittenOpen {
    name: String,
    reason: String,
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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

#[cfg(verus_keep_ghost)]
verus! {

/// What a row writes of a box.
pub struct SignatureSays {
    /// Why it is a box, as the row words it.
    pub why: Text,
    /// What its answer depends on, where the row says.
    pub reads: Option<Text>,
    /// Whether equal inputs give equal answers, where the row says.
    pub same_answer: Option<Text>,
    /// What it does when it fails, where the row says.
    pub on_failure: Option<Text>,
}

/// What a `[[row]]` writes.
pub struct RowSays {
    /// The kind of entry it is a row of, such as `function` or `operator`.
    pub of: Text,
    /// The names it is written under.
    pub names: Seq<Text>,
    /// The types it takes its arguments as, in the language's words.
    pub takes: Seq<Text>,
    /// The type of what it gives.
    pub gives: Option<Text>,
    /// What a term of one argument gives where that argument is missing.
    pub absent: Option<Absent>,
    /// The text of the term it lowers to.
    pub term: Option<Text>,
    /// The text of the predicate it lowers to.
    pub test: Option<Text>,
    /// What the language's code makes of it.
    pub code: Option<Text>,
    /// The box it lowers to.
    pub boxed: Option<SignatureSays>,
    /// Why it changes no alert.
    pub nothing: Option<Text>,
    /// What it rests on.
    pub status: Status,
    /// Where that is said, or what was measured.
    pub source: Text,
}

/// What a text of a profile writes, without its answers.
pub struct WrittenSays {
    /// The profile's name, such as `kql/1`.
    pub profile: Text,
    /// The language's name.
    pub language: Text,
    /// Each open value's name and reason.
    pub open: Seq<(Text, Text)>,
    /// Its rows, in the order in which they are written.
    pub rows: Seq<RowSays>,
}

/// What an entry lowers to (`Lowers`).
pub enum LowersSays {
    /// A term, with holes.
    Term(formal::Json),
    /// A predicate, with holes.
    Test(formal::Json),
    /// Something the language's code makes; the text says what.
    Code(Text),
    /// A box, with what is known of its answer.
    Box(SignatureSays),
    /// Nothing: it changes no alert, and the text says why.
    Nothing(Text),
}

/// What a `Row` is.
pub struct EntrySays {
    /// What its entry lowers to.
    pub lowers: LowersSays,
    /// The types it takes its arguments as, in the language's words.
    pub takes: Seq<Text>,
    /// The type of what it gives.
    pub gives: Option<Text>,
    /// What a term of one argument gives where that argument is missing.
    pub absent: Option<Absent>,
    /// What it rests on.
    pub status: Status,
    /// Where that is said, or what was measured.
    pub source: Text,
}

/// The rows of a profile, each under what it is of and a name.
pub type RowsSay = Map<(Text, Text), EntrySays>;

/// What a profile is.
pub struct ProfileSays {
    /// The profile's name, as a module gives it.
    pub name: Text,
    /// The language's name.
    pub language: Text,
    /// The rows, found by what they are of and a name.
    pub rows: RowsSay,
    /// The reason of each open value.
    pub open: Map<Text, Text>,
}

/// What the TOML library reads in a text; `None` where it is no profile's.
pub uninterp spec fn written_in(text: Text) -> Option<WrittenSays>;

/// The text of one that may be written.
pub open spec fn text_of(of: Option<String>) -> Option<Text> {
    match of {
        Some(of) => Some(of@),
        None => None,
    }
}

/// The texts of several.
pub open spec fn texts_of(of: Seq<String>) -> Seq<Text> {
    of.map_values(|of: String| of@)
}

/// The value a row's text writes: JSON that nests no deeper than it is read.
pub open spec fn term_of(text: Text) -> Option<formal::Json> {
    match read_json(text) {
        Some(j) => if depth(j) <= DEEPEST {
            Some(j)
        } else {
            None
        },
        None => None,
    }
}

/// What a row lowers to: the one of `term`, `test`, `code`, `box` and `nothing`
/// that it writes. `None` where it writes none or more than one, where the text
/// of a term or a test is no such value, or where a test has `absent`.
pub open spec fn lowers_of(row: RowSays) -> Option<LowersSays> {
    match (row.term, row.test, row.code, row.boxed, row.nothing) {
        (Some(of), None, None, None, None) => match term_of(of) {
            Some(j) => Some(LowersSays::Term(j)),
            None => None,
        },
        (None, Some(of), None, None, None) => match term_of(of) {
            Some(j) => if row.absent is None {
                Some(LowersSays::Test(j))
            } else {
                None
            },
            None => None,
        },
        (None, None, Some(of), None, None) => Some(LowersSays::Code(of)),
        (None, None, None, Some(of), None) => Some(LowersSays::Box(of)),
        (None, None, None, None, Some(of)) => Some(LowersSays::Nothing(of)),
        _ => None,
    }
}

/// The entry a row makes under each of its names.
pub open spec fn entry_of(row: RowSays, lowers: LowersSays) -> EntrySays {
    EntrySays {
        lowers,
        takes: row.takes,
        gives: row.gives,
        absent: row.absent,
        status: row.status,
        source: row.source,
    }
}

/// What adding some things gives, one after another; `None` where one of them
/// cannot be added.
pub open spec fn added<A, B>(to: B, of: Seq<A>, add: spec_fn(B, A) -> Option<B>) -> Option<B>
    decreases of.len(),
{
    if of.len() == 0 {
        Some(to)
    } else {
        match added(to, of.drop_last(), add) {
            Some(to) => add(to, of.last()),
            None => None,
        }
    }
}

/// Adds an open value: no name has two reasons.
pub open spec fn adds_open() -> spec_fn(Map<Text, Text>, (Text, Text)) -> Option<Map<Text, Text>> {
    |open: Map<Text, Text>, one: (Text, Text)|
        if open.contains_key(one.0) {
            None
        } else {
            Some(open.insert(one.0, one.1))
        }
}

/// Adds a row under one of its names: the row lowers, and no entry has two rows.
pub open spec fn adds_name(row: RowSays) -> spec_fn(RowsSay, Text) -> Option<RowsSay> {
    |rows: RowsSay, name: Text|
        match lowers_of(row) {
            Some(lowers) => if rows.contains_key((row.of, name)) {
                None
            } else {
                Some(rows.insert((row.of, name), entry_of(row, lowers)))
            },
            None => None,
        }
}

/// Adds a row under each of its names. A row without a name lowers too.
pub open spec fn adds_row() -> spec_fn(RowsSay, RowSays) -> Option<RowsSay> {
    |rows: RowsSay, row: RowSays|
        if lowers_of(row) is None {
            None
        } else {
            added(rows, row.names, adds_name(row))
        }
}

/// A profile with what one more text writes: of the same name and language.
pub open spec fn with_written(to: ProfileSays, written: WrittenSays) -> Option<ProfileSays> {
    if written.profile != to.name || written.language != to.language {
        None
    } else {
        match (
            added(to.open, written.open, adds_open()),
            added(to.rows, written.rows, adds_row()),
        ) {
            (Some(open), Some(rows)) => Some(ProfileSays { rows, open, ..to }),
            _ => None,
        }
    }
}

/// Adds a text.
pub open spec fn adds_text() -> spec_fn(ProfileSays, Text) -> Option<ProfileSays> {
    |to: ProfileSays, text: Text|
        match written_in(text) {
            Some(written) => with_written(to, written),
            None => None,
        }
}

/// A profile of a name and a language with nothing in it.
pub open spec fn empty_profile(name: Text, language: Text) -> ProfileSays {
    ProfileSays { name, language, rows: Map::empty(), open: Map::empty() }
}

/// What texts write together. The first names the profile, all have that name
/// and language, every row lowers, no entry `(of, name)` has two rows and no
/// open value two reasons. `None` where one of these fails, or there is no text.
pub open spec fn profile_of(texts: Seq<Text>) -> Option<ProfileSays> {
    if texts.len() > 0 && written_in(texts[0]) is Some {
        let head = written_in(texts[0])->0;
        added(empty_profile(head.profile, head.language), texts, adds_text())
    } else {
        None
    }
}

/// One more thing added is what `add` makes of those before it.
proof fn lemma_added_step<A, B>(to: B, of: Seq<A>, add: spec_fn(B, A) -> Option<B>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        added(to, of.take(i + 1), add) == match added(to, of.take(i), add) {
            Some(to) => add(to, of[i]),
            None => None,
        },
{
    assert(of.take(i + 1).drop_last() =~= of.take(i));
}

/// What cannot be added stops the rest.
proof fn lemma_added_none<A, B>(to: B, of: Seq<A>, add: spec_fn(B, A) -> Option<B>, i: int)
    requires
        0 <= i <= of.len(),
    ensures
        added(to, of.take(i), add) is None ==> added(to, of, add) is None,
    decreases of.len() - i,
{
    if i < of.len() {
        lemma_added_step(to, of, add, i);
        lemma_added_none(to, of, add, i + 1);
    } else {
        assert(of.take(i) =~= of);
    }
}

/// What holds before adding and is kept by each thing added holds after.
proof fn lemma_added_keeps<A, B>(
    to: B,
    of: Seq<A>,
    add: spec_fn(B, A) -> Option<B>,
    holds: spec_fn(B) -> bool,
)
    requires
        added(to, of, add) is Some,
        holds(to),
        forall|to: B, one: A|
            holds(to) && (#[trigger] add(to, one)) is Some ==> holds(add(to, one)->0),
    ensures
        holds(added(to, of, add)->0),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_added_keeps(to, of.drop_last(), add, holds);
    }
}

/// What one of the things brings, and each later one keeps, holds after all.
proof fn lemma_added_brings<A, B>(
    to: B,
    of: Seq<A>,
    add: spec_fn(B, A) -> Option<B>,
    holds: spec_fn(B) -> bool,
    i: int,
)
    requires
        added(to, of, add) is Some,
        0 <= i < of.len(),
        forall|to: B| (#[trigger] add(to, of[i])) is Some ==> holds(add(to, of[i])->0),
        forall|to: B, one: A|
            holds(to) && (#[trigger] add(to, one)) is Some ==> holds(add(to, one)->0),
    ensures
        holds(added(to, of, add)->0),
    decreases of.len(),
{
    if i < of.len() - 1 {
        assert(of.drop_last()[i] == of[i]);
        lemma_added_brings(to, of.drop_last(), add, holds, i);
    }
}

/// A row that a text writes is in the profile under each of its names, as it is
/// written: what `Profile::row` finds there is what the text says.
pub proof fn lemma_written_row(texts: Seq<Text>, i: int, k: int, n: int)
    requires
        profile_of(texts) is Some,
        0 <= i < texts.len(),
        written_in(texts[i]) matches Some(written) && 0 <= k < written.rows.len() && 0 <= n
            < written.rows[k].names.len(),
    ensures
        ({
            let row = written_in(texts[i])->0.rows[k];
            let key = (row.of, row.names[n]);
            let rows = profile_of(texts)->0.rows;
            &&& lowers_of(row) is Some
            &&& rows.contains_key(key)
            &&& rows[key] == entry_of(row, lowers_of(row)->0)
        }),
{
    let written = written_in(texts[i])->0;
    let row = written.rows[k];
    let key = (row.of, row.names[n]);
    let in_rows = |rows: RowsSay|
        lowers_of(row) is Some && rows.contains_key(key) && rows[key] == entry_of(
            row,
            lowers_of(row)->0,
        );
    let in_profile = |of: ProfileSays| in_rows(of.rows);
    assert forall|rows: RowsSay, one: RowSays|
        in_rows(rows) && (#[trigger] adds_row()(rows, one)) is Some implies in_rows(
        adds_row()(rows, one)->0,
    ) by {
        lemma_added_keeps(rows, one.names, adds_name(one), in_rows);
    }
    assert forall|rows: RowsSay| (#[trigger] adds_row()(rows, row)) is Some implies in_rows(
        adds_row()(rows, row)->0,
    ) by {
        lemma_added_brings(rows, row.names, adds_name(row), in_rows, n);
    }
    assert forall|to: ProfileSays|
        (#[trigger] adds_text()(to, texts[i])) is Some implies in_profile(
        adds_text()(to, texts[i])->0,
    ) by {
        lemma_added_brings(to.rows, written.rows, adds_row(), in_rows, k);
    }
    assert forall|to: ProfileSays, text: Text|
        in_profile(to) && (#[trigger] adds_text()(to, text)) is Some implies in_profile(
        adds_text()(to, text)->0,
    ) by {
        lemma_added_keeps(to.rows, written_in(text)->0.rows, adds_row(), in_rows);
    }
    let head = written_in(texts[0])->0;
    lemma_added_brings(
        empty_profile(head.profile, head.language),
        texts,
        adds_text(),
        in_profile,
        i,
    );
}

/// What the entries say together.
closed spec fn said(entries: Seq<Entry>) -> RowsSay
    decreases entries.len(),
{
    if entries.len() == 0 {
        Map::empty()
    } else {
        let one = entries.last();
        said(entries.drop_last()).insert((one.of@, one.name@), one.row.says())
    }
}

/// Where no two entries are of the same, what they say is each of them.
proof fn lemma_said(entries: Seq<Entry>)
    requires
        forall|i: int, j: int|
            0 <= i < j < entries.len() ==> (#[trigger] entries[i]).of@ != (
            #[trigger] entries[j]).of@ || entries[i].name@ != entries[j].name@,
    ensures
        forall|i: int|
            #![trigger entries[i]]
            0 <= i < entries.len() ==> said(entries).contains_key(
                (entries[i].of@, entries[i].name@),
            ) && said(entries)[(entries[i].of@, entries[i].name@)] == entries[i].row.says(),
        forall|key: (Text, Text)| #[trigger]
            said(entries).contains_key(key) ==> exists|i: int|
                0 <= i < entries.len() && (#[trigger] entries[i]).of@ == key.0 && entries[i].name@
                    == key.1,
    decreases entries.len(),
{
    if entries.len() > 0 {
        let before = entries.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies #[trigger] before[i] == entries[i] by {}
        lemma_said(before);
        assert forall|i: int| 0 <= i < entries.len() implies said(entries).contains_key(
            (#[trigger] entries[i].of@, entries[i].name@),
        ) && said(entries)[(entries[i].of@, entries[i].name@)] == entries[i].row.says() by {
            if i < before.len() {
                assert(before[i] == entries[i]);
                assert(entries[i].of@ != entries.last().of@ || entries[i].name@
                    != entries.last().name@);
            }
        }
        assert forall|key: (Text, Text)| #[trigger] said(entries).contains_key(key) implies exists|
            i: int,
        |
            0 <= i < entries.len() && (#[trigger] entries[i]).of@ == key.0 && entries[i].name@
                == key.1 by {
            let last = entries.len() - 1;
            if key != (entries[last].of@, entries[last].name@) {
                assert(said(before).contains_key(key));
                let i = choose|i: int|
                    0 <= i < before.len() && (#[trigger] before[i]).of@ == key.0 && before[i].name@
                        == key.1;
                assert(entries[i] == before[i]);
            }
        }
    }
}

} // verus!
#[verus_verify]
impl Signature {
    #[rustfmt::skip]
    verus! {

/// What it says.
pub closed spec fn says(self) -> SignatureSays {
    SignatureSays {
        why: self.why@,
        reads: text_of(self.reads),
        same_answer: text_of(self.same_answer),
        on_failure: text_of(self.on_failure),
    }
}

} // verus!
    /// The same once more.
    #[verus_spec(r =>
        ensures
            r.says() == self.says(),
    )]
    fn again(&self) -> Self {
        Self {
            why: self.why.clone(),
            reads: copied(&self.reads),
            same_answer: copied(&self.same_answer),
            on_failure: copied(&self.on_failure),
        }
    }
}

/// A text once more, where there is one.
#[verus_spec(r =>
    ensures
        text_of(r) == text_of(*of),
)]
// A `match`: Verus gives a closure of `clone` nothing to say.
#[expect(
    clippy::ref_option,
    clippy::manual_map,
    reason = "the contract speaks of the whole option"
)]
fn copied(of: &Option<String>) -> Option<String> {
    match of {
        Some(of) => Some(of.clone()),
        None => None,
    }
}

/// Texts once more.
#[verus_spec(r =>
    ensures
        texts_of(r@) == texts_of(of@),
)]
fn copied_all(of: &[String]) -> Vec<String> {
    let mut all: Vec<String> = Vec::with_capacity(of.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ == of@[k]@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push(of[i].clone());
        i += 1;
    }
    proof! { assert(texts_of(all@) =~= texts_of(of@)); }
    all
}

#[verus_verify]
impl Written {
    #[rustfmt::skip]
    verus! {

/// What it says.
closed spec fn says(self) -> WrittenSays {
    WrittenSays {
        profile: self.profile@,
        language: self.language@,
        open: open_says(self.open@),
        rows: rows_say(self.row@),
    }
}

} // verus!
}

verus! {

closed spec fn open_says(of: Seq<WrittenOpen>) -> Seq<(Text, Text)> {
    of.map_values(|one: WrittenOpen| (one.name@, one.reason@))
}

closed spec fn rows_say(of: Seq<WrittenRow>) -> Seq<RowSays> {
    of.map_values(|row: WrittenRow| row.says())
}

} // verus!
/// What the TOML library reads in a text.
// unproved(library): `toml` reads the text, and `written_in` is what it reads
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Ok(w) ==> written_in(text@) == Some(w.says()),
        r is Err ==> written_in(text@) is None,
)]
fn written(text: &str) -> Result<Written, Wrong> {
    toml::from_str(text).map_err(|e| Wrong(e.to_string()))
}

#[verus_verify]
impl WrittenRow {
    #[rustfmt::skip]
    verus! {

/// What it says.
closed spec fn says(self) -> RowSays {
    RowSays {
        of: self.of@,
        names: texts_of(self.names@),
        takes: texts_of(self.takes@),
        gives: text_of(self.gives),
        absent: self.absent,
        term: text_of(self.term),
        test: text_of(self.test),
        code: text_of(self.code),
        boxed: match self.boxed {
            Some(of) => Some(of.says()),
            None => None,
        },
        nothing: text_of(self.nothing),
        status: self.status,
        source: self.source@,
    }
}

} // verus!
    /// The expression a text of this row writes.
    #[verus_spec(r =>
        ensures
            r matches Ok(t) ==> term_of(of@) == Some(t.formal()),
            r is Err ==> term_of(of@) is None,
    )]
    fn template(&self, of: &str) -> Result<Template, Wrong> {
        match Template::read(of) {
            Ok(template) => Ok(template),
            Err(at) => {
                let at = at.to_string();
                let what = Wrong::joined(&["no JSON at character ", at.as_str(), " of `", of, "`"]);
                Err(Wrong::of_row(&self.names, &what.0))
            }
        }
    }

    /// What it lowers to.
    #[verus_spec(r =>
        ensures
            r matches Ok(l) ==> lowers_of(self.says()) == Some(l.says()),
            r is Err ==> lowers_of(self.says()) is None,
    )]
    fn lowers(&self) -> Result<Lowers, Wrong> {
        let mut all = Vec::new();
        if let Some(of) = &self.term {
            all.push(Lowers::Term(self.template(of)?));
        }
        if let Some(of) = &self.test {
            if self.absent.is_some() {
                return Err(Wrong::of_row(
                    &self.names,
                    "`absent` is what a term gives, and this is a test",
                ));
            }
            all.push(Lowers::Test(self.template(of)?));
        }
        if let Some(of) = &self.code {
            all.push(Lowers::Code(of.clone()));
        }
        if let Some(of) = &self.boxed {
            all.push(Lowers::Box(of.again()));
        }
        if let Some(of) = &self.nothing {
            all.push(Lowers::Nothing(of.clone()));
        }
        match (all.pop(), all.len()) {
            (Some(one), 0) => Ok(one),
            _ => Err(Wrong::of_row(
                &self.names,
                "a row has one of `term`, `test`, `code`, `box` and `nothing`",
            )),
        }
    }

    /// The entry it makes.
    #[verus_spec(r =>
        ensures
            r matches Ok(row) ==> lowers_of(self.says()) is Some
                && row.says() == entry_of(self.says(), lowers_of(self.says())->0),
            r is Err ==> lowers_of(self.says()) is None,
    )]
    fn entry(&self) -> Result<Row, Wrong> {
        Ok(Row {
            lowers: self.lowers()?,
            takes: copied_all(self.takes.as_slice()),
            gives: copied(&self.gives),
            absent: self.absent,
            status: self.status,
            source: self.source.clone(),
        })
    }
}

#[verus_verify]
impl Lowers {
    #[rustfmt::skip]
    verus! {

/// What it is.
pub open spec fn says(self) -> LowersSays {
    match self {
        Self::Term(of) => LowersSays::Term(of.formal()),
        Self::Test(of) => LowersSays::Test(of.formal()),
        Self::Code(of) => LowersSays::Code(of@),
        Self::Box(of) => LowersSays::Box(of.says()),
        Self::Nothing(of) => LowersSays::Nothing(of@),
    }
}

} // verus!
}

#[verus_verify]
impl Rows {
    #[rustfmt::skip]
    verus! {

/// Each entry leads to the one before it of its name, the last of a name is the
/// one looked up, and no two entries are of the same.
closed spec fn wf(self) -> bool {
    &&& self.last.well_formed()
    &&& forall|i: int| 0 <= i < self.entries@.len() ==> #[trigger] self.leads(i)
    &&& forall|i: int|
        0 <= i < self.entries@.len() ==> {
            let name = (#[trigger] self.entries@[i]).name@;
            self.last@.contains_key(name) && i <= self.last@[name]
        }
    &&& forall|name: Text| #[trigger]
        self.last@.contains_key(name) ==> self.last@[name] < self.entries@.len()
            && self.entries@[self.last@[name] as int].name@ == name
    &&& forall|i: int, j: int|
        0 <= i < j < self.entries@.len() ==> (#[trigger] self.entries@[i]).of@ != (
        #[trigger] self.entries@[j]).of@ || self.entries@[i].name@ != self.entries@[j].name@
}

/// Whether an entry leads to the last one before it that has its name.
closed spec fn leads(self, i: int) -> bool {
    let name = self.entries@[i].name@;
    match self.entries@[i].before {
        Some(j) => j < i && self.entries@[j as int].name@ == name && forall|k: int|
            j < k < i ==> (#[trigger] self.entries@[k]).name@ != name,
        None => forall|k: int| 0 <= k < i ==> (#[trigger] self.entries@[k]).name@ != name,
    }
}

/// The rows it holds.
closed spec fn says(self) -> RowsSay {
    said(self.entries@)
}

/// An entry of a new `(of, name)` that leads to the last of its name keeps the rows
/// well formed.
proof fn lemma_pushed(before: Self, after: Self, one: Entry)
    requires
        before.wf(),
        after.last.well_formed(),
        after.entries@ == before.entries@.push(one),
        after.last@ == before.last@.insert(one.name@, after.last@[one.name@]),
        after.last@[one.name@] == before.entries@.len(),
        match one.before {
            Some(j) => before.last@.contains_key(one.name@) && j == before.last@[one.name@],
            None => !before.last@.contains_key(one.name@),
        },
        forall|i: int|
            0 <= i < before.entries@.len() ==> (#[trigger] before.entries@[i]).of@ != one.of@
                || before.entries@[i].name@ != one.name@,
    ensures
        after.wf(),
{
    let at = before.entries@.len() as int;
    assert forall|i: int| 0 <= i < after.entries@.len() implies #[trigger] after.leads(i) by {
        if i < at {
            assert(before.leads(i));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < after.entries@.len() implies (
    #[trigger] after.entries@[i]).of@ != (#[trigger] after.entries@[j]).of@
        || after.entries@[i].name@ != after.entries@[j].name@ by {
        assert(before.entries@[i] == after.entries@[i]);
        if j < at {
            assert(before.entries@[j] == after.entries@[j]);
        }
    }
}

} // verus!
    /// None.
    #[verus_spec(r =>
        ensures
            r.wf(),
            r.says() == RowsSay::empty(),
    )]
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            last: StringHashMap::new(),
        }
    }

    /// The place of the entry of a kind and a name.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r matches Some(p) ==> p < self.entries@.len() && self.entries@[p as int].of@ == of@
                && self.entries@[p as int].name@ == name@,
            r is None ==> forall|i: int| 0 <= i < self.entries@.len()
                ==> (#[trigger] self.entries@[i]).of@ != of@ || self.entries@[i].name@ != name@,
    )]
    fn place(&self, of: &str, name: &str) -> Option<usize> {
        let mut p = *self.last.get(name)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                p < self.entries@.len(),
                self.entries@[p as int].name@ == name@,
                forall|i: int| p < i < self.entries@.len()
                    ==> (#[trigger] self.entries@[i]).of@ != of@ || self.entries@[i].name@ != name@,
            decreases p,
        ))]
        while self.entries[p].of.as_str() != of {
            proof! { assert(self.leads(p as int)); }
            p = self.entries[p].before?;
        }
        Some(p)
    }

    /// The row of a kind and a name.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r matches Some(row) ==> self.says().contains_key((of@, name@))
                && self.says()[(of@, name@)] == row.says(),
            r is None ==> !self.says().contains_key((of@, name@)),
    )]
    fn get(&self, of: &str, name: &str) -> Option<&Row> {
        proof! { lemma_said(self.entries@); }
        let p = self.place(of, name)?;
        Some(&self.entries[p].row)
    }

    /// Adds a row under a name; `false`, and nothing, where there is one.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r == !old(self).says().contains_key((of@, name@)),
            r ==> final(self).says() == old(self).says().insert((of@, name@), row.says()),
            !r ==> final(self).says() == old(self).says(),
    )]
    fn add(&mut self, of: &str, name: &str, row: Row) -> bool {
        proof! { lemma_said(self.entries@); }
        if self.place(of, name).is_some() {
            return false;
        }
        proof_decl! { let ghost old_rows = *self; }
        let at = self.entries.len();
        let before = self.last.insert(name.to_owned(), at);
        let one = Entry {
            of: of.to_owned(),
            name: name.to_owned(),
            row,
            before,
        };
        proof_decl! { let ghost pushed = one; }
        self.entries.push(one);
        proof! {
            Self::lemma_pushed(old_rows, *self, pushed);
            assert(self.entries@.drop_last() =~= old_rows.entries@);
        }
        true
    }
}

#[verus_verify]
impl Table {
    #[rustfmt::skip]
    verus! {

closed spec fn wf(self) -> bool {
    self.rows.wf() && self.open.well_formed()
}

/// The reason of each open value.
closed spec fn reasons(self) -> Map<Text, Text> {
    self.open@.map_values(|reason: String| reason@)
}

} // verus!
    /// Nothing.
    #[verus_spec(r =>
        ensures
            r.wf(),
            r.rows.says() == RowsSay::empty(),
            r.reasons() == Map::<Text, Text>::empty(),
    )]
    fn new() -> Self {
        let r = Self {
            rows: Rows::new(),
            open: StringHashMap::new(),
            open_names: Vec::new(),
        };
        proof! { assert(r.reasons() =~= Map::empty()); }
        r
    }

    /// Adds open values.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).rows == old(self).rows,
            r is Ok ==> added(old(self).reasons(), open_says(open@), adds_open())
                == Some(final(self).reasons()),
            r is Err ==> added(old(self).reasons(), open_says(open@), adds_open()) is None,
    )]
    fn add_open(&mut self, open: &[WrittenOpen]) -> Result<(), Wrong> {
        proof_decl! {
            let ghost start = self.reasons();
            let ghost all = open_says(open@);
        }
        proof! { assert(all.take(0) =~= Seq::empty()); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= open@.len(),
                all == open_says(open@),
                start == old(self).reasons(),
                self.wf(),
                self.rows == old(self).rows,
                added(start, all.take(i as int), adds_open()) == Some(self.reasons()),
            decreases open@.len() - i,
        ))]
        while i < open.len() {
            proof! {
                lemma_added_step(start, all, adds_open(), i as int);
                lemma_added_none(start, all, adds_open(), i + 1);
            }
            let one = &open[i];
            proof! { assert(all[i as int] == (one.name@, one.reason@)); }
            proof_decl! { let ghost before = self.open@; }
            if self.open.contains_key(one.name.as_str()) {
                return Err(Wrong::joined(&[
                    "two open values are `",
                    one.name.as_str(),
                    "`",
                ]));
            }
            self.open.insert(one.name.clone(), one.reason.clone());
            self.open_names.push(one.name.clone());
            proof! {
                assert(self.reasons() =~= before.map_values(|reason: String| reason@)
                    .insert(one.name@, one.reason@));
            }
            i += 1;
        }
        proof! { assert(all.take(i as int) =~= all); }
        Ok(())
    }

    /// Adds rows, each under each of its names.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).reasons() == old(self).reasons(),
            r is Ok ==> added(old(self).rows.says(), rows_say(rows@), adds_row())
                == Some(final(self).rows.says()),
            r is Err ==> added(old(self).rows.says(), rows_say(rows@), adds_row()) is None,
    )]
    fn add_rows(&mut self, rows: &[WrittenRow]) -> Result<(), Wrong> {
        proof_decl! {
            let ghost start = self.rows.says();
            let ghost all = rows_say(rows@);
        }
        proof! { assert(all.take(0) =~= Seq::empty()); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= rows@.len(),
                all == rows_say(rows@),
                start == old(self).rows.says(),
                self.wf(),
                self.reasons() == old(self).reasons(),
                added(start, all.take(i as int), adds_row()) == Some(self.rows.says()),
            decreases rows@.len() - i,
        ))]
        while i < rows.len() {
            proof! {
                lemma_added_step(start, all, adds_row(), i as int);
                lemma_added_none(start, all, adds_row(), i + 1);
                assert(all[i as int] == rows@[i as int].says());
            }
            self.add_row(&rows[i])?;
            i += 1;
        }
        proof! { assert(all.take(i as int) =~= all); }
        Ok(())
    }

    /// Adds a row under each of its names.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).reasons() == old(self).reasons(),
            r is Ok ==> adds_row()(old(self).rows.says(), row.says())
                == Some(final(self).rows.says()),
            r is Err ==> adds_row()(old(self).rows.says(), row.says()) is None,
    )]
    fn add_row(&mut self, row: &WrittenRow) -> Result<(), Wrong> {
        // A row without a name lowers too.
        if row.names.is_empty() {
            row.lowers()?;
        }
        proof_decl! {
            let ghost start = self.rows.says();
            let ghost said = row.says();
        }
        proof! { assert(said.names.take(0) =~= Seq::empty()); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= row.names@.len(),
                said == row.says(),
                start == old(self).rows.says(),
                row.names@.len() == 0 || i > 0 ==> lowers_of(said) is Some,
                self.wf(),
                self.reasons() == old(self).reasons(),
                added(start, said.names.take(i as int), adds_name(said)) == Some(self.rows.says()),
            decreases row.names@.len() - i,
        ))]
        while i < row.names.len() {
            proof! {
                lemma_added_step(start, said.names, adds_name(said), i as int);
                lemma_added_none(start, said.names, adds_name(said), i + 1);
                assert(said.names[i as int] == row.names@[i as int]@);
            }
            let made = row.entry()?;
            let name = row.names[i].as_str();
            if !self.rows.add(row.of.as_str(), name, made) {
                return Err(Wrong::joined(&[
                    "two rows are of `",
                    name,
                    "` (",
                    row.of.as_str(),
                    ")",
                ]));
            }
            i += 1;
        }
        proof! { assert(said.names.take(i as int) =~= said.names); }
        Ok(())
    }
}

#[verus_verify]
impl Reading {
    #[rustfmt::skip]
    verus! {

closed spec fn says(self) -> ProfileSays {
    ProfileSays {
        name: self.name@,
        language: self.language@,
        rows: self.table.rows.says(),
        open: self.table.reasons(),
    }
}

} // verus!
    /// Adds what one more text writes.
    #[verus_spec(r =>
        requires
            old(self).table.wf(),
        ensures
            final(self).table.wf(),
            r is Ok ==> with_written(old(self).says(), written.says()) == Some(final(self).says()),
            r is Err ==> with_written(old(self).says(), written.says()) is None,
    )]
    fn add(&mut self, written: Written) -> Result<(), Wrong> {
        if self.name != written.profile || self.language != written.language {
            return Err(Wrong::joined(&[
                "`",
                self.name.as_str(),
                "` and `",
                written.profile.as_str(),
                "` are two profiles",
            ]));
        }
        let mut answers = written.answer;
        self.answers.append(&mut answers);
        self.table.add_open(written.open.as_slice())?;
        self.table.add_rows(written.row.as_slice())
    }
}

#[verus_verify]
impl Profile {
    #[rustfmt::skip]
    verus! {

#[verifier::type_invariant]
spec fn is_indexed(self) -> bool {
    self.table.wf()
}

/// What it is.
pub closed spec fn says(self) -> ProfileSays {
    ProfileSays {
        name: self.name@,
        language: self.language@,
        rows: self.table.rows.says(),
        open: self.table.reasons(),
    }
}

} // verus!
    /// Its name, as a module gives it.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r@ == self.says().name,
    )]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The name of its language.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r@ == self.says().language,
    )]
    pub fn language(&self) -> &str {
        &self.language
    }

    /// The profile some texts write, the first of which names it.
    ///
    /// # Errors
    ///
    /// What is wrong with one of them.
    #[verus_spec(r =>
        ensures
            r matches Ok(p) ==> profile_of(texts@.map_values(|t: &str| t@)) == Some(p.says()),
            r is Err ==> profile_of(texts@.map_values(|t: &str| t@)) is None,
    )]
    pub fn read(texts: &[&str]) -> Result<Self, Wrong> {
        proof_decl! { let ghost all = texts@.map_values(|t: &str| t@); }
        if texts.is_empty() {
            return Err(Wrong("no text".to_owned()));
        }
        let head = written(texts[0])?;
        let mut reading = Reading {
            name: head.profile.clone(),
            language: head.language.clone(),
            answers: Vec::new(),
            table: Table::new(),
        };
        proof_decl! { let ghost start = empty_profile(head.says().profile, head.says().language); }
        proof! {
            assert(all.take(0) =~= Seq::empty());
            lemma_added_step(start, all, adds_text(), 0);
            lemma_added_none(start, all, adds_text(), 1);
        }
        reading.add(head)?;
        let mut i = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i <= texts@.len(),
                all == texts@.map_values(|t: &str| t@),
                written_in(all[0]) matches Some(head)
                    && start == empty_profile(head.profile, head.language),
                reading.table.wf(),
                added(start, all.take(i as int), adds_text()) == Some(reading.says()),
            decreases texts@.len() - i,
        ))]
        while i < texts.len() {
            proof! {
                lemma_added_step(start, all, adds_text(), i as int);
                lemma_added_none(start, all, adds_text(), i + 1);
            }
            reading.add(written(texts[i])?)?;
            i += 1;
        }
        proof! { assert(all.take(i as int) =~= all); }
        let Reading {
            name,
            language,
            answers,
            table,
        } = reading;
        Ok(Self {
            name,
            language,
            answers,
            table,
        })
    }

    /// The row of an entry of a catalogue.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r matches Some(row) ==> self.says().rows.contains_key((of@, name@))
                && self.says().rows[(of@, name@)] == row.says(),
            r is None ==> !self.says().rows.contains_key((of@, name@)),
    )]
    pub fn row(&self, of: &str, name: &str) -> Option<&Row> {
        proof! { use_type_invariant(self); }
        self.table.rows.get(of, name)
    }

    /// Why a value is open. A name the profile does not have says so in its
    /// reason, and a test of each language finds it.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.name() == self.says().language + seq![':'] + name@,
            self.says().open.contains_key(name@) ==> r.because() == self.says().open[name@],
    )]
    pub fn unknown(&self, name: &str) -> Unknown {
        proof! {
            use_type_invariant(self);
            reveal_strlit(":");
            assert(":"@ =~= seq![':']);
        }
        let mut id = self.language.clone();
        id.push(':');
        id.push_str(name);
        let reason = match self.table.open.get(name) {
            Some(reason) => reason.clone(),
            None => {
                let mut none = "The profile ".to_owned();
                none.push_str(&self.name);
                none.push_str(" has no open value `");
                none.push_str(name);
                none.push_str("`.");
                none
            }
        };
        Unknown { id, reason }
    }
}

impl Profile {
    /// Every row, with what it is of, in the order they are written.
    // unproved(no-decision): each entry as it is held
    pub fn rows(&self) -> impl Iterator<Item = (&str, &str, &Row)> {
        self.table
            .rows
            .entries
            .iter()
            .map(|one| (one.of.as_str(), one.name.as_str(), &one.row))
    }

    /// The names of the open values it has, in the order they are written.
    pub fn open_values(&self) -> impl Iterator<Item = &str> {
        self.table.open_names.iter().map(String::as_str)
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
            self.says().reads == Some("args"@) ==> r.reads == Some(Depends::Args),
            self.says().same_answer == Some("always"@) ==> r.same_answer == Some(Repeats::Always),
            self.says().on_failure == Some("missing"@) ==> r.on_failure == Some(OnFailure::Missing),
    )]
    pub fn of(&self, name: &str, args: Vec<Argument>) -> Boxed {
        proof! {
            reveal_strlit("args");
            reveal_strlit("always");
            reveal_strlit("missing");
        }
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
        of.reads = match &self.reads {
            Some(reads) if reads.as_str() == "args" => Some(Depends::Args),
            Some(reads) if reads.as_str() == "group" => Some(Depends::Group),
            Some(reads) if reads.as_str() == "table" => Some(Depends::Table),
            _ => None,
        };
        of.same_answer = match &self.same_answer {
            Some(same) if same.as_str() == "always" => Some(Repeats::Always),
            Some(same) if same.as_str() == "run" => Some(Repeats::Run),
            _ => None,
        };
        of.on_failure = match &self.on_failure {
            Some(failure) if failure.as_str() == "missing" => Some(OnFailure::Missing),
            Some(failure) if failure.as_str() == "drop" => Some(OnFailure::Drop),
            Some(failure) if failure.as_str() == "fail" => Some(OnFailure::Fail),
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
    #[rustfmt::skip]
    verus! {

/// What it is.
pub open spec fn says(self) -> EntrySays {
    EntrySays {
        lowers: self.lowers.says(),
        takes: texts_of(self.takes@),
        gives: text_of(self.gives),
        absent: self.absent,
        status: self.status,
        source: self.source@,
    }
}

} // verus!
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
            .is_some_and(|name| profile.table.open.contains_key(name));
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

    const HEAD: &str = "profile = \"toy/1\"\nlanguage = \"toy\"\n";

    /// A row of some names, with what else it writes.
    fn row(of: &str, names: &str, more: &str) -> String {
        format!(
            "[[row]]\nof = \"{of}\"\nnames = [{names}]\nstatus = \"open\"\nsource = \"s\"\n{more}\n"
        )
    }

    fn open(name: &str, reason: &str) -> String {
        format!("[[open]]\nname = \"{name}\"\nreason = \"{reason}\"\n")
    }

    /// The profile of one text after the head.
    fn one(body: &str) -> Result<Profile, Wrong> {
        Profile::read(&[&format!("{HEAD}{body}")])
    }

    fn wrong(texts: &[&str]) -> String {
        Profile::read(texts).err().map(|w| w.0).unwrap_or_default()
    }

    /// What the row `f` of one text lowers to, or what is wrong.
    fn lowers(more: &str) -> String {
        match one(&row("function", "\"f\"", more)) {
            Ok(profile) => match profile.row("function", "f").map(|r| &r.lowers) {
                Some(Lowers::Term(_)) => "term".to_owned(),
                Some(Lowers::Test(_)) => "test".to_owned(),
                Some(Lowers::Code(code)) => format!("code {code}"),
                Some(Lowers::Box(of)) => format!(
                    "box {} {:?} {:?} {:?}",
                    of.why, of.reads, of.same_answer, of.on_failure
                ),
                Some(Lowers::Nothing(why)) => format!("nothing {why}"),
                None => "no row".to_owned(),
            },
            Err(wrong) => wrong.0,
        }
    }

    #[test]
    fn a_row_lowers_to_the_one_it_writes() {
        let one_of = "[\"f\"]: a row has one of `term`, `test`, `code`, `box` and `nothing`";
        let test_absent = "[\"f\"]: `absent` is what a term gives, and this is a test";
        let cases = [
            ("term = '1'", "term"),
            ("test = '1'", "test"),
            ("code = 'c'", "code c"),
            ("box = { why = \"w\" }", "box w None None None"),
            (
                "box = { why = \"w\", reads = \"r\", same_answer = \"s\", on_failure = \"o\" }",
                "box w Some(\"r\") Some(\"s\") Some(\"o\")",
            ),
            ("nothing = 'n'", "nothing n"),
            ("term = '1'\nabsent = \"empty\"", "term"),
            ("code = 'c'\nabsent = \"empty\"", "code c"),
            ("test = '1'\nabsent = \"missing\"", test_absent),
            ("", one_of),
            ("term = '1'\ntest = '1'", one_of),
            ("term = '1'\ncode = 'c'", one_of),
            ("test = '1'\nnothing = 'n'", one_of),
            ("code = 'c'\nbox = { why = \"w\" }", one_of),
            ("box = { why = \"w\" }\nnothing = 'n'", one_of),
            ("term = '['", "[\"f\"]: no JSON at character 1 of `[`"),
            ("test = '1 1'", "[\"f\"]: no JSON at character 2 of `1 1`"),
        ];
        for (more, expected) in cases {
            assert_eq!(lowers(more), expected, "{more}");
        }
    }

    #[test]
    fn a_text_is_read_as_deep_as_json_is() {
        let nested = |levels: usize| {
            let text = format!("{}{}", "[".repeat(levels), "]".repeat(levels));
            lowers(&format!("term = '{text}'"))
        };
        assert_eq!(nested(opentide_mir::DEEPEST), "term");
        assert!(nested(opentide_mir::DEEPEST + 2).contains("no JSON"));
    }

    #[test]
    fn a_row_without_a_name_lowers_too() {
        assert!(one(&row("function", "", "code = 'c'")).is_ok());
        assert!(one(&row("function", "", "")).is_err());
        assert!(one(&row("function", "", "term = '['")).is_err());
    }

    #[test]
    fn a_row_is_found_by_its_kind_and_each_of_its_names() {
        let body = [
            row("function", "\"a\", \"b\"", "code = '1'"),
            row("command", "\"a\"", "code = '2'"),
            row("option", "\"a\"", "code = '3'"),
            row("command", "\"b\"", "code = '4'"),
        ]
        .concat();
        let Ok(profile) = one(&body) else {
            unreachable!("a profile")
        };
        assert_eq!((profile.name(), profile.language()), ("toy/1", "toy"));
        let found = |of: &str, name: &str| match profile.row(of, name).map(|r| &r.lowers) {
            Some(Lowers::Code(code)) => code.clone(),
            _ => String::new(),
        };
        assert_eq!(found("function", "a"), "1");
        assert_eq!(found("function", "b"), "1");
        assert_eq!(found("command", "a"), "2");
        assert_eq!(found("option", "a"), "3");
        assert_eq!(found("command", "b"), "4");
        assert_eq!(found("option", "b"), "");
        assert_eq!(found("function", "c"), "");
        assert_eq!(found("a", "function"), "");
        let all: Vec<_> = profile.rows().map(|(of, name, _)| (of, name)).collect();
        assert_eq!(
            all,
            [
                ("function", "a"),
                ("function", "b"),
                ("command", "a"),
                ("option", "a"),
                ("command", "b"),
            ]
        );
    }

    #[test]
    fn an_open_value_that_the_profile_does_not_name_is_found_wherever_it_is() {
        let Ok(profile) = one(&open("known", "why")) else {
            unreachable!("a profile")
        };
        let unnamed = |of: &str| {
            let json = opentide_mir::read_text(of).ok();
            json.and_then(|json| unnamed_open(&profile, &json))
        };
        let said = |id: &str| Some(id.to_owned());
        assert_eq!(unnamed(r#"{"open": 1, "id": "toy:known"}"#), None);
        assert_eq!(
            unnamed(r#"{"open": 1, "id": "toy:other"}"#),
            said("toy:other")
        );
        assert_eq!(
            unnamed(r#"{"open": 1, "id": "alien:known"}"#),
            said("alien:known")
        );
        assert_eq!(unnamed(r#"{"open": 1, "id": "known"}"#), said("known"));
        assert_eq!(unnamed(r#"{"id": "toy:other"}"#), None);
        assert_eq!(unnamed(r#"{"open": 1, "id": 5}"#), None);
        assert_eq!(unnamed(r#"{"open": 1}"#), None);
        assert_eq!(unnamed(r#"[1, "toy:other"]"#), None);
        // In a list, in a member, and the first of several.
        let list = r#"[1, {"open": 1, "id": "toy:known"}, {"open": 1, "id": "toy:b"}, {"open": 1, "id": "toy:c"}]"#;
        assert_eq!(unnamed(list), said("toy:b"));
        let member = r#"{"a": 2, "b": {"c": [{"open": 1, "id": "toy:d"}]}}"#;
        assert_eq!(unnamed(member), said("toy:d"));
        assert_eq!(unnamed(r#"{"a": {"open": 1, "id": "toy:known"}}"#), None);
    }

    #[test]
    fn a_row_keeps_what_it_writes() {
        let body = row(
            "function",
            "\"f\"",
            "code = 'c'\ntakes = [\"a\", \"b\"]\ngives = \"g\"\nabsent = \"missing\"",
        );
        let profile = one(&body).ok();
        let Some(row) = profile.as_ref().and_then(|p| p.row("function", "f")) else {
            unreachable!("a row")
        };
        assert_eq!(row.takes, ["a", "b"]);
        assert_eq!(row.gives.as_deref(), Some("g"));
        assert_eq!(row.absent, Some(Absent::Missing));
        assert_eq!(row.status, Status::Open);
        assert_eq!(row.source, "s");
    }

    #[test]
    fn no_key_is_unknown() {
        let body = row("function", "\"f\"", "code = 'c'");
        assert!(one(&body).is_ok());
        assert!(one(&format!("{body}\nnotes = \"n\"\n")).is_err());
        assert!(one(&format!("[unknown]\na = 1\n{body}")).is_err());
    }

    #[test]
    fn no_entry_has_two_rows() {
        let first = row("function", "\"f\"", "code = 'c'");
        let two = "two rows are of `f` (function)";
        assert_eq!(wrong(&[&format!("{HEAD}{first}{first}")]), two);
        assert_eq!(
            wrong(&[&format!("{HEAD}{first}"), &format!("{HEAD}{first}")]),
            two
        );
        let twice = row("function", "\"f\", \"f\"", "code = 'c'");
        assert_eq!(wrong(&[&format!("{HEAD}{twice}")]), two);
        let other = row("command", "\"f\"", "code = 'c'");
        assert!(one(&format!("{first}{other}")).is_ok());
    }

    #[test]
    fn no_open_value_has_two_reasons() {
        let two = "two open values are `x`";
        let x = open("x", "r");
        assert_eq!(wrong(&[&format!("{HEAD}{x}{x}")]), two);
        assert_eq!(wrong(&[&format!("{HEAD}{x}"), &format!("{HEAD}{x}")]), two);
        let Ok(profile) = one(&format!("{}{x}", open("y", "s"))) else {
            unreachable!("a profile")
        };
        assert_eq!(profile.open_values().collect::<Vec<_>>(), ["y", "x"]);
        let unknown = profile.unknown("y");
        assert_eq!(
            (unknown.id.as_str(), unknown.reason.as_str()),
            ("toy:y", "s")
        );
        let unknown = profile.unknown("z");
        assert_eq!(unknown.id, "toy:z");
        assert_eq!(unknown.reason, "The profile toy/1 has no open value `z`.");
    }

    #[test]
    fn texts_write_one_profile() {
        let named = |name: &str, language: &str| {
            format!("profile = \"{name}\"\nlanguage = \"{language}\"\n")
        };
        assert_eq!(
            wrong(&[HEAD, &named("toy/2", "toy")]),
            "`toy/1` and `toy/2` are two profiles"
        );
        assert_eq!(
            wrong(&[HEAD, HEAD, &named("toy/1", "other")]),
            "`toy/1` and `toy/1` are two profiles"
        );
        assert!(Profile::read(&[HEAD, HEAD]).is_ok());
        assert_eq!(wrong(&[]), "no text");
        assert!(wrong(&[""]).contains("profile"));
        assert!(wrong(&[HEAD, "x"]).contains("expected"));
    }
}
