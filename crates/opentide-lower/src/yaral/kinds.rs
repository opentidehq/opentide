//! What is known of a value's type before it is lowered, and which letter case
//! a comparison of it ignores.
//!
//! Proved: the case of a text, of a pattern, of a comparison with a text and
//! between two values is the one [`meaning`](super::meaning) says, what says the
//! type of a part and the type that a field's zero value is of are its sorts
//! there, and [`put_case`] puts its case where it says.
//!
//! Verus: pending #5246
use opentide_core::ByteSpan;
use opentide_mir::Kind;
use opentide_yaral::reading::{self, Call, Gives, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::{is_ascii, is_ascii_alphabetic};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

use super::Lowering;
use super::aggs::AGGREGATES;
use super::fields::{self, Source, Zero};
#[cfg(verus_keep_ghost)]
use super::fields::{names_of, zero_of};
use super::funcs::string_of;
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Json, Term, Unknown, copy, under};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, lemma_json, listed, members_of};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::second;
use crate::words::Case;

verus! {

/// What a case that may be left out is read as where the environment is `e`:
/// with none, letters are compared as they are.
pub open spec fn reads_case(of: Option<formal::Json>, e: Env, case: words::Case) -> bool {
    match of {
        None => case is Exact,
        Some(j) => forall|c: means::Choice<words::Case>| #[trigger]
            form::option::<words::Case>(j) == Some(c) ==> taken(e, c) == case,
    }
}

/// A text that may be left out.
pub open spec fn written_with(with: Option<&str>) -> Option<Seq<char>> {
    match with {
        Some(text) => Some(text@),
        None => None,
    }
}

/// The JSON of a case that may be left out.
pub open spec fn case_json(of: Option<Choice<Case>>) -> Option<formal::Json> {
    match of {
        Some(c) => Some(c.formal()),
        None => None,
    }
}

/// A filled row with every `"case": "exact"` of the tests it is made of as
/// `case`: of itself, and of those under `all`, `any`, `not`, `where` and in
/// lists. A test inside a value keeps its own.
pub open spec fn recased(j: formal::Json, case: formal::Json) -> formal::Json
    decreases j,
{
    match j {
        formal::Json::Object(of) => formal::Json::Object(
            Seq::new(
                of.len(),
                |i: int|
                    if 0 <= i < of.len() {
                        if of[i].0 == "case"@ && get(j, "case"@) == Some(
                            formal::Json::Str("exact"@),
                        ) {
                            (of[i].0, case)
                        } else if of[i].0 == "all"@ || of[i].0 == "any"@ || of[i].0 == "not"@
                            || of[i].0 == "where"@ {
                            (of[i].0, recased(of[i].1, case))
                        } else {
                            of[i]
                        }
                    } else {
                        (Seq::empty(), formal::Json::Null)
                    },
            ),
        ),
        formal::Json::List(of) => formal::Json::List(
            Seq::new(
                of.len(),
                |i: int|
                    if 0 <= i < of.len() {
                        recased(of[i], case)
                    } else {
                        formal::Json::Null
                    },
            ),
        ),
        _ => j,
    }
}

} // verus!
/// A value's type, as far as the query and the catalogue say it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Typed {
    /// Text, or something nobody says is not.
    Text,
    /// A number, a boolean, a time or a message: it has no letters.
    Plain,
    /// An enum, which compares by its value.
    Enum(&'static [String]),
}

verus! {

impl Typed {
    /// The sort of the meaning that it is.
    pub(super) open spec fn sorted(self) -> meaning::Sort {
        match self {
            Typed::Text => meaning::Sort::Text,
            Typed::Plain => meaning::Sort::Plain,
            Typed::Enum(names) => meaning::Sort::Enum(names_of(names@)),
        }
    }
}

/// The sort that what says the type of a part gives it.
pub(super) open spec fn said_sort(q: meaning::Asked, of: Says<'_>) -> meaning::Sort {
    match of {
        Says::Is(typed) => typed.sorted(),
        Says::Field(part) => meaning::sort_of(q, *part),
        Says::Variable(name) => (q.sort)(meaning::Read::Variable(name@)),
    }
}

} // verus!
/// What says the type of a part: its form, or what its value is read from,
/// whose type the query and the catalogue know.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) enum Says<'p> {
    /// The form says it.
    Is(Typed),
    /// A field, or a column of a data table.
    Field(&'p Part),
    /// A variable.
    Variable(&'p str),
}

/// One argument of a call, where it has a value.
#[verus_spec(r =>
    ensures
        match r {
            Some(part) => n < call.args@.len() && call.args@[n as int].value == Some(*part),
            None => !(n < call.args@.len() && call.args@[n as int].value is Some),
        },
)]
fn argument(call: &Call, n: usize) -> Option<&Part> {
    if n < call.args.len() {
        call.args[n].value.as_ref()
    } else {
        None
    }
}

/// What says the type of a part. What `if`, `min`, `max`, `window.first` and
/// `window.last` give has the type of what they read, `any` and `all` that of
/// their path, and past the reader's depth it says what the chain ends in.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked| #[trigger] meaning::sort_of(q, *expr) == said_sort(q, r),
        r matches Says::Field(part) ==> part.is is Field || part.is is Column,
)]
pub(super) fn said(expr: &Part) -> Says<'_> {
    proof_decl! { let ghost whole = *expr; }
    let mut expr = expr;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            forall|q: meaning::Asked| #[trigger] meaning::sort_of(q, whole) == meaning::sort_of(q, *expr),
        ensures
            match expr.is {
                reading::Kind::If(of) => of@.len() <= 1,
                reading::Kind::Call(c) => {
                    let n: int = if c.name@ == "min"@ || c.name@ == "max"@ {
                        0
                    } else if c.name@ == "window.first"@ || c.name@ == "window.last"@ {
                        1
                    } else {
                        -1
                    };
                    !(0 <= n < c.args@.len() && c.args@[n].value is Some)
                },
                reading::Kind::Each(..) => false,
                reading::Kind::Deep(_, gives) => !(gives is Part),
                _ => true,
            },
        decreases *expr,
    ))]
    loop {
        proof! {
            reveal_strlit("min");
            reveal_strlit("max");
            reveal_strlit("window.first");
            reveal_strlit("window.last");
        }
        let inner = match &expr.is {
            reading::Kind::If(parts) => {
                if parts.len() > 1 {
                    Some(&parts[1])
                } else {
                    None
                }
            }
            reading::Kind::Call(call) => {
                let name = call.name.as_str();
                if name == "min" || name == "max" {
                    argument(call, 0)
                } else if name == "window.first" || name == "window.last" {
                    argument(call, 1)
                } else {
                    None
                }
            }
            reading::Kind::Each(_, path) => Some(&**path),
            reading::Kind::Deep(_, Gives::Part(part)) => Some(&**part),
            _ => None,
        };
        match inner {
            Some(inner) => expr = inner,
            None => break,
        }
    }
    match &expr.is {
        reading::Kind::Text(_) => Says::Is(Typed::Text),
        reading::Kind::Regex(_)
        | reading::Kind::Int(_)
        | reading::Kind::Real(_)
        | reading::Kind::Duration(_)
        | reading::Kind::Bool(_) => Says::Is(Typed::Plain),
        // A number past what the pages have, which has no parts.
        reading::Kind::Broken(parts) if parts.is_empty() => Says::Is(Typed::Plain),
        reading::Kind::Field(_) | reading::Kind::Column(..) => Says::Field(expr),
        reading::Kind::Variable(name) => Says::Variable(name),
        reading::Kind::Call(call) => Says::Is(typed_call(&call.name)),
        reading::Kind::Count(_)
        | reading::Kind::Math(..)
        | reading::Kind::Minus(_)
        | reading::Kind::Bound(_)
        | reading::Kind::And(_)
        | reading::Kind::Or(_)
        | reading::Kind::Not(_)
        | reading::Kind::Compare(..)
        | reading::Kind::In(..)
        | reading::Kind::Deep(_, Gives::Plain) => Says::Is(Typed::Plain),
        _ => Says::Is(Typed::Text),
    }
}

/// The type of a field by the zero value it has.
#[verus_spec(r =>
    ensures
        forall|ty: meaning::Type| #[trigger] zero_of(*zero, ty) ==> r.sorted() == meaning::sort_type(ty),
)]
fn zeroed(zero: &Zero) -> Typed {
    match zero {
        Zero::Int | Zero::Real | Zero::Bool | Zero::Message => Typed::Plain,
        Zero::Enum(names) | Zero::EnumOpen(names) => Typed::Enum(names),
        Zero::Text | Zero::Open => Typed::Text,
    }
}

/// Whether a text is one of the names of an enum's values.
#[verus_spec(r =>
    ensures
        r == names_of(names@).contains(text@),
)]
fn among(names: &[String], text: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names_of(names@)[k]) != text@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].as_str() == text {
            proof! { assert(names_of(names@)[i as int] == text@); }
            return true;
        }
        proof! { assert(names_of(names@)[i as int] != text@); }
        i += 1;
    }
    false
}

/// Whether some letter of a text has another case.
#[verus_spec(r =>
    ensures
        r == meaning::cased(text@),
)]
fn cased(text: &str) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == text@,
            forall|i: int| 0 <= i < it.index() ==> !meaning::lettered(#[trigger] text@[i]),
    ))]
    for c in text.chars() {
        if c.is_alphabetic() && (!c.is_ascii() || c.is_ascii_alphabetic()) {
            return true;
        }
    }
    false
}

/// Whether a text's letters fold alike in ASCII and in Unicode: of the letters
/// A to Z only K and S have a partner outside ASCII (the Kelvin sign and the
/// long s).
#[verus_spec(r =>
    ensures
        r == meaning::folds_alike(text@),
)]
fn folds_alike(text: &str) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == text@,
            forall|i: int|
                0 <= i < it.index() ==> {
                    let c = #[trigger] text@[i];
                    c <= '\x7f' && c != 'k' && c != 'K' && c != 's' && c != 'S'
                },
    ))]
    for c in text.chars() {
        if !c.is_ascii() || c == 'k' || c == 'K' || c == 's' || c == 'S' {
            return false;
        }
    }
    true
}

/// The same of a pattern: a class of digits or of white space has no case.
#[verus_spec(r =>
    ensures
        r == meaning::pattern_cased(pattern@),
)]
fn pattern_cased(pattern: &str) -> bool {
    let mut escaped = false;
    proof! { assert(pattern@.skip(0) =~= pattern@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == pattern@,
            meaning::pattern_cased(pattern@) == if escaped {
                meaning::escaped_cased(pattern@.skip(it.index() as int))
            } else {
                meaning::pattern_cased(pattern@.skip(it.index() as int))
            },
    ))]
    for c in pattern.chars() {
        proof! {
            let n = it.index() as int;
            assert(pattern@.skip(n).drop_first() =~= pattern@.skip(n + 1));
        }
        if escaped {
            escaped = false;
            if !is_class(c) && c.is_alphabetic() {
                return true;
            }
        } else if c == '\\' {
            escaped = true;
        } else if c.is_alphabetic() {
            return true;
        }
    }
    false
}

/// Whether a letter behind a backslash names a class or a character, not itself.
#[verus_spec(r =>
    ensures
        r == meaning::class_escape(c),
)]
const fn is_class(c: char) -> bool {
    matches!(
        c,
        'd' | 'D' | 's' | 'S' | 'b' | 'B' | 'A' | 'z' | 'n' | 'r' | 't' | 'f' | 'v'
    )
}

/// What stands in a text behind `head`, where it begins with it.
#[verus_spec(r =>
    ensures
        match r {
            Some(rest) => head@.len() <= text@.len() && text@.take(head@.len() as int) == head@
                && rest@ == text@.skip(head@.len() as int),
            None => !(head@.len() <= text@.len() && text@.take(head@.len() as int) == head@),
        },
)]
fn behind<'t>(text: &'t str, head: &str) -> Option<&'t str> {
    let mut rest = text.chars();
    proof! { assert(text@.skip(0) =~= text@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == head@,
            it.index() <= text@.len(),
            rest.remaining() == text@.skip(it.index() as int),
            forall|i: int| 0 <= i < it.index() ==> #[trigger] text@[i] == head@[i],
    ))]
    for want in head.chars() {
        proof! {
            let n = it.index() as int;
            assert(n < text@.len() ==> text@.skip(n).drop_first() =~= text@.skip(n + 1));
        }
        let got = rest.next();
        if got != Some(want) {
            proof! {
                let n = it.index() as int;
                if head@.len() <= text@.len() && text@.take(head@.len() as int) == head@ {
                    assert(text@.take(head@.len() as int)[n] == text@[n]);
                }
            }
            return None;
        }
    }
    proof! { assert(text@.take(head@.len() as int) =~= head@); }
    Some(rest.as_str())
}

/// What the profile says of an open value.
// unproved(no-promise): a sentence of the profile, for a person
#[verus_verify(external_body)]
fn because(name: &str) -> String {
    super::profile().map_or_else(|wrong| wrong.0.clone(), |of| of.unknown(name).reason)
}

/// Why a value of YARA-L is open, by the profile's name.
#[verus_spec(r =>
    ensures
        r.name() == "yaral:"@ + name@,
)]
pub(super) fn unknown(name: &str) -> Unknown {
    let mut id = "yaral:".to_owned();
    id.push_str(name);
    Unknown::new(&id, &because(name))
}

/// The case a comparison with a text ignores, in a rule or in Search. `with` is
/// that text, where the query writes it.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked|
            q.search == search ==> reads_case(
                case_json(r),
                q.world.env,
                #[trigger] meaning::case_of(q, nocase, written_with(with)),
            ),
)]
fn case_in(search: bool, nocase: bool, with: Option<&str>) -> Option<Choice<Case>> {
    let (mut plain, mut alike) = (false, false);
    if let Some(text) = with {
        plain = !cased(text);
        alike = folds_alike(text);
    }
    if plain {
        None
    } else if nocase {
        if alike {
            let r = Choice::of(Case::Ascii);
            proof! {
                Case::Ascii.lemma_reads();
            }
            Some(r)
        } else {
            let why = unknown("case_folding");
            let r = Choice::open(&why, Case::Ascii, Case::Simple);
            proof! {
                reveal_strlit("yaral:");
                reveal_strlit("case_folding");
                reveal_strlit("yaral:case_folding");
                assert(why.name() =~= "yaral:case_folding"@);
                Case::Ascii.lemma_reads();
                Case::Simple.lemma_reads();
                assert forall|c: means::Choice<words::Case>| #[trigger]
                    form::option::<words::Case>(r.formal()) == Some(c) implies forall|e: Env| #[trigger]
                    taken(e, c) == if second(e, why.name()) {
                        words::Case::Simple
                    } else {
                        words::Case::Ascii
                    } by {
                    lemma_open_option(why, Case::Ascii, Case::Simple, c);
                }
            }
            Some(r)
        }
    } else if search {
        let why = unknown("search_case");
        let r = Choice::open(&why, Case::Exact, Case::Simple);
        proof! {
            reveal_strlit("yaral:");
            reveal_strlit("search_case");
            reveal_strlit("yaral:search_case");
            assert(why.name() =~= "yaral:search_case"@);
            Case::Exact.lemma_reads();
            Case::Simple.lemma_reads();
            assert forall|c: means::Choice<words::Case>| #[trigger]
                form::option::<words::Case>(r.formal()) == Some(c) implies forall|e: Env| #[trigger]
                taken(e, c) == if second(e, why.name()) {
                    words::Case::Simple
                } else {
                    words::Case::Exact
                } by {
                lemma_open_option(why, Case::Exact, Case::Simple, c);
            }
        }
        Some(r)
    } else {
        None
    }
}

/// The case an equality of two values ignores, by their types and by the texts
/// the query writes on either side. A number has none, and nor has an enum
/// beside another or beside the name of one of its values.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked, a: Part, b: Part|
            q.search == search && left.sorted() == meaning::sort_of(q, a) && right.sorted()
                == meaning::sort_of(q, b) && written_with(left_text) == meaning::literal_text(a)
                && written_with(right_text) == meaning::literal_text(b) ==> reads_case(
                case_json(r),
                q.world.env,
                #[trigger] meaning::case_between(q, nocase, a, b),
            ),
)]
fn case_of_sides(
    search: bool,
    nocase: bool,
    left: Typed,
    left_text: Option<&str>,
    right: Typed,
    right_text: Option<&str>,
) -> Option<Choice<Case>> {
    match (left, right) {
        (Typed::Plain, _) | (_, Typed::Plain) => return None,
        // An enum is its value, whatever the letters of its name.
        (Typed::Enum(_), Typed::Enum(_)) => return None,
        _ => {}
    }
    let named = match (left, right_text) {
        (Typed::Enum(values), Some(text)) => among(values, text),
        _ => false,
    };
    if named {
        return None;
    }
    let named = match (right, left_text) {
        (Typed::Enum(values), Some(text)) => among(values, text),
        _ => false,
    };
    if named {
        return None;
    }
    let beside = match right_text {
        Some(text) => Some(text),
        None => left_text,
    };
    case_in(search, nocase, beside)
}

/// A pattern without the `(?i)` it may start with, and the case it is asked in.
#[verus_spec(r =>
    ensures
        forall|q: meaning::Asked|
            q.search == search ==> {
                let said = #[trigger] meaning::cased_pattern(q, pattern@, nocase);
                r.0@ == said.0 && reads_case(Some(r.1.formal()), q.world.env, said.1)
            },
)]
pub(super) fn pattern_case(search: bool, pattern: &str, nocase: bool) -> (&str, Choice<Case>) {
    proof! {
        reveal_strlit("(?i)");
        Case::Simple.lemma_reads();
        Case::Exact.lemma_reads();
    }
    if let Some(rest) = behind(pattern, "(?i)") {
        return (rest, Choice::of(Case::Simple));
    }
    let case = if pattern_cased(pattern) {
        case_in(search, nocase, None)
    } else {
        None
    };
    match case {
        Some(case) => (pattern, case),
        None => (pattern, Choice::of(Case::Exact)),
    }
}

/// Puts a case on the tests of a filled row that take one: those it is made
/// of, and not those inside its values. A test that says itself which case it
/// ignores keeps it.
#[verus_spec(r =>
    ensures
        json(r) == recased(json(of), json(*case)),
    decreases json(of),
)]
pub(super) fn put_case(of: Json, case: &Json) -> Json {
    proof_decl! { let ghost whole = json(of); }
    proof! {
        lemma_json(of);
        reveal_strlit("case");
        reveal_strlit("exact");
    }
    let exact = match under(&of, "case") {
        Some(found) => match &found.kind {
            Kind::Str(word) => word.as_str() == "exact",
            _ => false,
        },
        None => false,
    };
    proof! {
        if let Some(found) = get(whole, "case"@) {
            assert(exact <==> found == formal::Json::Str("exact"@));
        }
    }
    let Json { at, kind } = of;
    let kind = match kind {
        Kind::Object(members) => {
            proof_decl! { let ghost given = members@; }
            let mut all: Vec<(String, Json)> = Vec::new();
            #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                invariant
                    it.seq() == given,
                    whole == json(of),
                    whole == formal::Json::Object(members_of(given)),
                    exact <==> get(whole, "case"@) == Some(formal::Json::Str("exact"@)),
                    all@.len() == it.index(),
                    forall|i: int|
                        0 <= i < all@.len() ==> {
                            &&& (#[trigger] all@[i]).0@ == recased(whole, json(*case))->Object_0[i].0
                            &&& json(all@[i].1) == recased(whole, json(*case))->Object_0[i].1
                        },
            ))]
            for (key, value) in members {
                proof! {
                    let n = it.index() as int;
                    assert(whole->Object_0[n] == (given[n].0@, json(given[n].1)));
                    reveal_strlit("all");
                    reveal_strlit("any");
                    reveal_strlit("not");
                    reveal_strlit("where");
                    reveal_strlit("case");
                }
                let name = key.as_str();
                let value = if name == "case" && exact {
                    copy(case)
                } else if name == "all"
                    || name == "any"
                    || name == "not"
                    || name == "where"
                    || name == "case"
                {
                    if name == "case" {
                        value
                    } else {
                        proof! { assert(whole->Object_0[it.index() as int].1 == json(value)); }
                        put_case(value, case)
                    }
                } else {
                    value
                };
                all.push((key, value));
            }
            proof! {
                assert(members_of(all@) =~= recased(whole, json(*case))->Object_0);
            }
            Kind::Object(all)
        }
        Kind::List(items) => {
            proof_decl! { let ghost given = items@; }
            let mut all: Vec<Json> = Vec::new();
            #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                invariant
                    it.seq() == given,
                    whole == json(of),
                    whole == listed(given),
                    all@.len() == it.index(),
                    forall|i: int|
                        0 <= i < all@.len() ==> json(#[trigger] all@[i])
                            == recased(whole, json(*case))->List_0[i],
            ))]
            for item in items {
                proof! { assert(whole->List_0[it.index() as int] == json(item)); }
                all.push(put_case(item, case));
            }
            proof! { assert(listed(all@)->List_0 =~= recased(whole, json(*case))->List_0); }
            Kind::List(all)
        }
        other => other,
    };
    let r = Json { at, kind };
    proof! {
        assert(json(r) is List ==> json(r)->List_0 =~= recased(whole, json(*case))->List_0);
        assert(json(r) is Object ==> json(r)->Object_0 =~= recased(whole, json(*case))->Object_0);
    }
    r
}

impl Lowering<'_, '_> {
    /// A pattern without the `(?i)` it may start with, and the case it ignores.
    pub(super) fn case_of_pattern<'p>(
        &self,
        pattern: &'p str,
        nocase: bool,
    ) -> (&'p str, Choice<Case>) {
        pattern_case(self.search, pattern, nocase)
    }

    /// The type of a value.
    pub(super) fn typed(&mut self, expr: &Part) -> Typed {
        match said(expr) {
            Says::Is(typed) => typed,
            Says::Field(part) => self.typed_field(part),
            Says::Variable(name) => self.typed_placeholder(name),
        }
    }

    // unproved(pending #5246)
    fn typed_field(&mut self, expr: &Part) -> Typed {
        let Some((input, path)) = self.locate(expr) else {
            return Typed::Text;
        };
        if let Some(Source::Stage(stage)) = self.inputs.get(input).map(|i| &i.source) {
            let name = fields::written(&path.steps);
            if matches!(name.as_str(), "window_start" | "window_end") {
                return Typed::Plain;
            }
            return self
                .stages
                .get(stage)
                .and_then(|s| s.columns.get(&name))
                .copied()
                .unwrap_or(Typed::Text);
        }
        zeroed(&path.zero)
    }

    /// The case an equality of two values ignores, where it may ignore one.
    pub(super) fn case_between(
        &mut self,
        nocase: bool,
        left: &Part,
        right: &Part,
    ) -> Option<Choice<Case>> {
        let (a, b) = (string_of(left), string_of(right));
        let (of, beside) = (self.typed(left), self.typed(right));
        case_of_sides(self.search, nocase, of, a.as_deref(), beside, b.as_deref())
    }

    /// The case a comparison with a text ignores. `with` is that text, where
    /// the query writes it.
    pub(super) fn case_of(&self, nocase: bool, with: Option<&str>) -> Option<Choice<Case>> {
        case_in(self.search, nocase, with)
    }

    /// A key that Search may put in lower case: a match variable, and what
    /// joins two events.
    pub(super) fn search_key(&self, key: Term, of: Typed, at: ByteSpan) -> Term {
        if !self.search || of != Typed::Text {
            return key;
        }
        let lower = Term::call("lower", vec![key.again()])
            .with("case", Case::Simple)
            .at(at, &[]);
        Term::open(&self.profile.unknown("search_case"), key, lower).at(at, &[])
    }

    /// The type of what a placeholder or an outcome variable holds.
    pub(super) fn typed_placeholder(&self, name: &str) -> Typed {
        self.placeholders
            .get(name)
            .and_then(|p| p.typed)
            .or_else(|| self.defined.get(name).copied())
            .unwrap_or(Typed::Text)
    }
}

/// Whether a function is an aggregate, which is of the rows of a group.
#[verus_spec(r =>
    ensures
        r == meaning::aggregate(name@),
)]
fn is_aggregate(name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= AGGREGATES@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] AGGREGATES@[k])@ != name@,
        decreases AGGREGATES@.len() - i,
    ))]
    while i < AGGREGATES.len() {
        if AGGREGATES[i] == name {
            proof! { lemma_aggregates(name@); }
            return true;
        }
        i += 1;
    }
    proof! { lemma_aggregates(name@); }
    false
}

verus! {

/// The list of the aggregates is the meaning's.
proof fn lemma_aggregates(name: Seq<char>)
    ensures
        meaning::aggregate(name) <==> exists|k: int|
            0 <= k < AGGREGATES@.len() && (#[trigger] AGGREGATES@[k])@ == name,
{
    let all = AGGREGATES@;
    assert(all.len() == 18);
    if meaning::aggregate(name) {
        let _ = (
            all[0],
            all[1],
            all[2],
            all[3],
            all[4],
            all[5],
            all[6],
            all[7],
            all[8],
            all[9],
            all[10],
            all[11],
            all[12],
            all[13],
            all[14],
            all[15],
            all[16],
            all[17],
        );
    }
}

} // verus!
/// The type of what a function gives.
#[verus_spec(r =>
    ensures
        r == if meaning::call_sort(name@) is Plain {
            Typed::Plain
        } else {
            Typed::Text
        },
)]
fn typed_call(name: &str) -> Typed {
    proof! { reveal_strlit("math."); }
    let plain = behind(name, "math.").is_some()
        || is_aggregate(name)
        || name == "arrays.length"
        || name == "arrays.size"
        || name == "arrays.index_to_int"
        || name == "arrays.index_to_float"
        || name == "arrays.max"
        || name == "arrays.min"
        || name == "cast.as_int"
        || name == "cast.as_float"
        || name == "cast.as_uint"
        || name == "cast.as_bool"
        || name == "strings.length"
        || name == "strings.count_substrings"
        || name == "timestamp.get_date"
        || name == "timestamp.get_day_of_week"
        || name == "timestamp.get_hour"
        || name == "timestamp.get_minute"
        || name == "timestamp.get_week"
        || name == "timestamp.as_unix_seconds"
        || name == "timestamp.current_seconds"
        || name == "timestamp.now";
    if plain { Typed::Plain } else { Typed::Text }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_reason_is_the_profiles() {
        let of = super::super::profile().unwrap();
        assert_eq!(because("search_case"), of.unknown("search_case").reason);
        assert_eq!(because("case_folding"), of.unknown("case_folding").reason);
    }
}
