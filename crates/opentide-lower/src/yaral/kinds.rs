//! What is known of a value's type before it is lowered, and which letter case
//! a comparison of it ignores.
//!
//! Verus: proved in #5246
//!
//! What a pattern finds is taken on trust ([`pattern_cased`]).
use opentide_core::ByteSpan;
use opentide_mir::Kind;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use opentide_mir::spelled::{characters, folds_as_ascii, has_case};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{simple_fold, unicode_lower};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use opentide_yaral::reading::{self, Call, Gives, Part};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::catalogue::is_plain;
use super::expr::itself;
use super::fields::{self, Source, Zero};
#[cfg(verus_keep_ghost)]
use super::fields::{enum_as, keyed};
#[cfg(verus_keep_ghost)]
use super::fits::{input_of, located, read_typing};
use super::funcs::{arguments, string_of};
#[cfg(verus_keep_ghost)]
use super::named::Named;
#[cfg(verus_keep_ghost)]
use super::page::keeps_case;
#[cfg(verus_keep_ghost)]
use super::parts::{lemma_value_below, values_of};
#[cfg(verus_keep_ghost)]
use super::query::Stage;
#[cfg(verus_keep_ghost)]
use super::spelled::{all_said, written_as};
use crate::called::in_simple_lower_case;
#[cfg(verus_keep_ghost)]
use crate::called::per_text;
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Json, Term, copy, object, under};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, lemma_dressed_term, lemma_json, listed, members_of, open_json, says_term,
    term_opens,
};
#[cfg(verus_keep_ghost)]
use crate::told::fields::{lemma_open_option, lemma_open_term_taken};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, second, worth};
use crate::words::Case;

/// A value's type, as far as the query and the catalogue say it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Typed {
    /// Text, or something nobody says is not.
    Text,
    /// A number, a boolean, a time or a message: it has no letters.
    Plain,
    /// An enum, which compares by its value.
    Enum(&'static [String]),
}

verus! {

/// Whether what a variable holds is an enum to the lowering: the type of the
/// placeholder, else that of the outcome or key of its name.
pub(super) open spec fn holds_enum(l: Lowering, name: Seq<char>) -> bool {
    match l.placeholders.at(name) {
        Some(found) if found.typed is Some => found.typed->0 is Enum,
        _ => l.defined.at(name) matches Some(typed) && typed is Enum,
    }
}

/// Whether what a variable holds has no letters to the lowering, as
/// [`holds_enum`].
pub(super) open spec fn holds_plain(l: Lowering, name: Seq<char>) -> bool {
    match l.placeholders.at(name) {
        Some(found) if found.typed is Some => found.typed->0 is Plain,
        _ => l.defined.at(name) matches Some(typed) && typed is Plain,
    }
}

/// A value with each text of it in lower case, by Unicode's simple mapping.
pub(super) open spec fn in_lower(v: Value) -> Value {
    per_text(v, |t: Text| Value::Str(unicode_lower(t, false)))
}

/// Whether a term is the open value `search_case` of two readings: the key as it
/// is, and one worth the key's value in lower case.
pub(super) open spec fn either_case(x: means::Term, key: Term) -> bool {
    x matches means::Term::Open(of) && of.id == "yaral:search_case"@ && (of.candidates matches Some(
        xs,
    ) && xs.len() == 2 && says_term(key.formal(), xs[0]) && forall|w: World, s: Scope, v: Value|
     #[trigger]
        worth(w, key, s, v) ==> gives(w, xs[1], s, in_lower(v)))
}

/// The type of a column of a stage.
pub(super) open spec fn column_type(
    stages: Named<Stage>,
    stage: Seq<char>,
    name: Seq<char>,
) -> Typed {
    if name == "window_start"@ || name == "window_end"@ {
        Typed::Plain
    } else {
        match stages.at(stage) {
            Some(found) => match found.columns.at(name) {
                Some(typed) => typed,
                None => Typed::Text,
            },
            None => Typed::Text,
        }
    }
}

/// The part that an `if` has its type of: what it gives where its test holds, and
/// so on through one `if` in another.
pub(super) open spec fn source_of(part: Part) -> Part
    decreases part,
{
    match part.is {
        reading::Kind::If(parts) => if parts@.len() > 1 {
            source_of(parts@[1])
        } else {
            part
        },
        // Its element has the field's type.
        reading::Kind::Each(_, of) => if of.is is Field {
            *of
        } else {
            part
        },
        _ => part,
    }
}

/// Whether a function gives one of the values that it reads, and has its type.
pub(super) open spec fn passes_on(name: Seq<char>) -> bool {
    name == "min"@ || name == "max"@ || name == "window.first"@ || name == "window.last"@
}

/// Whether a function is one of `math.*`, by its name.
pub(super) open spec fn is_math(name: Seq<char>) -> bool {
    name.len() >= 5 && name.take(5) == "math."@
}

/// Whether what a function gives has no letters by its page: a number, a boolean, a
/// time, or a date that is digits and `-`. `cast.as_uint` has no page of its own.
pub(super) open spec fn gives_no_letters(name: Seq<char>) -> bool {
    is_math(name) || name == "arrays.length"@ || name == "arrays.size"@ || name
        == "arrays.index_to_int"@ || name == "arrays.index_to_float"@ || name == "arrays.max"@
        || name == "arrays.min"@ || name == "cast.as_int"@ || name == "cast.as_float"@ || name
        == "cast.as_uint"@ || name == "cast.as_bool"@ || name == "strings.length"@ || name
        == "strings.count_substrings"@ || name == "timestamp.get_date"@ || name
        == "timestamp.get_day_of_week"@ || name == "timestamp.get_hour"@ || name
        == "timestamp.get_minute"@ || name == "timestamp.get_week"@ || name
        == "timestamp.as_unix_seconds"@ || name == "timestamp.current_seconds"@ || name
        == "timestamp.now"@
}

/// Whether a function is an aggregate (`aggs::AGGREGATES`).
pub(super) open spec fn is_aggregate(name: Seq<char>) -> bool {
    passes_on(name) || name == "array"@ || name == "array_distinct"@ || name == "avg"@ || name
        == "count"@ || name == "count_distinct"@ || name == "earliest"@ || name == "latest"@ || name
        == "stddev"@ || name == "sum"@ || name == "window.avg"@ || name == "window.median"@ || name
        == "window.range"@ || name == "window.stddev"@ || name == "window.variance"@
}

/// What a part is that the lowering says has no letters: a field that is a
/// number, a boolean or a message in the schema, a variable that holds one
/// ([`holds_plain`]), or a literal of one, a count or a number that no page has.
/// An `if` is what it gives ([`source_of`]), and a call by its function's name.
/// Of what [`typed_as`] leaves out this says nothing either.
pub(super) open spec fn plain_as(l: Lowering, part: Part) -> bool {
    match source_of(part).is {
        reading::Kind::Field(path) => of_stage(l, path) || located(l, path) is Some && is_plain(
            read_typing(l, path),
        ),
        reading::Kind::Column(table, _) => input_of(l, "%"@ + table@) matches Some(i)
            && l.inputs@[i].source is Stage,
        reading::Kind::Variable(name) => holds_plain(l, name@),
        reading::Kind::Text(_) | reading::Kind::List(_) | reading::Kind::If(_) => false,
        reading::Kind::Call(call) => gives_no_letters(call.name@) || is_aggregate(call.name@),
        reading::Kind::Broken(parts) => parts@.len() == 0,
        _ => true,
    }
}

/// The case that ignoring case, or not, comes to in an environment: the
/// meaning's `letter_case` outside the groups of a search.
pub(super) open spec fn case_in(e: Env, search: bool, nocase: bool) -> Case {
    if nocase {
        if second(e, "yaral:case_folding"@) {
            Case::Simple
        } else {
            Case::Ascii
        }
    } else if search && second(e, "yaral:search_case"@) {
        Case::Simple
    } else {
        Case::Exact
    }
}

/// The case that a test with this choice is compared by: exact without one.
pub(super) open spec fn case_taken(of: Option<Choice<Case>>, e: Env) -> Case {
    match of {
        Some(of) => match form::option::<Case>(of.formal()) {
            Some(c) => taken(e, c),
            None => Case::Exact,
        },
        None => Case::Exact,
    }
}

/// Whether a choice is written as one that is read, as those in a module are.
pub(super) open spec fn is_read(of: Option<Choice<Case>>) -> bool {
    of matches Some(of) ==> form::option::<Case>(of.formal()) is Some
}

/// Whether the texts that one case takes for this one are those that another
/// does.
pub(super) open spec fn folded_alike(text: Text, c: Case, d: Case) -> bool {
    forall|s: Text| (#[trigger] fold(c, s) == fold(c, text)) == (fold(d, s) == fold(d, text))
}

/// Whether a text is the only one that any case but the full one takes for it.
pub(super) open spec fn caseless(text: Text) -> bool {
    forall|c: Case, d: Case| !(c is Full) && !(d is Full) ==> #[trigger] folded_alike(text, c, d)
}

/// Whether a choice of case comes to what is asked for, or, beside a text that
/// the query writes, to one that takes the same texts for it.
pub(super) open spec fn goes_by(
    of: Option<Choice<Case>>,
    with: Option<Text>,
    search: bool,
    nocase: bool,
) -> bool {
    is_read(of) ==> forall|e: Env|
        {
            let (c, d) = (#[trigger] case_taken(of, e), case_in(e, search, nocase));
            c == d || (with matches Some(text) && folded_alike(text, c, d))
        }
}

/// A text that may be there.
pub(super) open spec fn text_in(of: Option<&str>) -> Option<Text> {
    match of {
        Some(text) => Some(text@),
        None => None,
    }
}

/// The text of a string that the query writes, where the pages say what it is.
pub(super) open spec fn text_written(part: Part) -> Option<Text> {
    match part.is {
        reading::Kind::Text(readings) => if readings@.len() == 1 {
            Some(readings@[0]@)
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a choice is the case of an equality of two sides: exact where the
/// lowering has either as an enum or as something without letters, else what is
/// asked for ([`goes_by`]).
pub(super) open spec fn goes_between(
    l: Lowering,
    of: Option<Choice<Case>>,
    left: Part,
    right: Part,
    nocase: bool,
) -> bool {
    if !l.search && !nocase {
        of is None
    } else {
        exists|a: bool, b: bool| #[trigger]
            typed_as(l, left, a) && #[trigger] typed_as(l, right, b) && if a || b {
                of is None
            } else {
                (of is None && (plain_as(l, left) || plain_as(l, right))) || goes_by(
                    of,
                    text_written(right),
                    l.search,
                    nocase,
                )
            }
    }
}

/// What [`pattern_cased`] says of a pattern, turned round.
pub(super) uninterp spec fn without_letters(pattern: Text) -> bool;

/// Whether no other character is taken for this one.
spec fn alone(c: char) -> bool {
    &&& forall|x: char| #[trigger] simple_fold(x) == simple_fold(c) ==> x == c
    &&& forall|x: char| #[trigger] ascii_lower(x) == ascii_lower(c) ==> x == c
}

/// Whether ASCII and Unicode take the same characters for this one.
spec fn same_fellows(c: char) -> bool {
    forall|x: char|
        (#[trigger] simple_fold(x) == simple_fold(c)) == (ascii_lower(x) == ascii_lower(c))
}

/// A text of such characters is the only one that is folded as it is.
proof fn lemma_alone(text: Text, s: Text, c: Case)
    requires
        forall|k: int| 0 <= k < text.len() ==> alone(#[trigger] text[k]),
        !(c is Full),
    ensures
        (fold(c, s) == fold(c, text)) == (s == text),
{
    if fold(c, s) == fold(c, text) {
        assert(fold(c, s).len() == s.len() && fold(c, text).len() == text.len());
        assert forall|k: int| 0 <= k < s.len() implies s[k] == text[k] by {
            assert(fold(c, s)[k] == fold(c, text)[k]);
            assert(alone(text[k]));
        }
        assert(s =~= text);
    }
}

/// A text of such characters is folded as the same texts are in both.
proof fn lemma_same_fellows(text: Text, s: Text)
    requires
        forall|k: int| 0 <= k < text.len() ==> same_fellows(#[trigger] text[k]),
    ensures
        (fold(Case::Ascii, s) == fold(Case::Ascii, text)) == (fold(Case::Simple, s) == fold(
            Case::Simple,
            text,
        )),
{
    let (a, b) = (fold(Case::Ascii, s), fold(Case::Ascii, text));
    let (x, y) = (fold(Case::Simple, s), fold(Case::Simple, text));
    assert(a.len() == s.len() && x.len() == s.len() && b.len() == text.len() && y.len()
        == text.len());
    if s.len() == text.len() {
        assert forall|k: int| 0 <= k < s.len() implies (a[k] == b[k]) == (x[k] == y[k]) by {
            assert(same_fellows(text[k]));
        }
        if a == b {
            assert(x =~= y);
        }
        if x == y {
            assert(a =~= b);
        }
    }
}

/// An open case comes to the one of the two that the environment takes.
proof fn lemma_open_case(why: Unknown, a: Case, b: Case, of: Choice<Case>)
    requires
        of.formal() == open_json(why, formal::Json::List(seq![a.formal(), b.formal()])),
    ensures
        forall|e: Env| #[trigger]
            case_taken(Some(of), e) == if form::option::<Case>(of.formal()) is None {
                Case::Exact
            } else if second(e, why.name()) {
                b
            } else {
                a
            },
{
    if let Some(c) = form::option::<Case>(of.formal()) {
        lemma_open_option(why, a, b, c);
    }
}

/// Whether a path is read from the rows of a stage.
pub(super) open spec fn of_stage(l: Lowering, path: reading::Path) -> bool {
    located(l, path) matches Some((i, _)) && l.inputs@[i].source is Stage
}

/// Whether `found` says that a part is an enum where it is one: a field where
/// the schema says so ([`enum_as`]), and a variable where what it holds is one.
/// An `if` is what it gives ([`source_of`]). A column of a stage or of a data
/// table, `any` of a path, a function that gives what it reads ([`passes_on`]) and
/// what is too deep are left out, and no other part is an enum.
pub(super) open spec fn typed_as(l: Lowering, part: Part, found: bool) -> bool {
    match source_of(part).is {
        reading::Kind::Field(path) => located(l, path) is None && !found || of_stage(l, path)
            || enum_as(found, read_typing(l, path), keyed(path.steps@)),
        reading::Kind::Column(table, _) => input_of(l, "%"@ + table@) matches Some(i)
            && l.inputs@[i].source is Stage || !found,
        reading::Kind::Variable(name) => found == holds_enum(l, name@),
        reading::Kind::Call(call) => passes_on(call.name@) || !found,
        reading::Kind::Deep(_, _) | reading::Kind::Each(_, _) => true,
        _ => !found,
    }
}

} // verus!

/// One argument of a call.
#[verus_spec(r =>
    ensures
        (r is Some) == (n < values_of(call.args@).len()),
        r matches Some(of) ==> *of == values_of(call.args@)[n as int],
        r matches Some(of) ==> is_smaller_than(*of, *call),
)]
fn argument(call: &Call, n: usize) -> Option<&Part> {
    let all = arguments(call);
    if n >= all.len() {
        return None;
    }
    let of = all[n].1;
    proof! {
        assert(*of == values_of(call.args@)[n as int]);
        lemma_value_below(call.args, n as int);
        assert(is_smaller_than(call.args, *call));
    }
    Some(of)
}

/// Whether some letter of a text has another case.
#[verus_spec(r =>
    ensures
        !r ==> caseless(text@),
)]
fn cased(text: &str) -> bool {
    let all = characters(text);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == text@,
            forall|k: int| 0 <= k < i ==> alone(#[trigger] all@[k]),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if has_case(all[i]) {
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|c: Case, d: Case| !(c is Full) && !(d is Full) implies #[trigger] folded_alike(text@, c, d) by {
            assert forall|s: Text| (#[trigger] fold(c, s) == fold(c, text@)) == (fold(d, s) == fold(d, text@)) by {
                lemma_alone(text@, s, c);
                lemma_alone(text@, s, d);
            }
        }
    }
    false
}

/// Whether a text's letters fold alike in ASCII and in Unicode.
#[verus_spec(r =>
    ensures
        r ==> folded_alike(text@, Case::Ascii, Case::Simple),
)]
fn folds_alike(text: &str) -> bool {
    let all = characters(text);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == text@,
            forall|k: int| 0 <= k < i ==> same_fellows(#[trigger] all@[k]),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if !folds_as_ascii(all[i]) {
            return false;
        }
        i += 1;
    }
    proof! {
        assert forall|s: Text| (#[trigger] fold(Case::Ascii, s) == fold(Case::Ascii, text@)) == (fold(Case::Simple, s) == fold(Case::Simple, text@)) by {
            lemma_same_fellows(text@, s);
        }
    }
    true
}

/// Whether a pattern may find more where letter case is ignored. It does not where it
/// writes no character that has another case, no class but those of digits, white space
/// and what is not one, and no range but of digits: `[@-_]` has the letters A to Z, and
/// `\101` is one.
// unproved(library): what a pattern finds is the definition's; the answer has a name, and what it means is a premise (`patterns::pattern_ready`)
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == !without_letters(pattern@),
)]
pub(super) fn pattern_cased(pattern: &str) -> bool {
    let all: Vec<char> = pattern.chars().collect();
    let digit = |at: Option<usize>| {
        at.and_then(|at| all.get(at))
            .is_some_and(char::is_ascii_digit)
    };
    let mut i = 0;
    while let Some(&c) = all.get(i) {
        let plain = match c {
            '\\' => {
                i += 1;
                all.get(i)
                    .is_none_or(|&c| "dDsSbBAz".contains(c) || !c.is_alphanumeric())
            }
            '-' => digit(i.checked_sub(1)) && digit(Some(i + 1)),
            c => !has_case(c),
        };
        if !plain {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether a key of a filled row leads to tests it is made of.
pub(super) open spec fn made_of_tests(key: Seq<char>) -> bool {
    key == "all"@ || key == "any"@ || key == "not"@ || key == "where"@
}

/// A filled row with `case` on the tests that take one: in each object that says `case`
/// is `exact`, `case` stands under that name. What is under `all`, `any`, `not` and
/// `where`, and each item of a list, has the same done to it; all else stays.
pub(super) open spec fn with_case(j: formal::Json, case: formal::Json) -> formal::Json
    decreases j,
{
    match j {
        formal::Json::Object(of) => formal::Json::Object(
            Seq::new(
                of.len(),
                |i: int|
                    if 0 <= i < of.len() {
                        (
                            of[i].0,
                            if of[i].0 == "case"@ && get(j, "case"@) == Some(
                                formal::Json::Str("exact"@),
                            ) {
                                case
                            } else if made_of_tests(of[i].0) {
                                with_case(of[i].1, case)
                            } else {
                                of[i].1
                            },
                        )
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
                        with_case(of[i], case)
                    } else {
                        formal::Json::Null
                    },
            ),
        ),
        _ => j,
    }
}

} // verus!
/// Puts a case on the tests of a filled row that take one: those it is made
/// of, and not those inside its values. A test that says itself which case it
/// ignores keeps it.
#[verus_spec(r =>
    ensures
        json(r) == with_case(json(of), json(*case)),
    decreases json(of),
)]
pub(super) fn put_case(of: Json, case: &Json) -> Json {
    proof! { lemma_json(of); }
    let exact = match under(&of, "case") {
        Some(c) => match &c.kind {
            Kind::Str(s) => s.as_str() == "exact",
            _ => false,
        },
        None => false,
    };
    proof_decl! { let ghost whole = json(of); }
    let Json { at, kind } = of;
    let kind = match kind {
        Kind::Object(members) => {
            let mut all: Vec<(String, Json)> = Vec::with_capacity(members.len());
            proof_decl! { let ghost read = members@; }
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == read,
                    all@.len() == iter.index(),
                    whole == formal::Json::Object(members_of(read)),
                    whole == json(of),
                    exact == (get(whole, "case"@) == Some(formal::Json::Str("exact"@))),
                    forall|k: int| 0 <= k < all@.len() ==> (#[trigger] all@[k]).0@ == read[k].0@
                        && json(all@[k].1) == with_case(whole, json(*case))->Object_0[k].1,
            ))]
            for (key, value) in members {
                proof! { assert(whole->Object_0[all@.len() as int].1 == json(value)); }
                let name = key.as_str();
                let value = if name == "case" && exact {
                    copy(case)
                } else if name == "all" || name == "any" || name == "not" || name == "where" {
                    put_case(value, case)
                } else {
                    value
                };
                all.push((key, value));
            }
            Kind::Object(all)
        }
        Kind::List(items) => {
            let mut all: Vec<Json> = Vec::with_capacity(items.len());
            proof_decl! { let ghost read = items@; }
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == read,
                    all@.len() == iter.index(),
                    whole == listed(read),
                    whole == json(of),
                    forall|k: int| 0 <= k < all@.len() ==> json(#[trigger] all@[k]) == with_case(json(read[k]), json(*case)),
            ))]
            for item in items {
                proof! { assert(whole->List_0[all@.len() as int] == json(item)); }
                all.push(put_case(item, case));
            }
            Kind::List(all)
        }
        other => other,
    };
    let r = Json { at, kind };
    proof! {
        lemma_json(r);
        assert(json(r) is Object ==> json(r)->Object_0 =~= with_case(whole, json(*case))->Object_0);
        assert(json(r) is List ==> json(r)->List_0 =~= with_case(whole, json(*case))->List_0);
    }
    r
}

verus! {

/// The first argument of a call.
pub(super) open spec fn first_of(j: formal::Json) -> Option<formal::Json> {
    match get(j, "args"@) {
        Some(formal::Json::List(args)) => if args.len() > 0 {
            Some(args[0])
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a term is a call of `coalesce`.
pub(super) open spec fn is_coalesce(j: formal::Json) -> bool {
    get(j, "call"@) == Some(formal::Json::Str("coalesce"@))
}

/// What is under a key, and a first argument, are parts of a term.
proof fn lemma_member_smaller(of: Seq<(Text, formal::Json)>, key: Text)
    ensures
        member(of, key) matches Some(v) ==> exists|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).1 == v,
    decreases of.len(),
{
    if of.len() > 0 && of.last().0 != key {
        lemma_member_smaller(of.drop_last(), key);
        if member(of, key) is Some {
            let i = choose|i: int|
                0 <= i < of.drop_last().len() && (#[trigger] of.drop_last()[i]).1 == member(
                    of.drop_last(),
                    key,
                )->0;
            assert(of[i] == of.drop_last()[i]);
        }
    } else if of.len() > 0 {
        assert(of[of.len() - 1] == of.last());
    }
}

proof fn lemma_first_smaller(j: formal::Json)
    ensures
        first_of(j) matches Some(a) ==> is_smaller_than(a, j),
{
    if first_of(j) is Some {
        let of = j->Object_0;
        lemma_member_smaller(of, "args"@);
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).1 == member(of, "args"@)->0;
        let args = of[i].1->List_0;
        assert(is_smaller_than(of, j));
        assert(is_smaller_than(of[i], of));
        assert(is_smaller_than(of[i].1, of[i]));
        assert(is_smaller_than(args, of[i].1));
        assert(is_smaller_than(args[0], args));
    }
}

/// Whether what a `coalesce` takes first comes, through the first arguments of
/// calls that are no `coalesce`, to a field whose name ends in `$id` or `$time`.
pub(super) open spec fn leads_to_own(j: formal::Json) -> bool
    decreases j,
    via leads_to_own_ends
{
    match get(j, "field"@) {
        Some(name) => name matches formal::Json::Str(s) && ("$id"@.is_suffix_of(s)
            || "$time"@.is_suffix_of(s)),
        None => !is_coalesce(j) && match first_of(j) {
            Some(a) => leads_to_own(a),
            None => false,
        },
    }
}

#[via_fn]
proof fn leads_to_own_ends(j: formal::Json) {
    lemma_first_smaller(j);
}

/// Whether a term is an event's own id or time, or the seconds of it, with the
/// zero value that it has where there is no event: a `coalesce` that does not
/// say `empty`, over what leads to one of the two.
pub(super) open spec fn own_or_zero(j: formal::Json) -> bool {
    is_coalesce(j) && get(j, "empty"@) is None && (first_of(j) matches Some(a) && leads_to_own(a))
}

/// The constant that is no value.
pub(super) open spec fn nothing() -> formal::Json {
    formal::Json::Object(seq![("const"@, formal::Json::Null)])
}

/// A term in which each object that reads a field, or is an event's own id or
/// time with its zero ([`own_or_zero`]), is [`nothing`], and all else stays.
pub(super) open spec fn blanked(j: formal::Json) -> formal::Json
    decreases j,
{
    match j {
        formal::Json::Object(of) => if get(j, "field"@) is Some || own_or_zero(j) {
            nothing()
        } else {
            formal::Json::Object(
                Seq::new(
                    of.len(),
                    |i: int|
                        if 0 <= i < of.len() {
                            (of[i].0, blanked(of[i].1))
                        } else {
                            (Seq::empty(), formal::Json::Null)
                        },
                ),
            )
        },
        formal::Json::List(of) => formal::Json::List(
            Seq::new(
                of.len(),
                |i: int|
                    if 0 <= i < of.len() {
                        blanked(of[i])
                    } else {
                        formal::Json::Null
                    },
            ),
        ),
        _ => j,
    }
}

} // verus!
/// Whether a text ends in another.
#[verus_spec(r =>
    ensures
        r == suffix@.is_suffix_of(text@),
)]
fn ends_in(text: &str, suffix: &str) -> bool {
    let (all, end) = (characters(text), characters(suffix));
    if end.len() > all.len() {
        return false;
    }
    let from = all.len() - end.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == text@,
            end@ == suffix@,
            from + end@.len() == all@.len(),
            i <= end@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] end@[k] == all@[from + k],
        decreases end@.len() - i,
    ))]
    while i < end.len() {
        if all[from + i] != end[i] {
            proof! { assert(text@.subrange(from as int, text@.len() as int)[i as int] != suffix@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(text@.subrange(from as int, text@.len() as int) =~= suffix@); }
    true
}

#[verus_spec(r =>
    ensures
        r == is_coalesce(json(*of)),
)]
fn calls_coalesce(of: &Json) -> bool {
    match under(of, "call") {
        Some(c) => match &c.kind {
            Kind::Str(s) => s.as_str() == "coalesce",
            _ => false,
        },
        None => false,
    }
}

#[verus_spec(r =>
    ensures
        match r {
            Some(a) => first_of(json(*of)) == Some(json(*a)),
            None => first_of(json(*of)) is None,
        },
)]
fn first_argument(of: &Json) -> Option<&Json> {
    match under(of, "args") {
        Some(args) => {
            proof! { lemma_json(*args); }
            match &args.kind {
                Kind::List(args) => {
                    if args.is_empty() {
                        None
                    } else {
                        Some(&args[0])
                    }
                }
                _ => None,
            }
        }
        None => None,
    }
}

/// Whether a term is an event's own id or time, or the seconds of it, with the zero value that it
/// has where there is no event. Those of its other fields are in a `map`.
#[verus_spec(r =>
    ensures
        r == own_or_zero(json(*of)),
)]
fn is_own_or_zero(of: &Json) -> bool {
    if !calls_coalesce(of) || under(of, "empty").is_some() {
        return false;
    }
    let Some(mut one) = first_argument(of) else {
        return false;
    };
    proof_decl! { let ghost first = json(*one); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            leads_to_own(json(*one)) == leads_to_own(first),
            own_or_zero(json(*of)) == leads_to_own(first),
        decreases json(*one),
    ))]
    loop {
        if let Some(name) = under(one, "field") {
            return match &name.kind {
                Kind::Str(s) => ends_in(s.as_str(), "$id") || ends_in(s.as_str(), "$time"),
                _ => false,
            };
        }
        if calls_coalesce(one) {
            return false;
        }
        proof! { lemma_first_smaller(json(*one)); }
        match first_argument(one) {
            Some(next) => one = next,
            None => return false,
        }
    }
}

/// A term with nothing in each field that it reads.
#[verus_spec(r =>
    ensures
        json(r) == blanked(json(*of)),
    decreases json(*of),
)]
pub(super) fn without_fields(of: &Json) -> Json {
    proof! { lemma_json(*of); }
    let kind = match &of.kind {
        Kind::Object(members) => {
            if under(of, "field").is_some() || is_own_or_zero(of) {
                let r = object(vec![("const", Constant::Missing.json().0)]);
                proof! { assert(json(r)->Object_0 =~= nothing()->Object_0); }
                return r;
            }
            let mut all: Vec<(String, Json)> = Vec::with_capacity(members.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    json(*of) == formal::Json::Object(members_of(members@)),
                    i <= members@.len(),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).0@ == members@[k].0@
                        && json(all@[k].1) == blanked(json(members@[k].1)),
                decreases members@.len() - i,
            ))]
            while i < members.len() {
                proof! { assert(json(*of)->Object_0[i as int].1 == json(members@[i as int].1)); }
                all.push((members[i].0.clone(), without_fields(&members[i].1)));
                i += 1;
            }
            Kind::Object(all)
        }
        Kind::List(items) => {
            let mut all: Vec<Json> = Vec::with_capacity(items.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    json(*of) == listed(items@),
                    i <= items@.len(),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> json(#[trigger] all@[k]) == blanked(json(items@[k])),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                proof! { assert(json(*of)->List_0[i as int] == json(items@[i as int])); }
                all.push(without_fields(&items[i]));
                i += 1;
            }
            Kind::List(all)
        }
        _ => return copy(of),
    };
    let r = Json { at: of.at, kind };
    proof! {
        lemma_json(r);
        assert(json(r) is List ==> json(r)->List_0 =~= blanked(json(*of))->List_0);
        assert(json(r) is Object ==> json(r)->Object_0 =~= blanked(json(*of))->Object_0);
    }
    r
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The case that a search for a pattern in a text ignores: none where the pattern
    /// has no letters.
    #[verus_spec(r =>
        ensures
            without_letters(pattern@) ==> r is None,
            !nocase && !self.search ==> r is None,
            !without_letters(pattern@) && self.profile.says().language == "yaral"@ ==> goes_by(r, None, self.search, nocase),
    )]
    pub(super) fn case_of_letters(&self, pattern: &str, nocase: bool) -> Option<Choice<Case>> {
        if pattern_cased(pattern) {
            self.case_of(nocase, None)
        } else {
            None
        }
    }

    /// The case a comparison with a text ignores. `with` is that text, where
    /// the query writes it.
    #[verus_spec(r =>
        ensures
            !nocase && !self.search ==> r is None,
            self.profile.says().language == "yaral"@ ==> goes_by(r, text_in(with), self.search, nocase),
    )]
    pub(super) fn case_of(&self, nocase: bool, with: Option<&str>) -> Option<Choice<Case>> {
        let letters = match with {
            Some(text) => cased(text),
            None => true,
        };
        proof! {
            reveal_strlit("case_folding");
            reveal_strlit("search_case");
            reveal_strlit("yaral");
            reveal_strlit("yaral:case_folding");
            reveal_strlit("yaral:search_case");
            Case::Ascii.lemma_reads();
        }
        if !letters {
            return None;
        }
        if nocase {
            let alike = match with {
                Some(text) => folds_alike(text),
                None => false,
            };
            if alike {
                return Some(Choice::of(Case::Ascii));
            }
            let why = self.profile.unknown("case_folding");
            let r = Choice::open(&why, Case::Ascii, Case::Simple);
            proof! {
                if self.profile.says().language == "yaral"@ {
                    assert(why.name() =~= "yaral:case_folding"@);
                    lemma_open_case(why, Case::Ascii, Case::Simple, r);
                }
            }
            Some(r)
        } else if self.search {
            let why = self.profile.unknown("search_case");
            let r = Choice::open(&why, Case::Exact, Case::Simple);
            proof! {
                if self.profile.says().language == "yaral"@ {
                    assert(why.name() =~= "yaral:search_case"@);
                    lemma_open_case(why, Case::Exact, Case::Simple, r);
                }
            }
            Some(r)
        } else {
            None
        }
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The type of a value, or none where it is that of a variable whose type
    /// is not found yet.
    #[verus_spec(
        ensures
            *final(self) == *old(self),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus does not read let chains")
    )]
    pub(super) fn typed_so_far(&mut self, expr: &Part) -> Option<Typed> {
        if let reading::Kind::Variable(name) = &typed_by(expr).is {
            if let Some(found) = self.placeholders.get(name.as_str()) {
                found.typed?;
            }
        }
        Some(self.typed(expr))
    }

    /// The type of a value: an enum where the schema or the query says that it
    /// is one ([`typed_as`]). Of what is past the reader's depth
    /// nothing is proved.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            typed_as(*old(self), *expr, r is Enum),
            r is Plain ==> plain_as(*old(self), *expr),
    )]
    pub(super) fn typed(&mut self, expr: &Part) -> Typed {
        let expr = if matches!(
            expr.is,
            reading::Kind::If(_) | reading::Kind::Call(_) | reading::Kind::Deep(..)
        ) {
            typed_by(expr)
        } else {
            expr
        };
        match &expr.is {
            reading::Kind::Text(_) => Typed::Text,
            reading::Kind::Regex(_)
            | reading::Kind::Int(_)
            | reading::Kind::Real(_)
            | reading::Kind::Duration(_)
            | reading::Kind::Bool(_) => Typed::Plain,
            // A number past what the pages have, which has no parts.
            reading::Kind::Broken(parts) if parts.is_empty() => Typed::Plain,
            reading::Kind::Field(_) | reading::Kind::Column(..) => self.typed_field(expr),
            reading::Kind::Each(_, path) => {
                let path = itself(path);
                match path.is {
                    reading::Kind::Field(_) => self.typed_field(path),
                    _ => Typed::Text,
                }
            }
            reading::Kind::Variable(name) => self.typed_placeholder(name),
            reading::Kind::Call(call) => typed_call(call.name.as_str()),
            reading::Kind::Count(_)
            | reading::Kind::Math(..)
            | reading::Kind::Minus(_)
            | reading::Kind::Bound(_)
            | reading::Kind::And(_)
            | reading::Kind::Or(_)
            | reading::Kind::Not(_)
            | reading::Kind::Compare(..)
            | reading::Kind::In(..)
            | reading::Kind::Deep(_, Gives::Plain) => Typed::Plain,
            _ => Typed::Text,
        }
    }

    /// The type of a stage's column: that of a window's bounds is plain, any other is
    /// what the stage of that name says of it, and text where it says none.
    #[verus_spec(r =>
        ensures
            r == column_type(*self.stages, stage@, written_as(all_said(path.steps@))),
    )]
    fn typed_column(&self, stage: &str, path: &fields::Path) -> Typed {
        let name = fields::written(&path.steps);
        let name = name.as_str();
        if name == "window_start" || name == "window_end" {
            return Typed::Plain;
        }
        match self.stages.get(stage) {
            Some(s) => match s.columns.get(name) {
                Some(typed) => *typed,
                None => Typed::Text,
            },
            None => Typed::Text,
        }
    }

    /// The type of a field, or of a column of a data table.
    #[verus_spec(r =>
        requires
            expr.is is Field || expr.is is Column,
        ensures
            *final(self) == *old(self),
            typed_as(*old(self), *expr, r is Enum),
            r is Plain ==> plain_as(*old(self), *expr),
    )]
    fn typed_field(&mut self, expr: &Part) -> Typed {
        let Some((input, path)) = self.locate(expr) else {
            return Typed::Text;
        };
        if let Source::Stage(stage) = &self.inputs[input].source {
            return self.typed_column(stage.as_str(), &path);
        }
        match path.zero {
            Zero::Int | Zero::Real | Zero::Bool | Zero::Message => Typed::Plain,
            Zero::Enum(names) | Zero::EnumOpen(names) => Typed::Enum(names),
            Zero::Text | Zero::Open(_) => Typed::Text,
        }
    }

    /// The case an equality of two values ignores, where it may ignore one: none
    /// where a side is an enum, which is its value, whatever the letters of its
    /// name, or has no letters.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            !nocase && !old(self).search ==> r is None,
            old(self).profile.says().language == "yaral"@ ==> goes_between(*old(self), r, *left, *right, nocase),
    )]
    pub(super) fn case_between(
        &mut self,
        nocase: bool,
        left: &Part,
        right: &Part,
    ) -> Option<Choice<Case>> {
        // Letter case is kept.
        if !nocase && !self.search {
            return None;
        }
        let types = (self.typed(left), self.typed(right));
        proof! {
            assert(typed_as(*old(self), *left, types.0 is Enum));
            assert(typed_as(*old(self), *right, types.1 is Enum));
        }
        if !matches!(types, (Typed::Text, Typed::Text)) {
            return None;
        }
        let literal = string_of(right);
        match &literal {
            Some(text) => self.case_of(nocase, Some(text.as_str())),
            None => self.case_of(nocase, None),
        }
    }

    /// The case that a comparison of a value with a pattern ignores.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            old(self).profile.says().language == "yaral"@ ==> exists|found: bool| #[trigger]
                typed_as(*old(self), *of, found) && if found { r is None } else { goes_by(r, None, old(self).search, nocase) },
    )]
    pub(super) fn case_beside(&mut self, nocase: bool, of: &Part) -> Option<Choice<Case>> {
        let typed = self.typed(of);
        proof! { assert(typed_as(*old(self), *of, typed is Enum)); }
        match typed {
            Typed::Enum(_) => None,
            _ => self.case_of(nocase, None),
        }
    }

    /// A key that Search may put in lower case: a match variable, and what
    /// joins two events.
    #[verus_spec(r =>
        ensures
            self.profile.says().language == "yaral"@ ==> forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, r, s, v)]
                worth(w, key, s, v) && keeps_case(*self, w) ==> worth(w, r, s, v),
            !self.search || !(of is Text) ==> r == key,
            self.search && of is Text && self.profile.says().language == "yaral"@ ==> forall|
                x: means::Term,
            | #[trigger] says_term(r.formal(), x) ==> either_case(x, key),
    )]
    pub(super) fn search_key(&self, key: Term, of: Typed, at: ByteSpan) -> Term {
        if !self.search || !matches!(of, Typed::Text) {
            return key;
        }
        let same = key.again();
        proof_decl! { let ghost twin = same; }
        let small = in_simple_lower_case(same);
        proof_decl! { let ghost unplaced = small; }
        let lower = small.at(at, &[]);
        proof_decl! { let ghost (bare, low, given) = (key.formal(), lower.formal(), key); }
        let why = self.profile.unknown("search_case");
        let either = Term::open(&why, key, lower);
        proof_decl! { let ghost open = either.formal(); }
        let r = either.at(at, &[]);
        proof! {
            if self.profile.says().language == "yaral"@ {
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, r, s, v)]
                    worth(w, key, s, v) && keeps_case(*self, w) implies worth(w, r, s, v) by {
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
                        lemma_dressed_term(r.formal(), open, x);
                        assert(x matches means::Term::Open(of) && term_opens(of, why, bare, low));
                        let of = x->Open_0;
                        assert(why.name() == "yaral:search_case"@) by {
                            reveal_strlit("yaral");
                            reveal_strlit("search_case");
                            reveal_strlit("yaral:search_case");
                            assert("yaral"@ + seq![':'] + "search_case"@ =~= "yaral:search_case"@);
                        }
                        assert(says_term(bare, of.candidates->0[0]));
                        lemma_open_term_taken(w, of, s, v);
                    }
                }
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies either_case(
                    x,
                    given,
                ) by {
                    lemma_dressed_term(r.formal(), open, x);
                    assert(x matches means::Term::Open(of) && term_opens(of, why, bare, low));
                    let of = x->Open_0;
                    assert(why.name() == "yaral:search_case"@) by {
                        reveal_strlit("yaral");
                        reveal_strlit("search_case");
                        reveal_strlit("yaral:search_case");
                        assert("yaral"@ + seq![':'] + "search_case"@ =~= "yaral:search_case"@);
                    }
                    let second = of.candidates->0[1];
                    assert(says_term(low, second));
                    lemma_dressed_term(low, unplaced.formal(), second);
                    assert forall|w: World, s: Scope, v: Value| #[trigger]
                        worth(w, given, s, v) implies gives(w, second, s, in_lower(v)) by {
                        assert(worth(w, twin, s, v));
                        assert(worth(w, unplaced, s, per_text(v, |t: Text| Value::Str(unicode_lower(t, false)))));
                        assert(per_text(v, |t: Text| Value::Str(unicode_lower(t, false))) == in_lower(v));
                    }
                }
            }
        }
        r
    }

    /// The type of what a placeholder or an outcome variable holds.
    #[verus_spec(r =>
        ensures
            r is Enum == holds_enum(*self, name@),
            r is Plain == holds_plain(*self, name@),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus does not read let chains")
    )]
    pub(super) fn typed_placeholder(&self, name: &str) -> Typed {
        if let Some(found) = self.placeholders.get(name) {
            if let Some(typed) = found.typed {
                return typed;
            }
        }
        match self.defined.get(name) {
            Some(typed) => *typed,
            None => Typed::Text,
        }
    }
}

/// The part of a value that has its type: what `if`, `min` and the like give has
/// the type of what they read.
#[verus_spec(r =>
    ensures
        ({
            let of = source_of(*expr);
            ||| of.is is Deep
            ||| of.is matches reading::Kind::Call(call) && passes_on(call.name@)
            ||| *r == of
            ||| r.is is Each && source_of(*r) == of
        }),
)]
fn typed_by(expr: &Part) -> &Part {
    proof_decl! { let ghost whole = *expr; }
    let mut expr = expr;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            source_of(whole) == source_of(*expr) || (source_of(whole).is matches reading::Kind::Call(call)
                && passes_on(call.name@)),
        ensures
            source_of(*expr) == *expr || expr.is is Each && source_of(*expr) == source_of(whole) || (source_of(whole).is matches reading::Kind::Call(call)
                && passes_on(call.name@)),
        decreases *expr,
    ))]
    loop {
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
            _ => None,
        };
        match inner {
            Some(inner) => expr = inner,
            None => break,
        }
    }
    // Past the reader's depth, it says what the chain ends in.
    match &expr.is {
        reading::Kind::Deep(_, Gives::Part(part)) => part,
        _ => expr,
    }
}

/// The type of what a function gives.
#[verus_spec(r =>
    ensures
        !(r is Enum),
        r is Plain ==> gives_no_letters(name@) || is_aggregate(name@),
)]
fn typed_call(name: &str) -> Typed {
    let plain = of_math(name)
        || aggregates(name)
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

/// Whether a function is an aggregate: one of `aggs::AGGREGATES`.
#[verus_spec(r =>
    ensures
        r == is_aggregate(name@),
)]
pub(super) fn aggregates(name: &str) -> bool {
    name == "array"
        || name == "array_distinct"
        || name == "avg"
        || name == "count"
        || name == "count_distinct"
        || name == "earliest"
        || name == "latest"
        || name == "max"
        || name == "min"
        || name == "stddev"
        || name == "sum"
        || name == "window.avg"
        || name == "window.first"
        || name == "window.last"
        || name == "window.median"
        || name == "window.range"
        || name == "window.stddev"
        || name == "window.variance"
}

/// Whether a name starts with `math.`.
#[verus_spec(r =>
    ensures
        r == is_math(name@),
)]
fn of_math(name: &str) -> bool {
    let all = characters(name);
    let r = all.len() >= 5
        && all[0] == 'm'
        && all[1] == 'a'
        && all[2] == 't'
        && all[3] == 'h'
        && all[4] == '.';
    proof! {
        reveal_strlit("math.");
        if r {
            assert(name@.take(5) =~= "math."@);
        } else if name@.len() >= 5 {
            assert(name@.take(5)[0] == name@[0] && name@.take(5)[1] == name@[1] && name@.take(5)[2]
                == name@[2] && name@.take(5)[3] == name@[3] && name@.take(5)[4] == name@[4]);
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::super::aggs::AGGREGATES;
    use super::{aggregates, of_math, typed_by};
    use opentide_core::ByteSpan;
    use opentide_yaral::reading::{Argument, Call, Kind, Part};

    fn part(is: Kind) -> Part {
        let at = ByteSpan { start: 0, end: 0 };
        Part { at, is }
    }

    fn call(name: &str, args: &[i64]) -> Part {
        let args = args.iter().map(|n| Argument {
            at: ByteSpan { start: 0, end: 0 },
            name: None,
            value: Some(part(Kind::Int(*n))),
            value_at: None,
        });
        part(Kind::Call(Call {
            name: name.to_owned(),
            args: args.collect(),
            nocase: false,
        }))
    }

    /// The least and the greatest have the type of their first argument, the first and
    /// the last of a window that of their second, and without it that of the call.
    #[test]
    fn what_gives_its_argument_has_its_type() {
        for (name, args, at) in [
            ("min", &[7, 8][..], Some(7)),
            ("max", &[7, 8], Some(7)),
            ("window.first", &[7, 8], Some(8)),
            ("window.last", &[7, 8], Some(8)),
            ("min", &[], None),
            ("window.last", &[7], None),
            ("sum", &[7, 8], None),
        ] {
            let whole = call(name, args);
            let of = at.map_or_else(|| whole.clone(), |n| part(Kind::Int(n)));
            assert_eq!(*typed_by(&whole), of, "{name}");
            let test = part(Kind::Bool(true));
            let chosen = part(Kind::If(vec![test, whole]));
            assert_eq!(*typed_by(&chosen), of, "if of {name}");
        }
    }

    /// Each aggregate is one here too, and here are no more of them.
    #[test]
    fn the_aggregates_are_those_of_the_lowering() {
        assert!(AGGREGATES.iter().all(|name| aggregates(name)));
        assert_eq!(AGGREGATES.len(), 18);
        assert!(!aggregates("window.last_seen") && !aggregates("math.min"));
    }

    #[test]
    fn a_function_of_math_starts_with_math() {
        assert!(of_math("math.round") && of_math("math."));
        assert!(!of_math("math") && !of_math("maths.x") && !of_math("strings.math."));
    }
}
