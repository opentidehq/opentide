//! What is known of a value's type before it is lowered, and which letter case
//! a comparison of it ignores.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
use opentide_mir::Kind;
use opentide_mir::spelled::{characters, folds_as_ascii, has_case};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::simple_fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_yaral::reading::{self, Call, Gives, Part};
use vstd::prelude::*;

use super::Lowering;
use super::aggs::AGGREGATES;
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
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Json, Term, copy, under};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, open_json};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_option;
#[cfg(verus_keep_ghost)]
use crate::told::second;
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

/// What a part is that the lowering says has no letters: a field that is a
/// number, a boolean or a message in the schema, a variable that holds one
/// ([`holds_plain`]), or a literal of one, a count or a number that no page has.
/// Of what [`typed_as`] leaves out this says nothing either.
pub(super) open spec fn plain_as(l: Lowering, part: Part) -> bool {
    match part.is {
        reading::Kind::Field(path) => of_stage(l, path) || located(l, path) is Some && is_plain(
            read_typing(l, path),
        ),
        reading::Kind::Column(table, _) => input_of(l, "%"@ + table@) matches Some(i)
            && l.inputs@[i].source is Stage,
        reading::Kind::Variable(name) => holds_plain(l, name@),
        reading::Kind::Text(_) | reading::Kind::List(_) => false,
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
/// A column of a stage or of a data table, `if`, `any` of a path, a call and
/// what is too deep are left out, and no other part is an enum.
pub(super) open spec fn typed_as(l: Lowering, part: Part, found: bool) -> bool {
    match part.is {
        reading::Kind::Field(path) => located(l, path) is None && !found || of_stage(l, path)
            || enum_as(found, read_typing(l, path), keyed(path.steps@)),
        reading::Kind::Column(table, _) => input_of(l, "%"@ + table@) matches Some(i)
            && l.inputs@[i].source is Stage || !found,
        reading::Kind::Variable(name) => found == holds_enum(l, name@),
        reading::Kind::If(_)
        | reading::Kind::Call(_)
        | reading::Kind::Deep(_, _)
        | reading::Kind::Each(_, _) => true,
        _ => !found,
    }
}

} // verus!

/// One argument of a call.
// unproved(pending #5246)
fn argument(call: &Call, n: usize) -> Option<&Part> {
    arguments(call).into_iter().nth(n).map(|(_, a)| a)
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

/// Puts a case on the tests of a filled row that take one: those it is made
/// of, and not those inside its values. A test that says itself which case it
/// ignores keeps it.
pub(super) fn put_case(of: Json, case: &Json) -> Json {
    let exact = matches!(under(&of, "case").map(|c| &c.kind), Some(Kind::Str(s)) if s == "exact");
    let Json { at, kind } = of;
    let kind = match kind {
        Kind::Object(members) => Kind::Object(
            members
                .into_iter()
                .map(|(key, value)| {
                    let value = match key.as_str() {
                        "case" if exact => copy(case),
                        "all" | "any" | "not" | "where" => put_case(value, case),
                        _ => value,
                    };
                    (key, value)
                })
                .collect(),
        ),
        Kind::List(items) => {
            Kind::List(items.into_iter().map(|item| put_case(item, case)).collect())
        }
        other => other,
    };
    Json { at, kind }
}

/// The text behind the `(?i)` a pattern starts with, where it does.
#[verus_spec(r =>
    ensures
        r is Some == "(?i)"@.is_prefix_of(pattern@),
        r matches Some(rest) ==> rest@ == pattern@.skip(4),
)]
pub(super) fn behind_flag(pattern: &str) -> Option<&str> {
    proof! { reveal_strlit("(?i)"); }
    let len = pattern.unicode_len();
    let flagged = len >= 4
        && pattern.get_char(0) == '('
        && pattern.get_char(1) == '?'
        && pattern.get_char(2) == 'i'
        && pattern.get_char(3) == ')';
    if flagged {
        proof! { assert("(?i)"@ =~= pattern@.subrange(0, 4)); }
        Some(pattern.substring_char(4, len))
    } else {
        proof! {
            if "(?i)"@.is_prefix_of(pattern@) {
                let start = pattern@.subrange(0, 4);
                assert(start[0] == '(' && start[1] == '?' && start[2] == 'i' && start[3] == ')');
            }
        }
        None
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// A pattern without the `(?i)` it may start with, and the case it ignores.
    // unproved(pending #5246)
    #[verus_verify(external)]
    pub(super) fn case_of_pattern<'p>(
        &self,
        pattern: &'p str,
        nocase: bool,
    ) -> (&'p str, Choice<Case>) {
        if let Some(rest) = behind_flag(pattern) {
            return (rest, Choice::of(Case::Simple));
        }
        (
            pattern,
            self.case_of_letters(pattern, nocase)
                .unwrap_or_else(|| Choice::of(Case::Exact)),
        )
    }

    /// The case that a search for a pattern in a text ignores: none where the pattern
    /// has no letters.
    #[verus_spec(r =>
        ensures
            without_letters(pattern@) ==> r is None,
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

impl Lowering<'_, '_> {
    /// The type of a value, or none where it is that of a variable whose type
    /// is not found yet.
    // unproved(pending #5246)
    pub(super) fn typed_so_far(&mut self, expr: &Part) -> Option<Typed> {
        if let reading::Kind::Variable(name) = &typed_by(expr).is
            && self
                .placeholders
                .get(name)
                .is_some_and(|found| found.typed.is_none())
        {
            return None;
        }
        Some(self.typed(expr))
    }

    /// The type of a value: an enum where the schema or the query says that it
    /// is one ([`typed_as`]). Of `if`, a call and what is past the reader's
    /// depth nothing is proved.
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

    /// The type of a stage's column.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    fn typed_column(&self, stage: &str, path: &fields::Path) -> Typed {
        let name = fields::written(&path.steps);
        if matches!(name.as_str(), "window_start" | "window_end") {
            return Typed::Plain;
        }
        self.stages
            .get(stage)
            .and_then(|s| s.columns.get(&name))
            .copied()
            .unwrap_or(Typed::Text)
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
            Zero::Text | Zero::Open => Typed::Text,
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
// unproved(pending #5246)
#[verus_verify(external_body)]
fn typed_by(expr: &Part) -> &Part {
    let mut expr = expr;
    loop {
        let inner = match &expr.is {
            reading::Kind::If(parts) => parts.get(1),
            reading::Kind::Call(call) => match call.name.as_str() {
                "min" | "max" => argument(call, 0),
                "window.first" | "window.last" => argument(call, 1),
                _ => None,
            },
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
// unproved(pending #5246)
#[verus_verify(external_body)]
fn typed_call(name: &str) -> Typed {
    let plain = name.starts_with("math.")
        || AGGREGATES.contains(&name)
        || matches!(
            name,
            "arrays.length"
                | "arrays.size"
                | "arrays.index_to_int"
                | "arrays.index_to_float"
                | "arrays.max"
                | "arrays.min"
                | "cast.as_int"
                | "cast.as_float"
                | "cast.as_uint"
                | "cast.as_bool"
                | "strings.length"
                | "strings.count_substrings"
                | "timestamp.get_date"
                | "timestamp.get_day_of_week"
                | "timestamp.get_hour"
                | "timestamp.get_minute"
                | "timestamp.get_week"
                | "timestamp.as_unix_seconds"
                | "timestamp.current_seconds"
                | "timestamp.now"
        );
    if plain { Typed::Plain } else { Typed::Text }
}
