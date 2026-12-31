//! What is known of a value's type before it is lowered, and which letter case
//! a comparison of it ignores.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
use opentide_mir::Kind;
use opentide_yaral::reading::{self, Call, Gives, Part};
use vstd::prelude::*;

use super::Lowering;
use super::aggs::AGGREGATES;
use super::expr::itself;
use super::fields::{self, Source, Zero};
#[cfg(verus_keep_ghost)]
use super::fields::{enum_as, keyed};
#[cfg(verus_keep_ghost)]
use super::fits::{input_of, located, read_typing};
use super::funcs::{arguments, string_of};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Json, Term, copy, under};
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
// unproved(pending #5246)
#[verus_verify(external_body)]
fn cased(text: &str) -> bool {
    text.chars()
        .any(|c| c.is_alphabetic() && (!c.is_ascii() || c.is_ascii_alphabetic()))
}

/// Whether a text's letters fold alike in ASCII and in Unicode: of the letters
/// A to Z only K and S have a partner outside ASCII (the Kelvin sign and the
/// long s).
// unproved(pending #5246)
#[verus_verify(external_body)]
fn folds_alike(text: &str) -> bool {
    text.is_ascii() && !text.contains(['k', 'K', 's', 'S'])
}

/// The same of a pattern: a class of digits or of white space has no case.
// unproved(pending #5246)
#[verus_verify(external_body)]
fn pattern_cased(pattern: &str) -> bool {
    let mut chars = pattern.chars();
    while let Some(c) = chars.next() {
        let plain = match c {
            '\\' => chars
                .next()
                .is_none_or(|c| "dDsSbBAznrtfv".contains(c) || !c.is_alphabetic()),
            c => !c.is_alphabetic(),
        };
        if !plain {
            return true;
        }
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
fn behind_flag(pattern: &str) -> Option<&str> {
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
    #[verus_spec(r =>
        ensures
            !"(?i)"@.is_prefix_of(pattern@) ==> r.0@ == pattern@,
            !"(?i)"@.is_prefix_of(pattern@) && !nocase && !self.search ==> r.1.formal()
                == Case::Exact.formal(),
    )]
    pub(super) fn case_of_pattern<'p>(
        &self,
        pattern: &'p str,
        nocase: bool,
    ) -> (&'p str, Choice<Case>) {
        if let Some(rest) = behind_flag(pattern) {
            return (rest, Choice::of(Case::Simple));
        }
        let case = if pattern_cased(pattern) {
            self.case_of(nocase, None)
        } else {
            None
        };
        let case = match case {
            Some(case) => case,
            None => Choice::of(Case::Exact),
        };
        (pattern, case)
    }

    /// The case a comparison with a text ignores. `with` is that text, where
    /// the query writes it.
    #[verus_spec(r =>
        ensures
            !nocase && !self.search ==> r is None,
    )]
    pub(super) fn case_of(&self, nocase: bool, with: Option<&str>) -> Option<Choice<Case>> {
        let letters = match with {
            Some(text) => cased(text),
            None => true,
        };
        if !letters {
            return None;
        }
        if nocase {
            let alike = match with {
                Some(text) => folds_alike(text),
                None => false,
            };
            Some(if alike {
                Choice::of(Case::Ascii)
            } else {
                Choice::open(
                    &self.profile.unknown("case_folding"),
                    Case::Ascii,
                    Case::Simple,
                )
            })
        } else if self.search {
            Some(Choice::open(
                &self.profile.unknown("search_case"),
                Case::Exact,
                Case::Simple,
            ))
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

    /// The case an equality of two values ignores, where it may ignore one.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            !nocase && !old(self).search ==> r is None,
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
        self.case_ignored(nocase, types, right)
    }

    /// The same where the query or a search's setting ignores case.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    fn case_ignored(
        &self,
        nocase: bool,
        types: (Typed, Typed),
        right: &Part,
    ) -> Option<Choice<Case>> {
        let literal = string_of(right);
        match types {
            (Typed::Plain, _) | (_, Typed::Plain) => return None,
            // An enum is its value, whatever the letters of its name.
            (Typed::Enum(_), Typed::Enum(_)) => return None,
            (Typed::Enum(names), _) | (_, Typed::Enum(names))
                if literal.as_ref().is_some_and(|l| names.contains(l)) =>
            {
                return None;
            }
            _ => {}
        }
        self.case_of(nocase, literal.as_deref())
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
