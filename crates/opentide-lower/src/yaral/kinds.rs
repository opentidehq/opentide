//! What is known of a value's type before it is lowered, and which letter case
//! a comparison of it ignores.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_core::ByteSpan;
use opentide_mir::Kind;
use opentide_yaral::ast::{Expr, FieldRef, FunctionCall};

use super::Lowering;
use super::aggs::AGGREGATES;
use super::expr::unparen;
use super::fields::{self, Source, Zero};
use super::funcs::{arguments, call_name, string_of};
use super::query::bare_variable;
use crate::form::{Choice, Json, Term, copy, under};
use crate::words::Case;

/// A value's type, as far as the query and the catalogue say it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Typed {
    /// Text, or something nobody says is not.
    Text,
    /// A number, a boolean, a time or a message: it has no letters.
    Plain,
    /// An enum, which compares by its value.
    Enum(&'static [String]),
}

/// One argument of a call.
fn argument(call: &FunctionCall, n: usize) -> Option<Expr> {
    arguments(call).into_iter().nth(n).map(|(_, a)| a)
}

/// Whether some letter of a text has another case.
fn cased(text: &str) -> bool {
    text.chars()
        .any(|c| c.is_alphabetic() && (!c.is_ascii() || c.is_ascii_alphabetic()))
}

/// Whether a text's letters fold alike in ASCII and in Unicode: of the letters
/// A to Z only K and S have a partner outside ASCII (the Kelvin sign and the
/// long s).
fn folds_alike(text: &str) -> bool {
    text.is_ascii() && !text.contains(['k', 'K', 's', 'S'])
}

/// The same of a pattern: a class of digits or of white space has no case.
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

impl Lowering<'_, '_> {
    /// A pattern without the `(?i)` it may start with, and the case it ignores.
    pub(super) fn case_of_pattern<'p>(
        &self,
        pattern: &'p str,
        nocase: bool,
    ) -> (&'p str, Choice<Case>) {
        if let Some(rest) = pattern.strip_prefix("(?i)") {
            return (rest, Choice::of(Case::Simple));
        }
        let case = if pattern_cased(pattern) {
            self.case_of(nocase, None)
        } else {
            None
        };
        (pattern, case.unwrap_or_else(|| Choice::of(Case::Exact)))
    }

    /// The type of a value.
    pub(super) fn typed(&mut self, expr: &Expr) -> Typed {
        let mut expr = unparen(expr.clone());
        // What these give has the type of what they read.
        loop {
            let inner = match &expr {
                Expr::IfExpr(choice) => choice.exprs().nth(1),
                Expr::FunctionCall(call) => match call_name(call).as_str() {
                    "min" | "max" => argument(call, 0),
                    "window.first" | "window.last" => argument(call, 1),
                    _ => None,
                },
                _ => None,
            };
            match inner {
                Some(inner) => expr = unparen(inner),
                None => break,
            }
        }
        match &expr {
            Expr::Literal(l) => {
                if l.string_token().is_some() || l.raw_string_token().is_some() {
                    Typed::Text
                } else {
                    Typed::Plain
                }
            }
            Expr::UdmField(_) | Expr::BareField(_) | Expr::DataTableColumn(_) => {
                self.typed_field(&expr)
            }
            Expr::QuantifiedField(quantified) => match quantified.field() {
                Some(FieldRef::UdmField(f)) => self.typed_field(&Expr::UdmField(f)),
                Some(FieldRef::BareField(f)) => self.typed_field(&Expr::BareField(f)),
                _ => Typed::Text,
            },
            Expr::Variable(_) => {
                bare_variable(&expr).map_or(Typed::Text, |name| self.typed_placeholder(&name))
            }
            Expr::FunctionCall(call) => typed_call(&call_name(call)),
            Expr::CountRef(_)
            | Expr::BinaryExpr(_)
            | Expr::UnaryExpr(_)
            | Expr::WindowBound(_)
            | Expr::AndExpr(_)
            | Expr::OrExpr(_)
            | Expr::NotExpr(_)
            | Expr::Comparison(_)
            | Expr::InExpr(_) => Typed::Plain,
            _ => Typed::Text,
        }
    }

    fn typed_field(&mut self, expr: &Expr) -> Typed {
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
        match path.zero {
            Zero::Int | Zero::Real | Zero::Bool | Zero::Message => Typed::Plain,
            Zero::Enum(names) | Zero::EnumOpen(names) => Typed::Enum(names),
            Zero::Text | Zero::Open => Typed::Text,
        }
    }

    /// The case an equality of two values ignores, where it may ignore one.
    pub(super) fn case_between(
        &mut self,
        nocase: bool,
        left: &Expr,
        right: &Expr,
    ) -> Option<Choice<Case>> {
        let literal = string_of(right);
        match (self.typed(left), self.typed(right)) {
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

    /// The case a comparison with a text ignores. `with` is that text, where
    /// the query writes it.
    pub(super) fn case_of(&self, nocase: bool, with: Option<&str>) -> Option<Choice<Case>> {
        if with.is_some_and(|text| !cased(text)) {
            return None;
        }
        if nocase {
            Some(if with.is_some_and(folds_alike) {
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

/// The type of what a function gives.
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
