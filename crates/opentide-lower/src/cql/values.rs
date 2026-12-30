//! The functions that compute one value of each row.
//!
//! `None` from any of these is a call this crate does not lower as written: the
//! caller makes its box. A function is lowered only where the core expression
//! gives the vendor's answer for every input the documentation speaks of.
//!
//! Verus: pending #5245

use crate::form::{Term, Why};
use crate::profile::Lowers;

use super::call::names_in_backticks;
use super::expr::Ty;
use super::texts::{chosen_if, coalesced};
use super::{Columns, Lowerer};
use opentide_cql::reading::{Arg, Call, Kind};

/// Whether only `field` and `as` are written. A parameter given twice is the vendor's
/// before this is asked ([`gives_a_parameter_twice`]).
fn of_fields(call: &Call) -> bool {
    call.args
        .iter()
        .all(|(name, _)| name == "field" || name == "as")
}

/// Whether a parameter is given twice. No page lets one repeat, so
/// `crypto:md5(field=a, field=b)` is the vendor's, and a list is written
/// `field=[a, b]` (review (a) of #5727, R5).
fn gives_a_parameter_twice(call: &Call) -> bool {
    call.args
        .iter()
        .enumerate()
        .any(|(i, (name, _))| call.args.iter().skip(i + 1).any(|(other, _)| other == name))
}

/// What is known of a call's value before there is a row: a number where the function's
/// name says so, else nothing (`call_kind` of the meaning). A call that is the vendor's is
/// of that type too.
pub(super) fn kind_of(name: &str) -> Ty {
    let number = (name.len() > 5 && name.starts_with("math:"))
        || matches!(
            name,
            "time:year"
                | "time:month"
                | "time:dayOfMonth"
                | "time:hour"
                | "time:minute"
                | "time:second"
                | "time:millisecond"
                | "time:dayOfWeek"
                | "time:dayOfYear"
                | "time:weekOfYear"
                | "length"
                | "text:length"
                | "text:positionOf"
                | "text:editDistance"
                | "hash"
                | "parseInt"
                | "round"
                | "parseTimestamp"
                | "duration"
                | "array:length"
                | "shannonEntropy"
                | "geography:distance"
                | "now"
                | "start"
                | "end"
        );
    if number { Ty::Num } else { Ty::Any }
}

/// What a part of the functions says of a call.
pub(super) enum Claim {
    /// The call is not of a function of the part.
    Other,
    /// It is, and the value it gives, or `None` for a call that is not lowered as written.
    Mine(Option<(Term, Ty)>),
}

impl Lowerer<'_> {
    /// The value a call gives. The functions of the parts have a method each:
    /// [`Self::edited`] (texts cut, decoded and replaced), [`Self::numbered`] (numbers and
    /// formats) and [`Self::timed`] (times).
    pub(super) fn function_value(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        // `as` names the column. What is no name may be a query of its own, and
        // a value would leave it out.
        if call.stray
            || call
                .get("as")
                .is_some_and(|name| name.literal().is_none_or(|n| n.is_empty()))
        {
            return None;
        }
        self.profile.row("function", &call.name)?;
        // The pages have no function that takes a parameter twice or a field in backticks:
        // the call is the vendor's (review (a) of #5727, R5 and R6).
        // A filter gives no value: its box keeps rows and writes no column.
        if names_in_backticks(call) || gives_a_parameter_twice(call) {
            if call
                .function()
                .is_some_and(|f| f.kind.iter().any(|kind| kind == "filter"))
            {
                return None;
            }
            return Some((self.boxed_value(call, cols), kind_of(&call.name)));
        }
        if let Claim::Mine(made) = self.edited(call, cols) {
            return made;
        }
        if let Claim::Mine(made) = self.numbered(call, cols) {
            return made;
        }
        if let Claim::Mine(made) = self.timed(call, cols) {
            return made;
        }
        if self.by_row(call) {
            return self.row_value(call, cols);
        }
        let (term, ty) = match call.name.as_str() {
            "if" => self.if_value(call, cols)?,
            "coalesce" => self.coalesce(call, cols)?,
            "concat" => self.concat(call, cols)?,
            "array:length" => self.array_length(call, cols)?,
            "concatArray" => self.concat_array(call, cols)?,
            // What a call gives is of no known type but where the function's name says a
            // number (`call_kind`): a text that a function makes is a value like a field's.
            "getField" => {
                if !call.only(&["source", "as"]) {
                    return None;
                }
                let boxed = self.boxed_value(call, cols);
                (self.get_field(call, cols, boxed), Ty::Any)
            }
            "lower" | "upper" => {
                if !call.only(&["field", "as"]) {
                    return None;
                }
                let boxed = self.boxed_value(call, cols);
                (self.lower(call, call.name == "upper", cols, boxed), Ty::Any)
            }
            "crypto:md5" | "crypto:sha1" | "crypto:sha256" => {
                if !of_fields(call) {
                    return None;
                }
                let boxed = self.boxed_value(call, cols);
                (self.digest(call, cols, boxed), Ty::Any)
            }
            _ => return None,
        };
        Some((self.at(term, call.at), ty))
    }

    /// Whether the profile writes the function as one expression.
    pub(super) fn by_row(&self, call: &Call) -> bool {
        self.profile
            .row("function", &call.name)
            .is_some_and(|row| matches!(row.lowers, Lowers::Term(_)))
    }

    /// A value made of a call, at the call's place.
    pub(super) fn placed(&self, made: Option<(Term, Ty)>, call: &Call) -> Option<(Term, Ty)> {
        made.map(|(term, ty)| (self.at(term, call.at), ty))
    }

    /// An argument that names a field, or is an expression.
    pub(super) fn field_or_value(&mut self, value: &Arg, cols: &Columns, parameter: &str) -> Term {
        let named = matches!(parameter, "field" | "string");
        match (named, value.literal()) {
            (true, Some(name)) => self.read(&name, cols, value.at).0,
            _ => self.arg_value(value, cols).0,
        }
    }

    /// The value of a parameter that names a field, or is an expression.
    pub(super) fn input(&mut self, call: &Call, cols: &Columns, parameter: &str) -> Option<Term> {
        let value = call.get(parameter)?.clone();
        Some(self.field_or_value(&value, cols, parameter))
    }

    fn if_value(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["condition", "then", "else", "as"]) {
            return None;
        }
        let condition = call.get("condition")?.expr()?.clone();
        let then = call.get("then")?.clone();
        let otherwise = call.get("else")?.clone();
        let test = self.predicate(&condition, cols);
        let then = self.arg_value(&then, cols).0;
        let otherwise = self.arg_value(&otherwise, cols).0;
        Some((chosen_if(test, then, otherwise), Ty::Any))
    }

    fn coalesce(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if call
            .args
            .iter()
            .any(|(name, _)| !matches!(name.as_str(), "expressions" | "as" | "ignoreEmpty"))
        {
            return None;
        }
        let ignore = call.flag("ignoreEmpty", true)?;
        let parts = call.all("expressions");
        if parts.is_empty() {
            return None;
        }
        let terms = parts.iter().map(|p| self.arg_value(p, cols).0).collect();
        Some((coalesced(terms, ignore), Ty::Any))
    }

    fn concat(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !of_fields(call) {
            return None;
        }
        let boxed = self.boxed_value(call, cols);
        Some((self.concatenated(call, cols, boxed), Ty::Any))
    }

    /// The box of a call, for where its value is not said.
    fn boxed_value(&mut self, call: &Call, cols: &Columns) -> Term {
        let of = self.signature_box(call, Why::Unsupported, cols);
        self.at(Term::boxed(of), call.at)
    }
}

/// Whether an argument is a field or a literal, which may be written twice:
/// a call in a call would double with each level.
pub(super) fn simple(arg: &Arg) -> bool {
    matches!(
        arg.expr().map(|e| &e.is),
        Some(Kind::Text(_) | Kind::Number(_) | Kind::Bool(..) | Kind::Name(_))
    )
}

/// The text a regular expression matches, where it matches only one.
pub(super) fn plain_pattern(of: &str) -> Option<String> {
    let mut out = String::new();
    let mut chars = of.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next()? {
                't' => out.push('\t'),
                'n' => out.push('\n'),
                other if other.is_ascii_punctuation() => out.push(other),
                _ => return None,
            },
            '.' | '*' | '+' | '?' | '(' | ')' | '[' | ']' | '{' | '}' | '|' | '^' | '$' => {
                return None;
            }
            other => out.push(other),
        }
    }
    (!out.is_empty()).then_some(out)
}
