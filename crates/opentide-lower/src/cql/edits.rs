//! The functions that cut, decode and replace the text of a value: `replace()`,
//! `text:substring()`, `text:trim()`, `base64Decode()`, `parseHexString()`,
//! `splitString()` with an `index`, and, as rows, `length()`, `text:length()` and
//! `urlDecode()`.
//!
//! `None` is a call this crate does not lower as written, as in `values`.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;

use crate::form::{Constant, Op, Predicate, Term};
use crate::words::{Case, Dialect, Span, Truth};

use super::expr::Ty;
use super::filter::{regexp, text_test};
use super::values::Claim;
use super::values::plain_pattern;
use super::{Columns, Lowerer};
use opentide_cql::reading::Call;

impl Lowerer<'_> {
    /// The value of a call of the functions of this module. [`Claim::Other`] is a call that
    /// is not of them, `Mine(None)` one that is and is not lowered as written.
    pub(super) fn edited(&mut self, call: &Call, cols: &Columns) -> Claim {
        let made = match call.name.as_str() {
            "length" | "text:length" | "urlDecode" if self.by_row(call) => {
                return Claim::Mine(self.row_value(call, cols));
            }
            "replace" => self.replace(call, cols),
            "base64Decode" => self.decode(call, cols, "base64_decode"),
            "parseHexString" => self.decode(call, cols, "hex_decode"),
            "text:substring" => self.substring(call, cols),
            "text:trim" => self.trim(call, cols),
            "splitString" => self.split_part(call, cols),
            _ => return Claim::Other,
        };
        Claim::Mine(self.placed(made, call))
    }

    fn replace(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "regex", "replacement", "with", "flags", "as"]) {
            return None;
        }
        let pattern = call.literal("regex")?;
        let flags = match call.get("flags") {
            Some(flags) => flags.literal()?,
            None => "m".to_owned(),
        };
        let re = regexp(&pattern, &flags)?;
        let mut new = match call.get("replacement").or_else(|| call.get("with")) {
            Some(with) => with.literal()?,
            None => String::new(),
        };
        for (name, number) in &re.groups {
            new = new.replace(&format!("${{{name}}}"), &format!("${number}"));
        }
        let field = match call.get("field") {
            Some(field) => field.literal()?,
            None => super::filter::RAW.to_owned(),
        };
        let read = self.read(&field, cols, call.at).0;
        let what = self.at(Term::text(&re.pattern), call.at);
        let new = self.at(Term::text(&new), call.at);
        let term = Term::call("replace", vec![read, what, new])
            .with("dialect", "java")
            .with("case", self.case(re.insensitive, "regex_case"));
        let term = if re.flags.is_empty() {
            term
        } else {
            term.with("flags", re.flags)
        };
        Some((term, Ty::Str))
    }

    fn decode(&mut self, call: &Call, cols: &Columns, function: &str) -> Option<(Term, Ty)> {
        if !call.only(&["field", "charset", "as"]) {
            return None;
        }
        let value = self.input(call, cols, "field")?;
        let charset = match call.get("charset") {
            Some(charset) => charset.literal()?,
            None => "UTF-8".to_owned(),
        };
        // Those a module has: another is left to a box.
        if !matches!(
            charset.as_str(),
            "UTF-8" | "UTF-16LE" | "UTF-16BE" | "ISO-8859-1"
        ) {
            return None;
        }
        let term = Term::call(function, vec![value]).with("charset", charset.as_str());
        Some((term, Ty::Str))
    }

    /// `text:substring()` between two written places.
    fn substring(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["string", "begin", "end", "as"]) {
            return None;
        }
        let place = |of: &str, or: i64| match call.get(of) {
            Some(a) => a.literal()?.parse::<i64>().ok().filter(|n| *n >= 0),
            None => Some(or),
        };
        let begin = place("begin", 0)?;
        let end = place("end", i64::from(i32::MAX))?;
        let count = end.checked_sub(begin).filter(|n| *n >= 0)?;
        let value = self.input(call, cols, "string")?;
        let int = |of: &Self, n: i64| of.at(Term::constant(Constant::Int(n)), call.at);
        let (start, count) = (int(self, begin), int(self, count));
        let part = Term::call("substring", vec![value, start, count]).with("unit", "utf16");
        if begin == 0 {
            return Some((part, Ty::Str));
        }
        // A start past the end is invalid, and then no field is added.
        let value = self.input(call, cols, "string")?;
        let length = self.at(
            Term::call("length", vec![value]).with("unit", "utf16"),
            call.at,
        );
        let start = int(self, begin);
        let long = Predicate::test(length, Op::Ge, vec![start], Truth::False);
        let long = self.at(long, call.at);
        let part = self.at(part, call.at);
        Some((Term::choose(vec![(long, part)], None), Ty::Str))
    }

    fn trim(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "mode", "as"]) {
            return None;
        }
        let value = self.input(call, cols, "field")?;
        let mode = match call.get("mode") {
            Some(mode) => mode.literal()?.to_ascii_lowercase(),
            None => "both".to_owned(),
        };
        let side = match mode.as_str() {
            "both" => "both",
            "start" => "start",
            "end" => "end",
            _ => return None,
        };
        Some((Term::call("trim", vec![value]).with("side", side), Ty::Str))
    }

    /// `splitString()` with an `index`.
    fn split_part(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["field", "by", "index", "as"]) {
            return None;
        }
        let by = plain_pattern(&call.literal("by")?)?;
        let index: i64 = call.literal("index")?.parse().ok()?;
        let field = match call.get("field") {
            Some(field) => field.literal()?,
            None => super::filter::RAW.to_owned(),
        };
        let read = self.read(&field, cols, call.at).0;
        let by = self.at(Term::text(&by), call.at);
        let parts = self.at(Term::call("split", vec![read, by]), call.at);
        let index = self.at(Term::constant(Constant::Int(index)), call.at);
        Some((Term::call("get", vec![parts, index]), Ty::Str))
    }

    pub(super) fn matches(&self, value: Term, pattern: &str, at: ByteSpan) -> Predicate {
        let test = text_test(
            value,
            Op::Regex(Case::Exact.into(), Dialect::Java, "", Span::Part),
            vec![self.at(Term::text(pattern), at)],
            Truth::False,
        );
        self.at(test, at)
    }
}
