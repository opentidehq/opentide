//! The stages that write fields of each row: `lowercase()`,
//! `parseFixedWidth()`, the flags of a number, and the two beta functions.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;

use crate::form::{Choice, Op, Predicate, Term};

use super::args::Call;
use super::filter::RAW;
use super::{Columns, Flow, Lowerer};

/// Whether a name is one the query may write a column of: not one of the
/// event's own.
fn own(name: &str) -> bool {
    !name.is_empty() && !name.starts_with('@') && !name.contains('*')
}

impl Lowerer<'_> {
    /// The stages of this module. Whether the call is one of them; one that is
    /// not lowered as written is its box.
    pub(super) fn field_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let done = match call.name.as_str() {
            "lowercase" => self.lowercase(call, flow, at),
            "parseFixedWidth" => self.fixed_width(call, flow, at),
            "bitfield:extractFlags" => self.extract_flags(call, flow, at),
            "bitfield:extractFlagsAsArray" => self.flags_array(call, flow, at),
            "beta:param" => self.parameter_field(call, flow, at),
            "beta:repeating" => self.repeating(call, at),
            _ => return false,
        };
        if done.is_none() {
            self.box_call(call, flow, at);
        }
        true
    }

    /// Columns made from the same input row.
    fn columns(&self, flow: &mut Flow, at: ByteSpan, set: Vec<(String, Term)>) {
        for (name, _) in &set {
            flow.cols.set(name, false);
        }
        self.node(flow, at, |plan| plan.map(set));
    }

    /// The names a parameter lists, each one the query may write.
    fn own_names(&self, call: &Call, parameter: &str) -> Option<Vec<String>> {
        let names: Vec<String> = call
            .all(parameter)
            .iter()
            .map(|a| a.literal(self.query).filter(|n| own(n)))
            .collect::<Option<_>>()?;
        let twice = names
            .iter()
            .enumerate()
            .any(|(i, n)| names[..i].contains(n));
        (!names.is_empty() && !twice).then_some(names)
    }

    /// `lowercase()` of values, which is `lower()` in place. Of the names of
    /// fields, or in a named locale, it is a box.
    fn lowercase(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> Option<()> {
        if !call.only(&["field", "include"]) {
            return None;
        }
        if let Some(include) = call.get("include")
            && include.literal(self.query)? != "values"
        {
            return None;
        }
        let set = self
            .own_names(call, "field")?
            .into_iter()
            .map(|name| {
                let read = self.read(&name, &flow.cols, at).0;
                let case = Choice::open(&self.profile.unknown("unicode_case"), "simple", "ascii");
                let lower = Term::call("lower", vec![read]).with("case", case);
                (name, self.at(lower, at))
            })
            .collect();
        self.columns(flow, at, set);
        Some(())
    }

    /// `parseFixedWidth()`: each column is so many characters, one after the
    /// other. One that the text ends before is not set.
    fn fixed_width(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> Option<()> {
        if !call.only(&["columns", "field", "trim", "widths"]) {
            return None;
        }
        let names = self.own_names(call, "columns")?;
        let widths: Vec<i64> = call
            .all("widths")
            .iter()
            .map(|a| a.literal(self.query)?.parse().ok().filter(|w| *w > 0))
            .collect::<Option<_>>()?;
        if widths.len() != names.len() {
            return None;
        }
        let trim = call.flag(self.query, "trim", true)?;
        let field = match call.get("field") {
            Some(field) => field.literal(self.query)?,
            None => RAW.to_owned(),
        };
        let unit =
            |of: &Self| Choice::open(&of.profile.unknown("fixed_width_unit"), "char", "utf16");
        let mut set = Vec::new();
        let mut start = 0_i64;
        for (name, width) in names.into_iter().zip(widths) {
            let text = |of: &Self| of.read(&field, &flow.cols, at).0;
            let length = Term::call("length", vec![text(self)]).with("unit", unit(self));
            let length = self.at(length, at);
            let reaches = self.holds(length, Op::Gt, self.whole(start, at), at);
            let numbers = vec![text(self), self.whole(start, at), self.whole(width, at)];
            let part = Term::call("substring", numbers).with("unit", unit(self));
            let mut part = self.at(part, at);
            if trim {
                part = self.at(Term::call("trim", vec![part]).with("side", "both"), at);
            }
            let found = self.at(Term::choose(vec![(reaches, part)], None), at);
            let old = self.read(&name, &flow.cols, at).0;
            set.push((name, self.two("coalesce", found, old, at)));
            start = start.checked_add(width)?;
        }
        self.columns(flow, at, set);
        Some(())
    }

    /// `bitfield:extractFlags()`: a field for each flag, `true` or `false`.
    fn extract_flags(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> Option<()> {
        if !call.only(&["field", "onlyTrue", "output"]) {
            return None;
        }
        let flags = self.flags(call, "output")?;
        if !flags.iter().all(|(_, name)| own(name)) {
            return None;
        }
        let only_true = call.flag(self.query, "onlyTrue", false)?;
        let mut set = Vec::new();
        for (bit, name) in flags {
            let bits = self.bit_field(call, &flow.cols)?;
            let yes = self.at(Term::text("true"), at);
            let no = (!only_true).then(|| self.at(Term::text("false"), at));
            let is = self.bit(&bits.number, bit, at);
            let value = self.at(Term::choose(vec![(is, yes)], no), at);
            // The box answers with a map of the flags by name.
            let value = self.where_known(
                call,
                &flow.cols,
                bits.known,
                value,
                vec![bits.read],
                Some(&name),
            );
            let value = self.at(value, at);
            let old = self.read(&name, &flow.cols, at).0;
            set.push((name, self.two("coalesce", value, old, at)));
        }
        self.columns(flow, at, set);
        Some(())
    }

    /// `bitfield:extractFlagsAsArray()`: the names of the set flags as an
    /// array, and nothing where the field is missing.
    fn flags_array(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> Option<()> {
        if !call.only(&["asArray", "field", "flagNames"]) {
            return None;
        }
        let out = match call.get("asArray") {
            Some(_) => self.array(call, "asArray")?,
            None => "_flags".to_owned(),
        };
        let flags = self.flags(call, "flagNames")?;
        let bits = self.bit_field(call, &flow.cols)?;
        let names = self.set_flags(&bits.number, &flags, at);
        let there = self.at(Predicate::present(bits.read.again()), at);
        let absent = self.at(Predicate::not(there), at);
        let kept = self.kept_array(&out, call.get("asArray").is_some(), &flow.cols, at);
        let value = self.where_known(call, &flow.cols, bits.known, names, vec![bits.read], None);
        let value = self.at(value, at);
        let list = Term::choose(vec![(absent, kept)], Some(value));
        let list = self.at(list, at);
        flow.cols.set(&out, false);
        flow.cols.lists.insert(out.clone());
        self.node(flow, at, |plan| plan.map(vec![(out, list)]));
        Some(())
    }

    /// The array a stage leaves as it was: an earlier stage's, or the event's
    /// where the query names it.
    fn kept_array(&mut self, name: &str, named: bool, cols: &Columns, at: ByteSpan) -> Term {
        if named || cols.lists.contains(name) {
            self.elements(name, cols, (0, None), at)
        } else {
            self.at(Term::call("list", Vec::new()), at)
        }
    }

    /// `beta:param()`: the value a parameter has when the query runs.
    fn parameter_field(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> Option<()> {
        if !call.only(&["as", "parameter"]) {
            return None;
        }
        let name = call.literal(self.query, "as").filter(|n| own(n))?;
        call.literal(self.query, "parameter")?;
        let parameter = call.get("parameter")?.at();
        self.s.leave_out(
            parameter,
            "the value of a parameter is open, whatever it is called",
        );
        let any = self.at(Term::any(&self.profile.unknown("parameter_value")), at);
        self.columns(flow, at, vec![(name, any)]);
        Some(())
    }

    /// `beta:repeating()` says how a live query is run again, and changes no
    /// event of a search over a window. The page does not say what `as` holds.
    fn repeating(&mut self, call: &Call, at: ByteSpan) -> Option<()> {
        if !call.only(&["interval"]) {
            return None;
        }
        self.s.leave_out(
            at,
            "beta:repeating() changes how a live query is run again, and no event of it",
        );
        Some(())
    }
}
