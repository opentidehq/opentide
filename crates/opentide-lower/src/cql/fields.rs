//! The stages that write fields of each row: `lowercase()`,
//! `parseFixedWidth()`, the flags of a number, and the two beta functions.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
use crate::placed;

#[cfg(verus_keep_ghost)]
use super::flow::boxes::unnumbered;
#[cfg(verus_keep_ghost)]
use super::flow::columns::can_set;
#[cfg(verus_keep_ghost)]
use super::flow::fields::fields_of;
#[cfg(verus_keep_ghost)]
use super::flow::fields_set::*;
#[cfg(verus_keep_ghost)]
use super::flow::fills::made_by;
#[cfg(verus_keep_ghost)]
use super::flow::{self, holds_field, worth_there};
#[cfg(verus_keep_ghost)]
use super::meaning::{args_of, argument};
#[cfg(verus_keep_ghost)]
use super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::stages::read::columns::spelled;
#[cfg(verus_keep_ghost)]
use super::stages::read::fields::*;
#[cfg(verus_keep_ghost)]
use super::steps::staged;
use super::steps::{Field, all_free, each_once, given, names_written, own_names_all, text_written};

use super::filter::RAW;
use super::{Columns, Flow, Lowerer};
use opentide_cql::reading::Call;

#[verus_verify]
impl Lowerer<'_> {
    /// `lowercase()` of values, which is `lower()` in place. Of the names of
    /// fields, or in a named locale, it is a box. `None` where it is not lowered,
    /// and the flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r is None ==> *final(flow) == *old(flow),
            r is Some ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|stage: flow::Stage| {
                    &&& #[trigger] lowercase_means(old(self).query@, old(flow).cols.layout(), *call,
                        old(self).depth as nat, stage, final(flow).cols.layout())
                    &&& final(flow).may() == flow::behind(old(flow).may(), stage)
                },
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn lowercase(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> Option<()> {
        proof! {
            reveal_strlit("field");
            reveal_strlit("include");
            reveal_strlit("values");
        }
        let parameters = ["field", "include"];
        if call.stray || !each_once(call, &parameters) {
            return None;
        }
        proof! { assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "include"@]); }
        if let Some(include) = given(call, "include") {
            match text_written(include) {
                Some(text) if text.as_str() == "values" => {}
                _ => return None,
            }
        }
        let names = names_written(call, "field")?;
        if !own_names_all(&names) || !all_free(&flow.cols, &names) {
            return None;
        }
        proof_decl! {
            let ghost (query, cols, plans) = (self.query@, flow.cols.layout(), self.plans());
            let ghost depth = self.depth as nat;
            let ghost named = texts_of(names@);
        }
        let mut set: Vec<Field> = Vec::with_capacity(names.len());
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                *flow == *old(flow),
                self.query == old(self).query,
                self.depth == old(self).depth,
                self.query@ == query,
                self.plans() == plans,
                cols == flow.cols.layout(),
                named == texts_of(names@),
                set@.len() == next,
                forall|i: int| 0 <= i < names@.len() ==> can_set(cols, (#[trigger] names@[i])@),
                forall|k: int| 0 <= k < next ==> {
                    &&& (#[trigger] set@[k]).name@ == named[k]
                    &&& !set@[k].number
                    &&& worth_there(plans, query, cols, set@[k].value, lowered_field(named[k]))
                    &&& holds_field(plans, query, cols, lowered_field(named[k]), false)
                },
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            let name = &names[next];
            proof! {
                assert(named[next as int] == name@);
                assert(can_set(cols, names@[next as int]@));
            }
            let (read, _) = self.field(name, &flow.cols, at);
            proof_decl! { let ghost given_read = read; }
            let why = self.open_value("unicode_case");
            let case = Choice::open(&why, "simple", "ascii");
            proof_decl! { let ghost taken_case = case; }
            let one = vec![read];
            proof! { assert(one@ =~= seq![given_read]); }
            let first = Term::call("lower", one);
            proof_decl! { let ghost made_first = first; }
            let lower = first.with("case", case);
            proof_decl! { let ghost made_lower = lower; }
            let value = placed::term(&self.s, lower, at);
            proof! {
                reveal_strlit("cql:");
                reveal_strlit("unicode_case");
                reveal_strlit("cql:unicode_case");
                assert("cql:"@ + "unicode_case"@ =~= "cql:unicode_case"@);
                lemma_lowered_field(plans, query, cols, name@, given_read, made_first, made_lower, value,
                    why, taken_case.formal());
            }
            set.push(Field {
                name: name.clone(),
                value,
                number: false,
            });
            next += 1;
        }
        proof_decl! {
            let ghost says: spec_fn(int) -> flow::Says = |k: int| lowered_field(named[k]);
            let ghost to = lowercased(named);
            let ghost fields = set@;
        }
        proof! {
            assert(fields_of(fields) =~= unnumbered(named));
            assert forall|k: int| 0 <= k < set@.len() implies {
                &&& can_set(cols, (#[trigger] set@[k]).name@)
                &&& worth_there(plans, query, cols, set@[k].value, says(k))
                &&& holds_field(plans, query, cols, says(k), set@[k].number)
            } by {
                assert(set@[k].name@ == named[k]);
                assert(named[k] == names@[k]@);
            }
            lemma_lowercase_writes(plans, flow.shape(query), named);
            assert(named == texts_of(names@));
        }
        proof_with! { Ghost(says), Ghost(to) }
        self.put_each(flow, at, set);
        proof! {
            assert(argument(args_of(*call), "include"@) matches Some(a) ==> spelled(a) == Some("values"@));
            assert(lowercase_names(*call) == Some(named));
            let stage = flow::each_by(made_by(to));
            assert(lowercase_means(query, cols, *call, depth, stage, flow.cols.layout()));
        }
        Some(())
    }
}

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
            .map(|a| a.literal().filter(|n| own(n)))
            .collect::<Option<_>>()?;
        let twice = names
            .iter()
            .enumerate()
            .any(|(i, n)| names[..i].contains(n));
        (!names.is_empty() && !twice).then_some(names)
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
            .map(|a| a.literal()?.parse().ok().filter(|w| *w > 0))
            .collect::<Option<_>>()?;
        if widths.len() != names.len() {
            return None;
        }
        let trim = call.flag("trim", true)?;
        let field = match call.get("field") {
            Some(field) => field.literal()?,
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
        let only_true = call.flag("onlyTrue", false)?;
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
        let name = call.literal("as").filter(|n| own(n))?;
        call.literal("parameter")?;
        let parameter = call.get("parameter")?.at;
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
