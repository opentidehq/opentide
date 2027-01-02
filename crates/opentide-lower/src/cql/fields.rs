//! The stages that write fields of each row: `lowercase()`,
//! `parseFixedWidth()`, the flags of a number, and the two beta functions.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Predicate, Term};
use crate::placed;

#[cfg(verus_keep_ghost)]
use super::flow::boxes::unnumbered;
#[cfg(verus_keep_ghost)]
use super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::flow::columns::can_set;
#[cfg(verus_keep_ghost)]
use super::flow::drops::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::flow::fields::fields_of;
#[cfg(verus_keep_ghost)]
use super::flow::fields_set::lemma_stays;
#[cfg(verus_keep_ghost)]
use super::flow::fields_set::*;
#[cfg(verus_keep_ghost)]
use super::flow::fills::made_by;
#[cfg(verus_keep_ghost)]
use super::flow::flags::*;
#[cfg(verus_keep_ghost)]
use super::flow::parsed::{
    lemma_param_sets, lemma_param_worth, param_done, param_given, param_says,
};
#[cfg(verus_keep_ghost)]
use super::flow::sets::{lemma_as_worth, lemma_either, lemma_or_else, or_else};
#[cfg(verus_keep_ghost)]
use super::flow::widths::*;
#[cfg(verus_keep_ghost)]
use super::flow::{self, holds_field, worth_there};
#[cfg(verus_keep_ghost)]
use super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, args_of, argument, field, field as field_of, open_name};
#[cfg(verus_keep_ghost)]
use super::names::texts_of;
use super::names::{bare, listed};
#[cfg(verus_keep_ghost)]
use super::stages::parsed::{flags_array_means, param_args, param_means};
#[cfg(verus_keep_ghost)]
use super::stages::read::calls::{field_function, field_means, is_box};
#[cfg(verus_keep_ghost)]
use super::stages::read::columns::spelled;
#[cfg(verus_keep_ghost)]
use super::stages::read::fields::*;
#[cfg(verus_keep_ghost)]
use super::stages::rows;
#[cfg(verus_keep_ghost)]
use super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::steps::staged;
use super::steps::{
    Field, all_free, by_bit, each_once, field_written, flags_given, given, names_written,
    own_names_all, switched, text_written, widths_given,
};
#[cfg(verus_keep_ghost)]
use super::steps::{as_flags, as_widths, flag_open};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::plans::has_all;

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
            let ghost does = made_by(to);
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
            lemma_sets_as(plans, flow.shape(query), unnumbered(named), says, to);
            assert(named == texts_of(names@));
        }
        proof_with! { Ghost(says), Ghost(does) }
        self.put_each(flow, at, set);
        proof! {
            assert(argument(args_of(*call), "include"@) matches Some(a) ==> spelled(a) == Some("values"@));
            assert(lowercase_names(*call) == Some(named));
            let stage = flow::each_by(does);
            assert(lowercase_means(query, cols, *call, depth, stage, flow.cols.layout()));
        }
        Some(())
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// `bitfield:extractFlags()`: a field for each flag, `true` or `false`. `None`
    /// where it is not lowered, and the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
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
                    &&& #[trigger] extract_flags_means(old(self).query@, old(flow).cols.layout(), *call,
                        old(self).depth as nat, stage, final(flow).cols.layout())
                    &&& final(flow).may() == flow::behind(old(flow).may(), stage)
                },
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[expect(
        clippy::question_mark,
        reason = "Verus loses what `?` leaves unchanged"
    )]
    fn extract_flags(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> Option<()> {
        proof! {
            reveal_strlit("field");
            reveal_strlit("onlyTrue");
            reveal_strlit("output");
        }
        let parameters = ["field", "onlyTrue", "output"];
        if call.stray || !each_once(call, &parameters) {
            return None;
        }
        proof! {
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "onlyTrue"@, "output"@]);
        }
        // The value of a flag reads the name as it is written, so one in backticks
        // is left to a box.
        let arg = given(call, "field")?;
        let spelt = text_written(arg)?;
        let number = bare(spelt.as_str());
        if number.as_str() != spelt.as_str() {
            return None;
        }
        let written = flags_given(call, "output")?;
        let only_true = switched(call, "onlyTrue", false)?;
        let flags = by_bit(&written);
        let mut names: Vec<String> = Vec::with_capacity(flags.len());
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= flags@.len(),
                names@.len() == next,
                forall|k: int| 0 <= k < next ==> (#[trigger] names@[k])@ == flags@[k].1@,
            decreases flags@.len() - next,
        ))]
        while next < flags.len() {
            names.push(flags[next].1.clone());
            next += 1;
        }
        if number.is_empty() || !own_names_all(&names) || !all_free(&flow.cols, &names) {
            return None;
        }
        proof_decl! {
            let ghost (query, cols, plans) = (self.query@, flow.cols.layout(), self.plans());
            let ghost depth = self.depth as nat;
            let ghost set_in_order = as_flags(flags@);
            let ghost all = as_flags(written@);
            let ghost opens: spec_fn(int) -> spec_fn(Asked) -> Value =
                |k: int| flag_open(*call, set_in_order[k].1, depth);
            let ghost says: spec_fn(int) -> flow::Says = |k: int|
                |q: Asked| or_else(
                    flag_says(number@, set_in_order[k].0, only_true, opens(k))(q),
                    field(q, set_in_order[k].1),
                );
        }
        let mut set: Vec<Field> = Vec::with_capacity(flags.len());
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                next <= flags@.len(),
                *flow == *old(flow),
                self.query == old(self).query,
                self.depth == old(self).depth,
                self.query@ == query,
                self.plans() == plans,
                plans == old(self).plans(),
                cols == flow.cols.layout(),
                number@.len() > 0,
                argument(args_of(*call), "field"@) == Some(*arg),
                spelled(*arg) == Some(number@),
                set_in_order == as_flags(flags@),
                names@.len() == flags@.len(),
                forall|k: int| 0 <= k < flags@.len() ==> (#[trigger] names@[k])@ == flags@[k].1@,
                forall|k: int| 0 <= k < names@.len() ==> can_set(cols, (#[trigger] names@[k])@),
                says == (|k: int|
                    |q: Asked| or_else(
                        flag_says(number@, set_in_order[k].0, only_true, opens(k))(q),
                        field(q, set_in_order[k].1),
                    )),
                depth == old(self).depth as nat,
                opens == (|k: int| flag_open(*call, set_in_order[k].1, depth)),
                set@.len() == next,
                forall|k: int| 0 <= k < next ==> {
                    &&& (#[trigger] set@[k]).name@ == set_in_order[k].1
                    &&& !set@[k].number
                    &&& worth_there(plans, query, cols, set@[k].value, says(k))
                    &&& holds_field(plans, query, cols, says(k), false)
                },
            decreases flags@.len() - next,
        ))]
        while next < flags.len() {
            let bit = flags[next].0;
            let name = &flags[next].1;
            proof! {
                assert(set_in_order[next as int] == (bit as nat, name@));
                assert(names@[next as int]@ == name@);
                assert(can_set(cols, names@[next as int]@));
                assert(name@.len() > 0);
            }
            let flag_of = (bit, name.as_str(), only_true);
            let Some(value) = self.flag_value(call, &flow.cols, &number, flag_of) else {
                return None;
            };
            proof_decl! {
                let ghost flag = value;
                let ghost said = flag_says(number@, bit as nat, only_true, opens(next as int));
            }
            let (old, _) = self.field(name, &flow.cols, at);
            proof_decl! { let ghost was = old; }
            let both = vec![value, old];
            proof! { assert(both@ =~= seq![flag, was]); }
            let kept = Term::call("coalesce", both);
            proof! {
                lemma_either(plans, query, cols, kept, flag, was, said, name@);
                lemma_or_else(plans, query, cols, flag, said, name@, false, false);
            }
            let value = placed::term(&self.s, kept, at);
            proof! {
                lemma_as_worth(plans, query, cols, value, kept, says(next as int));
            }
            set.push(Field {
                name: name.clone(),
                value,
                number: false,
            });
            next += 1;
        }
        proof_decl! {
            let ghost does = flags_done(number@, all, only_true);
            let ghost fields = set@;
        }
        proof! {
            assert(fields_of(fields) =~= unnumbered(flag_names(set_in_order)));
            assert forall|k: int| 0 <= k < set@.len() implies {
                &&& can_set(cols, (#[trigger] set@[k]).name@)
                &&& worth_there(plans, query, cols, set@[k].value, says(k))
                &&& holds_field(plans, query, cols, says(k), set@[k].number)
            } by {
                assert(set@[k].name@ == set_in_order[k].1);
                assert(names@[k]@ == flags@[k].1@);
            }
            assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).1.len() > 0 by {
                assert(written@[i].1@.len() > 0);
            }
            assert forall|k: int| 0 <= k < set_in_order.len() implies all.contains(#[trigger] set_in_order[k]) by {}
            assert forall|i: int| 0 <= i < all.len() implies set_in_order.contains(#[trigger] all[i]) by {}
            lemma_flags_sets(plans, flow.shape(query), number@, all, only_true, set_in_order, opens, says);
        }
        proof_with! { Ghost(says), Ghost(does) }
        self.put_each(flow, at, set);
        proof! {
            // The same names, in whatever order.
            let (some, others) = (flag_names(set_in_order), flag_names(all));
            assert forall|n: Text| some.contains(n) <==> others.contains(n) by {
                if some.contains(n) {
                    let k = some.index_of(n);
                    let i = all.index_of(set_in_order[k]);
                    assert(others[i] == n);
                }
                if others.contains(n) {
                    let i = others.index_of(n);
                    let k = set_in_order.index_of(all[i]);
                    assert(some[k] == n);
                }
            }
            assert(some.to_set() =~= others.to_set());
            lemma_sets_unnumbered(cols, some);
            lemma_sets_unnumbered(cols, others);
            assert(extract_flags_args(*call) == Some((number@, all, only_true)));
            let stage = flow::each_by(does);
            assert(extract_flags_means(query, cols, *call, depth, stage, flow.cols.layout()));
        }
        Some(())
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// `beta:repeating()` says how a live query is run again, and changes no
    /// event of a search over a window. The page does not say what `as` holds,
    /// so with it the call is a box. `None` where it is not lowered.
    #[verus_spec(r =>
        requires
            staged(*flow),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r is Some ==> exists|stage: flow::Stage| {
                &&& #[trigger] repeating_means(*call, stage)
                &&& flow.may() == flow::behind(flow.may(), stage)
            },
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the contract reads the flow")
    )]
    fn repeating(&mut self, call: &Call, flow: &Flow, at: ByteSpan) -> Option<()> {
        proof! { reveal_strlit("interval"); }
        let parameters = ["interval"];
        if call.stray || !each_once(call, &parameters) {
            return None;
        }
        proof! { assert(parameters@.map_values(|one: &str| one@) =~= seq!["interval"@]); }
        self.s.leave_out(
            at,
            "beta:repeating() changes how a live query is run again, and no event of it",
        );
        proof! {
            lemma_stays(flow.may());
            assert(repeating_means(*call, unchanged()));
        }
        Some(())
    }

    /// `parseFixedWidth()`: each column is so many characters, one after the other.
    /// One that the text ends before is not set. `None` where it is not lowered, and
    /// the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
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
                    &&& #[trigger] fixed_width_means(old(self).query@, old(flow).cols.layout(), *call,
                        old(self).depth as nat, stage, final(flow).cols.layout())
                    &&& final(flow).may() == flow::behind(old(flow).may(), stage)
                },
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn fixed_width(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> Option<()> {
        proof! {
            reveal_strlit("columns");
            reveal_strlit("field");
            reveal_strlit("trim");
            reveal_strlit("widths");
            reveal_strlit("@rawstring");
        }
        let parameters = ["columns", "field", "trim", "widths"];
        if call.stray || !each_once(call, &parameters) {
            return None;
        }
        proof! {
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["columns"@, "field"@, "trim"@, "widths"@]);
        }
        let names = names_written(call, "columns")?;
        let widths = widths_given(call)?;
        if widths.len() != names.len() || !own_names_all(&names) || !all_free(&flow.cols, &names) {
            return None;
        }
        let trim = switched(call, "trim", true)?;
        // A column of the text reads the name as it is written, so one in backticks
        // is left to a box.
        let field = match given(call, "field") {
            Some(arg) => {
                let spelt = text_written(arg)?;
                let field = bare(spelt.as_str());
                if field.as_str() != spelt.as_str() || field.is_empty() {
                    return None;
                }
                field
            }
            None => "@rawstring".to_owned(),
        };
        proof_decl! {
            let ghost (query, cols, plans) = (self.query@, flow.cols.layout(), self.plans());
            let ghost depth = self.depth as nat;
            let ghost named = texts_of(names@);
            let ghost wide = as_widths(widths@);
            let ghost number = field@;
            let ghost says: spec_fn(int) -> flow::Says = |k: int|
                |q: Asked| or_else(
                    part_says(number, start_of(wide, k), wide[k], trim)(q),
                    field_of(q, named[k]),
                );
        }
        let mut set: Vec<Field> = Vec::with_capacity(names.len());
        let mut start = 0_i64;
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                next <= names@.len(),
                *flow == *old(flow),
                self.query == old(self).query,
                self.depth == old(self).depth,
                self.query@ == query,
                self.plans() == plans,
                plans == old(self).plans(),
                cols == flow.cols.layout(),
                number == field@,
                number.len() > 0,
                named == texts_of(names@),
                wide == as_widths(widths@),
                widths@.len() == names@.len(),
                start == start_of(wide, next as int),
                forall|k: int| 0 <= k < names@.len() ==> can_set(cols, (#[trigger] names@[k])@),
                says == (|k: int|
                    |q: Asked| or_else(
                        part_says(number, start_of(wide, k), wide[k], trim)(q),
                        field_of(q, named[k]),
                    )),
                set@.len() == next,
                forall|k: int| 0 <= k < next ==> {
                    &&& (#[trigger] set@[k]).name@ == named[k]
                    &&& !set@[k].number
                    &&& worth_there(plans, query, cols, set@[k].value, says(k))
                    &&& holds_field(plans, query, cols, says(k), false)
                },
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            let name = &names[next];
            let width = widths[next];
            proof! {
                assert(named[next as int] == name@);
                assert(wide[next as int] == width);
                assert(can_set(cols, names@[next as int]@));
            }
            let part = self.fixed_part(&field, &flow.cols, (start, width, trim), at);
            proof_decl! {
                let ghost found = part;
                let ghost said = part_says(number, start as int, width as int, trim);
            }
            let (old, _) = self.field(name, &flow.cols, at);
            proof_decl! { let ghost was = old; }
            let both = vec![part, old];
            proof! { assert(both@ =~= seq![found, was]); }
            let kept = Term::call("coalesce", both);
            proof! {
                lemma_either(plans, query, cols, kept, found, was, said, name@);
                lemma_or_else(plans, query, cols, found, said, name@, false, false);
            }
            let value = placed::term(&self.s, kept, at);
            proof! { lemma_as_worth(plans, query, cols, value, kept, says(next as int)); }
            set.push(Field {
                name: name.clone(),
                value,
                number: false,
            });
            start = start.checked_add(width)?;
            next += 1;
        }
        proof_decl! {
            let ghost does = fixed_done(number, named, wide, trim);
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
            assert forall|i: int| 0 <= i < named.len() implies (#[trigger] named[i]).len() > 0 by {
                assert(can_set(cols, names@[i]@));
            }
            assert forall|n: int| 0 <= n < wide.len() implies #[trigger] wide[n] > 0 by {
                assert(widths@[n] > 0);
            }
            lemma_widths_sets(plans, flow.shape(query), number, named, wide, trim, says);
        }
        proof_with! { Ghost(says), Ghost(does) }
        self.put_each(flow, at, set);
        proof! {
            assert(fixed_width_args(*call) == Some((number, named, wide, trim)));
            let stage = flow::each_by(does);
            assert(fixed_width_means(query, cols, *call, depth, stage, flow.cols.layout()));
        }
        Some(())
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// The stages of this module. Whether the call is one of them; one that is
    /// not lowered as written is its box.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> field_function(call.name@) && final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: flow::Stage|
                    (field_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout())
                        || is_box(s))
                        && final(flow).may() == #[trigger] flow::behind(old(flow).may(), s),
    )]
    pub(super) fn field_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof! {
            reveal_strlit("lowercase");
            reveal_strlit("parseFixedWidth");
            reveal_strlit("bitfield:extractFlags");
            reveal_strlit("bitfield:extractFlagsAsArray");
            reveal_strlit("beta:param");
            reveal_strlit("beta:repeating");
        }
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
        }
        let name = call.name.as_str();
        let done = if name == "lowercase" {
            let done = self.lowercase(call, flow, at);
            proof! {
                if done is Some {
                    let s = choose|s: flow::Stage| #[trigger] lowercase_means(query, before, *call, depth, s, flow.cols.layout())
                        && flow.may() == flow::behind(was, s);
                    assert(field_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            done
        } else if name == "parseFixedWidth" {
            let done = self.fixed_width(call, flow, at);
            proof! {
                if done is Some {
                    let s = choose|s: flow::Stage| #[trigger] fixed_width_means(query, before, *call, depth, s, flow.cols.layout())
                        && flow.may() == flow::behind(was, s);
                    assert(field_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            done
        } else if name == "bitfield:extractFlags" {
            let done = self.extract_flags(call, flow, at);
            proof! {
                if done is Some {
                    let s = choose|s: flow::Stage| #[trigger] extract_flags_means(query, before, *call, depth, s, flow.cols.layout())
                        && flow.may() == flow::behind(was, s);
                    assert(field_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            done
        } else if name == "bitfield:extractFlagsAsArray" {
            let done = self.flags_array(call, flow, at);
            proof! {
                if done is Some {
                    let s = choose|s: flow::Stage| #[trigger] flags_array_means(*call, s)
                        && flow.may() == flow::behind(was, s);
                    assert(field_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            done
        } else if name == "beta:param" {
            let done = self.parameter_field(call, flow, at);
            proof! {
                if done is Some {
                    let s = choose|s: flow::Stage| #[trigger] param_means(*call, s)
                        && flow.may() == flow::behind(was, s);
                    assert(field_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            done
        } else if name == "beta:repeating" {
            let done = self.repeating(call, flow, at);
            proof! {
                if done is Some {
                    let s = choose|s: flow::Stage| #[trigger] repeating_means(*call, s)
                        && flow.may() == flow::behind(was, s);
                    assert(field_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            done
        } else {
            return false;
        };
        if done.is_none() {
            self.boxed_call(call, flow, at);
            proof! {
                let s = choose|s: flow::Stage| is_box(s) && flow.may() == #[trigger] flow::behind(was, s);
            }
        }
        proof! { assert(field_function(call.name@)); }
        true
    }

    /// `bitfield:extractFlagsAsArray()`: the names of the set flags as an
    /// array, and nothing where the field is missing. Stated and not proved yet.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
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
                    &&& #[trigger] flags_array_means(*call, stage)
                    &&& final(flow).may() == flow::behind(old(flow).may(), stage)
                },
    )]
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
        flow.cols.set_list(&out);
        self.node(flow, at, |plan| plan.map(vec![(listed(&out), list)]));
        Some(())
    }

    /// The array a stage leaves as it was: an earlier stage's, or the event's
    /// where the query names it.
    #[verus_verify(external)]
    fn kept_array(&mut self, name: &str, named: bool, cols: &Columns, at: ByteSpan) -> Term {
        if named || cols.lists.contains(name) {
            self.all_elements(name, cols, at)
        } else {
            self.at(Term::call("list", Vec::new()), at)
        }
    }

    /// `beta:param()`: the value a parameter has when the query runs, and the field as
    /// it was where the run has none. `None` where it is not lowered, and the flow is
    /// as it was.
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
                    &&& #[trigger] param_means(*call, stage)
                    &&& final(flow).may() == flow::behind(old(flow).may(), stage)
                },
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn parameter_field(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> Option<()> {
        proof! {
            reveal_strlit("as");
            reveal_strlit("parameter");
            reveal_strlit("parameter_value");
        }
        let parameters = ["as", "parameter"];
        if call.stray || !each_once(call, &parameters) {
            return None;
        }
        proof! { assert(parameters@.map_values(|one: &str| one@) =~= seq!["as"@, "parameter"@]); }
        let to = given(call, "as")?;
        let name = field_written(to)?;
        let parameter = given(call, "parameter")?;
        text_written(parameter)?;
        let names = vec![name];
        if !own_names_all(&names) || !all_free(&flow.cols, &names) {
            return None;
        }
        proof_decl! {
            let ghost (query, cols, plans) = (self.query@, flow.cols.layout(), self.plans());
            let ghost (depth, was) = (self.depth as nat, *flow);
            let ghost named = names@[0]@;
            let ghost says: spec_fn(int) -> flow::Says = |k: int| param_says(named);
            let ghost does = param_done(named);
        }
        proof! {
            assert(can_set(cols, named));
            assert(param_args(*call) == Some(named));
        }
        self.s.leave_out(
            parameter.at,
            "the value of a parameter is open, whatever it is called",
        );
        let why = self.unknown("parameter_value");
        proof_decl! { let ghost taken = why; }
        let made = Term::any(&why);
        proof_decl! { let ghost asked_of = made; }
        let found = placed::term(&self.s, made, at);
        proof_decl! { let ghost left = found; }
        proof! {
            lemma_plans_vendors(*self);
            lemma_param_worth(plans, query, cols, left, asked_of, taken);
        }
        let (old, _) = self.field(names[0].as_str(), &flow.cols, at);
        proof_decl! { let ghost was_read = old; }
        let both = vec![found, old];
        proof! { assert(both@ =~= seq![left, was_read]); }
        let kept = Term::call("coalesce", both);
        proof_decl! { let ghost said: flow::Says = |q: Asked| (q.env.opened)(open_name("parameter_value"@)).value; }
        proof! {
            lemma_either(plans, query, cols, kept, left, was_read, said, named);
            lemma_or_else(plans, query, cols, left, said, named, false, false);
        }
        let value = placed::term(&self.s, kept, at);
        proof! {
            assert(param_says(named) =~= (|q: Asked| or_else(said(q), field(q, named))));
            lemma_as_worth(plans, query, cols, value, kept, param_says(named));
        }
        let set = vec![Field {
            name: names[0].clone(),
            value,
            number: false,
        }];
        proof_decl! { let ghost fields = set@; }
        proof! {
            assert(fields_of(fields) =~= unnumbered(seq![named]));
            assert(names@[0]@ == named);
            lemma_param_sets(plans, flow.shape(query), named);
            assert(each_of(says, fields.len()) =~= each_of(says, 1));
            assert forall|k: int| 0 <= k < set@.len() implies {
                &&& can_set(cols, (#[trigger] set@[k]).name@)
                &&& worth_there(plans, query, cols, set@[k].value, says(k))
                &&& holds_field(plans, query, cols, says(k), set@[k].number)
            } by {
                assert(k == 0);
                assert(set@[0].name@ == named);
            }
        }
        proof_decl! {
            let ghost stage = |g: Ground, before: Events, after: Events|
                exists|v: Value| #![trigger rows::assigned(before[0], named, v)]
                    (v is Str || v is Missing) && rows::each(
                        before,
                        |x: Event, y: Event| y == rows::assigned(x, named, v),
                        after,
                    );
            let ghost each = flow::each_by(does);
        }
        proof_with! { Ghost(says), Ghost(does) }
        self.put_each(flow, at, set);
        proof! {
            assert(param_means(*call, stage));
            assert forall|g: Ground, a: Events|
                #[trigger] flow::behind(was.may(), each)(g, a) implies flow::behind(was.may(), stage)(g, a) by {
                let (before, made) = choose|before: Events, made: Events| #[trigger]
                    was.may()(g, before) && #[trigger] each(g, before, made) && flow::all_alike(made, a);
                assert(made.len() == before.len());
                // With no event, any value of the parameter will do.
                let v = if before.len() > 0 {
                    param_given(g)
                } else {
                    Value::Missing
                };
                if before.len() > 0 {
                    assert(does(g, before[0], made[0]));
                }
                assert(v is Str || v is Missing);
                assert forall|i: int| 0 <= i < before.len() implies (|x: Event, y: Event| y == rows::assigned(x, named, v))(before[i], #[trigger] made[i]) by {
                    assert(does(g, before[i], made[i]));
                }
                assert(rows::assigned(before[0], named, v) == rows::assigned(before[0], named, v));
                assert(stage(g, before, made));
            }
            lemma_weaker(flow.plan.formal(), plans, flow.shape(query), flow::behind(was.may(), each), flow::behind(was.may(), stage));
            lemma_behind_closed(was.may(), stage);
            flow.said@ = flow::behind(was.may(), stage);
            assert(flow.told(query, plans));
            assert(staged(*flow));
        }
        Some(())
    }
}
