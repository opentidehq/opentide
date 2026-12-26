//! Calls as stages: which family a function is of, the filter functions and the
//! values as stages, `eval()`, `dropEvent()` and the assignments.
//!
//! A family that is not proved yet is behind a contract marked TEMPORARY, which its
//! proof is to take over.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Assignment, Call, Called, Given, Kind, Matched, Pipeline};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Boxed, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, has_all};
use crate::words::BoxRows;

#[cfg(verus_keep_ghost)]
use super::super::asks::{is_list, true_there};
use super::super::expr::Ty;
use super::super::filter::Cond;
#[cfg(verus_keep_ghost)]
use super::super::flow::boxes::never_stop;
#[cfg(verus_keep_ghost)]
use super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::can_set;
#[cfg(verus_keep_ghost)]
use super::super::flow::drops;
#[cfg(verus_keep_ghost)]
use super::super::flow::filters::captures_fit;
#[cfg(verus_keep_ghost)]
use super::super::flow::sets::lemma_as_worth;
#[cfg(verus_keep_ghost)]
use super::super::flow::{
    self, Stage, all_alike, assigns, behind, each_by, holds_field, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::flow::{asked, sound};
#[cfg(verus_keep_ghost)]
use super::super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{self, Asked, args_of, argument, unticked};
use super::super::names::bare;
#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::super::stages::Events;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::boxes::{any_events, left_open};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::branches::{case_means, match_means};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::calls::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::{
    assign_stage, default_stage, drop_stage, rename_stage, select_stage, spelled, switch,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::row_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::{Test, passing, takes};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::saved::saved_means;
use super::super::{Columns, Flow, Lowerer};
use super::boxes::settable;
#[cfg(verus_keep_ghost)]
use super::chain::{between, staged};
use super::filters::groups_writable;
use super::written::{given, switched, text_written};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{ground, has_plans};

/// Which family a call is of ([`Kinds`]).
#[verus_verify]
#[derive(Clone, Copy)]
enum Family {
    Aggregate,
    Parse,
    Sequence,
    Sort,
    Rename,
    Drop,
    Select,
    Default,
    Array,
    Correlate,
    CreateEvents,
    DropEvent,
    Eval,
    Join,
    Other,
}

verus! {

spec fn kind_of_family(of: Family) -> Kinds {
    match of {
        Family::Aggregate => Kinds::Aggregate,
        Family::Parse => Kinds::Parse,
        Family::Sequence => Kinds::Sequence,
        Family::Sort => Kinds::Sort,
        Family::Rename => Kinds::Rename,
        Family::Drop => Kinds::Drop,
        Family::Select => Kinds::Select,
        Family::Default => Kinds::Default,
        Family::Array => Kinds::Array,
        Family::Correlate => Kinds::Correlate,
        Family::CreateEvents => Kinds::CreateEvents,
        Family::DropEvent => Kinds::DropEvent,
        Family::Eval => Kinds::Eval,
        Family::Join => Kinds::Join,
        Family::Other => Kinds::Other,
    }
}

/// One stage and then another are one stage after the other.
pub(super) proof fn lemma_behind_then(may: flow::May, first: Stage, second: Stage)
    ensures
        behind(behind(may, first), second) == behind(may, then(first, second)),
{
    let one = behind(behind(may, first), second);
    let other = behind(may, then(first, second));
    assert forall|g: Ground, a: Events| #[trigger] one(g, a) == other(g, a) by {
        if one(g, a) {
            let (b, made) = choose|b: Events, made: Events| #[trigger]
                behind(may, first)(g, b) && #[trigger] second(g, b, made) && all_alike(made, a);
            let (b0, m1) = choose|b0: Events, m1: Events| #[trigger]
                may(g, b0) && #[trigger] first(g, b0, m1) && all_alike(m1, b);
            assert(then(first, second)(g, b0, made));
            assert(may(g, b0) && then(first, second)(g, b0, made) && all_alike(made, a));
        }
        if other(g, a) {
            let (b0, made) = choose|b0: Events, made: Events| #[trigger]
                may(g, b0) && #[trigger] then(first, second)(g, b0, made) && all_alike(made, a);
            let (m1, b) = choose|m1: Events, b: Events|
                #![trigger first(g, b0, m1), second(g, b, made)]
                first(g, b0, m1) && all_alike(m1, b) && second(g, b, made);
            assert(may(g, b0) && first(g, b0, m1) && all_alike(m1, b));
            assert(behind(may, first)(g, b));
            assert(behind(may, first)(g, b) && second(g, b, made) && all_alike(made, a));
        }
    }
    assert(one =~= other);
}

/// Stages composed with one more.
proof fn lemma_composed_more(said: Seq<Stage>, more: Stage)
    requires
        said.len() > 0,
    ensures
        composed(said.push(more)) == then(composed(said), more),
{
    assert(said.push(more).drop_last() =~= said);
}

} // verus!

/// The family of a function by its name.
#[verus_verify]
#[verus_spec(r =>
    ensures
        kind_of_family(r) == family(call.name@, argument(args_of(*call), "index"@) is Some),
)]
fn family_of(call: &Call) -> Family {
    let name = call.name.as_str();
    if name == "count"
        || name == "sum"
        || name == "avg"
        || name == "min"
        || name == "max"
        || name == "range"
        || name == "stdDev"
        || name == "percentile"
        || name == "collect"
        || name == "selectLast"
        || name == "selectFromMax"
        || name == "selectFromMin"
        || name == "stats"
        || name == "percentage"
        || name == "array:union"
        || name == "groupBy"
        || name == "top"
        || name == "sankey"
        || name == "bucket"
        || name == "timeChart"
        || name == "array:intersection"
        || name == "appendAggregation"
    {
        Family::Aggregate
    } else if name == "parseCsv" || name == "kvParse" || name == "parseJson" {
        Family::Parse
    } else if name == "accumulate"
        || name == "neighbor"
        || name == "partition"
        || name == "session"
        || name == "slidingTimeWindow"
        || name == "slidingWindow"
    {
        Family::Sequence
    } else if name == "head" || name == "tail" || name == "sort" || name == "table" {
        Family::Sort
    } else if name == "rename" {
        Family::Rename
    } else if name == "drop" {
        Family::Drop
    } else if name == "select" {
        Family::Select
    } else if name == "default" {
        Family::Default
    } else if name == "split"
        || (name == "splitString" && given(call, "index").is_none())
        || name == "array:filter"
        || name == "array:eval"
        || name == "array:append"
        || name == "array:sort"
        || name == "array:reduceColumn"
        || name == "array:reduceAll"
    {
        Family::Array
    } else if name == "correlate" {
        Family::Correlate
    } else if name == "createEvents" {
        Family::CreateEvents
    } else if name == "dropEvent" {
        Family::DropEvent
    } else if name == "eval" {
        Family::Eval
    } else if name == "join"
        || name == "selfJoin"
        || name == "selfJoinFilter"
        || name == "match"
        || name == "matchAsArray"
        || name == "defineTable"
        || name == "readFile"
    {
        Family::Join
    } else {
        Family::Other
    }
}

/// A call, apart from the reading of the query.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == *call,
)]
fn cloned_call(call: &Call) -> Call {
    call.clone()
}

/// An argument, apart from the reading of the query.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == *arg,
)]
fn cloned_arg(arg: &Arg) -> Arg {
    arg.clone()
}

/// The parameter of the catalogue that `field =~ f()` gives the field to.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> field_parameter(*call) == Some(name@),
        r is None ==> field_parameter(*call) is None,
)]
fn parameter_for_field(call: &Call) -> Option<String> {
    let function = call.function()?;
    ["field", "string"]
        .iter()
        .find(|name| function.parameters.iter().any(|p| p.name == **name))
        .map(|name| (*name).to_owned())
}

/// Whether two places of the query read the same.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == written_alike(query@, a, b),
)]
fn same_text(query: &str, a: ByteSpan, b: ByteSpan) -> bool {
    query.get(a.start..a.end) == query.get(b.start..b.end)
}

/// Whether the catalogue has an `as` for the function.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == takes_as(*call),
)]
fn has_as(call: &Call) -> bool {
    call.function()
        .is_some_and(|f| f.parameters.iter().any(|p| p.name == "as"))
}

/// The column a function writes where no `as` says one.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> default_output(*call) == Some(name@),
        r is None ==> default_output(*call) is None,
)]
fn catalogue_output(call: &Call) -> Option<String> {
    call.function()?
        .parameters
        .iter()
        .find(|p| p.name == "as")
        .and_then(|p| p.default.clone())
}

/// The unnamed parameter of a function where it is not of text.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> input_parameter(*call) == Some(name@),
        r is None ==> input_parameter(*call) is None,
)]
fn catalogue_input(call: &Call) -> Option<String> {
    call.function()
        .and_then(opentide_cql::catalog::Function::unnamed_parameter)
        .filter(|p| p.ty != "string")
        .map(|p| p.name.clone())
}

/// The call that `field =~ f()` is: the field as the argument of the function.
#[verus_verify]
#[verus_spec(
    ensures
        binds_field(query@, *old(call), field, *final(call)),
)]
pub(in crate::cql) fn bind_field(call: &mut Call, field: Arg, query: &str) {
    proof_decl! {
        let ghost was = *call;
        let ghost args = args_of(*call);
    }
    let parameter = parameter_for_field(call);
    if parameter.is_none() {
        call.stray = true;
    }
    let name = match parameter {
        Some(name) => name,
        None => "field".to_owned(),
    };
    // `aid =~ join(..., field=aid)` says the field twice.
    let mut said = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= call.args@.len(),
            args == args_of(*call),
            said == exists|k: int|
                0 <= k < i && (#[trigger] args[k]).0 == name@ && written_alike(query@, args[k].1.at, field.at),
        decreases call.args@.len() - i,
    ))]
    while i < call.args.len() {
        proof! { assert(args[i as int] == (call.args@[i as int].0@, call.args@[i as int].1)); }
        if call.args[i].0.as_str() == name.as_str() && same_text(query, call.args[i].1.at, field.at)
        {
            said = true;
        }
        i += 1;
    }
    if !said {
        proof_decl! { let ghost named = name@; }
        call.args.insert(0, (name, field));
        proof! { assert(args_of(*call) =~= args.insert(0, (named, field))); }
    }
}

/// Whether a call writes or takes away an array that is one column, or one element of
/// it, which leaves a gap in it or puts something past its end. Nothing is claimed of
/// it: where it says yes, the call is a box.
#[verus_verify(external_body)]
fn writes_list(call: &Call, cols: &Columns) -> bool {
    let parameters: &[&str] = match call.name.as_str() {
        "drop" => &["fields"],
        "rename" => &["field", "as"],
        "parseCsv" => &["columns"],
        "default" | "lowercase" => &["field"],
        _ if call.get("as").is_some() => &["as"],
        // Without `as` and a default for it, they write to what they read.
        _ if call.output().is_none() && has_as(call) => &["field"],
        _ => return false,
    };
    // An array has no field of its own name, so there is none to drop.
    let none = |n: &str| call.name == "drop" && cols.lists.contains(n);
    let named = |arg: &Arg| arg.literal().is_some_and(|n| !none(&n) && !cols.free(&n));
    !cols.lists.is_empty()
        && parameters
            .iter()
            .flat_map(|p| call.all(p))
            .any(|a| named(&a) || a.elements().iter().any(named))
}

/// Whether an argument is written `[…]`.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == is_list(*arg),
)]
fn is_written_list(arg: &Arg) -> bool {
    match &arg.is {
        Given::Expr(x) => matches!(x.is, Kind::Array(_)),
        _ => false,
    }
}

/// Whether `eval()` is lowered: `eval(x = e)` or `eval(x := e)`, one assignment or
/// several, each to a name that can be written.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r ==> call.args@.len() > 0,
)]
fn eval_lowered(call: &Call, cols: &Columns) -> bool {
    if call.args.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= call.args@.len(),
        decreases call.args@.len() - i,
    ))]
    while i < call.args.len() {
        let (name, arg) = &call.args[i];
        let assigns = matches!(arg.is, Given::Assign(_));
        let valued = matches!(arg.is, Given::Expr(_)) && !is_written_list(arg);
        if !(assigns || valued && settable(cols, bare(name).as_str())) {
            return false;
        }
        i += 1;
    }
    true
}

/// The text written for a parameter.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(text) ==> (argument(args_of(*call), parameter@) matches Some(arg)
            && spelled(arg) == Some(text@)),
        r is None ==> (argument(args_of(*call), parameter@) matches Some(arg) ==> spelled(arg) is None),
)]
fn written_for(call: &Call, parameter: &str) -> Option<String> {
    let arg = given(call, parameter)?;
    let text = text_written(arg)?;
    Some(text.clone())
}

/// The column a function writes as a stage: its `as`, or its default, or else the
/// field it reads.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(column) ==> output_column(*call) == Some(column@),
)]
fn column_written(call: &Call) -> Option<String> {
    proof! {
        reveal_strlit("replace");
        reveal_strlit("@rawstring");
    }
    let input = if call.name.as_str() == "replace" {
        if given(call, "field").is_some() {
            written_for(call, "field")
        } else {
            Some("@rawstring".to_owned())
        }
    } else {
        match catalogue_input(call) {
            Some(parameter) => written_for(call, parameter.as_str()),
            None => None,
        }
    };
    let output = match given(call, "as") {
        Some(arg) => match text_written(arg) {
            Some(text) => {
                if text.as_str().unicode_len() > 0 {
                    Some(text.clone())
                } else {
                    None
                }
            }
            None => None,
        },
        None => catalogue_output(call),
    };
    let chosen = match output {
        Some(name) => Some(name),
        None => input,
    };
    let name = chosen?;
    Some(bare(name.as_str()))
}

#[verus_verify]
impl Lowerer<'_> {
    /// A function as a stage, also as `field =~ f()`.
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                call_means(old(self).query@, old(flow).cols.layout(), *call, match field {
                    Some(f) => Some(*f),
                    None => None,
                }, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn call_step(
        &mut self,
        call: &Call,
        field: Option<&Arg>,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
            let ghost written = match field {
                Some(f) => Some(*f),
                None => None,
            };
        }
        let mut bound = cloned_call(call);
        if let Some(field) = field {
            bind_field(&mut bound, cloned_arg(field), self.query);
        }
        self.run(&bound, flow, at);
        proof! {
            assert(bound_as(query, *call, written, bound));
            let s = choose|s: Stage|
                run_means(query, before, bound, depth, s, flow.cols.layout()) && flow.may()
                    == #[trigger] behind(was, s);
            assert(call_means(query, before, *call, written, depth, s, flow.cols.layout()));
        }
    }

    /// `!f(...)`, the call saying that it is negated. `!f()` is where the `!`
    /// is, `written`, also after `field =~`.
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                negated_means(old(self).query@, old(flow).cols.layout(), *call, match field {
                    Some(f) => Some(*f),
                    None => None,
                }, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn negated_step(
        &mut self,
        call: &Call,
        written: ByteSpan,
        field: Option<&Arg>,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
            let ghost given_field = match field {
                Some(f) => Some(*f),
                None => None,
            };
        }
        let mut bound = cloned_call(call);
        if let Some(field) = field {
            bind_field(&mut bound, cloned_arg(field), self.query);
        }
        proof! { assert(bound_as(query, *call, given_field, bound)); }
        if self.negated_entry(&bound, flow, at, written) {
            proof! {
                let s = choose|s: Stage|
                    (join_not_means(query, before, bound, depth, s, flow.cols.layout()) || is_box(s))
                        && flow.may() == #[trigger] behind(was, s);
                assert(negated_means(query, before, *call, given_field, depth, s, flow.cols.layout()));
            }
            return;
        }
        // "No page says what `!` makes of" a `regex()` that keeps every event.
        let regex = bound.name.as_str() == "regex"
            && !matches!(switched(&bound, "strict", true), Some(true));
        let tested = if regex {
            None
        } else {
            self.call_tested(&bound, &flow.cols)
        };
        match tested {
            Some(cond) => {
                self.turned(&bound, cond, flow, at, written);
                proof! {
                    let s = choose|s: Stage|
                        test_means(query, before, bound, true, depth, s, flow.cols.layout())
                            && flow.may() == #[trigger] behind(was, s);
                    assert(negated_means(query, before, *call, given_field, depth, s, flow.cols.layout()));
                }
            }
            None => {
                self.boxed_call(&bound, flow, at);
                proof! {
                    let s = choose|s: Stage| is_box(s) && flow.may() == #[trigger] behind(was, s);
                    assert(negated_means(query, before, *call, given_field, depth, s, flow.cols.layout()));
                }
            }
        }
    }

    /// `!f()` of a function that is a filter: the events it does not hold of.
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            true_there(old(self).plans(), old(self).query@, old(flow).cols.layout(), cond.test, says_call(*call, false, old(self).depth as nat)),
            call.name@ == "regex"@ ==> switch(args_of(*call), "strict"@, true) == Some(true),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                test_means(old(self).query@, old(flow).cols.layout(), *call, true, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn turned(
        &mut self,
        call: &Call,
        cond: Cond,
        flow: &mut Flow,
        at: ByteSpan,
        written: ByteSpan,
    ) {
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
            let ghost says = says_call(*call, false, depth);
            let ghost not_says = says_call(*call, true, depth);
        }
        proof! { lemma_turned(*call, depth); }
        let not = self.not_at(cond.test, call.at, written);
        proof! {
            assert forall|w: opentide_semantics::meaning::World, here: opentide_semantics::env::Scope|
                has_plans(w, self.plans()) && #[trigger] sound(ground(w), query, before, here.row)
                implies #[trigger] crate::told::true_when(w, not, here, not_says(asked(ground(w), query, before, here.row))) by {
                let q = asked(ground(w), query, before, here.row);
                assert(crate::told::true_when(w, cond.test, here, says(q)));
                assert(not_says(q) == !says(q));
            }
        }
        proof_with! { Ghost(not_says) }
        self.filter(flow, at, not);
        proof! {
            let s = passing(query, before, not_says);
            lemma_behind_closed(was, s);
            assert(test_means(query, before, *call, true, depth, s, flow.cols.layout()));
        }
    }

    /// `field =~ f(...)`.
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                shorthand_means(old(self).query@, old(flow).cols.layout(), *field, *called, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn shorthand_step(
        &mut self,
        field: &Arg,
        called: &Called,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
        }
        match called {
            Called::Plain(call) => {
                self.call_step(call, Some(field), flow, at);
                proof! {
                    let s = choose|s: Stage|
                        call_means(query, before, *call, Some(*field), depth, s, flow.cols.layout())
                            && flow.may() == #[trigger] behind(was, s);
                    assert(shorthand_means(query, before, *field, *called, depth, s, flow.cols.layout()));
                }
            }
            Called::Not(written, call) => {
                self.negated_step(call, *written, Some(field), flow, at);
                proof! {
                    let s = choose|s: Stage|
                        negated_means(query, before, *call, Some(*field), depth, s, flow.cols.layout())
                            && flow.may() == #[trigger] behind(was, s);
                    assert(shorthand_means(query, before, *field, *called, depth, s, flow.cols.layout()));
                }
            }
            Called::Broken => {
                self.opaque(flow, at, "=~", Why::Unsupported);
                proof! {
                    lemma_behind_closed(was, any_events());
                    assert(shorthand_means(query, before, *field, *called, depth, any_events(), flow.cols.layout()));
                }
            }
        }
    }

    /// A condition, settled and turned, at its places.
    #[verus_spec(r =>
        ensures
            forall|w: opentide_semantics::meaning::World, here: opentide_semantics::env::Scope, x: bool|
                #[trigger] crate::told::true_when(w, of, here, x) ==> crate::told::true_when(w, r, here, !x),
    )]
    fn not_at(&self, of: Predicate, at: ByteSpan, written: ByteSpan) -> Predicate {
        let inner = placed::put(&self.s, of, at);
        let settled = Predicate::settle(inner);
        let kept = placed::put(&self.s, settled, at);
        let made = Predicate::not(kept);
        let r = placed::put(&self.s, made, written);
        proof! {
            assert forall|w: opentide_semantics::meaning::World, here: opentide_semantics::env::Scope, x: bool|
                #[trigger] crate::told::true_when(w, of, here, x) implies crate::told::true_when(w, r, here, !x) by {
                assert forall|p: opentide_semantics::module::Predicate| #[trigger] crate::made::says(r.formal(), p)
                    implies crate::told::tells(w, p, here, !x) by {
                    assert(crate::made::says(made.formal(), p));
                    let q = *p->Not_0;
                    assert(crate::made::says(settled.formal(), q));
                    assert(crate::made::says(of.formal(), *q->Settle_0));
                    crate::told::lemma_not_tells(w, *q->Settle_0, here, x);
                }
            }
        }
        r
    }

    /// A call, its arguments bound.
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                run_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    pub(in crate::cql) fn run(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
        }
        if !call.known || writes_list(call, &flow.cols) {
            let why = if call.known {
                Why::Unsupported
            } else {
                Why::Unresolved
            };
            let of = self.boxed_as(call, why, &flow.cols);
            self.boxed_step(flow, at, of, BoxRows::Any);
            proof! {
                assert(left_open(BoxRows::Any, None) == any_events());
                lemma_behind_closed(was, any_events());
                assert(run_says(0, query, before, *call, depth, any_events(), flow.cols.layout()));
                assert(run_means(query, before, *call, depth, any_events(), flow.cols.layout()));
            }
            return;
        }
        match family_of(call) {
            Family::Aggregate => {
                self.aggregate_entry(call, flow, at);
                proof! {
                    let s = choose|s: Stage|
                        (aggregate_means(query, before, *call, depth, s, flow.cols.layout()) || is_box(s)) && flow.may() == #[trigger] behind(was, s);
                    assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                    assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            Family::Parse => {
                self.parse_entry(call, flow, at);
                proof! {
                    let s = choose|s: Stage|
                        (parse_means(query, before, *call, depth, s, flow.cols.layout()) || is_box(s)) && flow.may() == #[trigger] behind(was, s);
                    assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                    assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            Family::Sequence => {
                self.sequence_entry(call, flow, at);
                proof! {
                    let s = choose|s: Stage|
                        (sequence_means(query, before, *call, depth, s, flow.cols.layout()) || is_box(s)) && flow.may() == #[trigger] behind(was, s);
                    assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                    assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            Family::Sort => {
                self.sort_entry(call, flow, at);
                proof! {
                    let s = choose|s: Stage|
                        (sort_means(query, before, *call, depth, s, flow.cols.layout()) || is_box(s)) && flow.may() == #[trigger] behind(was, s);
                    assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                    assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            Family::Array => {
                self.array_entry(call, flow, at);
                proof! {
                    let s = choose|s: Stage|
                        (array_means(query, before, *call, depth, s, flow.cols.layout()) || is_box(s)) && flow.may() == #[trigger] behind(was, s);
                    assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                    assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            Family::Correlate => {
                self.correlate_entry(call, flow, at);
                proof! {
                    let s = choose|s: Stage|
                        (correlate_means(query, before, *call, depth, s, flow.cols.layout()) || is_box(s)) && flow.may() == #[trigger] behind(was, s);
                    assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                    assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            Family::Join => {
                self.join_entry(call, flow, at);
                proof! {
                    let s = choose|s: Stage|
                        (join_means(query, before, *call, depth, s, flow.cols.layout()) || is_box(s)) && flow.may() == #[trigger] behind(was, s);
                    assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                    assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            Family::CreateEvents => {
                self.create_entry(call, flow, at);
                proof! {
                    let s = choose|s: Stage|
                        (create_events_means(*call, s) || is_box(s)) && flow.may() == #[trigger] behind(was, s);
                    assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                    assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            Family::DropEvent => {
                self.drop_event(call, flow, at);
                proof! {
                    let s = choose|s: Stage|
                        (args_of(*call).len() == 0 && !call.stray && s == drop_event_stage() || is_box(s)) && flow.may() == #[trigger] behind(was, s);
                    assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                    assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            Family::Eval => {
                self.eval(call, flow, at);
                proof! {
                    let s = choose|s: Stage|
                        ((exists|f: nat| #[trigger] eval_says(f, query, before, *call, depth, s, flow.cols.layout())) || is_box(s))
                            && flow.may() == #[trigger] behind(was, s);
                    if !is_box(s) {
                        let f = choose|f: nat| #[trigger] eval_says(f, query, before, *call, depth, s, flow.cols.layout());
                        assert(run_says(f, query, before, *call, depth, s, flow.cols.layout()));
                    } else {
                        assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                    }
                    assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                }
            }
            Family::Rename => {
                if self.renaming(call, flow, at) {
                    proof! {
                        let s = rename_stage(*call)->0;
                        lemma_behind_closed(was, s);
                        assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                        assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                    }
                } else {
                    self.boxed_call(call, flow, at);
                    proof! {
                        let s = choose|s: Stage| is_box(s) && flow.may() == #[trigger] behind(was, s);
                        assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                        assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                    }
                }
            }
            Family::Drop => {
                if self.dropping(call, flow, at) {
                    proof! {
                        let s = drop_stage(*call)->0;
                        lemma_behind_closed(was, s);
                        assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                        assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                    }
                } else {
                    self.boxed_call(call, flow, at);
                    proof! {
                        let s = choose|s: Stage| is_box(s) && flow.may() == #[trigger] behind(was, s);
                        assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                        assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                    }
                }
            }
            Family::Select => {
                if self.selecting(call, flow, at) {
                    proof! {
                        let s = select_stage(*call)->0;
                        lemma_behind_closed(was, s);
                        assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                        assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                    }
                } else {
                    self.boxed_call(call, flow, at);
                    proof! {
                        let s = choose|s: Stage| is_box(s) && flow.may() == #[trigger] behind(was, s);
                        assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                        assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                    }
                }
            }
            Family::Default => {
                if self.defaulting(call, flow, at) {
                    proof! {
                        let s = default_stage(*call)->0;
                        lemma_behind_closed(was, s);
                        assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                        assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                    }
                } else {
                    self.boxed_call(call, flow, at);
                    proof! {
                        let s = choose|s: Stage| is_box(s) && flow.may() == #[trigger] behind(was, s);
                        assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                        assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                    }
                }
            }
            Family::Other => {
                if self.field_entry(call, flow, at) {
                    proof! {
                        let s = choose|s: Stage| (field_means(query, before, *call, depth, s, flow.cols.layout()) || is_box(s)) && flow.may() == #[trigger] behind(was, s);
                        assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                        assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                    }
                    return;
                }
                match self.call_tested(call, &flow.cols) {
                    Some(cond) => {
                        self.passed_on(call, cond, flow, at);
                        proof! {
                            let s = choose|s: Stage| test_means(query, before, *call, false, depth, s, flow.cols.layout()) && flow.may() == #[trigger] behind(was, s);
                            assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                            assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                        }
                    }
                    None => {
                        if self.value_step(call, flow, at) {
                            proof! {
                                let s = choose|s: Stage| value_means(query, before, *call, depth, s, flow.cols.layout()) && flow.may() == #[trigger] behind(was, s);
                                assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                                assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                            }
                        } else {
                            self.boxed_call(call, flow, at);
                            proof! {
                                let s = choose|s: Stage| is_box(s) && flow.may() == #[trigger] behind(was, s);
                                assert(run_says(0, query, before, *call, depth, s, flow.cols.layout()));
                                assert(run_means(query, before, *call, depth, s, flow.cols.layout()));
                            }
                        }
                    }
                }
            }
        }
    }

    /// A call as its box, after the stages there are.
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage| is_box(s) && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn boxed_call(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        proof_decl! { let ghost was = flow.may(); }
        self.box_call(call, flow, at);
        proof! {
            let (rows, fields) = choose|rows: BoxRows, fields: Option<Set<Text>>|
                flow.may() == behind(was, #[trigger] left_open(rows, fields));
            let s = left_open(rows, fields);
            lemma_behind_closed(was, s);
            assert(is_box(s) && flow.may() == behind(was, s));
        }
    }

    /// A function that is a filter, as a stage: the events it holds of, with the
    /// fields of its named groups.
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            true_there(old(self).plans(), old(self).query@, old(flow).cols.layout(), cond.test, says_call(*call, false, old(self).depth as nat)),
            captures_fit(old(self).plans(), old(self).query@, old(flow).cols.layout(), cond.extracts@, call_captures(old(self).query@, *call, old(self).depth as nat)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                test_means(old(self).query@, old(flow).cols.layout(), *call, false, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn passed_on(&mut self, call: &Call, cond: Cond, flow: &mut Flow, at: ByteSpan) {
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
            let ghost says = says_call(*call, false, depth);
            let ghost of = call_captures(query, *call, depth);
        }
        let written = groups_writable(&flow.cols, &cond.extracts);
        proof! {
            assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 == cond.extracts@[i].0@ by {}
            if written {
                assert forall|i: int| 0 <= i < of.len() implies writable(before, (#[trigger] of[i]).0)
                    && can_set(before, of[i].0) by {
                    assert(writable(before, cond.extracts@[i].0@));
                    assert(of[i].0 == cond.extracts@[i].0@);
                }
            } else {
                let k = choose|k: int| 0 <= k < cond.extracts@.len() && !writable(before, (#[trigger] cond.extracts@[k]).0@);
                assert(of[k].0 == cond.extracts@[k].0@);
            }
        }
        // A group over an array that is one column would write a part of it.
        if !written {
            self.opaque(flow, at, call.name.as_str(), Why::Unsupported);
            proof! {
                lemma_behind_closed(was, any_events());
                assert(test_means(query, before, *call, false, depth, any_events(), flow.cols.layout()));
            }
            return;
        }
        proof_with! { Ghost(says) }
        self.filter(flow, at, cond.test);
        proof_with! { Ghost(of) }
        self.extract(flow, cond.extracts, at);
        proof! {
            let filtered = passing(query, before, says);
            let s = captured(filtered, query, before, of);
            if of.len() > 0 {
                lemma_behind_then(was, filtered, each_by(takes(query, before, of)));
            }
            assert(flow.may() == behind(was, s));
            lemma_behind_closed(was, s);
            assert(test_means(query, before, *call, false, depth, s, flow.cols.layout()));
        }
    }

    /// A function that gives a value, as a stage: the value written to its column.
    /// Whether it is one that is lowered.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && exists|s: Stage|
                    value_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout())
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn value_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
            let ghost says = value_of_call(*call, depth);
        }
        let Some((value, number)) = self.call_valued(call, &flow.cols) else {
            return false;
        };
        let Some(column) = column_written(call) else {
            return false;
        };
        if !settable(&flow.cols, column.as_str()) {
            return false;
        }
        proof_decl! { let ghost unplaced = value; }
        let placed = placed::term(&self.s, value, at);
        proof! { lemma_as_worth(self.plans(), query, before, placed, unplaced, says); }
        proof_with! { Ghost(says) }
        self.set(flow, at, column.as_str(), placed, number);
        proof! {
            let s = each_by(assigns(column@, says));
            lemma_behind_closed(was, s);
            assert(value_means(query, before, *call, depth, s, flow.cols.layout()));
        }
        true
    }

    /// `dropEvent()`: "simply an alias for false".
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (args_of(*call).len() == 0 && !call.stray && s == drop_event_stage() || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn drop_event(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        proof_decl! {
            let ghost (query, was, before) = (self.query@, flow.may(), flow.cols.layout());
            let ghost says: Test = |q: Asked| false;
        }
        if call.stray || !call.args.is_empty() {
            self.boxed_call(call, flow, at);
            return;
        }
        let never = placed::literal(&self.s, false, at);
        proof_with! { Ghost(says) }
        self.filter(flow, at, never);
        proof! {
            let kept = passing(query, before, says);
            let dropped = drop_event_stage();
            let (given, more) = (behind(was, kept), behind(was, dropped));
            assert forall|g: Ground, a: Events| #[trigger] given(g, a) implies more(g, a) by {
                let (b, made) = choose|b: Events, made: Events|
                    #[trigger] was(g, b) && #[trigger] kept(g, b, made) && all_alike(made, a);
                lemma_none_pass(g, query, before, b, made);
                assert(dropped(g, b, made));
                assert(was(g, b) && dropped(g, b, made) && all_alike(made, a));
            }
            drops::lemma_weaker(flow.plan.formal(), self.plans(), flow.shape(query), given, more);
            flow.said@ = more;
            lemma_behind_closed(was, dropped);
        }
    }

    /// `eval()`: its assignments one after another, each reading what those before it
    /// wrote.
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                ((exists|f: nat| #[trigger] eval_says(f, old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()))
                    || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn eval(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !eval_lowered(call, &flow.cols) {
            self.boxed_call(call, flow, at);
            return;
        }
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
            let ghost first = self.plans();
            let ghost mut said: Seq<Stage> = Seq::empty();
            let ghost mut fuel: nat = 1;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= call.args@.len(),
                call.args@.len() > 0,
                self.query@ == query,
                self.query == old(self).query,
                self.depth == old(self).depth,
                self.depth as nat == depth,
                has_all(self.plans(), first),
                flow.told(query, self.plans()),
                staged(*flow),
                said.len() == i,
                i == 0 ==> flow.may() == was,
                i > 0 ==> flow.may() == behind(was, composed(said)),
                forall|k: int|
                    0 <= k < i ==> argument_says(fuel, query, *call, depth, k, #[trigger] said[k]),
            decreases call.args@.len() - i,
        ))]
        while i < call.args.len() {
            proof_decl! {
                let ghost (may, cols) = (flow.may(), flow.cols.layout());
                let ghost mut one: Stage = any_events();
                let ghost mut less: nat = 0;
            }
            let (name, arg) = &call.args[i];
            proof! { assert(args_of(*call)[i as int] == (name@, *arg)); }
            match &arg.is {
                Given::Assign(assignment) => {
                    self.assignment_step(assignment, flow, at);
                    proof! {
                        one = choose|s: Stage|
                            assign_means(query, cols, *assignment, depth, s, flow.cols.layout())
                                && flow.may() == #[trigger] behind(may, s);
                        less = choose|f: nat| #[trigger] assign_says(f, query, cols, *assignment, depth, one, flow.cols.layout());
                        assert(evaluated(less, query, cols, name@, *arg, depth, one, flow.cols.layout()));
                    }
                }
                _ => {
                    let column = bare(name);
                    if !is_written_list(arg) && settable(&flow.cols, column.as_str()) {
                        let (value, number) = self.argued(arg, &flow.cols);
                        proof_decl! { let ghost says = value_of_arg(*arg, depth); }
                        proof! { assert(says =~= (|q: Asked| meaning::arg_value(q, *arg, depth))); }
                        proof_with! { Ghost(says) }
                        self.set(flow, at, column.as_str(), value, number);
                        proof! {
                            one = each_by(assigns(column@, says));
                            lemma_behind_closed(may, one);
                        }
                    } else {
                        self.opaque(flow, at, "eval", Why::Unsupported);
                        proof! {
                            lemma_behind_closed(may, one);
                            assert(left_open(BoxRows::Any, None) == any_events());
                            assert(is_box(one));
                        }
                    }
                    proof! { assert(evaluated(less, query, cols, name@, *arg, depth, one, flow.cols.layout())); }
                }
            }
            proof! {
                let now = said.push(one);
                if i == 0 {
                    assert(composed(now) == one);
                } else {
                    lemma_composed_more(said, one);
                    lemma_behind_then(was, composed(said), one);
                }
                let old_fuel = fuel;
                if less >= fuel {
                    fuel = less + 1;
                }
                assert forall|k: int| 0 <= k < i + 1 implies argument_says(fuel, query, *call, depth, k, #[trigger] now[k]) by {
                    if k < i {
                        assert(argument_says(old_fuel, query, *call, depth, k, said[k]));
                        let (l, between, next) = choose|l: nat, between: Layout, next: Layout|
                            #[trigger] chained(l, between, next) && l < old_fuel && evaluated(l, query, between, args_of(*call)[k].0, args_of(*call)[k].1, depth, said[k], next);
                        assert(chained(l, between, next) && l < fuel && evaluated(l, query, between, args_of(*call)[k].0, args_of(*call)[k].1, depth, now[k], next));
                    } else {
                        assert(chained(less, cols, flow.cols.layout()) && less < fuel && evaluated(less, query, cols, args_of(*call)[k].0, args_of(*call)[k].1, depth, now[k], flow.cols.layout()));
                    }
                }
                said = now;
            }
            i += 1;
        }
        proof! {
            let s = composed(said);
            assert(eval_says(fuel, query, before, *call, depth, s, flow.cols.layout()));
        }
    }

    /// `field := value`. A function that is a stage writes the column itself.
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                assign_means(old(self).query@, old(flow).cols.layout(), *assignment, old(self).depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::cql) fn assignment_step(
        &mut self,
        assignment: &Assignment,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost (query, depth, was, before) = (self.query@, self.depth as nat, flow.may(), flow.cols.layout());
        }
        let free = match text_written(&assignment.field) {
            Some(name) => settable(&flow.cols, bare(name.as_str()).as_str()),
            None => false,
        };
        if free {
            // A function that is a stage writes the column itself.
            if let Kind::Call(call) = &assignment.value.is {
                let stage = !self.is_value_call(call, &flow.cols) && given(call, "as").is_none();
                if stage {
                    let mut bound = cloned_call(call);
                    let to = cloned_arg(&assignment.field);
                    if !has_as(call) {
                        bound.stray = true;
                    }
                    // Its page assigns it to a name, and shows the result under
                    // the function's own.
                    proof! { reveal_strlit("array:reduceColumn"); }
                    if call.name.as_str() == "array:reduceColumn" {
                        bound.stray = true;
                    }
                    bound.args.push(("as".to_owned(), to));
                    proof! {
                        assert(args_of(bound) =~= args_of(*call).push(("as"@, *assignment.field)));
                        assert(with_output(*call, *assignment.field, bound));
                    }
                    self.run(&bound, flow, at);
                    proof! {
                        let s = choose|s: Stage|
                            run_means(query, before, bound, depth, s, flow.cols.layout())
                                && flow.may() == #[trigger] behind(was, s);
                        let f = choose|f: nat| #[trigger] run_says(f, query, before, bound, depth, s, flow.cols.layout());
                        assert(assign_says(f + 1, query, before, *assignment, depth, s, flow.cols.layout()));
                        assert(assign_means(query, before, *assignment, depth, s, flow.cols.layout()));
                    }
                    return;
                }
            }
            if self.assigning(assignment, flow, at) {
                proof! {
                    let s = assign_stage(*assignment, depth)->0;
                    lemma_behind_closed(was, s);
                    assert(assign_says(0, query, before, *assignment, depth, s, flow.cols.layout()));
                    assert(assign_means(query, before, *assignment, depth, s, flow.cols.layout()));
                }
                return;
            }
        }
        self.opaque(flow, at, ":=", Why::Unsupported);
        proof! {
            lemma_behind_closed(was, any_events());
            assert(left_open(BoxRows::Any, None) == any_events());
            assert(is_box(any_events()));
            assert(assign_says(0, query, before, *assignment, depth, any_events(), flow.cols.layout()));
            assert(assign_means(query, before, *assignment, depth, any_events(), flow.cols.layout()));
        }
    }

    /// The box of a call, for the reason there is. Another proof is to say that none of
    /// its arguments stops.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            never_stop(old(self).plans(), r.args@),
    )]
    fn boxed_as(&mut self, call: &Call, why: Why, cols: &Columns) -> Boxed {
        self.signature_box(call, why, cols)
    }

    /// TEMPORARY contract: the functions that are filters.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(c) ==> true_there(old(self).plans(), old(self).query@, cols.layout(), c.test, says_call(*call, false, old(self).depth as nat))
                && captures_fit(old(self).plans(), old(self).query@, cols.layout(), c.extracts@, call_captures(old(self).query@, *call, old(self).depth as nat)),
    )]
    fn call_tested(&mut self, call: &Call, cols: &Columns) -> Option<Cond> {
        self.call_test(call, cols)
    }

    /// TEMPORARY contract: the value of a function, and whether it is a number.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(v) ==> worth_there(old(self).plans(), old(self).query@, cols.layout(), v.0, value_of_call(*call, old(self).depth as nat))
                && holds_field(old(self).plans(), old(self).query@, cols.layout(), value_of_call(*call, old(self).depth as nat), v.1),
    )]
    fn call_valued(&mut self, call: &Call, cols: &Columns) -> Option<(Term, bool)> {
        let (term, ty) = self.function_value(call, cols)?;
        Some((term, ty == Ty::Num))
    }

    /// Whether a function gives a value or is a filter. Nothing is claimed of it.
    #[verus_verify(external_body)]
    #[verus_spec(
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
    )]
    fn is_value_call(&mut self, call: &Call, cols: &Columns) -> bool {
        self.function_value(call, cols).is_some() || self.call_test(call, cols).is_some()
    }

    /// TEMPORARY contract: the negated joins. Whether the call is one of them.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> negates_join(call.name@) && final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (join_not_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn negated_entry(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        written: ByteSpan,
    ) -> bool {
        match call.name.as_str() {
            "match" => self.match_table(call, flow, at, Some(written)),
            "matchAsArray" => self.match_array(call, flow, at, Some(written)),
            "selfJoinFilter" => self.self_join_filter(call, flow, at, Some(written)),
            "join" => return self.joined(call, flow, at, Some(written)),
            _ => return false,
        }
        true
    }

    /// TEMPORARY contract: `lowercase()`, `parseFixedWidth()`, the flags of a number
    /// and the two beta functions. Whether the call is one of them.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> field_function(call.name@) && final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (field_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn field_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        self.field_step(call, flow, at)
    }

    /// TEMPORARY contract: the aggregate functions.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (aggregate_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn aggregate_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        match call.name.as_str() {
            "groupBy" => self.group_by(call, flow, at),
            "top" => self.top(call, flow, at),
            "sankey" => self.sankey(call, flow, at),
            "bucket" | "timeChart" => self.bucket(call, flow, at),
            "array:intersection" => self.array_intersection(call, flow, at),
            "appendAggregation" => self.append_aggregation(call, flow, at),
            _ => self.stats_step(call, flow, at),
        }
    }

    /// TEMPORARY contract: `parseCsv()`, `kvParse()` and `parseJson()`.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (parse_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn parse_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let done = match call.name.as_str() {
            "parseCsv" => self.parse_csv(call, flow, at),
            "kvParse" => self.kv_parse(call, flow, at),
            _ => {
                self.parse_json(call, flow, at);
                true
            }
        };
        if !done {
            self.box_call(call, flow, at);
        }
    }

    /// TEMPORARY contract: the functions that read the rows in their order.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (sequence_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn sequence_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.sequence_step(call, flow, at);
    }

    /// TEMPORARY contract: `sort()`, `table()`, `head()` and `tail()`.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (sort_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn sort_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        match call.name.as_str() {
            "sort" => self.sort(call, flow, at),
            "table" => self.table(call, flow, at),
            _ => self.ends(call, flow, at),
        }
    }

    /// TEMPORARY contract: the functions of arrays.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn array_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        match call.name.as_str() {
            "split" => self.split(call, flow, at),
            "splitString" => self.split_list(call, flow, at),
            "array:sort" => self.sort_array(call, flow, at),
            "array:reduceColumn" => self.reduce_column(call, flow, at),
            "array:reduceAll" => self.reduce_all(call, flow, at),
            _ => self.array_step(call, flow, at),
        }
    }

    /// TEMPORARY contract: `correlate()`.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (correlate_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn correlate_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.correlate(call, flow, at);
    }

    /// TEMPORARY contract: the joins and the tables.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn join_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        match call.name.as_str() {
            "join" => self.join(call, flow, at),
            "selfJoin" => self.self_join(call, flow, at),
            "selfJoinFilter" => self.self_join_filter(call, flow, at, None),
            "match" => self.match_table(call, flow, at, None),
            "matchAsArray" => self.match_array(call, flow, at, None),
            "defineTable" => self.define_table(call, flow, at),
            _ => self.read_file(call, flow, at),
        }
    }

    /// TEMPORARY contract: `createEvents()`.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (create_events_means(*call, s) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn create_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.create_events(call, flow, at);
    }

    /// TEMPORARY contract: `[f(), g()]`.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (stats_means(old(self).query@, old(flow).cols.layout(), functions@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn stats_entry(&mut self, functions: &[Arg], flow: &mut Flow, at: ByteSpan) {
        self.shorthand_stats(functions, flow, at);
    }

    /// TEMPORARY contract: `case { }`.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (case_means(old(self).query@, old(flow).cols.layout(), branches@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn case_entry(
        &mut self,
        branches: &[Pipeline],
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        self.case_step(branches, flow, at);
    }

    /// TEMPORARY contract: `match { }`.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (match_means(old(self).query@, old(flow).cols.layout(), *field, branches@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn match_entry(
        &mut self,
        field: &Arg,
        branches: &[Matched],
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        self.match_step(field, branches, flow, at);
    }

    /// TEMPORARY contract: a saved search.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (saved_means(old(self).query@, old(flow).cols.layout(), at, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn saved_entry(&mut self, at: ByteSpan, flow: &mut Flow) {
        self.saved_step(at, flow);
    }
}

verus! {

/// A filter that holds of no row lets no event pass.
proof fn lemma_none_pass(g: Ground, query: Text, cols: Layout, before: Events, after: Events)
    requires
        passing(query, cols, |q: Asked| false)(g, before, after),
    ensures
        after =~= Seq::empty(),
{
    if after.len() > 0 {
        let holds = |e: Event| (|q: Asked| false)(asked(g, query, cols, row_of(e)));
        assert(after =~= before.filter(holds));
        before.filter_lemma(holds);
        assert(holds(after[0]));
    }
}

/// `!f()` holds where `f()` does not, but for a `regex()` that keeps every event.
proof fn lemma_turned(call: Call, depth: nat)
    requires
        call.name@ == "regex"@ ==> switch(args_of(call), "strict"@, true) == Some(true),
    ensures
        forall|q: Asked| #[trigger]
            says_call(call, true, depth)(q) == !says_call(call, false, depth)(q),
{
    reveal_strlit("true");
    reveal_strlit("false");
    assert forall|q: Asked| #[trigger]
        says_call(call, true, depth)(q) == !says_call(call, false, depth)(q) by {
        let args = args_of(call);
        assert(meaning::said(q, call.name@, args, true, call.at, depth) == meaning::said(
            q,
            call.name@,
            args,
            false,
            call.at,
            depth,
        ));
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use opentide_cql::reading::{self, Call, Stage};

    use super::{
        catalogue_input, catalogue_output, cloned_arg, cloned_call, has_as, parameter_for_field,
        same_text,
    };

    fn call(query: &str) -> Call {
        let (tree, _) = opentide_cql::parser::parse(query);
        let pipeline = reading::pipeline(query, &tree).expect("a pipeline");
        match pipeline.steps.into_iter().next().map(|step| step.is) {
            Some(Stage::Call(call)) => call,
            other => panic!("no call: {other:?}"),
        }
    }

    /// The questions to the catalogue answer of the function what it says of it.
    #[test]
    fn the_catalogue_is_asked_of_the_function() {
        let abs = call("math:abs(x)");
        assert_eq!(catalogue_output(&abs).as_deref(), Some("_abs"));
        assert_eq!(catalogue_input(&abs).as_deref(), Some("field"));
        assert!(has_as(&abs));
        assert_eq!(
            parameter_for_field(&call("regex(\"a\")")).as_deref(),
            Some("field")
        );
        let none = call("createEvents(a)");
        assert_eq!(catalogue_output(&none), None);
        assert_eq!(parameter_for_field(&none), None);
        assert!(!has_as(&none));
    }

    /// Two places read the same when their text is, and a copy is what it copies.
    #[test]
    fn places_and_copies() {
        let query = "join({x}, field=aid, key=aid)";
        let join = call(query);
        let at = |name: &str| join.get(name).expect(name).at;
        assert!(same_text(query, at("field"), at("key")));
        assert!(!same_text(query, at("field"), join.at));
        assert_eq!(cloned_call(&join), join);
        assert_eq!(&cloned_arg(&join.args[0].1), &join.args[0].1);
    }
}
