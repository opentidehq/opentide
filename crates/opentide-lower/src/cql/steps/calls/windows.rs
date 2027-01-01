//! The events that a subquery reads: those of the query's own search, or those of the
//! window that its `start` and `end` give as relative times.
//!
//! "The defaults for all these parameters are inherited from the primary query"
//! (functions-join). A time is so long "before the end of the main query", and a plan
//! writes it as `subtract(end, duration)`. A call that gives `repo` or `view`, or a time
//! that is not such a span above zero, or one whose nanoseconds 64 bits do not hold, is
//! left to the vendor.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;

use super::super::super::SOURCE;
use super::super::super::numbers::lasting::milliseconds;
use super::super::super::steps::written::{given, text_written};
use crate::form::{Constant, Duration, Plan, Reach, Term};

#[cfg(verus_keep_ghost)]
use super::super::super::flow::boxes::lemma_no_keys;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::first_layout;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::columns;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::windows::{
    bounds, has_edge, lemma_own_bound, lemma_span_bound, lemma_window_flows, lemma_windowed_closed,
    reads_between,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::once_each;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    source_known, source_of, span_given, windowed_events,
};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_reach, lemma_source_windowed};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_is, lemma_known};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

#[verus_verify]
impl Lowerer<'_> {
    /// One edge of the window: the run's own where the parameter is not given, else so
    /// long before the end of the run.
    #[verus_spec(r =>
        ensures
            r matches Some(t) ==> span_given(args_of(*call), name@) is Some
                && forall|x: means::Term| #[trigger] says_term(t.formal(), x) ==> bounds(
                    x,
                    span_given(args_of(*call), name@)->0,
                    start,
                ) && has_edge(x),
    )]
    fn window_edge(&self, call: &Call, name: &str, start: bool, at: ByteSpan) -> Option<Term> {
        let Some(arg) = given(call, name) else {
            let edge = Term::edge(start);
            proof_decl! { let ghost made = edge.formal(); }
            let r = placed::term(&self.s, edge, at);
            proof! {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies bounds(
                    x,
                    None,
                    start,
                ) && has_edge(x) by {
                    assert(says_term(made, x));
                    lemma_own_bound(x, start);
                }
            }
            return Some(r);
        };
        let text = text_written(arg)?;
        let many = milliseconds(text.as_str())?;
        if many <= 0 {
            return None;
        }
        let nanos = many.checked_mul(1_000_000)?;
        let end = Term::edge(false);
        proof_decl! { let ghost end_made = end.formal(); }
        let end = placed::term(&self.s, end, arg.at);
        let length = Constant::Duration(Duration(nanos));
        proof_decl! { let ghost length_of = length; }
        let before = Term::constant(length);
        proof_decl! { let ghost before_made = before.formal(); }
        let before = placed::term(&self.s, before, arg.at);
        let args = vec![end, before];
        proof_decl! { let ghost of = args@; }
        let moved = Term::call("subtract", args);
        proof_decl! { let ghost made = moved.formal(); }
        let r = placed::term(&self.s, moved, arg.at);
        proof! {
            assert(span_given(args_of(*call), name@) == Some(Some(many as int)));
            reveal_strlit("subtract");
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies bounds(
                x,
                Some(many as int),
                start,
            ) && has_edge(x) by {
                assert(says_term(made, x));
                let (f, xs) = (x->Call_0, x->Call_1);
                lemma_known("subtract"@, each(of), f);
                assert(f == means::Function::Subtract);
                assert(says_term(each(of)->List_0[0], xs[0]) && says_term(
                    each(of)->List_0[1],
                    xs[1],
                ));
                assert(says_term(end_made, xs[0]));
                assert(xs[0] == means::Term::End);
                assert(says_term(before_made, xs[1]));
                let v = xs[1]->Const_0;
                lemma_constant_is(length_of, v);
                assert(xs =~= seq![
                    means::Term::End,
                    means::Term::Const(Value::Duration(many * 1_000_000)),
                ]);
                lemma_span_bound(xs, many as int, start);
            }
        }
        Some(r)
    }

    /// The flow over the events that the subquery of a call reads, for one written at
    /// `at`. A call that is not read here is left to the vendor.
    #[verus_spec(r =>
        requires
            once_each(args_of(*call)),
        ensures
            r matches Some(f) ==> f.told(self.query@, self.plans()) && staged(f)
                && f.cols.layout() == first_layout() && f.may() == source_of(self.query@, args_of(*call))
                && source_known(args_of(*call)),
    )]
    pub(super) fn source_flow(&self, call: &Call, at: ByteSpan) -> Option<Flow> {
        if given(call, "repo").is_some() || given(call, "view").is_some() {
            return None;
        }
        if given(call, "start").is_none() && given(call, "end").is_none() {
            return Some(self.subquery_flow(at));
        }
        let from = self.window_edge(call, "start", true, call.at)?;
        let to = self.window_edge(call, "end", false, call.at)?;
        let names = [SOURCE.to_owned()];
        let source = Plan::source(&names);
        proof_decl! {
            let ghost plain = source.formal();
            let ghost (f, t) = (from, to);
        }
        let reach = Reach::Between(from, to);
        proof_decl! { let ghost said = reach; }
        let windowed = source.window_of(reach);
        proof_decl! { let ghost made = windowed.formal(); }
        let plan = placed::plan(&self.s, windowed, at);
        proof_decl! {
            let ghost query = self.query@;
            let ghost start = span_given(args_of(*call), "start"@)->0;
            let ghost end = span_given(args_of(*call), "end"@)->0;
            let ghost may = windowed_events(query, start, end);
            let ghost formal = plan.formal();
        }
        proof! {
            reveal_strlit("events");
            let name = crate::form::Value::formal(names@[0]);
            assert(names@.len() == 1 && names@[0]@ == "events"@);
            let name = opentide_semantics::json::Json::Str("events"@);
            assert(is_node(made, "source"@, seq![("name"@, name)] + seq![("window"@, said.says())]));
            assert(seq![("name"@, name)] + seq![("window"@, said.says())]
                =~= seq![("name"@, name), ("window"@, said.says())]);
            assert forall|p: means::Plan| #[trigger] says_plan(formal, p) implies reads_between(
                p,
                start,
                end,
            ) by {
                assert(says_plan(made, p));
                lemma_source_windowed(made, name, said.says(), p);
                if let means::Plan::Source { window, .. } = p {
                    lemma_reach(said, window);
                }
            }
        }
        proof_with! { Ghost(may) }
        let flow = Flow::new(plan);
        proof! {
            lemma_no_keys();
            lemma_window_flows(formal, self.plans(), flow.shape(query), start, end);
            lemma_windowed_closed(query, start, end);
            assert(columns(flow.cols.kept().1) =~= Seq::empty());
        }
        Some(flow)
    }
}
