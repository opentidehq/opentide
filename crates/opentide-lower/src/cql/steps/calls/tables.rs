//! `defineTable()`: the events go on as they are.
//!
//! "Executes a subquery that generates an in-memory, ad-hoc table based on its results" and
//! "Must Come Before Main query" (functions-definetable). The usual form (`query`, `name` and
//! `include`) is proved here: the stage changes no event, and its subquery is one that the
//! pages read, one call deeper. Which rows the table has is said where a function reads it,
//! and those (`match()`, `readFile()`) are not proved yet. A call with `start`, `end`, a
//! `*` or another form is left to `join_entry`.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;

use super::super::super::join::Table;
use super::super::super::{DEPTH, SOURCE};
use crate::form::{Plan, Term};

#[cfg(verus_keep_ghost)]
use super::super::super::flow::boxes::lemma_no_keys;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::{first_layout, lemma_searched_closed, lemma_source_flows};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_nodes::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::columns;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, flows};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::DEPTH as DEPTH_READ;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::branches::chain_tried;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::chain::{reads_chain, searched, step_means};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{of_parameters, once_each};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    braced, define_stage, defined_says, inner, inner_steps, piped, rows_tried, stage_tried,
    table_include, table_rows,
};
use super::super::super::steps::written::{each_once, given, names_written, text_written};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, lemma_more_names, table_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

verus! {

/// A flow told in a session is told in one that has more plans.
proof fn lemma_told_more(flow: Flow, query: Text, of: Names, more: Names)
    requires
        flow.told(query, of),
        has_all(more, of),
    ensures
        flow.told(query, more),
{
    let j = flow.plan.formal();
    let s = flow.shape(query);
    let may = flow.may();
    let sat = |g: Ground, rows: opentide_semantics::env::Table|
        super::super::super::flow::sits(g, s, may, rows);
    assert(table_of(j, of, sat)) by {
        reveal(table_of);
    }
    lemma_more_names(j, of, more, sat);
    assert(flows(j, more, s, may)) by {
        reveal(table_of);
    }
}

/// A pipeline that was read one deeper is one that a call may mean.
proof fn lemma_read_inside(
    query: Text,
    cols: Layout,
    p: Pipeline,
    depth: nat,
    stages: Seq<Stage>,
    end: Layout,
)
    requires
        depth + 1 < DEPTH_READ,
        reads_chain(step_means(query, (depth + 1) as nat), cols, p.steps@, stages, end),
    ensures
        inner(query, cols, p, depth, piped(stages)),
{
    assert(chain_tried(stages, end));
    assert(inner_steps(query, cols, p.steps@, depth, piped(stages)));
}

/// What there may be before a stage that changes nothing, there may be behind it.
proof fn lemma_kept_on(may: May, g: Ground, after: Events)
    requires
        may(g, after),
    ensures
        behind(may, define_stage())(g, after),
{
    assert(define_stage()(g, after, after));
    assert(all_alike(after, after));
}

} // verus!

/// The pipeline that an argument writes in braces.
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> braced(*arg) == Some(*p),
)]
fn in_braces(arg: &Arg) -> Option<&Pipeline> {
    match &arg.is {
        Given::Expr(x) => match &x.is {
            Kind::Subquery(Some(p)) => Some(p),
            _ => None,
        },
        _ => None,
    }
}

/// Each name once: a column asked for twice is one column.
#[verus_spec()]
fn each_name_once(names: Vec<String>) -> Vec<String> {
    let mut once: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let mut seen = false;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < names@.len(),
                k <= once@.len(),
            decreases once@.len() - k,
        ))]
        while k < once.len() {
            if once[k].as_str() == names[i].as_str() {
                seen = true;
            }
            k += 1;
        }
        if !seen {
            once.push(names[i].clone());
        }
        i += 1;
    }
    once
}

#[verus_verify]
impl Lowerer<'_> {
    /// A flow over the events of the search, for a subquery written at `at`.
    #[verus_spec(r =>
        ensures
            r.told(self.query@, self.plans()),
            staged(r),
            r.cols.layout() == first_layout(),
    )]
    fn subquery_flow(&self, at: ByteSpan) -> Flow {
        let names = [SOURCE.to_owned()];
        let source = Plan::source(&names);
        proof_decl! { let ghost made = source.formal(); }
        let plan = placed::plan(&self.s, source, at);
        proof_decl! {
            let ghost query = self.query@;
            let ghost said = searched(query, first_layout());
            let ghost formal = plan.formal();
        }
        proof! {
            assert(names@.map_values(|n: String| n@) =~= seq!["events"@]);
            assert forall|p: means::Plan| #[trigger] says_plan(formal, p) implies says_plan(made, p) by {}
        }
        proof_with! { Ghost(said) }
        let flow = Flow::new(plan);
        proof! {
            lemma_no_keys();
            lemma_source_flows(formal, self.plans(), flow.shape(query));
            lemma_searched_closed(query, first_layout());
            assert(columns(flow.cols.kept().1) =~= Seq::empty());
        }
        flow
    }

    /// `defineTable()` in its usual form. Whether the call is of it; where it is not, the
    /// flow and the plans are as they were.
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
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "the flow is the proof's alone: no event changes"
        )
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    pub(super) fn define_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost (was, had) = (flow.may(), self.plans());
            let ghost args = args_of(*call);
        }
        let parameters = ["query", "name", "include"];
        if call.name.as_str() != "defineTable"
            || call.stray
            || self.depth >= DEPTH / 4
            || !each_once(call, &parameters)
        {
            return false;
        }
        let Some(name) = given(call, "name") else {
            return false;
        };
        let Some(name) = text_written(name) else {
            return false;
        };
        if name.as_str().unicode_len() == 0 {
            return false;
        }
        let Some(query_arg) = given(call, "query") else {
            return false;
        };
        let Some(pipeline) = in_braces(query_arg) else {
            return false;
        };
        if given(call, "include").is_none() {
            return false;
        }
        let Some(include) = names_written(call, "include") else {
            return false;
        };
        let include = each_name_once(include);
        if include.is_empty() {
            return false;
        }

        let mut sub = self.subquery_flow(pipeline.at);
        self.depth += 1;
        self.pipeline(pipeline, &mut sub);
        self.depth -= 1;
        proof_decl! {
            let ghost said = choose|said: Seq<Stage>| {
                &&& #[trigger] reads_chain(step_means(query, (depth + 1) as nat), first_layout(), pipeline.steps@, said, sub.cols.layout())
            };
            let ghost read = piped(said);
            let ghost now = self.plans();
        }
        proof! {
            lemma_read_inside(query, first_layout(), *pipeline, depth, said, sub.cols.layout());
            assert(inner(query, first_layout(), *pipeline, depth, read));
        }

        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= include@.len(),
                self.query@ == query,
                self.depth as nat == depth,
                self.plans() == now,
            decreases include@.len() - i,
        ))]
        while i < include.len() {
            let (read, _) = self.read(include[i].as_str(), &sub.cols, at);
            set.push((include[i].clone(), read));
            i += 1;
        }
        self.closes(&sub.cols);
        let rows = placed::plan(&self.s, sub.plan.project(set, Vec::new()), at);
        let table = Table {
            plan: Some(rows),
            columns: Some(include),
            at: self.s.place(at),
        };
        if let Some(old) = self.tables.insert(name.clone(), table) {
            self.unread(&old);
        }
        proof! {
            assert(self.plans() == now);
            lemma_told_more(*flow, query, had, now);
        }
        proof_decl! {
            let ghost made = behind(was, define_stage());
            let ghost shape = flow.shape(query);
        }
        proof! {
            assert forall|g: Ground, after: Events| #[trigger] was(g, after) implies made(g, after) by {
                lemma_kept_on(was, g, after);
            }
            lemma_weaker(flow.plan.formal(), self.plans(), shape, shape.also, was, made);
            flow.said@ = made;

            reveal_strlit("join");
            reveal_strlit("selfJoin");
            reveal_strlit("selfJoinFilter");
            reveal_strlit("match");
            reveal_strlit("matchAsArray");
            reveal_strlit("defineTable");
            assert("defineTable"@.len() == 11);
            let of = parameters@.map_values(|one: &str| one@);
            let all = seq!["query"@, "name"@, "include"@, "start"@, "end"@, "view"@];
            assert forall|k: int| 0 <= k < args.len() implies all.contains((#[trigger] args[k]).0) by {
                assert(of.contains(args[k].0));
                let j = choose|j: int| 0 <= j < of.len() && of[j] == args[k].0;
                assert(all[j] == of[j]);
            }
            let kept = table_include(args)->0;
            let own = super::super::super::stages::read::joins::own_window(args);
            let tabled = table_rows(query, own, read, kept);
            reveal_with_fuel(defined_says, 2);
            assert(!call.stray);
            assert(argument(args, "name"@) matches Some(a) && spelled(a) matches Some(n) && n.len() > 0);
            assert(braced(*query_arg) == Some(*pipeline));
            assert(of_parameters(args, all));
            assert(once_each(args));
            assert(table_include(args) is Some);
            assert(argument(args, "query"@) == Some(*query_arg));
            assert(stage_tried(read));
            assert(defined_says(query, *call, depth, tabled));
            assert(rows_tried(tabled));
            let s = define_stage();
            assert(join_means(query, before, *call, depth, s, flow.cols.layout()));
        }
        true
    }
}
