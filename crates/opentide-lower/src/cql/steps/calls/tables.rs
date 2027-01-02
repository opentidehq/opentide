//! `defineTable()`: the events go on as they are, or it is a box.
//!
//! "Executes a subquery that generates an in-memory, ad-hoc table based on its results" and
//! "Must Come Before Main query" (functions-definetable). The usual form (`query`, `name` and
//! `include`) is lowered and proved here: the stage changes no event, and its subquery is one
//! that the pages read, one call deeper. The subquery may give `start` and `end`
//! ([`windows`](super::windows)). Which rows the table has is said where a function reads
//! it, and those (`match()`, `readFile()`) are not proved yet. Every other call is a box,
//! and no lookup file is meant where its name is read.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;

use super::super::super::join::Table;
#[cfg(verus_keep_ghost)]
use super::super::super::kept_tables::entry_fits;
use super::super::super::{DEPTH, SOURCE};
use crate::form::{Plan, Term};

#[cfg(verus_keep_ghost)]
use super::super::super::flow::boxes::lemma_no_keys;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::lemma_worth_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::{first_layout, lemma_searched_closed, lemma_source_flows};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_projects, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_nodes::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::tables::{
    Told, gives_rows, lemma_gives_rows, lemma_included_once, reads_included,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::columns;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::worth_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, flows};
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::DEPTH as DEPTH_READ;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::field;
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::joins::Include;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::boxes::left_open;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::branches::chain_tried;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::chain::one_after_another;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::chain::{reads_chain, searched, step_means};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{of_parameters, once_each};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    braced, define_stage, defined_says, inner, inner_steps, piped, rows_tried, source_of,
    stage_tried, table_include, table_rows,
};
use super::super::super::steps::written::{each_once, given, names_written, text_written};
#[cfg(verus_keep_ghost)]
use super::joined_all::lemma_reads_sub;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, lemma_more_names, table_of};
#[cfg(verus_keep_ghost)]
use crate::words::BoxRows;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

verus! {

/// A flow told in a session is told in one that has more plans.
pub(super) proof fn lemma_told_more(flow: Flow, query: Text, of: Names, more: Names)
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

/// The plan of a table, from the flow of its subquery and the terms of its columns.
proof fn lemma_table_told(
    j: formal::Json,
    plain: formal::Json,
    names: Names,
    sub: Flow,
    query: Text,
    source: May,
    said: Seq<Stage>,
    of: Seq<(String, Term)>,
    none: Seq<String>,
    inc: Seq<Text>,
    written: Seq<Text>,
)
    requires
        sub.told(query, names),
        sub.may() == one_after_another(source, said),
        reads_included(names, query, sub.cols.layout(), of, inc),
        none.len() == 0,
        is_node(
            plain,
            "map"@,
            seq![("input"@, sub.plan.formal()), ("set"@, each_pair(of)), ("keep"@, each(none))],
        ),
        forall|p: means::Plan| #[trigger] says_plan(j, p) ==> says_plan(plain, p),
        forall|name: Text| #[trigger] inc.contains(name) == written.contains(name),
    ensures
        gives_rows(j, names, table_rows(source, piped(said), Include::Only(written))),
{
    let input = sub.plan.formal();
    let s = sub.shape(query);
    lemma_reads_sub(source, said);
    assert(flows(input, names, s, sub.may()));
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies says_map(
        p,
        input,
        of,
        Some(Seq::<Text>::empty()),
        Seq::empty(),
    ) by {
        lemma_projects(plain, input, of, none, p);
        assert(none.map_values(|n: String| n@) =~= Seq::<Text>::empty());
    }
    lemma_gives_rows(j, input, names, s, source, piped(said), sub.may(), of, inc);
    lemma_included_once(j, names, source, piped(said), inc, written);
}

/// The names that stay where each is taken once are those that were written.
proof fn lemma_same_names(a: Seq<String>, b: Seq<String>)
    requires
        forall|name: Text| #[trigger] has_name(a, name) == has_name(b, name),
    ensures
        forall|name: Text| #[trigger] texts_of(a).contains(name) == texts_of(b).contains(name),
{
    assert forall|name: Text| #[trigger]
        texts_of(a).contains(name) == texts_of(b).contains(name) by {
        assert(has_name(a, name) == has_name(b, name));
        assert forall|of: Seq<String>| #[trigger]
            has_name(of, name) == texts_of(of).contains(name) by {
            if has_name(of, name) {
                let k = choose|k: int| 0 <= k < of.len() && (#[trigger] of[k])@ == name;
                assert(texts_of(of)[k] == name);
            }
            if texts_of(of).contains(name) {
                let k = choose|k: int| 0 <= k < texts_of(of).len() && texts_of(of)[k] == name;
                assert(of[k]@ == name);
            }
        }
    }
}

/// A pipeline that was read one deeper is one that a call may mean.
pub(super) proof fn lemma_read_inside(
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

/// Whether some of the names is this one.
pub(super) open spec fn has_name(of: Seq<String>, name: Text) -> bool {
    exists|k: int| 0 <= k < of.len() && (#[trigger] of[k])@ == name
}

/// The names up to one more have what those before have, and that one.
proof fn lemma_has_one_more(of: Seq<String>, k: int, name: Text)
    requires
        0 <= k < of.len(),
    ensures
        has_name(of.take(k + 1), name) == (has_name(of.take(k), name) || of[k]@ == name),
{
    let (less, more) = (of.take(k), of.take(k + 1));
    assert(more[k] == of[k]);
    if has_name(less, name) {
        let j = choose|j: int| 0 <= j < less.len() && (#[trigger] less[j])@ == name;
        assert(more[j]@ == name);
    }
    if has_name(more, name) {
        let j = choose|j: int| 0 <= j < more.len() && (#[trigger] more[j])@ == name;
        if j < k {
            assert(less[j]@ == name);
        }
    }
}

} // verus!
/// The pipeline that an argument writes in braces.
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> braced(*arg) == Some(*p),
)]
pub(super) fn in_braces(arg: &Arg) -> Option<&Pipeline> {
    match &arg.is {
        Given::Expr(x) => match &x.is {
            Kind::Subquery(Some(p)) => Some(p),
            _ => None,
        },
        _ => None,
    }
}

/// Each name once: a column asked for twice is one column.
#[verus_spec(r =>
    ensures
        forall|name: Text| #[trigger] has_name(r@, name) == has_name(names@, name),
        forall|a: int, b: int| 0 <= a < b < r@.len() ==> (#[trigger] r@[a])@ != (#[trigger] r@[b])@,
)]
pub(super) fn each_name_once(names: Vec<String>) -> Vec<String> {
    let mut once: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|name: Text| #[trigger] has_name(once@, name) == has_name(names@.take(i as int), name),
            forall|a: int, b: int| 0 <= a < b < once@.len() ==> (#[trigger] once@[a])@ != (#[trigger] once@[b])@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let mut seen = false;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < names@.len(),
                k <= once@.len(),
                seen == has_name(once@.take(k as int), names@[i as int]@),
            decreases once@.len() - k,
        ))]
        while k < once.len() {
            let same = once[k].as_str() == names[i].as_str();
            proof! { lemma_has_one_more(once@, k as int, names@[i as int]@); }
            if same {
                seen = true;
            }
            k += 1;
        }
        proof_decl! { let ghost had = once@; }
        proof! { assert(once@.take(once@.len() as int) =~= once@); }
        if !seen {
            once.push(names[i].clone());
        }
        proof! {
            assert forall|name: Text| #[trigger] has_name(once@, name) == has_name(names@.take(i + 1), name) by {
                lemma_has_one_more(names@, i as int, name);
                assert(has_name(had, name) == has_name(names@.take(i as int), name));
                if !seen {
                    assert(once@.take(had.len() as int) =~= had);
                    assert(once@.take(once@.len() as int) =~= once@);
                    lemma_has_one_more(once@, had.len() as int, name);
                }
            }
            if !seen {
                assert forall|a: int, b: int| 0 <= a < b < once@.len() implies (#[trigger] once@[a])@ != (#[trigger] once@[b])@ by {
                    if b == had.len() {
                        assert(once@[a] == had[a]);
                    }
                }
            }
        }
        i += 1;
    }
    proof! { assert(names@.take(names@.len() as int) =~= names@); }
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
            r.may() == searched(self.query@, first_layout()),
    )]
    pub(super) fn subquery_flow(&self, at: ByteSpan) -> Flow {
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

    /// `defineTable()`. Whether the call is one; where it is not,
    /// the flow and the plans are as they were.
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
    pub(super) fn define_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        if call.name.as_str() != "defineTable" {
            return false;
        }
        if !self.define_usual(call, flow, at) {
            self.define_boxed(call, flow, at);
        }
        true
    }

    /// No lookup file is meant where the name of a `defineTable()` that is not lowered is
    /// read.
    #[verus_spec(
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
    )]
    pub(in crate::cql) fn shadow_table(&mut self, call: &Call, at: ByteSpan) {
        if let Some(name) = call.literal("name") {
            proof_with! { told: Ghost(arbitrary()) }
            let table = Table {
                plan: None,
                columns: None,
                at: self.s.place(at),
                base: self.base,
                call: call.at,
            };
            proof_decl! { let ghost (was, one) = (*self, (name, table)); }
            let before = self.tables.insert(name, table);
            proof! {
                self.kept@ = was.sure();
                assert(entry_fits(one, was.raw_plans()));
            }
            if let Some(old) = before {
                self.unread(&old);
            }
        }
    }

    /// A `defineTable()` that is not lowered: a box, which leaves anything open.
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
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
    fn define_boxed(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        proof_decl! { let ghost was = flow.may(); }
        self.shadow_table(call, at);
        self.box_call(call, flow, at);
        proof! {
            let (name, rows, fields) = choose|name: Text, rows: BoxRows, fields: Option<Set<Text>>|
                flow.may() == behind(was, #[trigger] left_open(name, rows, fields));
            let s = left_open(name, rows, fields);
            assert(is_box(s));
            lemma_behind_closed(was, s);
        }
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
    fn define_usual(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost (was, had) = (flow.may(), self.plans());
            let ghost args = args_of(*call);
        }
        let parameters = ["query", "name", "include", "start", "end"];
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
        let Some(include_arg) = given(call, "include") else {
            return false;
        };
        // "If set to * all fields will be included": which those are is not known here.
        let all = match text_written(include_arg) {
            Some(all) => all.as_str() == "*",
            None => false,
        };
        if all {
            return false;
        }
        let Some(include) = names_written(call, "include") else {
            return false;
        };
        proof_decl! { let ghost wrote = include@; }
        let include = each_name_once(include);
        proof! { lemma_same_names(include@, wrote); }
        if include.is_empty() {
            return false;
        }

        let Some(mut sub) = self.source_flow(call, pipeline.at) else {
            return false;
        };
        self.depth += 1;
        self.pipeline(pipeline, &mut sub);
        self.depth -= 1;
        proof_decl! {
            let ghost said = choose|said: Seq<Stage>| {
                &&& #[trigger] reads_chain(step_means(query, (depth + 1) as nat), first_layout(), pipeline.steps@, said, sub.cols.layout())
                &&& sub.may() == one_after_another(source_of(query, args), said)
            };
            let ghost read = piped(said);
            let ghost now = self.plans();
        }
        proof! {
            lemma_read_inside(query, first_layout(), *pipeline, depth, said, sub.cols.layout());
            assert(inner(query, first_layout(), *pipeline, depth, read));
        }

        proof_decl! { let ghost (inc, layout) = (texts_of(include@), sub.cols.layout()); }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= include@.len(),
                self.query@ == query,
                self.depth as nat == depth,
                self.plans() == now,
                inc == texts_of(include@),
                layout == sub.cols.layout(),
                set@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] set@[k]).0@ == inc[k]
                    && worth_there(now, query, layout, set@[k].1, |q: Asked| field(q, inc[k])),
            decreases include@.len() - i,
        ))]
        while i < include.len() {
            let (read, _) = self.read(include[i].as_str(), &sub.cols, at);
            proof! {
                lemma_plans_vendors(*self);
                lemma_worth_there(now, query, layout, read, |q: Asked| field(q, inc[i as int]));
            }
            set.push((include[i].clone(), read));
            i += 1;
        }
        self.closes(&sub.cols);
        let none: Vec<String> = Vec::new();
        proof_decl! {
            let ghost (terms, kept_none) = (set@, none@);
            let ghost given_rows = table_rows(source_of(query, args), read, table_include(args)->0);
        }
        proof_decl! { let ghost subquery = sub; }
        proof! {
            reveal_strlit("defineTable");
            let of = parameters@.map_values(|one: &str| one@);
            let all = seq!["query"@, "name"@, "include"@, "start"@, "end"@, "view"@];
            assert forall|k: int| 0 <= k < args.len() implies all.contains((#[trigger] args[k]).0) by {
                assert(of.contains(args[k].0));
                let j = choose|j: int| 0 <= j < of.len() && of[j] == args[k].0;
                assert(all[j] == of[j]);
            }
            reveal_with_fuel(defined_says, 2);
            assert(!call.stray);
            assert(argument(args, "name"@) matches Some(a) && spelled(a) matches Some(n) && n.len() > 0);
            assert(braced(*query_arg) == Some(*pipeline));
            assert(of_parameters(args, all));
            assert(once_each(args));
            assert(table_include(args) is Some);
            assert(argument(args, "query"@) == Some(*query_arg));
            assert(stage_tried(read));
            assert(defined_says(query, *call, depth, given_rows));
        }
        let tabled = sub.plan.project(set, none);
        proof_decl! { let ghost plain = tabled.formal(); }
        let rows = placed::plan(&self.s, tabled, at);
        proof! {
            reveal_strlit("*");
            assert(table_include(args) == Some(Include::Only(texts_of(wrote))));
            lemma_table_told(rows.formal(), plain, now, subquery, query, source_of(query, args), said, terms, kept_none, inc, texts_of(wrote));
        }
        proof_decl! {
            let ghost told = Told { query, call: *call, depth, rows: given_rows, names: now, plan: rows.formal() };
        }
        proof_with! { told: Ghost(told) }
        let table = Table {
            plan: Some(rows),
            columns: Some(include),
            at: self.s.place(at),
            base: self.base,
            call: call.at,
        };
        let name = name.clone();
        proof_decl! { let ghost (kept_as, one) = (*self, (name, table)); }
        let before_it = self.tables.insert(name, table);
        proof! {
            self.kept@ = kept_as.sure();
            if kept_as.sure() {
                assert(now == kept_as.raw_plans());
                assert(entry_fits(one, now));
            }
            assert(self.plans() == now);
        }
        if let Some(old) = before_it {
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
            assert(rows_tried(given_rows));
            let s = define_stage();
            assert(join_means(query, before, *call, depth, s, flow.cols.layout()));
        }
        true
    }
}
