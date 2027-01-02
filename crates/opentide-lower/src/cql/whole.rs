//! A whole query: what its module gives is what LogScale would give.
//!
//! What is said ([`answers`]): the plan `main` of the module gives a table in every run, and its
//! rows are, in some order, events that the query's own stages give, one after another, of the
//! events of the search ([`searched`]). The stages are those that the text is read as
//! ([`read_as`]), and each means what its page says, or is a box, which gives what LogScale
//! answered to it (`stages::read::boxes`). Which of a stage's meanings holds, and which stages
//! are boxes, is one choice for the module, not one for each run.
//!
//! What is taken for granted of a run ([`runs`]): the environment answers as the module asks of
//! it, LogScale's answers are values of LogScale's (`flow::vendors`), the events and the files
//! hold what a field may hold (`flow::logged_fields`, `flow::text_files`), and as many references
//! are followed as there are plans. Each module has such a run with any such event
//! ([`lemma_some_run`]), so the theorem is not about nothing.
//!
//! Left out, by name:
//! - a module that is not the one drafted (`Lowered::as_drafted`), and one with a pattern that a
//!   module does not read (`Lowered::unread`), which is a box that no stage here knows of;
//! - in which order the result shows its rows: a `sort()` or a `top()` that no later stage reads
//!   the order of may leave them in any;
//! - that a search without an aggregate shows its newest 200 events: a filter alert takes them
//!   all, and the module says so as a bound;
//! - what `pending_holds` stands for, and a call that `unread_means` is asked of.
use opentide_cql::reading::Pipeline;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Event as Logged, Run, Scope, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{admits, nowhere};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{From, Limit, Plan};
#[cfg(verus_keep_ghost)]
use crate::made::{each_its_name, lemma_there, module_says, says_plan};
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of};

#[cfg(verus_keep_ghost)]
use super::flow::chain::first_layout;
#[cfg(verus_keep_ghost)]
use super::flow::{
    self, May, Shape, Stage, arranged, events, flows, in_turn, logged, logged_fields, sits, sound,
    text_files, vendors,
};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::stages::read::chain::{
    one_after_another, reads_chain, searched, searched_rows, step_means,
};
#[cfg(verus_keep_ghost)]
use super::stages::read::joins::read_as;
#[cfg(verus_keep_ghost)]
use super::steps::pending_holds;
use super::{Flow, Lowerer, TAIL, join};

verus! {

// ---- What is said
/// What is taken for granted of a run of a module.
pub open spec fn runs(w: World) -> bool {
    &&& admits(w.module, w.env)
    &&& vendors(ground(w))
    &&& logged_fields(ground(w))
    &&& text_files(ground(w))
    &&& w.left >= w.module.plans.dom().len()
}

/// A flow with these columns of whose order nothing is said.
pub open spec fn unordered(query: Text, cols: Layout) -> Shape {
    Shape {
        query,
        cols,
        by: |g: Ground, a: opentide_semantics::value::Record, b: opentide_semantics::value::Record|
            true,
        also: |g: Ground, row: opentide_semantics::value::Record| true,
    }
}

/// Whether the rows of a table are, in some order, events that some stages may give of those
/// that the search reads, `cols` being the columns behind the last stage: what each field of
/// an event is read from.
pub open spec fn result_of(
    g: Ground,
    query: Text,
    stages: Seq<Stage>,
    cols: Layout,
    rows: Table,
) -> bool {
    &&& forall|i: int| 0 <= i < rows.len() ==> sound(g, query, cols, (#[trigger] rows[i]).row)
    &&& exists|order: Seq<int>| #[trigger]
        is_order(order, rows.len()) && one_after_another(searched(query, first_layout()), stages)(
            g,
            arranged(events(g, unordered(query, cols), rows), order),
        )
}

/// Whether a module gives, in every run, what these stages may give.
pub open spec fn gives_result(
    m: means::Module,
    query: Text,
    stages: Seq<Stage>,
    cols: Layout,
) -> bool {
    forall|w: World, at: Scope|
        w.module == m && runs(w) ==> (#[trigger] table(w, m.plans["main"@], at) matches Ok(rows)
            && result_of(ground(w), query, stages, cols, rows))
}

/// Whether a module is the query: its stages have each a meaning, or are a box, and the module
/// gives in every run what they may give one after another.
pub open spec fn answers(m: means::Module, query: Text) -> bool {
    &&& m.plans.contains_key("main"@)
    &&& exists|stages: Seq<Stage>, cols: Layout| #[trigger]
        reads_chain(
            step_means(query, 0),
            first_layout(),
            read_as(query).steps@,
            stages,
            cols,
        ) && gives_result(m, query, stages, cols)
}

// ---- That it is about something
/// Each module has a run with any events that a search may have: [`runs`] asks for nothing that
/// the module rules out.
pub proof fn lemma_some_run(m: means::Module, of: Seq<Logged>) -> (w: World)
    requires
        forall|i: int| 0 <= i < of.len() ==> logged(#[trigger] of[i]),
    ensures
        runs(w),
        w.module == m,
        w.run.events == of,
        w.run.start is None && w.run.end is None,
{
    super::seen::lemma_answering(m);
    let env = super::seen::answering(m);
    let none = nowhere(m);
    let w = World {
        env,
        run: Run { events: of, ..none.run },
        left: m.plans.dom().len(),
        ..none
    };
    assert(flow::answers_rows(Value::Missing)) by {
        assert(opentide_semantics::value::listed(Value::Missing) =~= seq![Value::Missing]);
    }
    assert(vendors(ground(w)));
    assert(text_files(ground(w))) by {
        reveal(text_files);
    }
    w
}

/// A module that loses an event of a search without a stage, or doubles one, is refused.
pub proof fn lemma_as_many(g: Ground, query: Text, cols: Layout, rows: Table)
    requires
        result_of(g, query, Seq::empty(), cols, rows),
    ensures
        rows.len() == searched_rows(g).len(),
{
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, rows.len()) && one_after_another(
            searched(query, first_layout()),
            Seq::empty(),
        )(g, arranged(events(g, unordered(query, cols), rows), order));
    reveal_with_fuel(one_after_another, 1);
    assert(searched(query, first_layout())(
        g,
        arranged(events(g, unordered(query, cols), rows), order),
    ));
}

// ---- That it holds
/// A module of some plans that each have a name of their own has them all, and as many
/// references as there are plans reach each.
proof fn lemma_has_each(m: means::Module, named: Seq<(Text, formal::Json)>, main: formal::Json)
    requires
        each_its_name(named.push(("main"@, main))),
        module_says(m, named.push(("main"@, main))),
    ensures
        m.plans.contains_key("main"@),
        says_plan(main, m.plans["main"@]),
        forall|i: int|
            0 <= i < named.len() ==> {
                let one = #[trigger] named[i];
                m.plans.contains_key(one.0) && says_plan(one.1, m.plans[one.0])
            },
        named.len() <= m.plans.dom().len(),
{
    let all = named.push(("main"@, main));
    assert forall|i: int| 0 <= i < all.len() implies m.plans.dom().contains(
        (#[trigger] all[i]).0,
    ) && says_plan(all[i].1, m.plans[all[i].0]) by {
        lemma_there(all, i);
    }
    assert(all[named.len() as int] == ("main"@, main));
    assert forall|i: int| 0 <= i < named.len() implies {
        let one = #[trigger] named[i];
        m.plans.contains_key(one.0) && says_plan(one.1, m.plans[one.0])
    } by {
        assert(all[i] == named[i]);
    }
    let names = named.map_values(|one: (Text, formal::Json)| one.0);
    assert(names.no_duplicates()) by {
        assert forall|i: int, k: int|
            0 <= i < names.len() && 0 <= k < names.len() && i != k implies names[i] != names[k] by {
            assert(all[i].0 == names[i] && all[k].0 == names[k]);
            if i < k {
                assert(all[i].0 != all[k].0);
            } else {
                assert(all[k].0 != all[i].0);
            }
        }
    }
    names.unique_seq_to_set();
    assert(names.to_set().subset_of(m.plans.dom())) by {
        assert forall|name: Text| #[trigger]
            names.to_set().contains(name) implies m.plans.dom().contains(name) by {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
            assert(all[i].0 == name);
        }
    }
    vstd::set_lib::lemma_len_subset(names.to_set(), m.plans.dom());
}

/// The events of a table do not depend on what is known of its order.
proof fn lemma_same_events(g: Ground, s: Shape, rows: Table)
    ensures
        events(g, s, rows) == events(g, unordered(s.query, s.cols), rows),
{
    assert(events(g, s, rows) =~= events(g, unordered(s.query, s.cols), rows));
}

/// The rows of a flow are a result, whatever is known of their order: they stand in some
/// order that nothing rules out, and what may be is so in each.
proof fn lemma_sits_result(g: Ground, s: Shape, stages: Seq<Stage>, may: May, rows: Table)
    requires
        sits(g, s, may, rows),
        may == one_after_another(searched(s.query, first_layout()), stages),
    ensures
        result_of(g, s.query, stages, s.cols, rows),
{
    let order = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
    assert(in_turn(g, s.by, rows, order));
    assert(may(g, arranged(events(g, s, rows), order)));
    lemma_same_events(g, s, rows);
    assert(is_order(order, rows.len()));
    assert forall|i: int| 0 <= i < rows.len() implies sound(
        g,
        s.query,
        s.cols,
        (#[trigger] rows[i]).row,
    ) by {
        assert(flow::fit(g, s, rows[i].row));
    }
}

/// A run of a module that has the plans of a session is one that they are told in.
proof fn lemma_runs_has(w: World, names: Names)
    requires
        runs(w),
        names == flow::names_of(names.plans, names.once),
        w.module.once == names.once.to_set(),
        names.plans.len() <= w.module.plans.dom().len(),
        forall|i: int|
            0 <= i < names.plans.len() ==> {
                let one = #[trigger] names.plans[i];
                w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
            },
    ensures
        has_plans(w, names),
{
    assert forall|i: int| 0 <= i < names.once.len() implies w.module.once.contains(
        #[trigger] names.once[i],
    ) by {
        assert(names.once.contains(names.once[i]));
    }
    assert((names.given)(ground(w)));
}

/// What a flow gives in one run of a module that has its plans.
proof fn lemma_gives(
    w: World,
    at: Scope,
    names: Names,
    main: formal::Json,
    p: means::Plan,
    s: Shape,
    stages: Seq<Stage>,
)
    requires
        flows(main, names, s, one_after_another(searched(s.query, first_layout()), stages)),
        has_plans(w, names),
        says_plan(main, p),
    ensures
        table(w, p, at) matches Ok(rows) && result_of(ground(w), s.query, stages, s.cols, rows),
{
    let may = one_after_another(searched(s.query, first_layout()), stages);
    let sat = |g: Ground, rows: Table| sits(g, s, may, rows);
    lemma_table_of(w, main, p, at, names, sat);
    let rows = table(w, p, at)->Ok_0;
    assert(sat(ground(w), rows));
    lemma_sits_result(ground(w), s, stages, may, rows);
}

/// What is proved of the plan of a query holds of the module's.
proof fn lemma_answers(
    m: means::Module,
    names: Names,
    main: formal::Json,
    s: Shape,
    stages: Seq<Stage>,
)
    requires
        flows(main, names, s, one_after_another(searched(s.query, first_layout()), stages)),
        names == flow::names_of(names.plans, names.once),
        m.once == names.once.to_set(),
        each_its_name(names.plans.push(("main"@, main))),
        module_says(m, names.plans.push(("main"@, main))),
        reads_chain(
            step_means(s.query, 0),
            first_layout(),
            read_as(s.query).steps@,
            stages,
            s.cols,
        ),
    ensures
        answers(m, s.query),
{
    lemma_has_each(m, names.plans, main);
    let p = m.plans["main"@];
    assert forall|w: World, at: Scope| w.module == m && runs(w) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && result_of(ground(w), s.query, stages, s.cols, rows)) by {
        lemma_runs_has(w, names);
        lemma_gives(w, at, names, main, p, s, stages);
    }
    assert(gives_result(m, s.query, stages, s.cols));
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The whole query, once. Its module is the query ([`answers`]), where it is what was
    /// drafted and no pattern in it is one that a module does not read.
    #[verus_spec(r =>
        requires
            pending_holds(),
            old(self).depth == 0,
            pipeline.steps@ == read_as(old(self).query@).steps@,
        ensures
            r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> answers(it.module@, old(self).query@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(super) fn answered(&mut self, pipeline: &Pipeline) -> Result<Lowered, Refused> {
        let mut flow = self.first_flow();
        self.pipeline(pipeline, &mut flow);
        proof_decl! {
            let ghost query = self.query@;
            let ghost stages = choose|said: Seq<Stage>| {
                &&& #[trigger] reads_chain(step_means(query, 0), first_layout(), pipeline.steps@, said, flow.cols.layout())
                &&& flow.may() == one_after_another(searched(query, first_layout()), said)
            };
            let ghost names = self.plans();
            let ghost shape = flow.shape(query);
        }
        self.all_unread();
        self.all_read(&flow.cols);
        proof_decl! { let ghost plan = flow.plan.formal(); }
        let main = self.tail(flow);
        let session = std::mem::replace(&mut self.s, Session::new(self.profile, self.query));
        proof! { assert(names == flow::names_of(session.named(), session.alone())); }
        let r = session.finish_boxing(main);
        proof! {
            if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 {
                lemma_answers(r->Ok_0.module@, names, plan, shape, stages);
            }
        }
        r
    }

    /// Says which tables no stage reads.
    #[verus_spec(
        ensures
            final(self).query == old(self).query,
            final(self).plans() == old(self).plans(),
    )]
    fn all_unread(&mut self) {
        let left = tables_left(&mut self.tables);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= left@.len(),
                self.query == old(self).query,
                self.plans() == old(self).plans(),
            decreases left@.len() - i,
        ))]
        while i < left.len() {
            self.unread(&left[i]);
            i += 1;
        }
    }

    /// A search without an aggregate function shows its newest events, as if
    /// `tail(200)` ended it. A filter alert raises every event all the same, so
    /// it is of the way the query is run: a bound says it, not a node.
    #[verus_spec(r =>
        ensures
            r == flow.plan,
            final(self).query == old(self).query,
            final(self).plans() == old(self).plans(),
    )]
    fn tail(&mut self, flow: Flow) -> Plan {
        if !flow.aggregated {
            self.s.bound(
                "events of a search",
                Limit::by(From::Default, TAIL),
                "A search without an aggregate function gives its newest 200 events, as if tail(200) ended it. A filter alert takes every event.",
            );
        }
        flow.plan
    }
}

/// The tables that a query defines, taken out of what the lowering keeps.
// unproved(library): vstd has no specification of `BTreeMap::into_values`; it claims nothing
#[verus_verify(external_body)]
fn tables_left(of: &mut std::collections::BTreeMap<String, join::Table>) -> Vec<join::Table> {
    std::mem::take(of).into_values().collect()
}
