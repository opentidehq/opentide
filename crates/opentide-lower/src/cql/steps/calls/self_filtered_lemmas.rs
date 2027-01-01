//! What the proof of the lowering of `selfJoinFilter()` needs beside
//! [`flow::sieves`](super::super::super::flow::sieves): the node of a join that keeps or
//! drops rows, what a clause's pipeline of filters decides, and the last step from the
//! plan to the stage.
//!
//! Only ghost code: a normal build has none of it.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;
use crate::form::{Predicate, Term};
use crate::words::{JoinKind, MissingKey};
use opentide_cql::reading::{Arg, Step};

use super::super::super::asks::true_there;
use super::super::super::flow::chain::lemma_behind_closed;
use super::super::super::flow::sets::lemma_as_flows;
use super::super::super::flow::sieves::{
    Keeps, Test, lemma_self_filtered, of_event, of_events, says_of, sieved, sieves,
};
use super::super::super::flow::{May, Shape, Stage, all_alike, an_order, behind, flows, sits};
use super::super::super::meaning::{Asked, Layout, argument, items_of};
use super::super::super::stages::read::calls::composed;
use super::super::super::stages::read::chain::{means_at, reads_chain, step_means};
use super::super::super::stages::read::columns::{items_given, once_each};
use super::super::super::stages::read::filters::{passing, row_of};
use super::super::super::stages::read::joins::{
    decided, decided_all, gives_none, gives_some, keys_filtered, piped,
};
use super::super::super::stages::{Event, Events};
use crate::made::nodes::{each_equal, equal, is_node, lemma_join_says, lemma_set};
use crate::made::{Reads as _, says_plan, says_term};
use crate::told::plans::{Ground, Names, has_all, has_plans, lemma_node, table_of};
use opentide_core::ByteSpan;
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Scope, Table};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text};
use opentide_semantics::words::{JoinKind as Kinds, ListKey, MissingKey as Missing};

verus! {

/// All the rows of a table.
pub open spec fn every_row() -> Keeps {
    |g: Ground, all: Table, row: Record| true
}

/// Whether all of some conditions hold.
pub open spec fn met_all(of: Seq<Test>) -> Test {
    |q: Asked| forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i])(q)
}

/// The stages of a pipeline of filters with these conditions.
pub open spec fn passes(query: Text, cols: Layout, says: Seq<Test>) -> Seq<Stage> {
    Seq::new(says.len(), |i: int| passing(query, cols, says[i]))
}

/// Whether some tests are what the stages of a pipeline say, and those stages are what
/// its steps mean.
pub open spec fn clause_read(
    names: Names,
    query: Text,
    cols: Layout,
    depth: nat,
    steps: Seq<Step>,
    tests: Seq<(Predicate, ByteSpan)>,
    says: Seq<Test>,
) -> bool {
    &&& says.len() == steps.len()
    &&& tests.len() == steps.len()
    &&& forall|i: int|
        0 <= i < says.len() ==> true_there(names, query, cols, (#[trigger] tests[i]).0, says[i])
    &&& reads_chain(step_means(query, depth), cols, steps, passes(query, cols, says), cols)
}

/// Whether every plan that is read from the first is read over one that is read from
/// the second.
pub open spec fn reads_base(j: formal::Json, j_base: formal::Json) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> exists|q: means::Plan| #[trigger] says_plan(j_base, q)
}

/// A term that is true under some plans is so under more of them.
pub proof fn lemma_true_more(
    names: Names,
    more: Names,
    query: Text,
    cols: Layout,
    test: Predicate,
    says: Test,
)
    requires
        true_there(names, query, cols, test, says),
        has_all(more, names),
    ensures
        true_there(more, query, cols, test, says),
{
    assert forall|w: World, here: Scope|
        has_plans(w, more) && #[trigger] super::super::super::flow::sound(
            crate::told::plans::ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] crate::told::true_when(
        w,
        test,
        here,
        says(
            super::super::super::flow::asked(crate::told::plans::ground(w), query, cols, here.row),
        ),
    ) by {
        assert(has_plans(w, names)) by {
            assert forall|i: int| 0 <= i < names.plans.len() implies {
                let one = #[trigger] names.plans[i];
                w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
            } by {
                assert(names.plans[i] == more.plans[i]);
            }
            assert forall|i: int| 0 <= i < names.once.len() implies w.module.once.contains(
                #[trigger] names.once[i],
            ) by {
                assert(names.once[i] == more.once[i]);
            }
        }
    }
}

/// The items of a parameter that is given once are those of its argument.
pub proof fn lemma_items_once(args: Seq<(Text, Arg)>, name: Text, arg: Arg)
    requires
        once_each(args),
        argument(args, name) == Some(arg),
    ensures
        items_given(args, name) == items_of(arg),
{
    let k = lemma_at(args, name);
    lemma_items_none_but(args, name, k);
}

/// Where the argument of a parameter is.
proof fn lemma_at(args: Seq<(Text, Arg)>, name: Text) -> (k: int)
    requires
        argument(args, name) is Some,
    ensures
        0 <= k < args.len(),
        args[k].0 == name,
        Some(args[k].1) == argument(args, name),
    decreases args.len(),
{
    if args[0].0 == name {
        0
    } else {
        let k = lemma_at(args.skip(1), name);
        k + 1
    }
}

/// The items of a parameter that stands at one place and at no other.
proof fn lemma_items_none_but(args: Seq<(Text, Arg)>, name: Text, k: int)
    requires
        once_each(args),
        0 <= k <= args.len(),
        k < args.len() ==> args[k].0 == name,
        k == args.len() ==> forall|i: int| 0 <= i < args.len() ==> (#[trigger] args[i]).0 != name,
    ensures
        items_given(args, name) == if k < args.len() {
            items_of(args[k].1)
        } else {
            Seq::<Arg>::empty()
        },
    decreases args.len(),
{
    if args.len() > 0 {
        let less = args.drop_last();
        let n = args.len() - 1;
        assert(once_each(less)) by {
            assert forall|i: int, j: int|
                #![trigger less[i], less[j]]
                0 <= i < less.len() && 0 <= j < less.len() && less[i].0 == less[j].0 implies i
                == j by {
                assert(less[i] == args[i] && less[j] == args[j]);
            }
        }
        if k == n {
            assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]).0 != name by {
                assert(less[i] == args[i]);
                if args[i].0 == name {
                    assert(args[i].0 == args[k].0);
                }
            }
            lemma_items_none_but(less, name, less.len() as int);
            assert(Seq::<Arg>::empty() + items_of(args.last().1) =~= items_of(args[k].1));
        } else {
            assert(args.last().0 != name) by {
                if k < args.len() && args.last().0 == name {
                    assert(args[n].0 == args[k].0);
                }
            }
            if k < n {
                assert(less[k] == args[k]);
                lemma_items_none_but(less, name, k);
            } else {
                assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]).0
                    != name by {
                    assert(less[i] == args[i]);
                }
                lemma_items_none_but(less, name, less.len() as int);
            }
        }
    }
}

/// A join that keeps or drops rows is read from what is under each of its names.
pub proof fn lemma_mate_node(
    b: formal::Json,
    kind: JoinKind,
    left: formal::Json,
    right: formal::Json,
    on: Seq<(Term, Term)>,
    missing_key: MissingKey,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        kind == JoinKind::Semi || kind == JoinKind::Anti,
        missing_key == MissingKey::Drop || missing_key == MissingKey::Alone,
        is_node(
            b,
            "join"@,
            seq![
                ("kind"@, kind.formal()),
                ("left"@, left),
                ("right"@, right),
                ("on"@, each_equal(on)),
                ("missing_key"@, missing_key.formal()),
            ],
        ),
    ensures
        p matches means::Plan::Join {
            kind: k,
            left: l,
            right: r,
            on: pairs,
            missing,
            list,
            condition,
            ..
        } && {
            &&& k == if kind == JoinKind::Anti {
                Kinds::Anti
            } else {
                Kinds::Semi
            }
            &&& says_plan(left, *l)
            &&& says_plan(right, *r)
            &&& pairs.len() == on.len()
            &&& forall|i: int|
                0 <= i < on.len() ==> says_term(on[i].0.formal(), (#[trigger] pairs[i]).0)
                    && says_term(on[i].1.formal(), pairs[i].1)
            &&& missing == Some(
                means::Choice::Set(
                    if missing_key == MissingKey::Alone {
                        Missing::Alone
                    } else {
                        Missing::Drop
                    },
                ),
            )
            &&& list == means::Choice::Set(ListKey::Whole)
            &&& condition is None
        },
{
    reveal_strlit("node");
    reveal_strlit("kind");
    reveal_strlit("left");
    reveal_strlit("right");
    reveal_strlit("on");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("where");
    reveal_strlit("names");
    reveal_strlit("clash");
    let members = seq![
        ("kind"@, kind.formal()),
        ("left"@, left),
        ("right"@, right),
        ("on"@, each_equal(on)),
        ("missing_key"@, missing_key.formal()),
    ];
    assert forall|i: int| 0 <= i < members.len() implies (#[trigger] members[i]).0 != "node"@ by {}
    lemma_node(b, "join"@, members);
    assert(members[0].0 == "kind"@ && members[1].0 == "left"@ && members[2].0 == "right"@
        && members[3].0 == "on"@ && members[4].0 == "missing_key"@);
    lemma_join_says(b, p);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "where"@) is None);
    assert(p->Join_kind == if kind == JoinKind::Anti {
        Kinds::Anti
    } else {
        Kinds::Semi
    }) by {
        Kinds::Semi.lemma_reads();
        Kinds::Anti.lemma_reads();
    }
    if let Some(c) = p->Join_missing {
        if missing_key == MissingKey::Alone {
            lemma_set(Missing::Alone, c);
        } else {
            lemma_set(Missing::Drop, c);
        }
    }
    let all = each_equal(on);
    assert(all->List_0.len() == on.len());
    assert forall|i: int| 0 <= i < on.len() implies says_term(
        on[i].0.formal(),
        (#[trigger] p->Join_on[i]).0,
    ) && says_term(on[i].1.formal(), p->Join_on[i].1) by {
        assert(all->List_0[i] == equal(on[i]));
    }
}

/// Filters one after another give an event that is read whole when each condition
/// holds of it, and nothing when one does not.
proof fn lemma_composed(g: Ground, query: Text, cols: Layout, says: Seq<Test>, e: Event)
    requires
        says.len() > 0,
        crate::cql::stages::read::filters::genuine(g, query, cols, e),
    ensures
        composed(passes(query, cols, says))(
            g,
            seq![e],
            if met_all(says)(super::super::super::flow::asked(g, query, cols, row_of(e))) {
                seq![e]
            } else {
                Seq::<Event>::empty()
            },
        ),
    decreases says.len(),
{
    reveal(Seq::filter);
    reveal_with_fuel(Seq::filter, 3);
    let asks = super::super::super::flow::asked(g, query, cols, row_of(e));
    let stages = passes(query, cols, says);
    let n = says.len() - 1;
    let last = says[n];
    let out = if met_all(says)(asks) {
        seq![e]
    } else {
        Seq::<Event>::empty()
    };
    let less = says.drop_last();
    let made = if met_all(less)(asks) {
        seq![e]
    } else {
        Seq::<Event>::empty()
    };
    assert(met_all(says)(asks) == (met_all(less)(asks) && last(asks))) by {
        if met_all(says)(asks) {
            assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i])(asks) by {
                assert(less[i] == says[i]);
            }
            assert(says[n](asks));
        }
        if met_all(less)(asks) && last(asks) {
            assert forall|i: int| 0 <= i < says.len() implies (#[trigger] says[i])(asks) by {
                if i < n {
                    assert(less[i] == says[i]);
                }
            }
        }
    }
    let keep = |x: Event| last(super::super::super::flow::asked(g, query, cols, row_of(x)));
    let input = if says.len() == 1 {
        seq![e]
    } else {
        made
    };
    assert(input.filter(keep) =~= out) by {
        if says.len() == 1 {
            assert(less =~= Seq::<Test>::empty());
            assert(met_all(less)(asks));
        }
        assert(Seq::<Event>::empty().filter(keep) =~= Seq::<Event>::empty());
        assert(seq![e].drop_last() =~= Seq::<Event>::empty());
        assert(seq![e].filter(keep) =~= if keep(e) {
            seq![e]
        } else {
            Seq::<Event>::empty()
        });
    }
    assert(passing(query, cols, last)(g, input, out));
    assert(stages[n] == passing(query, cols, last));
    if says.len() == 1 {
        assert(composed(stages) == stages[0]);
    } else {
        assert(stages.drop_last() =~= passes(query, cols, less));
        lemma_composed(g, query, cols, less, e);
        assert(all_alike(made, made));
        assert(composed(stages.drop_last())(g, seq![e], made));
    }
}

/// The first of some filters is asked of what they all are asked of.
proof fn lemma_composed_genuine(
    g: Ground,
    query: Text,
    cols: Layout,
    says: Seq<Test>,
    before: Events,
    after: Events,
)
    requires
        says.len() > 0,
        composed(passes(query, cols, says))(g, before, after),
    ensures
        forall|i: int|
            0 <= i < before.len() ==> crate::cql::stages::read::filters::genuine(
                g,
                query,
                cols,
                #[trigger] before[i],
            ),
    decreases says.len(),
{
    let stages = passes(query, cols, says);
    if says.len() == 1 {
        assert(composed(stages) == stages[0]);
        assert(stages[0] == passing(query, cols, says[0]));
    } else {
        assert(stages.drop_last() =~= passes(query, cols, says.drop_last()));
        let (made, between) = choose|made: Events, between: Events|
            #![trigger composed(stages.drop_last())(g, before, made), stages.last()(g, between, after)]
            composed(stages.drop_last())(g, before, made) && all_alike(made, between)
                && stages.last()(g, between, after);
        lemma_composed_genuine(g, query, cols, says.drop_last(), before, made);
    }
}

/// A pipeline of filters decides, of each event, whether all its conditions hold.
pub proof fn lemma_clause_decided(g: Ground, s: Shape, says: Seq<Test>)
    ensures
        decided(g, piped(passes(s.query, s.cols, says)), of_event(g, s, met_all(says))),
{
    let stage = piped(passes(s.query, s.cols, says));
    let holds = of_event(g, s, met_all(says));
    assert forall|e: Event|
        {
            &&& #[trigger] holds(e) ==> gives_some(g, stage, e) || !gives_none(g, stage, e)
            &&& !holds(e) ==> gives_none(g, stage, e) || !gives_some(g, stage, e)
        } by {
        let query = s.query;
        let cols = s.cols;
        let asks = super::super::super::flow::asked(g, query, cols, row_of(e));
        assert(holds(e) == met_all(says)(asks));
        if says.len() == 0 {
            assert(passes(query, cols, says) =~= Seq::<Stage>::empty());
            assert(all_alike(seq![e], seq![e]));
            assert(met_all(says)(asks));
            assert(stage(g, seq![e], seq![e]));
        } else if crate::cql::stages::read::filters::genuine(g, query, cols, e) {
            assert(stage == composed(passes(query, cols, says)));
            lemma_composed(g, query, cols, says, e);
            if holds(e) {
                assert(stage(g, seq![e], seq![e]));
            } else {
                assert(stage(g, seq![e], Seq::empty()));
            }
        } else {
            assert(stage == composed(passes(query, cols, says)));
            assert forall|out: Events| !#[trigger] stage(g, seq![e], out) by {
                if stage(g, seq![e], out) {
                    lemma_composed_genuine(g, query, cols, says, seq![e], out);
                    assert(seq![e][0] == e);
                }
            }
            assert(!stage(g, seq![e], Seq::empty()));
        }
    }
}

/// What the stages of a pipeline mean, one more step.
pub proof fn lemma_reads_push(
    query: Text,
    cols: Layout,
    depth: nat,
    steps: Seq<Step>,
    says: Seq<Test>,
    one: Test,
    n: int,
)
    requires
        0 <= n < steps.len(),
        says.len() == n,
        reads_chain(step_means(query, depth), cols, steps.take(n), passes(query, cols, says), cols),
        means_at(step_means(query, depth), cols, steps[n], passing(query, cols, one), cols),
    ensures
        reads_chain(
            step_means(query, depth),
            cols,
            steps.take(n + 1),
            passes(query, cols, says.push(one)),
            cols,
        ),
{
    let more = passes(query, cols, says.push(one));
    assert(more.drop_last() =~= passes(query, cols, says));
    assert(steps.take(n + 1).drop_last() =~= steps.take(n));
    assert(steps.take(n + 1).last() == steps[n]);
    assert(more.last() == passing(query, cols, one));
    assert(means_at(step_means(query, depth), cols, steps.take(n + 1).last(), more.last(), cols));
}

/// The plan of the call is a flow of what the stage of the call gives.
#[verifier::spinoff_prover]
pub proof fn lemma_filtered_by_keys(
    r: formal::Json,
    j: formal::Json,
    j_base: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    stages: Seq<Stage>,
    fields: Seq<Text>,
    clauses: Seq<Seq<Test>>,
    tests: Seq<Test>,
    prefilter: bool,
    negated: bool,
)
    requires
        flows(j_base, names, s, may),
        an_order(s.by),
        sieves(j, j_base, names, sieved(s, fields, tests, prefilter, negated)),
        reads_base(j, j_base),
        forall|p: means::Plan| #[trigger] says_plan(r, p) ==> says_plan(j, p),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        clauses.len() > 0,
        tests.len() == clauses.len(),
        stages.len() == clauses.len(),
        forall|c: int|
            0 <= c < clauses.len() ==> (#[trigger] tests[c]) == met_all(clauses[c]) && stages[c]
                == piped(passes(s.query, s.cols, clauses[c])),
    ensures
        flows(r, names, s, behind(may, keys_filtered(stages, fields, prefilter, negated))),
{
    hide(sits);
    hide(sieved);
    hide(keys_filtered);
    hide(piped);
    let stage = keys_filtered(stages, fields, prefilter, negated);
    let behind_it = behind(may, stage);
    assert forall|g: Ground| decided_all(g, stages, #[trigger] of_events(g, s, tests)) by {
        let holds = of_events(g, s, tests);
        assert forall|i: int| 0 <= i < stages.len() implies decided(
            g,
            stages[i],
            #[trigger] holds[i],
        ) by {
            lemma_clause_decided(g, s, clauses[i]);
            assert(holds[i] == of_event(g, s, tests[i]));
            assert(tests[i] == met_all(clauses[i]));
        }
    }
    if exists|p: means::Plan| #[trigger] says_plan(j, p) {
        lemma_self_filtered(j, j_base, names, s, may, stages, fields, tests, prefilter, negated);
    } else {
        assert(flows(j, names, s, behind_it)) by {
            reveal(table_of);
        }
    }
    lemma_as_flows(r, j, names, s, behind_it);
}

} // verus!
