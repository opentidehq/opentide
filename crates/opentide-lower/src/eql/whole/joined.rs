//! What the code of `Work::sequence` knows at its end gives `finds_sequence`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence as Matched;
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::Scope;
use opentide_semantics::env::each_row;
use opentide_semantics::env::{Stop, Table, each, is_order, taken};
use opentide_semantics::equation::{join_is, reading, ref_is, side_of};
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::keys::Says;
use opentide_semantics::keys::{
    KeyedBy, RowKey, as_keys, choices, different_keys, keys_of, lacks, product, read_all, row_keys,
};
use opentide_semantics::keys::{all_rows, those};
use opentide_semantics::meaning::term;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{share, side_keys};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text};
use opentide_semantics::value::{Value, column, key as joined_key, one};
use opentide_semantics::words::{Dir, KeepTies, ListKey, PastKeep};
use vstd::prelude::*;

use super::super::Context;
use super::super::Work;
use super::super::meaning::sequences::{is_optimized, is_until_keyless};
use super::super::meaning::steps::{Log, is_event_of, is_of_step, key_value, keys_at, time_of};
use super::super::mirrors::{is_first_start, picked, stages};
use super::super::nodes::held;
use super::super::nodes::{
    Turned, is_asked, is_numbered, is_turned, open_named, order_said, tie_column, time_column,
    until_said, where_of,
};
use super::super::read::{Asks, both, drafts, events_of, finds, lemma_alike, passes};
use super::super::steps::{
    By, are_taken_apart, has_keys, is_key_term, is_named, needed_of, none_optional,
};
use super::{all_stages, finds_sequence, has_plans, is_claimed, is_regular, ties_in};
use crate::form::Predicate;
use crate::form::{Choice, Plan, Step, Term, Value as _};
use crate::made::nodes::{is_node, lemma_count, lemma_keep_says, lemma_ref_says, says_order};
use crate::made::{dressed, lemma_absent, lemma_there, put_in, says, says_plan};
use crate::session::refers;
use crate::told::rows::{directions, is_sorted, lemma_keep_sorted_tells, within};
use crate::told::{
    alike, first_in, gives, kept, lemma_each, lemma_filter_tells, lemma_kept_twice,
    lemma_plain_gives, tells,
};
use crate::words::{MissingKey, Place};

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// A plan that reads a named plan.
/// Whether a plan of a draft gives the events of some indices that are so, in every run whose
/// module has the named plans.
pub(in crate::eql) open(in crate::eql) spec fn drafts_with(
    of: Plan,
    names: Seq<Text>,
    named: Seq<(Text, formal::Json)>,
    holds: Asks,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(of.formal(), p) && admits(w.module, w.env) && has_plans(w, named)
            ==> #[trigger] table(w, p, at) == Ok::<Table, Stop>(
            kept(events_of(w, names), |row: Record| holds(w, row)),
        )
}

/// What `drafts` says of a plan, `drafts_with` says too.
pub(in crate::eql) proof fn lemma_drafts_with(
    of: Plan,
    names: Seq<Text>,
    named: Seq<(Text, formal::Json)>,
    holds: Asks,
)
    requires
        drafts(of, names, holds),
    ensures
        drafts_with(of, names, named, holds),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(of.formal(), p) && admits(w.module, w.env) && has_plans(
            w,
            named,
        ) implies #[trigger] table(w, p, at) == Ok::<Table, Stop>(
        kept(events_of(w, names), |row: Record| holds(w, row)),
    ) by {
        assert(finds(p, names, holds));
    }
}

/// It stays true when more plans are named.
pub(in crate::eql) proof fn lemma_more_named(
    of: Plan,
    names: Seq<Text>,
    named: Seq<(Text, formal::Json)>,
    more: Seq<(Text, formal::Json)>,
    holds: Asks,
)
    requires
        drafts_with(of, names, named, holds),
        forall|i: int| 0 <= i < named.len() ==> more.contains(#[trigger] named[i]),
    ensures
        drafts_with(of, names, more, holds),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(of.formal(), p) && admits(w.module, w.env) && has_plans(
            w,
            more,
        ) implies #[trigger] table(w, p, at) == Ok::<Table, Stop>(
        kept(events_of(w, names), |row: Record| holds(w, row)),
    ) by {
        assert forall|i: int| 0 <= i < named.len() implies w.module.plans.contains_key(
            (#[trigger] named[i]).0,
        ) && says_plan(named[i].1, w.module.plans[named[i].0]) by {
            assert(more.contains(named[i]));
            let k = choose|k: int| 0 <= k < more.len() && more[k] == named[i];
            assert(more[k] == named[i]);
        }
        assert(has_plans(w, named));
    }
}

/// What is asked, one `ref` deeper. The log of a run is the same there.
pub(in crate::eql) open(in crate::eql) spec fn deeper(holds: Asks) -> Asks {
    |w: World, row: Record| holds(w.deeper(), row)
}

/// A written reference to a plan is read as one.
proof fn lemma_reads_ref(r: formal::Json, name: Text, p: means::Plan)
    requires
        refers(r, name),
        says_plan(r, p),
    ensures
        p == (means::Plan::Ref { plan: name }),
{
    letters!["node" "ref" "plan"];
    let all = seq![("node"@, formal::Json::Str("ref"@))] + seq![("plan"@, formal::Json::Str(name))];
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(get(r, "node"@) == member(all, "node"@));
    assert(get(r, "plan"@) == member(all, "plan"@));
    lemma_ref_says(r, p);
}

/// A `ref` to a plan with a name gives what that plan does.
pub(in crate::eql) proof fn lemma_named_reads(
    r: Plan,
    name: Text,
    of: Plan,
    names: Seq<Text>,
    named: Seq<(Text, formal::Json)>,
    holds: Asks,
)
    requires
        refers(r.formal(), name),
        drafts(of, names, holds),
        named.contains((name, of.formal())),
    ensures
        drafts_with(r, names, named, deeper(holds)),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r.formal(), p) && admits(w.module, w.env) && has_plans(
            w,
            named,
        ) implies #[trigger] table(w, p, at) == Ok::<Table, Stop>(
        kept(events_of(w, names), |row: Record| deeper(holds)(w, row)),
    ) by {
        lemma_reads_ref(r.formal(), name, p);
        let k = choose|k: int| 0 <= k < named.len() && named[k] == (name, of.formal());
        assert(named[k] == (name, of.formal()));
        let plan = w.module.plans[name];
        assert(w.module.plans.contains_key(name) && says_plan(of.formal(), plan));
        assert(finds(plan, names, holds));
        ref_is(w, p, at);
        let below = w.deeper();
        assert forall|here: Scope| #[trigger]
            table(below, plan, here) == Ok::<Table, Stop>(
                kept(events_of(w, names), |row: Record| deeper(holds)(w, row)),
            ) by {
            assert(admits(below.module, below.env));
            assert(events_of(below, names) == events_of(w, names));
            lemma_alike(
                events_of(w, names),
                |row: Record| holds(below, row),
                |row: Record| deeper(holds)(w, row),
            );
        }
    }
}

/// A filter over such a plan gives those of its input that pass it.
pub(in crate::eql) proof fn lemma_filter_with(
    r: Plan,
    of: Plan,
    meets: Predicate,
    names: Seq<Text>,
    named: Seq<(Text, formal::Json)>,
    a: Asks,
    b: Asks,
)
    requires
        drafts_with(of, names, named, a),
        passes(meets, b),
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(of.formal(), *input) && says(meets.formal(), condition)),
    ensures
        drafts_with(r, names, named, both(a, b)),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r.formal(), p) && admits(w.module, w.env) && has_plans(
            w,
            named,
        ) implies #[trigger] table(w, p, at) == Ok::<Table, Stop>(
        kept(events_of(w, names), |row: Record| both(a, b)(w, row)),
    ) by {
        let input = *p->Filter_input;
        let condition = p->Filter_condition;
        let (first, then) = (|row: Record| a(w, row), |row: Record| b(w, row));
        assert forall|here: Scope| #[trigger] tells(w, condition, here, then(here.row)) by {
            assert(says(meets.formal(), condition));
            assert(tells(w, condition, here, b(w, here.row)));
        }
        lemma_filter_tells(w, p, at, then);
        assert(table(w, input, at.part(0)) == Ok::<Table, Stop>(kept(events_of(w, names), first)));
        lemma_kept_twice(events_of(w, names), first, then);
        lemma_alike(
            events_of(w, names),
            |row: Record| first(row) && then(row),
            |row: Record| both(a, b)(w, row),
        );
    }
}

// The first of the first step.
/// The order that `first_of` keeps the first by: the time, then the tiebreaker.
pub(in crate::eql) open(in crate::eql) spec fn first_order(context: Context<'_>) -> Seq<
    (Dir, Place),
> {
    match tie_column(context) {
        Some(_) => seq![(Dir::Asc, Place::First), (Dir::Asc, Place::Last)],
        None => seq![(Dir::Asc, Place::First)],
    }
}

/// What a row holds under each part of that order.
pub(in crate::eql) open(in crate::eql) spec fn order_values(context: Context<'_>) -> spec_fn(
    Record,
) -> Seq<Value> {
    |row: Record|
        match tie_column(context) {
            Some(tie) => seq![held(row, time_column(context)), held(row, tie)],
            None => seq![held(row, time_column(context))],
        }
}

/// Whether a table is the first of some rows in that order, or none where there are none.
pub(in crate::eql) open(in crate::eql) spec fn is_first_kept(
    rows: Table,
    out: Table,
    context: Context<'_>,
) -> bool {
    exists|found: Seq<int>| #[trigger]
        is_order(found, rows.len()) && is_sorted(
            rows,
            found,
            first_order(context),
            order_values(context),
        ) && out == first_in(rows, found, 1)
}

/// What `first_of` gives: the events of the first step, by their name, and the first of
/// them that has its keys.
pub(in crate::eql) open(in crate::eql) spec fn is_first_step(
    events: Plan,
    first: Plan,
    work: Work,
    named: Seq<(Text, formal::Json)>,
    by: By,
    asks: Asks,
) -> bool {
    &&& drafts_with(events, work.names(), named, deeper(asks))
    &&& forall|p: means::Plan, w: World, at: Scope|
        says_plan(first.formal(), p) && admits(w.module, w.env) && has_plans(w, named) ==> (
        #[trigger] table(w, p, at) matches Ok(out) && is_first_kept(
            kept(
                events_of(w, work.names()),
                |row: Record| both(deeper(asks), work.has_every(by))(w, row),
            ),
            out,
            work.context,
        ))
}

/// The plan that `first_of` keeps the first by gives it.
pub(in crate::eql) proof fn lemma_first_kept(
    first: formal::Json,
    keyed: Plan,
    order: formal::Json,
    n: formal::Json,
    work: Work,
    named: Seq<(Text, formal::Json)>,
    holds: Asks,
)
    requires
        drafts_with(keyed, work.names(), named, holds),
        n == 1u32.formal(),
        forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
            says_order(order, o) ==> o == means::Choice::Set(order_said(work.context, Place::Last)),
        is_node(
            first,
            "keep"@,
            seq![
                ("input"@, keyed.formal()),
                ("n"@, n),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order),
            ],
        ),
    ensures
        forall|p: means::Plan, w: World, at: Scope|
            says_plan(first, p) && admits(w.module, w.env) && has_plans(w, named) ==> (
            #[trigger] table(w, p, at) matches Ok(out) && is_first_kept(
                kept(events_of(w, work.names()), |row: Record| holds(w, row)),
                out,
                work.context,
            )),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(first, p) && admits(w.module, w.env) && has_plans(w, named) implies (
    #[trigger] table(w, p, at) matches Ok(out) && is_first_kept(
        kept(events_of(w, work.names()), |row: Record| holds(w, row)),
        out,
        work.context,
    )) by {
        lemma_reads_keep(first, keyed.formal(), order, p);
        let context = work.context;
        let keys = order_said(context, Place::Last);
        assert(p->Keep_order == means::Choice::Set(keys));
        let values = order_values(context);
        assert forall|here: Scope, k: int|
            within(here, at) && 0 <= k < keys.len() implies #[trigger] gives(
            w,
            keys[k].by,
            here,
            values(here.row)[k],
        ) by {
            lemma_plain_gives(w, keys[k].by, here, values(here.row)[k]);
        }
        assert forall|row: Record| #[trigger] values(row).len() == keys.len() by {}
        lemma_keep_sorted_tells(w, p, at, values);
        let input = *p->Keep_input;
        assert(table(w, input, at.part(0)) == Ok::<Table, Stop>(
            kept(events_of(w, work.names()), |row: Record| holds(w, row)),
        ));
        assert(directions(w.env, keys) =~= first_order(context));
    }
}

/// How a `keep` of one row in an order is read.
proof fn lemma_reads_keep(j: formal::Json, input: formal::Json, order: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, 1u32.formal()),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order),
            ],
        ),
        forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger] says_order(order, o) ==> o is Set,
    ensures
        p matches means::Plan::Keep { input: q, n, per, order: by, ties, past } && says_plan(
            input,
            *q,
        ) && n == means::Choice::Set(1nat) && per.terms.len() == 0 && says_order(order, by) && ties
            == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(PastKeep::Cut),
{
    letters!["node" "input" "n" "per" "order" "past" "ties" "keep"];
    let of = seq![
        ("input"@, input),
        ("n"@, 1u32.formal()),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, order),
    ];
    let all = seq![("node"@, formal::Json::Str("keep"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "n"@) == member(all, "n"@));
    assert(get(j, "per"@) == member(all, "per"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "past"@) == member(all, "past"@));
    assert(get(j, "ties"@) == member(all, "ties"@));
    lemma_keep_says(j, p);
    lemma_count(1u32, p->Keep_n);
}

// The events but for one.
/// Whether a plan is some events but for those with the identity of one of another's.
pub(in crate::eql) open(in crate::eql) spec fn is_but_for(
    j: formal::Json,
    events: formal::Json,
    one: formal::Json,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> (p matches means::Plan::Join {
            kind,
            left,
            right,
            on,
            missing,
            list,
            condition,
            names,
            clash,
        } && {
            &&& kind is Anti
            &&& says_plan(events, *left)
            &&& says_plan(one, *right)
            &&& on == seq![(means::Term::Field("$id"@, None), means::Term::Field("$id"@, None))]
            &&& missing == Some(means::Choice::Set(MissingKey::Drop))
            &&& list == means::Choice::Set(ListKey::Whole)
            &&& condition is None
        })
}

/// The identity of a row of an event.
pub(in crate::eql) open(in crate::eql) spec fn id_of(row: Record) -> Value {
    column(Value::Map(row), "$id"@)
}

/// The keys of a side of the join on `$id`: its identity.
proof fn lemma_id_keys(w: World, by: KeyedBy, table: Table, at: Scope)
    requires
        by.terms.len() == 1,
        by.missing == MissingKey::Drop,
        by.list == ListKey::Whole,
        by.terms[0] == reading(w, means::Term::Field("$id"@, None)),
        forall|i: int| 0 <= i < table.len() ==> id_of((#[trigger] table[i]).row) is Str,
    ensures
        side_keys(by, table, at) == Ok::<Seq<Seq<RowKey>>, Stop>(
            Seq::new(table.len(), |i: int| seq![Some(seq![id_of(table[i].row)])]),
        ),
{
    let f = |i: int|
        match row_keys(by, at.on(i as nat, table[i].row)) {
            Err(Stop::Row) => Ok(Seq::empty()),
            out => out,
        };
    let want = Seq::new(table.len(), |i: int| seq![Some(seq![id_of(table[i].row)])]);
    assert forall|i: int| 0 <= i < table.len() implies #[trigger] f(i) == Ok::<Seq<RowKey>, Stop>(
        want[i],
    ) by {
        let here = at.on(i as nat, table[i].row);
        let id = id_of(table[i].row);
        let x = means::Term::Field("$id"@, None);
        reveal_with_fuel(one, 2);
        assert(one(id) == id);
        lemma_plain_gives(w, x, here, id);
        reveal(gives);
        let read = read_all(by.terms, here);
        assert((by.terms[0])(here.part(0)) == Ok::<Value, Stop>(id)) by {
            assert(alike(here.part(0), here));
            assert(term(w, x, here.part(0)) matches Ok(u) && u == id);
        }
        reveal_with_fuel(each, 2);
        assert(read == Ok::<Seq<Value>, Stop>(seq![id])) by {
            assert(read->Ok_0 =~= seq![id]);
        }
        lemma_one_text(by, id);
    }
    lemma_each(table.len(), f);
    assert(each(table.len(), f)->Ok_0 =~= want);
}

/// A key of one text is that text.
proof fn lemma_one_text(by: KeyedBy, v: Value)
    requires
        by.missing == MissingKey::Drop,
        by.list == ListKey::Whole,
        v is Str,
    ensures
        keys_of(by, seq![v]) == seq![Some(seq![v])],
{
    reveal_with_fuel(one, 2);
    let columns = seq![v].map_values(|v: Value| choices(v, by.list));
    assert(choices(v, by.list) =~= seq![v]);
    assert(columns =~= seq![seq![v]]);
    let ways = product(columns);
    assert(ways =~= seq![seq![v]]) by {
        reveal_with_fuel(product, 2);
        reveal_with_fuel(Seq::flatten, 2);
        assert(columns.drop_last() =~= Seq::<Seq<Value>>::empty());
        assert(Seq::<Value>::empty().push(v) =~= seq![v]);
    }
    reveal_with_fuel(different_keys, 2);
    assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
    assert(different_keys(ways) =~= seq![seq![v]]);
    assert(!lacks(seq![v]));
    reveal_with_fuel(Seq::filter, 2);
    assert(seq![seq![v]].drop_last() =~= Seq::<Seq<Value>>::empty());
    assert(keys_of(by, seq![v]) =~= seq![Some(seq![v])]);
}

/// The anti join on `$id` with at most one row leaves the rows of another identity.
pub(in crate::eql) proof fn lemma_but_for(
    r: formal::Json,
    events: formal::Json,
    one: formal::Json,
    p: means::Plan,
    w: World,
    at: Scope,
    a: Table,
    b: Table,
)
    requires
        is_but_for(r, events, one),
        says_plan(r, p),
        forall|x: means::Plan, below: Scope|
            says_plan(events, x) ==> #[trigger] table(w, x, below) == Ok::<Table, Stop>(a),
        forall|x: means::Plan, below: Scope|
            says_plan(one, x) ==> #[trigger] table(w, x, below) == Ok::<Table, Stop>(b),
        b.len() <= 1,
        forall|i: int| 0 <= i < a.len() ==> id_of((#[trigger] a[i]).row) is Str,
        forall|i: int| 0 <= i < b.len() ==> id_of((#[trigger] b[i]).row) is Str,
    ensures
        table(w, p, at) == Ok::<Table, Stop>(
            picked(a, |i: int| b.len() == 0 || id_of(a[i].row) != id_of(b[0].row)),
        ),
{
    join_is(w, p, at);
    let on = p->Join_on;
    let missing = p->Join_missing;
    let list = p->Join_list;
    let left = *p->Join_left;
    let right = *p->Join_right;
    assert(table(w, left, at.part(0)) == Ok::<Table, Stop>(a));
    assert(table(w, right, at.part(1)) == Ok::<Table, Stop>(b));
    let by_a = side_of(w, on, missing, list, true);
    let by_b = side_of(w, on, missing, list, false);
    assert(by_a.missing == MissingKey::Drop && by_b.missing == MissingKey::Drop) by {
        reveal(opentide_semantics::meaning::missing_key);
    }
    lemma_id_keys(w, by_a, a, at.part(9).part(0));
    lemma_id_keys(w, by_b, b, at.part(9).part(1));
    let keys_a = side_keys(by_a, a, at.part(9).part(0))->Ok_0;
    let keys_b = side_keys(by_b, b, at.part(9).part(1))->Ok_0;
    assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < b.len() implies (#[trigger] share(
        keys_a[i],
        keys_b[j],
    ) <==> id_of(a[i].row) == id_of(b[j].row)) by {
        let (x, y) = (id_of(a[i].row), id_of(b[j].row));
        assert(keys_a[i][0] == Some(seq![x]) && keys_b[j][0] == Some(seq![y]));
        assert(as_keys(seq![x]) =~= seq![joined_key(x)]);
        assert(as_keys(seq![y]) =~= seq![joined_key(y)]);
        if x == y {
            assert(share(keys_a[i], keys_b[j]));
        }
        if share(keys_a[i], keys_b[j]) {
            assert(seq![joined_key(x)][0] == seq![joined_key(y)][0]);
        }
    }
    reveal(opentide_semantics::nodes::join);
    reveal(opentide_semantics::meaning::says);
    assert(p->Join_condition is None);
    let condition: Option<Says> = None;
    let here = at.part(9);
    let matching = |i: int|
        each_row(
            b.len(),
            |j: int|
                if !share(keys_a[i], keys_b[j]) {
                    Ok(Seq::empty())
                } else {
                    match condition {
                        None => Ok(seq![j]),
                        Some(says) => match says(
                            here.part(2).part(i as nat).on(j as nat, Seq::empty()).beside(
                                "left"@,
                                a[i].row,
                            ).beside("right"@, b[j].row),
                        ) {
                            Ok(Truth::True) => Ok(seq![j]),
                            Ok(_) => Ok(Seq::empty()),
                            Err(stop) => Err(stop),
                        },
                    }
                },
        );
    let holds = |i: int| b.len() == 0 || id_of(a[i].row) != id_of(b[0].row);
    assert forall|i: int| 0 <= i < a.len() implies (#[trigger] matching(i) matches Ok(of) && (
    of.len() == 0 <==> holds(i))) by {
        reveal_with_fuel(each_row, 2);
        if b.len() == 1 {
            assert(share(keys_a[i], keys_b[0]) <==> id_of(a[i].row) == id_of(b[0].row));
        }
    }
    lemma_each(a.len(), matching);
    let matches = each(a.len(), matching)->Ok_0;
    let gone = |i: int| matches[i].len() == 0 && keys_a[i].len() > 0;
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] gone(i) == holds(i) by {
        assert(matching(i) == Ok::<Seq<int>, Stop>(matches[i]));
    }
    lemma_same_places(a.len(), gone, holds);
    assert(all_rows(a) =~= Seq::new(a.len(), |i: int| i));
    assert(table(w, p, at)->Ok_0 =~= picked(a, holds));
}

/// Two tests that agree at every place pick the same places.
proof fn lemma_same_places(n: nat, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] a(i) == b(i),
    ensures
        Seq::new(n, |i: int| i).filter(a) == Seq::new(n, |i: int| i).filter(b),
    decreases n,
{
    reveal(Seq::filter);
    if n > 0 {
        let of = Seq::new(n, |i: int| i);
        let rest = Seq::new((n - 1) as nat, |i: int| i);
        assert(of.drop_last() =~= rest);
        lemma_same_places((n - 1) as nat, a, b);
        assert(a(n - 1) == b(n - 1));
    } else {
        assert(Seq::new(n, |i: int| i) =~= Seq::<int>::empty());
    }
}

// What is known of a step.
/// Whether the terms of a key read what these keys hold.
pub(in crate::eql) open(in crate::eql) spec fn are_read(
    work: Work,
    terms: Seq<Term>,
    keys: Seq<opentide_eql::reading::Key>,
) -> bool {
    &&& terms.len() == keys.len()
    &&& forall|i: int|
        0 <= i < keys.len() && (#[trigger] keys[i]).field is Some ==> is_key_term(
            work,
            terms[i],
            keys[i],
        )
}

/// Whether what the events of step `n` ask is what the step asks: no less than what it asks
/// by itself, and with its keys just what makes an event one of the step, where no step is
/// rewritten.
pub(in crate::eql) open(in crate::eql) spec fn asks_step(
    work: Work,
    q: Matched,
    by: By,
    optional: bool,
    n: int,
    asks: Asks,
) -> bool {
    &&& forall|w: World, row: Record|
        admits(w.module, w.env) && #[trigger] asks(w, row) ==> work.step_asks(
            stages(q)[n],
            by,
            optional,
            true,
        )(w, row)
    &&& forall|w: World, row: Record|
        admits(w.module, w.env) && !is_optimized(q) && time_of(work.log_of(w), row) is Some
            && are_taken_apart(work.log_of(w), keys_at(q.by@, stages(q)[n]), row) ==> (
        #[trigger] asks(w, row) && has_keys(work.log_of(w), keys_at(q.by@, stages(q)[n]), row))
            == is_of_step(work.log_of(w), q.by@, stages(q), n, row)
}

/// What the code knows of step `n`: its keys, the plan of its events, and the step as it is
/// numbered and then with what is asked beside the others.
pub(in crate::eql) open(in crate::eql) spec fn is_step_of(
    work: Work,
    q: Matched,
    named: Seq<(Text, formal::Json)>,
    optional: bool,
    n: int,
    by: By,
    asks: Asks,
    input: Plan,
    numbered: Step,
    step: Step,
) -> bool {
    &&& is_named(by.names@, keys_at(q.by@, stages(q)[n]))
    &&& by.needed@ == needed_of(q.by@, stages(q), n)
    &&& are_read(work, by.terms@, keys_at(q.by@, stages(q)[n]))
    &&& asks_step(work, q, by, optional, n, asks)
    &&& drafts_with(input, work.names(), named, asks)
    &&& is_numbered(numbered.formal(), n, input.formal(), by.terms@, stages(q)[n].runs)
    &&& is_asked(
        numbered.formal(),
        step.formal(),
        stages(q)[n].missing,
        where_of(
            time_column(work.context),
            tie_column(work.context),
            open_named(work.lower.s.follows().says().language, "tiebreaker"@),
            stages(q),
            n,
        ),
    )
}

// What is known of `until`.
/// Whether a plan gives the events of `until` that are so, but for the first of all that the
/// first step finds, where something is claimed of the log.
pub(in crate::eql) open(in crate::eql) spec fn reads_until(
    of: Plan,
    work: Work,
    named: Seq<(Text, formal::Json)>,
    q: Matched,
    asks: Asks,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(of.formal(), p) && admits(w.module, w.env) && has_plans(w, named) && is_claimed(
            work.log_of(w),
            q,
            ties_in(work, w),
        ) ==> #[trigger] table(w, p, at) == Ok::<Table, Stop>(
            picked(
                work.log_of(w).events,
                |i: int|
                    asks(w, work.log_of(w).events[i].row) && !is_first_start(work.log_of(w), q, i),
            ),
        )
}

/// What the code knows of `until`: its keys and the plan of its events. What the events ask,
/// with the keys where none may be missing, is just what `until` asks of an event.
pub(in crate::eql) open(in crate::eql) spec fn is_until_of(
    work: Work,
    q: Matched,
    named: Seq<(Text, formal::Json)>,
    optional: bool,
    by: By,
    asks: Asks,
    events: Plan,
) -> bool {
    let until = q.until->0;
    let keys = keys_at(q.by@, until);
    &&& is_named(by.names@, keys)
    &&& are_read(work, by.terms@, keys)
    &&& forall|w: World, row: Record|
        admits(w.module, w.env) && #[trigger] asks(w, row) ==> work.step_asks(
            until,
            by,
            false,
            true,
        )(w, row)
    &&& forall|w: World, row: Record|
        admits(w.module, w.env) && !is_until_keyless(work.log_of(w), q) && time_of(
            work.log_of(w),
            row,
        ) is Some && are_taken_apart(work.log_of(w), keys, row) ==> (#[trigger] asks(w, row) && (
        !optional ==> has_keys(work.log_of(w), keys, row))) == is_event_of(
            work.log_of(w),
            q.by@,
            until,
            row,
        )
    &&& reads_until(events, work, named, q, asks)
}

// All of it.
/// The plan that `sequence` drafts gives the sequences that Elasticsearch finds.
///
/// `keys`, `asks`, `inputs`, `numbered` and `steps` are of the steps; `missing` and
/// `last_missing` are what `in_turn` is given and `node` what it gives; `until` is its keys,
/// what its events ask and their plan; `plan` is the node with `until` and `r` the same with
/// its place.
pub(in crate::eql) proof fn lemma_joined(
    work: Work,
    named: Seq<(Text, formal::Json)>,
    q: Matched,
    optional: bool,
    keys: Seq<By>,
    asks: Seq<Asks>,
    inputs: Seq<Plan>,
    numbered: Seq<Step>,
    steps: Seq<Step>,
    missing: Option<Choice<MissingKey>>,
    last_missing: bool,
    node: Plan,
    until: Option<(By, Asks, Plan)>,
    plan: Plan,
    r: Plan,
)
    requires
// The query.

        is_regular(work, q),
        !optional ==> none_optional(q.by@, all_stages(q)),
        // Its steps.
        stages(q).len() <= usize::MAX,
        keys.len() == stages(q).len(),
        asks.len() == stages(q).len(),
        inputs.len() == stages(q).len(),
        numbered.len() == stages(q).len(),
        steps.len() == stages(q).len(),
        forall|n: int|
            0 <= n < stages(q).len() ==> is_step_of(
                work,
                q,
                named,
                optional,
                n,
                #[trigger] keys[n],
                asks[n],
                inputs[n],
                numbered[n],
                steps[n],
            ),
        // The node.
        missing is Some <==> exists|n: int|
            0 <= n < stages(q).len() && (#[trigger] keys[n]).terms@.len() > 0,
        missing matches Some(c) ==> c.formal() == if optional {
            MissingKey::Same.formal()
        } else {
            MissingKey::Drop.formal()
        },
        is_turned(
            node.formal(),
            Turned {
                steps,
                order: order_said(work.context, Place::Last),
                language: work.lower.s.follows().says().language,
                within: q.within,
                missing,
                last_missing,
            },
        ),
        // `until`.
        q.until is Some <==> until is Some,
        until matches Some((by, asks, events)) ==> is_until_of(
            work,
            q,
            named,
            optional,
            by,
            asks,
            events,
        ) && put_in(node.formal(), "until"@, until_said(events.formal(), by.terms@), plan.formal()),
        until is None ==> plan.formal() == node.formal(),
        dressed(r.formal(), plan.formal()),
    ensures
        finds_sequence(work, named, r, q),
{
    assume(false);
}

} // verus!
