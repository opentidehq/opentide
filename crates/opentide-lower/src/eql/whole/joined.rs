//! What the code of `Work::sequence` knows at its end gives `finds_sequence`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence as Matched;
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::Scope;
use opentide_semantics::env::each_row;
use opentide_semantics::env::{Event, Tuple};
use opentide_semantics::env::{Stop, Table, each, is_order, taken};
use opentide_semantics::equation::{join_is, reading, ref_is, side_of};
use opentide_semantics::form;
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::keys::Says;
use opentide_semantics::keys::first_in as window_first;
use opentide_semantics::keys::last_in as window_last;
use opentide_semantics::keys::{
    KeyedBy, RowKey, as_keys, choices, different_keys, keys_of, lacks, product, read_all, row_keys,
};
use opentide_semantics::keys::{all_rows, those};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::meaning::{term, time_or_missing};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{event_row, named};
use opentide_semantics::nodes::{share, side_keys};
use opentide_semantics::sequence::{SequenceOf, rows_of};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{
    Key, Order, Value, column, holds, key, key as joined_key, keys, listed, numbers, one, value_at,
    with,
};
use opentide_semantics::value::{Key as Joined, Record, Text};
use opentide_semantics::words::{Clock, Dir, KeepTies, ListKey, PastKeep};
use vstd::prelude::*;

use super::super::Context;
use super::super::Work;
use super::super::machine::{
    lemma_first_step, lemma_head, lemma_held_key, lemma_mirrored, lemma_some_present,
};
use super::super::meaning::column_of;
use super::super::meaning::read_as as renamed_as;
use super::super::meaning::sequences::{
    all_terms, comes_before, has_leading, is_one_moment, is_optimized, is_start, is_timed,
    is_until_keyless, is_without_tiebreaker, positive, positives_before, row_of, steps,
};
use super::super::meaning::steps::{
    Log, field_of, has_key, is_event_of, is_of_step, is_required, key_value, key_values, keys_at,
    time_of,
};
use super::super::mirrors::{
    are_apart, has_read, has_tied_starts, is_first_start, is_not_said, is_read_by,
    is_read_by_until, is_under, mirrors, picked, stages,
};
use super::super::nodes::mirrored::{are_worth, has_table, lemma_sequence_mirrors};
use super::super::nodes::tables::{
    are_all_taken_apart, are_timed, lemma_has_keys, lemma_picked, lemma_table_read,
    lemma_under_keys,
};
use super::super::nodes::time_field;
use super::super::nodes::{
    Turned, held, is_asked, is_numbered, is_turned, open_named, order_said, tie_column,
    time_column, until_said, where_of,
};
use super::super::nodes::{is_step_said, lemma_sequence_said, lemma_step_said};
use super::super::read::{Asks, both, drafts, events_of, finds, lemma_alike, passes};
use super::super::steps::{
    By, are_fields, are_taken_apart, has_keys, have_brackets, is_flat, is_key_term, is_named,
    needed_of, none_optional,
};
use super::{all_stages, finds_sequence, has_plans, is_claimed, is_found, is_regular, ties_in};
use crate::form::Predicate;
use crate::form::{Choice, Plan, Step, Term, Value as _};
use crate::made::nodes::{
    each_equal, equal, is_node, lemma_count, lemma_join_says, lemma_keep_says, lemma_ref_says,
    lemma_set, says_order, says_step,
};
use crate::made::{
    Reads as _, dressed, lemma_absent, lemma_dressed_plan, lemma_there, put_in, says, says_plan,
    says_term,
};
use crate::session::refers;
use crate::told::rows::{
    directions, is_sorted, lemma_keep_sorted_tells, lemma_key_turn, stands, within,
};
use crate::told::{
    alike, first_in, gives, kept, lemma_each, lemma_filter_tells, lemma_kept_twice,
    lemma_plain_gives, tells, there, worth,
};
use crate::words::{JoinKind, MissingKey, Place};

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

/// What is asked may be said otherwise.
pub(in crate::eql) proof fn lemma_asked_with(
    of: Plan,
    names: Seq<Text>,
    named: Seq<(Text, formal::Json)>,
    a: Asks,
    b: Asks,
)
    requires
        drafts_with(of, names, named, a),
        forall|w: World, row: Record| admits(w.module, w.env) ==> #[trigger] a(w, row) == b(w, row),
    ensures
        drafts_with(of, names, named, b),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(of.formal(), p) && admits(w.module, w.env) && has_plans(
            w,
            named,
        ) implies #[trigger] table(w, p, at) == Ok::<Table, Stop>(
        kept(events_of(w, names), |row: Record| b(w, row)),
    ) by {
        lemma_alike(events_of(w, names), |row: Record| a(w, row), |row: Record| b(w, row));
    }
}

/// The same plan once more gives the same.
pub(in crate::eql) proof fn lemma_same_with(
    of: Plan,
    again: Plan,
    names: Seq<Text>,
    named: Seq<(Text, formal::Json)>,
    holds: Asks,
)
    requires
        drafts_with(of, names, named, holds),
        again.formal() == of.formal(),
    ensures
        drafts_with(again, names, named, holds),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(again.formal(), p) && admits(w.module, w.env) && has_plans(
            w,
            named,
        ) implies #[trigger] table(w, p, at) == Ok::<Table, Stop>(
        kept(events_of(w, names), |row: Record| holds(w, row)),
    ) by {
        assert(says_plan(of.formal(), p));
    }
}

/// What is asked, one `ref` deeper. The log of a run is the same there.
pub(in crate::eql) open(in crate::eql) spec fn deeper(holds: Asks) -> Asks {
    |w: World, row: Record| holds(w.deeper(), row)
}

/// A written reference to a plan is read as one.
pub(in crate::eql) proof fn lemma_reads_ref(r: formal::Json, name: Text, p: means::Plan)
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
        p matches means::Plan::Join { left, right, .. } ==> table(w, *left, at.part(0)) == Ok::<
            Table,
            Stop,
        >(a) && table(w, *right, at.part(1)) == Ok::<Table, Stop>(b),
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
    &&& forall|w: World, i: int|
        admits(w.module, w.env) && !is_until_keyless(work.log_of(w), q) && 0 <= i < work.log_of(
            w,
        ).events.len() && time_of(work.log_of(w), row_of(work.log_of(w), i)) is Some
            && are_taken_apart(work.log_of(w), keys, row_of(work.log_of(w), i)) ==> (
        #[trigger] asks(w, row_of(work.log_of(w), i)) && (!optional ==> has_keys(
            work.log_of(w),
            keys,
            row_of(work.log_of(w), i),
        ))) == is_event_of(work.log_of(w), q.by@, until, row_of(work.log_of(w), i))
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
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r.formal(), p) && admits(w.module, w.env) && has_plans(w, named) && at.of
            == Map::<Text, Record>::empty() && is_claimed(
            work.log_of(w),
            q,
            ties_in(work, w),
        ) implies is_found(#[trigger] table(w, p, at), work.log_of(w), q) by {
        lemma_joined_run(
            work,
            named,
            q,
            optional,
            keys,
            asks,
            inputs,
            numbered,
            steps,
            missing,
            last_missing,
            node,
            until,
            plan,
            r,
            p,
            w,
            at,
        );
    }
}

/// What `but_for` writes is read as that.
pub(in crate::eql) proof fn lemma_but_for_node(
    j: formal::Json,
    events: formal::Json,
    one: formal::Json,
    left: Term,
    right: Term,
)
    requires
        is_node(
            j,
            "join"@,
            seq![
                ("kind"@, JoinKind::Anti.formal()),
                ("left"@, events),
                ("right"@, one),
                ("on"@, each_equal(seq![(left, right)])),
                ("missing_key"@, MissingKey::Drop.formal()),
            ],
        ),
        forall|x: means::Term| #[trigger]
            says_term(left.formal(), x) ==> x == means::Term::Field("$id"@, None),
        forall|x: means::Term| #[trigger]
            says_term(right.formal(), x) ==> x == means::Term::Field("$id"@, None),
    ensures
        is_but_for(j, events, one),
{
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies (p matches means::Plan::Join {
        kind,
        left: a,
        right: b,
        on,
        missing,
        list,
        condition,
        names,
        clash,
    } && {
        &&& kind is Anti
        &&& says_plan(events, *a)
        &&& says_plan(one, *b)
        &&& on == seq![(means::Term::Field("$id"@, None), means::Term::Field("$id"@, None))]
        &&& missing == Some(means::Choice::Set(MissingKey::Drop))
        &&& list == means::Choice::Set(ListKey::Whole)
        &&& condition is None
    }) by {
        letters!["node" "kind" "left" "right" "on" "missing_key" "list_key" "where" "names" "clash" "join"];
        let all = seq![("node"@, formal::Json::Str("join"@))] + seq![
            ("kind"@, JoinKind::Anti.formal()),
            ("left"@, events),
            ("right"@, one),
            ("on"@, each_equal(seq![(left, right)])),
            ("missing_key"@, MissingKey::Drop.formal()),
        ];
        lemma_there(all, 0);
        lemma_there(all, 1);
        lemma_there(all, 2);
        lemma_there(all, 3);
        lemma_there(all, 4);
        lemma_there(all, 5);
        lemma_absent(all);
        assert(get(j, "node"@) == member(all, "node"@));
        assert(get(j, "kind"@) == member(all, "kind"@));
        assert(get(j, "left"@) == member(all, "left"@));
        assert(get(j, "right"@) == member(all, "right"@));
        assert(get(j, "on"@) == member(all, "on"@));
        assert(get(j, "missing_key"@) == member(all, "missing_key"@));
        assert(get(j, "list_key"@) == member(all, "list_key"@));
        assert(get(j, "where"@) == member(all, "where"@));
        lemma_join_says(j, p);
        lemma_join_word(p->Join_kind);
        let missing = p->Join_missing;
        lemma_set::<MissingKey>(MissingKey::Drop, missing->0);
        let on = p->Join_on;
        let written = each_equal(seq![(left, right)])->List_0;
        assert(written.len() == 1 && written[0] == equal((left, right)));
        assert(equal((left, right))->List_0 =~= seq![left.formal(), right.formal()]);
        assert(on.len() == 1);
        assert(says_term(left.formal(), on[0].0) && says_term(right.formal(), on[0].1));
        assert(on =~= seq![(means::Term::Field("$id"@, None), means::Term::Field("$id"@, None))]);
    }
}

/// The word an anti join is written as is read as that.
proof fn lemma_join_word(kind: JoinKind)
    requires
        form::word_of::<JoinKind>(JoinKind::Anti.formal()) == Some(kind),
    ensures
        kind is Anti,
{
    JoinKind::Anti.lemma_reads();
}

// The rows of events.
/// Each row of a source has the identity of its event, which stands behind it.
proof fn lemma_events_ids(w: World, names: Seq<Text>)
    ensures
        forall|i: int|
            0 <= i < events_of(w, names).len() ==> id_of(
                (#[trigger] events_of(w, names)[i]).row,
            ) is Str && events_of(w, names)[i].behind == Set::<Text>::empty().insert(
                id_of(events_of(w, names)[i].row)->Str_0,
            ),
{
    let ev = events_of(w, names);
    let from = time_or_missing(w.run.start);
    let to = time_or_missing(w.run.end);
    let edges = w.run.edges;
    let clock = Clock::Time;
    let read = |v: Event|
        {
            let at = if clock is Time {
                v.time
            } else {
                v.arrived
            };
            &&& named(names, v.source)
            &&& match one(from) {
                Value::Time(t) => t < at || (t == at && window_first(edges)),
                _ => true,
            }
            &&& match one(to) {
                Value::Time(t) => at < t || (t == at && window_last(edges)),
                _ => true,
            }
        };
    let those = w.run.events.filter(read);
    assert(ev == those.map_values(
        |v: Event| Tuple { row: event_row(v), behind: Set::empty().insert(v.id) },
    ));
    assert forall|i: int| 0 <= i < ev.len() implies id_of((#[trigger] ev[i]).row) is Str
        && ev[i].behind == Set::<Text>::empty().insert(id_of(ev[i].row)->Str_0) by {
        lemma_event_id(those[i]);
    }
}

/// The identity of the row of an event is the event's.
proof fn lemma_event_id(v: Event)
    ensures
        id_of(event_row(v)) == Value::Str(v.id),
{
    letters!["$time" "$arrived" "$id" "$source"];
    let fields = opentide_semantics::nodes::stored(v.fields);
    let time = with(fields, "$time"@, Value::Time(v.time));
    let arrived = with(time, "$arrived"@, Value::Time(v.arrived));
    let id = with(arrived, "$id"@, Value::Str(v.id));
    lemma_with(arrived, "$id"@, Value::Str(v.id), "$id"@);
    lemma_with(id, "$source"@, Value::Str(v.source), "$id"@);
    let row = with(id, "$source"@, Value::Str(v.source));
    assert(event_row(v) == row);
    assert("$id"@.len() != "$source"@.len());
    assert(holds(row, "$id"@) && value_at(row, "$id"@) == Value::Str(v.id));
    reveal(column);
    assert(column(Value::Map(row), "$id"@) == Value::Str(v.id));
}

// `until`.
/// Which of two events comes first is one or the other.
proof fn lemma_one_way(log: Log, i: int, j: int)
    ensures
        !(comes_before(log, i, j) && comes_before(log, j, i)),
{
    if comes_before(log, i, j) && comes_before(log, j, i) {
        let field = log.tiebreaker->0;
        lemma_key_turn(
            key(field_of(log, field, row_of(log, i))),
            key(field_of(log, field, row_of(log, j))),
        );
    }
}

/// An event that comes before another, both with a time and the tiebreaker, stands before
/// it in the order that `first_of` keeps by.
proof fn lemma_stands_after(context: Context<'_>, log: Log, j: int, k: int)
    requires
        log.timestamp == time_field(context),
        log.tiebreaker == match context.tiebreaker {
            Some(name) => Some(name@),
            None => None::<Text>,
        },
        comes_before(log, j, k),
        log.tiebreaker matches Some(field) ==> there(field_of(log, field, row_of(log, j))) && there(
            field_of(log, field, row_of(log, k)),
        ),
    ensures
        stands(
            first_order(context),
            as_keys(order_values(context)(row_of(log, k))),
            as_keys(order_values(context)(row_of(log, j))),
            first_order(context).len(),
        ) is After,
{
    let (a, b) = (row_of(log, k), row_of(log, j));
    let va = order_values(context)(a);
    let vb = order_values(context)(b);
    let ka = as_keys(va);
    let kb = as_keys(vb);
    let by = first_order(context);
    assert forall|name: Text, row: Record| #[trigger]
        held(row, column_of(name)) == field_of(log, name, row) by {
        assert(renamed_as(Seq::<(Text, Text)>::empty(), name) == name);
    }
    assert(va[0] == field_of(log, log.timestamp, a));
    assert(vb[0] == field_of(log, log.timestamp, b));
    let (ta, tb) = (time_of(log, a)->0, time_of(log, b)->0);
    assert(ka[0] == Key::Time(ta) && kb[0] == Key::Time(tb));
    reveal_with_fuel(stands, 3);
    assert(keys(Key::Time(ta), Key::Time(tb)) == numbers(ta, tb));
    if tb == ta {
        let field = log.tiebreaker->0;
        assert(va[1] == field_of(log, field, a));
        assert(vb[1] == field_of(log, field, b));
        lemma_held_key(log, field, a);
        lemma_held_key(log, field, b);
        lemma_key_turn(key(field_of(log, field, b)), key(field_of(log, field, a)));
    }
}

/// The numbers below `n`, each once, are all of them.
proof fn lemma_order_has(s: Seq<int>, n: nat, one: int)
    requires
        is_order(s, n),
        0 <= one < n,
    ensures
        s.contains(one),
{
    let below = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(s.no_duplicates());
    s.unique_seq_to_set();
    assert(s.to_set().subset_of(below)) by {
        assert forall|x: int| s.to_set().contains(x) implies below.contains(x) by {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(0 <= s[i] < n);
        }
    }
    vstd::set_lib::lemma_subset_equality(s.to_set(), below);
    assert(s.to_set().contains(one));
}

/// Whether the events that `first_of` takes are those that the first step finds.
spec fn are_starts(log: Log, q: Matched, keyed: spec_fn(Record) -> bool) -> bool {
    forall|i: int|
        0 <= i < log.events.len() ==> (#[trigger] keyed(row_of(log, i)) <==> is_start(log, q, i))
}

/// The events of the first step that have its keys are those it finds.
proof fn lemma_are_starts(work: Work, w: World, q: Matched, optional: bool, by: By, asks: Asks)
    requires
        stages(q).len() > 0,
        !stages(q)[0].missing,
        have_brackets(stages(q)),
        are_fields(q.by@, stages(q)),
        !optional ==> none_optional(q.by@, stages(q)),
        is_named(by.names@, keys_at(q.by@, stages(q)[0])),
        by.needed@ == needed_of(q.by@, stages(q), 0),
        asks_step(work, q, by, optional, 0, asks),
        admits(w.module, w.env),
        !is_optimized(q),
        are_timed(work.log_of(w)),
        are_all_taken_apart(work.log_of(w), keys_at(q.by@, stages(q)[0])),
    ensures
        are_starts(work.log_of(w), q, |row: Record| both(deeper(asks), work.has_every(by))(w, row)),
{
    let log = work.log_of(w);
    let terms = stages(q);
    let keys = keys_at(q.by@, terms[0]);
    let keyed = |row: Record| both(deeper(asks), work.has_every(by))(w, row);
    assert forall|i: int| 0 <= i < log.events.len() implies (#[trigger] keyed(row_of(log, i))
        <==> is_start(log, q, i)) by {
        let row = row_of(log, i);
        let below = w.deeper();
        assert(work.log_of(below) == log);
        assert(admits(below.module, below.env));
        assert(are_taken_apart(log, keys, row));
        lemma_first_step(log, q, row);
        assert(by.names@.len() == keys.len() && by.needed@.len() == keys.len());
        // The keys it has to have, and those it has.
        assert(work.has_every(by)(w, row) ==> has_keys(log, keys, row)) by {
            if work.has_every(by)(w, row) {
                assert forall|k: int| 0 <= k < keys.len() implies (#[trigger] key_values(
                    log,
                    keys[k],
                    row,
                )).len() > 0 by {
                    let field = keys[k].field;
                    assert(field is Some);
                    if !field->0.optional {
                        assert(is_required(q.by@, terms, k));
                        assert(by.names@[k] is Some && by.needed@[k]);
                        assert(there(field_of(log, by.names@[k]->0@, row)));
                        assert(is_flat(key_value(log, keys[k], row)));
                        lemma_values_there(log, keys[k], row);
                    }
                }
            }
        }
        if asks(below, row) {
            assert(work.step_asks(terms[0], by, optional, true)(below, row));
            assert(is_timed(log, i));
        }
        if keyed(row) {
            assert(has_keys(log, keys, row));
            assert(is_of_step(log, q.by@, terms, 0, row));
            assert(is_start(log, q, i));
        }
        if is_start(log, q, i) {
            assert(is_of_step(log, q.by@, terms, 0, row));
            assert(asks(below, row) && has_keys(log, keys, row));
            assert(work.step_asks(terms[0], by, optional, true)(below, row));
            if !optional {
                assert forall|k: int|
                    0 <= k < by.names@.len() && (#[trigger] by.names@[k]) is Some
                        && by.needed@[k] implies there(field_of(log, by.names@[k]->0@, row)) by {
                    assert(keys[k].field is Some);
                    assert(!keys[k].field->0.optional);
                    assert(key_values(log, keys[k], row).len() > 0);
                }
                assert(work.has_every(by)(w, row));
            } else {
                assert(work.has_every(by)(below, row));
                assert(work.has_every(by)(w, row));
            }
        }
    }
}

/// A field that is there has a value to join by.
proof fn lemma_values_there(log: Log, key: opentide_eql::reading::Key, row: Record)
    requires
        key.field is Some,
        is_flat(key_value(log, key, row)),
        there(key_value(log, key, row)),
    ensures
        key_values(log, key, row).len() > 0,
{
    let value = key_value(log, key, row);
    reveal_with_fuel(one, 3);
    let stays = |v: Value| there(v);
    let of = listed(one(value));
    assert(of.len() > 0 && there(of[0])) by {
        match value {
            Value::List(items) => {
                assert(items.len() > 0) by {
                    if items.len() == 0 {
                        assert(items =~= Seq::<Value>::empty());
                    }
                }
                if items.len() == 1 {
                    assert(!(items[0] is List) && !(items[0] is Missing));
                    assert(one(value) == items[0]);
                } else {
                    assert(!(items[0] is List) && !(items[0] is Missing));
                    assert(one(value) == value);
                }
            },
            _ => {},
        }
    }
    of.lemma_filter_contains(stays, 0);
}

/// `until` reads what `first_of` and `but_for` leave: its events but for the first of all
/// that the first step finds.
pub(in crate::eql) proof fn lemma_reads_until(
    work: Work,
    named: Seq<(Text, formal::Json)>,
    q: Matched,
    optional: bool,
    by: By,
    asks: Asks,
    events: Plan,
    first: Plan,
    ends: Plan,
    until_asks: Asks,
    r: Plan,
)
    requires
        q.until is Some,
        stages(q).len() > 0,
        have_brackets(stages(q)),
        are_fields(q.by@, stages(q)),
        !optional ==> none_optional(q.by@, stages(q)),
        is_named(by.names@, keys_at(q.by@, stages(q)[0])),
        by.needed@ == needed_of(q.by@, stages(q), 0),
        asks_step(work, q, by, optional, 0, asks),
        is_first_step(events, first, work, named, by, asks),
        drafts(ends, work.names(), until_asks),
        is_but_for(r.formal(), ends.formal(), first.formal()),
    ensures
        reads_until(r, work, named, q, until_asks),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r.formal(), p) && admits(w.module, w.env) && has_plans(w, named) && is_claimed(
            work.log_of(w),
            q,
            ties_in(work, w),
        ) implies #[trigger] table(w, p, at) == Ok::<Table, Stop>(
        picked(
            work.log_of(w).events,
            |i: int|
                until_asks(w, work.log_of(w).events[i].row) && !is_first_start(
                    work.log_of(w),
                    q,
                    i,
                ),
        ),
    ) by {
        let log = work.log_of(w);
        let names = work.names();
        let ev = events_of(w, names);
        assert(log.events == ev);
        assert(!stages(q)[0].missing) by {
            if stages(q)[0].missing {
                lemma_leading(q);
                assert(is_not_said(log, q));
            }
        }
        assert(all_stages(q)[0] == stages(q)[0]);
        assert(are_all_taken_apart(log, keys_at(q.by@, all_stages(q)[0])));
        let ask = |row: Record| until_asks(w, row);
        let keyed = |row: Record| both(deeper(asks), work.has_every(by))(w, row);
        lemma_are_starts(work, w, q, optional, by, asks);
        let a = kept(ev, ask);
        let rows = kept(ev, keyed);
        assert(p is Join);
        let left = *p->Join_left;
        let right = *p->Join_right;
        assert(says_plan(ends.formal(), left) && says_plan(first.formal(), right));
        assert(finds(left, names, until_asks));
        assert(table(w, left, at.part(0)) == Ok::<Table, Stop>(a));
        let b = table(w, right, at.part(1))->Ok_0;
        assert(table(w, right, at.part(1)) matches Ok(out) && is_first_kept(
            rows,
            out,
            work.context,
        ));
        lemma_events_ids(w, names);
        let chosen = |i: int| keyed(row_of(log, i));
        let taken_in = |i: int| ask(row_of(log, i));
        lemma_picked(ev, keyed, chosen);
        lemma_picked(ev, ask, taken_in);
        lemma_first_start(work, w, q, keyed, b);
        assert forall|i: int| 0 <= i < a.len() implies id_of((#[trigger] a[i]).row) is Str by {
            let places = Seq::new(ev.len(), |i: int| i);
            let k = places.filter(taken_in)[i];
            places.lemma_filter_contains_rev(taken_in, k);
            assert(a[i] == ev[k]);
        }
        assert forall|i: int| 0 <= i < b.len() implies id_of((#[trigger] b[i]).row) is Str by {
            let k = choose|k: int| 0 <= k < ev.len() && b[0] == ev[k] && is_first_start(log, q, k);
            assert(b[i] == ev[k]);
        }
        lemma_but_for(r.formal(), ends.formal(), first.formal(), p, w, at, a, b);
        let other = |row: Record| b.len() == 0 || id_of(row) != id_of(b[0].row);
        let after = |i: int| other(a[i].row);
        assert(picked(a, |i: int| b.len() == 0 || id_of(a[i].row) != id_of(b[0].row)) == picked(
            a,
            after,
        )) by {
            lemma_same_places(
                a.len(),
                |i: int| b.len() == 0 || id_of(a[i].row) != id_of(b[0].row),
                after,
            );
        }
        lemma_picked(a, other, after);
        lemma_kept_twice(ev, ask, other);
        let last = |row: Record| ask(row) && other(row);
        let places = |i: int| last(row_of(log, i));
        lemma_picked(ev, last, places);
        let want = |i: int| until_asks(w, log.events[i].row) && !is_first_start(log, q, i);
        assert forall|i: int| 0 <= i < ev.len() implies #[trigger] places(i) == want(i) by {
            if b.len() > 0 {
                let k = choose|k: int|
                    0 <= k < ev.len() && b[0] == ev[k] && is_first_start(log, q, k);
                if i != k {
                    assert(are_apart(log));
                    assert(log.events[i].behind != log.events[k].behind) by {
                        if i < k {
                            assert(log.events[i].behind != log.events[k].behind);
                        } else {
                            assert(log.events[k].behind != log.events[i].behind);
                        }
                    }
                    assert(id_of(ev[i].row) != id_of(ev[k].row));
                    if is_first_start(log, q, i) {
                        assert(comes_before(log, i, k));
                        assert(comes_before(log, k, i));
                        lemma_one_way(log, i, k);
                    }
                }
            } else {
                assert(!is_first_start(log, q, i));
            }
        }
        lemma_same_places(ev.len(), places, want);
    }
}

/// A first step with a missing event is one before all events.
proof fn lemma_leading(q: Matched)
    requires
        stages(q).len() > 0,
        stages(q)[0].missing,
    ensures
        has_leading(q),
{
    lemma_head(q);
    assert(steps(q)[0].missing);
    assert(positives_before(q, 0) == 0) by {
        assert(steps(q).take(0) =~= Seq::<opentide_eql::reading::Term>::empty());
        reveal_with_fuel(Seq::filter, 1);
    }
}

/// The first of the events that the first step finds, in the order, is the first of all.
proof fn lemma_first_start(
    work: Work,
    w: World,
    q: Matched,
    keyed: spec_fn(Record) -> bool,
    b: Table,
)
    requires
        stages(q).len() > 0,
        !stages(q)[0].missing,
        are_starts(work.log_of(w), q, keyed),
        is_first_kept(kept(work.log_of(w).events, keyed), b, work.context),
        are_apart(work.log_of(w)),
        !has_tied_starts(work.log_of(w), q),
        !is_without_tiebreaker(work.log_of(w), q),
    ensures
        b.len() <= 1,
        b.len() == 0 ==> forall|i: int|
            0 <= i < work.log_of(w).events.len() ==> !#[trigger] is_first_start(
                work.log_of(w),
                q,
                i,
            ),
        b.len() > 0 ==> exists|k: int|
            0 <= k < work.log_of(w).events.len() && b[0] == work.log_of(w).events[k]
                && #[trigger] is_first_start(work.log_of(w), q, k),
{
    let log = work.log_of(w);
    let ev = log.events;
    let context = work.context;
    let rows = kept(ev, keyed);
    let chosen = |i: int| keyed(row_of(log, i));
    lemma_picked(ev, keyed, chosen);
    let places = Seq::new(ev.len(), |i: int| i);
    let idx = places.filter(chosen);
    assert(rows == idx.map_values(|i: int| ev[i]));
    let found = choose|found: Seq<int>| #[trigger]
        is_order(found, rows.len()) && is_sorted(
            rows,
            found,
            first_order(context),
            order_values(context),
        ) && b == first_in(rows, found, 1);
    assert forall|i: int| 0 <= i < ev.len() && #[trigger] is_start(log, q, i) implies exists|m: int|

        0 <= m < idx.len() && idx[m] == i by {
        assert(places[i] == i);
        assert(keyed(row_of(log, i)));
        places.lemma_filter_contains(chosen, i);
        assert(idx.contains(i));
    }
    if rows.len() == 0 {
        assert forall|i: int| 0 <= i < ev.len() implies !#[trigger] is_first_start(log, q, i) by {
            if is_first_start(log, q, i) {
                assert(is_start(log, q, i));
            }
        }
    } else {
        let head = found[0];
        let k = idx[head];
        places.lemma_filter_pred(chosen, head);
        places.lemma_filter_contains_rev(chosen, k);
        assert(places.contains(k));
        assert(0 <= k < ev.len());
        assert(keyed(row_of(log, k)));
        assert(is_start(log, q, k));
        assert(b[0] == rows[head]);
        assert(rows[head] == ev[k]);
        assert forall|j: int|
            0 <= j < ev.len() && k != j && #[trigger] is_start(log, q, j) implies comes_before(
            log,
            k,
            j,
        ) by {
            let m = choose|m: int| 0 <= m < idx.len() && idx[m] == j;
            lemma_order_has(found, rows.len(), m);
            let t = choose|t: int| 0 <= t < found.len() && found[t] == m;
            assert(t != 0);
            assert(!(stands(
                first_order(context),
                as_keys(order_values(context)(rows[found[0]].row)),
                as_keys(order_values(context)(rows[found[t]].row)),
                first_order(context).len(),
            ) is After));
            assert(rows[m] == ev[j]);
            if comes_before(log, j, k) {
                lemma_start_tied(log, q, j);
                lemma_start_tied(log, q, k);
                lemma_stands_after(context, log, j, k);
            }
            if !comes_before(log, k, j) {
                assert(is_one_moment(log, k, j) && is_one_moment(log, j, k));
                if k < j {
                    assert(has_tied_starts(log, q));
                } else {
                    assert(has_tied_starts(log, q));
                }
            }
        }
        assert(is_first_start(log, q, k));
    }
}

/// An event that the first step finds has the tiebreaker.
proof fn lemma_start_tied(log: Log, q: Matched, i: int)
    requires
        stages(q).len() > 0,
        !stages(q)[0].missing,
        0 <= i < log.events.len(),
        is_start(log, q, i),
        !is_without_tiebreaker(log, q),
    ensures
        log.tiebreaker matches Some(field) ==> there(field_of(log, field, row_of(log, i))),
{
    if let Some(field) = log.tiebreaker {
        let row = row_of(log, i);
        lemma_first_step(log, q, row);
        assert(is_of_step(log, q.by@, stages(q), 0, row));
        assert(is_event_of(log, q.by@, stages(q)[0], row));
        let first = all_terms(q)[0];
        assert(keys_at(q.by@, first) == keys_at(q.by@, stages(q)[0]));
        assert(is_event_of(log, q.by@, all_terms(q)[0], row));
    }
}

/// The same in one run.
proof fn lemma_joined_run(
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
    p: means::Plan,
    w: World,
    at: Scope,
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
        // The run.
        says_plan(r.formal(), p),
        admits(w.module, w.env),
        has_plans(w, named),
        at.of == Map::<Text, Record>::empty(),
        is_claimed(work.log_of(w), q, ties_in(work, w)),
    ensures
        is_found(table(w, p, at), work.log_of(w), q),
{
    let log = work.log_of(w);
    let context = work.context;
    let st = stages(q);
    let all = all_stages(q);
    assert(forall|n: int| 0 <= n < st.len() ==> #[trigger] all[n] == st[n]);
    assert(have_brackets(st)) by {
        assert forall|j: int| 0 <= j < st.len() implies (#[trigger] st[j]).events is Some by {
            assert(all[j] == st[j]);
        }
    }
    assert(are_fields(q.by@, st)) by {
        assert forall|j: int, i: int|
            0 <= j < st.len() && 0 <= i < keys_at(q.by@, st[j]).len() implies (#[trigger] keys_at(
            q.by@,
            st[j],
        )[i]).field is Some by {
            assert(keys_at(q.by@, all[j])[i].field is Some);
        }
    }
    assert(!optional ==> none_optional(q.by@, st)) by {
        if !optional {
            assert forall|j: int, i: int|
                0 <= j < st.len() && 0 <= i < keys_at(q.by@, st[j]).len() implies ((
            #[trigger] keys_at(q.by@, st[j])[i]).field matches Some(field) ==> !field.optional) by {
                assert(all[j] == st[j]);
                assert(keys_at(q.by@, all[j])[i] == keys_at(q.by@, st[j])[i]);
            }
        }
    }
    let language = work.lower.s.follows().says().language;
    let turned = Turned {
        steps,
        order: order_said(context, Place::Last),
        language,
        within: q.within,
        missing,
        last_missing,
    };
    let until_of = match until {
        Some((by, _, events)) => Some((events.formal(), by.terms@)),
        None => None,
    };
    lemma_dressed_plan(r.formal(), plan.formal(), p);
    lemma_sequence_said(node.formal(), plan.formal(), turned, until_of, p);
    let inputs_of = Seq::new(st.len(), |n: int| inputs[n].formal());
    let bys = Seq::new(st.len(), |n: int| keys[n].terms@);
    let tables = Seq::new(st.len(), |n: int| kept(log.events, |row: Record| asks[n](w, row)));
    let says_of_keys = Seq::new(st.len(), |n: int| key_says(log, keys_at(q.by@, st[n])));
    let until_table = match until {
        Some((_, ask, _)) => picked(
            log.events,
            |i: int| ask(w, log.events[i].row) && !is_first_start(log, q, i),
        ),
        None => Seq::empty(),
    };
    let until_says = match q.until {
        Some(last) => key_says(log, keys_at(q.by@, last)),
        None => Seq::empty(),
    };
    assert forall|n: int, x: means::Step|
        0 <= n < st.len() && #[trigger] says_step(turned.steps[n].formal(), x) implies is_step_said(
        x,
        n,
        inputs_of[n],
        bys[n],
        st[n].runs,
        st[n].missing,
        where_of(
            time_column(context),
            tie_column(context),
            open_named(turned.language, "tiebreaker"@),
            st,
            n,
        ),
    ) by {
        assert(is_step_of(
            work,
            q,
            named,
            optional,
            n,
            keys[n],
            asks[n],
            inputs[n],
            numbered[n],
            steps[n],
        ));
        lemma_step_said(
            numbered[n].formal(),
            steps[n].formal(),
            n,
            inputs[n].formal(),
            keys[n].terms@,
            st[n].runs,
            st[n].missing,
            where_of(
                time_column(context),
                tie_column(context),
                open_named(language, "tiebreaker"@),
                st,
                n,
            ),
            x,
        );
    }
    assert forall|n: int| 0 <= n < st.len() implies has_table(w, inputs_of[n], #[trigger] tables[n])
        && are_worth(w, bys[n], says_of_keys[n]) by {
        assert(is_step_of(
            work,
            q,
            named,
            optional,
            n,
            keys[n],
            asks[n],
            inputs[n],
            numbered[n],
            steps[n],
        ));
        assert forall|x: means::Plan, below: Scope|
            says_plan(inputs_of[n], x) implies #[trigger] table(w, x, below) == Ok::<Table, Stop>(
            tables[n],
        ) by {}
        lemma_worth(work, w, keys[n].terms@, keys_at(q.by@, st[n]));
        assert(are_fields(q.by@, st));
    }
    assert forall|n: int| 0 <= n < st.len() implies are_worth(
        w,
        #[trigger] bys[n],
        says_of_keys[n],
    ) by {
        assert(tables[n] == tables[n]);
    }
    if let Some((by, ask, events)) = until {
        let last = q.until->0;
        assert(is_until_of(work, q, named, optional, by, ask, events));
        assert(all[st.len() as int] == last);
        assert forall|i: int| 0 <= i < keys_at(q.by@, last).len() implies (#[trigger] keys_at(
            q.by@,
            last,
        )[i]).field is Some by {
            assert(keys_at(q.by@, all[st.len() as int])[i].field is Some);
        }
        lemma_worth(work, w, by.terms@, keys_at(q.by@, last));
        assert forall|x: means::Plan, below: Scope|
            says_plan(events.formal(), x) implies #[trigger] table(w, x, below) == Ok::<
            Table,
            Stop,
        >(until_table) by {}
    }
    assert(exists|n: int| 0 <= n < st.len() && !(#[trigger] st[n]).missing) by {
        assert(positive(q).len() > 0);
        lemma_some_present(q);
    }
    let (s, rd) = lemma_sequence_mirrors(
        w,
        p,
        at,
        turned,
        until_of,
        context,
        log,
        q,
        inputs_of,
        bys,
        tables,
        says_of_keys,
        until_table,
        until_says,
    );
    // What a key that is missing does.
    let lacks_as = if optional {
        MissingKey::Same
    } else {
        MissingKey::Drop
    };
    assert(missing is Some ==> s.list is Each && s.missing == lacks_as) by {
        if let Some(c) = missing {
            assert(c.formal() == lacks_as.formal());
        }
    }
    assert forall|n: int| 0 <= n < st.len() implies has_read(
        log,
        s,
        (#[trigger] s.steps[n]).table,
        rd.keys[n],
        |i: int, key: Seq<Joined>| is_read_by(log, q, n, i, key),
    ) by {
        assert(is_step_of(
            work,
            q,
            named,
            optional,
            n,
            keys[n],
            asks[n],
            inputs[n],
            numbered[n],
            steps[n],
        ));
        let ks = keys_at(q.by@, st[n]);
        if ks.len() > 0 {
            assert(keys[n].terms@.len() > 0);
        }
        assert(all[n] == st[n]);
        assert(are_all_taken_apart(log, ks));
        let ask = asks[n];
        assert forall|i: int| 0 <= i < log.events.len() && is_timed(log, i) implies (ask(
            w,
            #[trigger] row_of(log, i),
        ) && has_keys(log, ks, row_of(log, i))) == is_of_step(
            log,
            q.by@,
            st,
            n,
            row_of(log, i),
        ) by {
            assert(are_taken_apart(log, ks, row_of(log, i)));
        }
        lemma_table_read(work, w, q, n, keys[n], optional, s, says_of_keys[n], tables[n], ask);
    }
    if let Some((by, ask, events)) = until {
        let last = q.until->0;
        let ks = keys_at(q.by@, last);
        assert(all[st.len() as int] == last);
        assert(are_all_taken_apart(log, ks));
        if ks.len() > 0 {
            assert(keys_at(q.by@, all[0]).len() == ks.len());
            assert(is_step_of(
                work,
                q,
                named,
                optional,
                0,
                keys[0],
                asks[0],
                inputs[0],
                numbered[0],
                steps[0],
            ));
            assert(keys[0].terms@.len() > 0);
        }
        assert(!optional ==> forall|k: int|
            0 <= k < ks.len() ==> !(#[trigger] ks[k]).field->0.optional) by {
            if !optional {
                assert forall|k: int| 0 <= k < ks.len() implies !(
                #[trigger] ks[k]).field->0.optional by {
                    assert(keys_at(q.by@, all[st.len() as int])[k].field is Some);
                }
            }
        }
        assert forall|k: int| 0 <= k < ks.len() implies (#[trigger] ks[k]).field is Some by {
            assert(keys_at(q.by@, all[st.len() as int])[k].field is Some);
        }
        lemma_until_read(work, w, q, optional, by, ask, events, named, s, until_says, until_table);
    }
    assert(mirrors(log, q, s, rd));
    let (x, found, occurrences) = lemma_mirrored(log, q, s, rd, w.env, w.run.times(), at.part(9));
    assert(table(w, p, at) == Ok::<Table, Stop>(rows_of(x, found, st.len())));
}

/// What each key of an event holds, as a function of the row.
pub(in crate::eql) open(in crate::eql) spec fn key_says(
    log: Log,
    keys: Seq<opentide_eql::reading::Key>,
) -> Seq<spec_fn(Record) -> Value> {
    Seq::new(keys.len(), |k: int| |row: Record| key_value(log, keys[k], row))
}

/// The terms of a key that reads fields have the values of those fields.
pub(in crate::eql) proof fn lemma_worth(
    work: Work,
    w: World,
    terms: Seq<Term>,
    keys: Seq<opentide_eql::reading::Key>,
)
    requires
        admits(w.module, w.env),
        are_read(work, terms, keys),
        forall|i: int| 0 <= i < keys.len() ==> (#[trigger] keys[i]).field is Some,
    ensures
        are_worth(w, terms, key_says(work.log_of(w), keys)),
{
    let says = key_says(work.log_of(w), keys);
    assert forall|j: int, at: Scope| 0 <= j < terms.len() implies #[trigger] worth(
        w,
        terms[j],
        at,
        (says[j])(at.row),
    ) by {
        assert(keys[j].field is Some);
        assert(is_key_term(work, terms[j], keys[j]));
        assert(worth(w, terms[j], at, key_value(work.log_of(w), keys[j], at.row)));
    }
}

/// The table of `until` has just the events that `until` reads.
proof fn lemma_until_read(
    work: Work,
    w: World,
    q: Matched,
    optional: bool,
    by: By,
    asks: Asks,
    events: Plan,
    named: Seq<(Text, formal::Json)>,
    s: SequenceOf,
    says: Seq<spec_fn(Record) -> Value>,
    table: Table,
)
    requires
        q.until is Some,
        admits(w.module, w.env),
        is_until_of(work, q, named, optional, by, asks, events),
        says == key_says(work.log_of(w), keys_at(q.by@, q.until->0)),
        forall|k: int|
            0 <= k < keys_at(q.by@, q.until->0).len() ==> (#[trigger] keys_at(
                q.by@,
                q.until->0,
            )[k]).field is Some,
        !optional ==> forall|k: int|
            0 <= k < keys_at(q.by@, q.until->0).len() ==> !(#[trigger] keys_at(
                q.by@,
                q.until->0,
            )[k]).field->0.optional,
        !is_until_keyless(work.log_of(w), q),
        are_timed(work.log_of(w)),
        are_all_taken_apart(work.log_of(w), keys_at(q.by@, q.until->0)),
        says.len() > 0 ==> s.list is Each && s.missing == if optional {
            MissingKey::Same
        } else {
            MissingKey::Drop
        },
        table == picked(
            work.log_of(w).events,
            |i: int| asks(w, work.log_of(w).events[i].row) && !is_first_start(work.log_of(w), q, i),
        ),
    ensures
        has_read(
            work.log_of(w),
            s,
            table,
            says,
            |i: int, key: Seq<Joined>| is_read_by_until(work.log_of(w), q, q.until->0, i, key),
        ),
{
    let log = work.log_of(w);
    let last = q.until->0;
    let ks = keys_at(q.by@, last);
    let holds = |i: int| asks(w, log.events[i].row) && !is_first_start(log, q, i);
    let reads = |i: int, key: Seq<Joined>| is_read_by_until(log, q, last, i, key);
    assert forall|i: int, key: Seq<Joined>| 0 <= i < log.events.len() implies (#[trigger] reads(
        i,
        key,
    ) <==> holds(i) && is_under(s, says, row_of(log, i), key)) by {
        let row = row_of(log, i);
        assert(log.events[i].row == row);
        assert(are_taken_apart(log, ks, row));
        if asks(w, row) {
            assert(work.step_asks(last, by, false, true)(w, row));
            assert(is_timed(log, i));
        }
        // An event of `until` has a value of each key that is not `?`.

        assert(is_event_of(log, q.by@, last, row) ==> forall|k: int|
            0 <= k < ks.len() && !(#[trigger] ks[k]).field->0.optional ==> there(
                key_value(log, ks[k], row),
            )) by {
            if is_event_of(log, q.by@, last, row) {
                assert forall|k: int|
                    0 <= k < ks.len() && !(#[trigger] ks[k]).field->0.optional implies there(
                    key_value(log, ks[k], row),
                ) by {
                    assert(key_values(log, keys_at(q.by@, last)[k], row).len() > 0);
                }
            }
        }
        if has_key(log, ks, row, key) {
            lemma_has_keys(log, ks, row, key);
        }
        if reads(i, key) || holds(i) && is_under(s, says, row, key) {
            assert(is_timed(log, i));
            assert(is_event_of(log, q.by@, last, row) ==> asks(w, row));
            assert(optional && asks(w, row) ==> is_event_of(log, q.by@, last, row));
            lemma_under_keys(log, ks, optional, s, says, row, key);
            if holds(i) && is_under(s, says, row, key) {
                assert(has_keys(log, ks, row));
                assert(is_event_of(log, q.by@, last, row));
            }
        }
    }
}

} // verus!
