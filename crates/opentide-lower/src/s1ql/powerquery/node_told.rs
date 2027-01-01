//! What a `group` node with `max_groups` gives, for [`lemma_group_node`]: which groups stay, and
//! which of their rows it reads.
//!
//! Of a group that may lack rows the node reads some of them in an order that the engine picks, so
//! they do not go up as [`rows_of`] asks. [`node_took`] is [`node_gave`] without that, and
//! [`lemma_group_took`] proves it.
//!
//! Only ghost code: a normal build has none of it.
//!
//! [`lemma_group_node`]: super::group_told::lemma_group_node
//! [`node_gave`]: super::group_told::node_gave
//! [`rows_of`]: super::group_told::rows_of
use opentide_semantics::aggregate::{AggregateOf, aggregate, own_scope};
use opentide_semantics::env::{
    Crumb, Fate, Scope, Site, Stop, Table, Tuple, behind, both, each, each_row, is_order, picked,
    shuffled, taken, taken_if,
};
use opentide_semantics::canonical::get;
use opentide_semantics::equation::group_is;
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_s1ql::hunt::{Set, Window};
use opentide_s1ql::reading::Part;
use opentide_semantics::kept_columns::{lemma_listed, lemma_over};
use opentide_semantics::keys::{
    Group, Groups, KeyedBy, RowKey, as_keys, choices, different_keys, grouped_by, keys_of,
    product, read_all, row_keys, those, with_ints,
};
use opentide_semantics::meaning::{World, keyed, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::nodes;
use opentide_semantics::value::{
    Record, Text, Value, holds, key, lemma_one_is_settled, one, over, place, value_at,
};
use opentide_semantics::words::{ListKey, MissingKey, OnEmpty, PastGroups};
use vstd::prelude::*;

use super::super::meaning;
use crate::form::{Aggregate, From, Term, Value as _};
use crate::made::nodes::{
    adds, by_whom, is_node, lemma_count, lemma_group_says, lemma_set, says_aggregate,
};
use crate::made::{dressed, each as written, each_pair, lemma_dressed_plan, says_plan, says_term};
use crate::told::plans::{Names, ground, lemma_node};
use crate::told::rows::set_on;
use crate::told::{gives as gives_value_of, worth};

use super::flows::{
    Hunting, Knows, Ordering, beside, carries, flow_of, found_at, hunted, is_map, is_ours,
    is_plain, lemma_itself, lemma_map_makes, lemma_placed, lemma_then, lemma_widened_beside, widens,
    windows_read, made_at, makes, mapped, mapped_by,
    neat, neat_key, plain, rank_of, reads_written, starts,
};
use super::group_told::{
    aggs_named, aggs_say, all_groups, all_set, always_gives, fit_together, gave, gave_at,
    group_holds, grouped_at, grouped_so, has_group, has_set, is_computed, is_kept, keys_read,
    lemma_group_node, node_gave, past_most, same_keys, says_written, sets_values,
};
use super::meaning::rows::{set_names, widened};
use super::meaning::{Flow, Hunted, cell, on};
use super::order_told::{lemma_cell_over, lemma_map_node, unread, values_set};
use super::rows_told::{lemma_alike_over, lemma_kept_alike, lemma_same_rank, of_row};
use crate::told::groups::{
    are_rows, lemma_all_grouped, lemma_members, lemma_order_has, lemma_rows_keys, is_grouped,
    rises,
};
use crate::told::{gives as term_gives, lemma_each, lemma_each_one};

verus! {

// ---- What the node reads
/// [`super::group_told::rows_of`], but that the rows of a group that may lack some stand in
/// the order that the engine picked.
pub open spec fn rows_taken(
    values: spec_fn(Record) -> Seq<Value>,
    rows: Table,
    lacks: bool,
    rep: int,
    members: Seq<int>,
) -> bool {
    &&& are_rows(members, rows.len())
    &&& !lacks ==> rises(members)
    &&& forall|k: int|
        0 <= k < members.len() ==> same_keys(
            values(rows[#[trigger] members[k]].row),
            values(rows[rep].row),
        )
    &&& forall|i: int|
        !lacks && 0 <= i < rows.len() && #[trigger] same_keys(
            values(rows[i].row),
            values(rows[rep].row),
        ) ==> members.contains(i)
}

/// [`super::group_told::node_gave`] with [`rows_taken`] for the rows that each group reads.
pub open spec fn node_took(
    w: World,
    names: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
    ms: Seq<means::Aggregate>,
    most: Option<nat>,
    rows: Table,
    reps: Seq<int>,
    subs: Seq<Seq<int>>,
    out: Table,
) -> bool {
    &&& out.len() == reps.len()
    &&& subs.len() == reps.len()
    &&& most matches Some(most) ==> reps.len() <= most
    &&& most is None || reps.len() < most->Some_0 ==> all_groups(values, rows, reps)
    &&& forall|j: int| 0 <= j < reps.len() ==> 0 <= #[trigger] reps[j] < rows.len()
    &&& forall|j: int, k: int|
        0 <= j < k < reps.len() ==> !same_keys(
            values(rows[#[trigger] reps[j]].row),
            values(rows[#[trigger] reps[k]].row),
        )
    &&& forall|j: int|
        0 <= j < reps.len() ==> rows_taken(
            values,
            rows,
            past_most(values, rows, reps, most),
            reps[j],
            #[trigger] subs[j],
        )
    &&& forall|j: int|
        0 <= j < out.len() ==> group_holds(
            w,
            names,
            values(rows[reps[j]].row),
            ms,
            rows,
            subs[j],
            (#[trigger] out[j]).row,
        )
}

// ---- The keys
/// The values of a key, each as one value.
pub open spec fn ones(values: Seq<Value>) -> Seq<Value> {
    values.map_values(|v: Value| one(v))
}

/// Where a list is one value, there is one way to take one of each.
proof fn lemma_one_way(values: Seq<Value>)
    ensures
        product(values.map_values(|v: Value| choices(v, ListKey::Whole))) == seq![ones(values)],
        different_keys(seq![ones(values)]) == seq![ones(values)],
    decreases values.len(),
{
    let columns = values.map_values(|v: Value| choices(v, ListKey::Whole));
    reveal_with_fuel(product, 2);
    assert(different_keys(seq![ones(values)]) =~= seq![ones(values)]) by {
        reveal_with_fuel(different_keys, 3);
        assert(seq![ones(values)].drop_last() =~= Seq::<Seq<Value>>::empty());
    }
    if values.len() == 0 {
        assert(ones(values) =~= Seq::<Value>::empty());
        assert(product(columns) =~= seq![ones(values)]);
    } else {
        let fewer = values.drop_last();
        lemma_one_way(fewer);
        assert(columns.drop_last() =~= fewer.map_values(|v: Value| choices(v, ListKey::Whole)));
        let x = one(values.last());
        assert(columns.last() =~= seq![x]);
        let last = columns.last();
        let front = ones(fewer);
        let grown = product(columns.drop_last()).map_values(
            |front: Seq<Value>| last.map_values(|v: Value| front.push(v)),
        );
        assert(front.push(x) =~= ones(values));
        assert(grown =~= seq![seq![ones(values)]]) by {
            assert(last.map_values(|v: Value| front.push(v)) =~= seq![ones(values)]);
        }
        assert(grown.flatten() =~= seq![ones(values)]) by {
            reveal_with_fuel(Seq::flatten, 3);
            assert(grown.drop_first() =~= Seq::<Seq<Seq<Value>>>::empty());
        }
    }
}

/// Two keys of one length are one exactly when each value of one has the key of the other's.
proof fn lemma_same_as_keys(a: Seq<Value>, b: Seq<Value>)
    ensures
        as_keys(ones(a)) == as_keys(ones(b)) <==> same_keys(a, b),
{
    let (x, y) = (as_keys(ones(a)), as_keys(ones(b)));
    assert(x.len() == a.len() && y.len() == b.len());
    if x == y {
        assert forall|c: int| 0 <= c < a.len() implies key(one(#[trigger] a[c])) == key(
            one(b[c]),
        ) by {
            assert(x[c] == y[c]);
        }
    }
    if same_keys(a, b) {
        assert forall|c: int| 0 <= c < x.len() implies x[c] == y[c] by {
            assert(key(one(a[c])) == key(one(b[c])));
        }
        assert(x =~= y);
    }
}

// ---- The node, group by group
/// The groups that stay, by number: all of them, or the first of those in the engine's order.
pub open spec fn stays(
    e: opentide_semantics::env::Env,
    n: nat,
    most: Option<nat>,
    at: Scope,
) -> Seq<int> {
    match most {
        Some(most) if most < n => picked(e, at.site.at(Crumb::Part(1)), n).take(most as int),
        _ => Seq::new(n, |i: int| i),
    }
}

/// The rows that the node reads of the `k`th group that stays.
pub open spec fn taken_rows(
    e: opentide_semantics::env::Env,
    g: Group,
    may_lack: bool,
    at: Scope,
    k: int,
) -> Seq<int> {
    if may_lack {
        nodes::some_of(e, at.part(2).part(k as nat).site, g.rows)
    } else {
        g.rows
    }
}

/// One group as the node takes it.
pub open spec fn group_taken(
    e: opentide_semantics::env::Env,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    made: Seq<AggregateOf>,
    at: Scope,
    kept: Seq<Group>,
    may_lack: bool,
) -> spec_fn(int) -> Fate<Table> {
    |k: int|
        {
            let g = kept[k];
            let read = taken_rows(e, g, may_lack, at, k);
            let values = if g.values.len() < names.len() && g.rows.len() == 1 {
                read_all(by.terms, at.part(0).on(g.rows[0] as nat, rows[g.rows[0]].row))
            } else {
                Ok(g.values)
            };
            let own = at.part(3).part(k as nat);
            match both(values, nodes::aggregates(e, made, rows, read, at.part(3).site, own)) {
                Err(stop) => Err(stop),
                Ok((values, more)) => Ok(
                    seq![
                        Tuple {
                            row: over(
                                over(
                                    Seq::empty(),
                                    Seq::new(
                                        names.len(),
                                        |c: int| (names[c], with_ints(values[c])),
                                    ),
                                ),
                                more,
                            ),
                            behind: behind(those(rows, read)),
                        },
                    ],
                ),
            }
        }
}

proof fn lemma_same_each_row<T>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    g: spec_fn(int) -> Fate<Seq<T>>,
)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == g(k),
    ensures
        each_row(n, f) == each_row(n, g),
    decreases n,
{
    reveal_with_fuel(each_row, 2);
    if n > 0 {
        lemma_same_each_row((n - 1) as nat, f, g);
        assert(f(n - 1) == g(n - 1));
    }
}

broadcast proof fn lemma_same_rows<T>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    g: spec_fn(int) -> Fate<Seq<T>>,
)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == g(k),
    ensures
        #[trigger] each_row(n, f) == #[trigger] each_row(n, g),
{
    lemma_same_each_row(n, f, g);
}

/// The node, taken one group after another.
#[verifier::spinoff_prover]
proof fn lemma_node_taken(
    e: opentide_semantics::env::Env,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    made: Seq<AggregateOf>,
    most: Option<nat>,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
    at: Scope,
    found: Groups,
    kept: Seq<Group>,
)
    requires
        on_empty != Some(OnEmpty::Row),
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(found),
        found.alone == Seq::<int>::empty(),
        kept == match most {
            Some(most) if most < found.groups.len() => shuffled(
                e,
                at.site.at(Crumb::Part(1)),
                found.groups,
            ).take(most as int),
            _ => found.groups,
        },
    ensures
        nodes::group(e, rows, names, by, made, most, past, on_empty, at) == each_row(
            kept.len(),
            group_taken(
                e,
                rows,
                names,
                by,
                made,
                at,
                kept,
                (most matches Some(most) && most < found.groups.len()) && past == Some(
                    PastGroups::Partial,
                ),
            ),
        ),
{
    hide(grouped_by);
    hide(nodes::aggregates);
    reveal(nodes::group);
    assert(found.alone.map_values(|i: int| Group { values: Seq::empty(), rows: seq![i] }) =~= Seq::<
        Group,
    >::empty());
    assert(found.groups + Seq::<Group>::empty() =~= found.groups);
    broadcast use lemma_same_rows;

}

/// Some of the rows of a group are rows of it, each once.
proof fn lemma_picked_some(e: opentide_semantics::env::Env, site: Site, rows: Seq<int>)
    requires
        rows.no_duplicates(),
    ensures
        nodes::some_of(e, site, rows).no_duplicates(),
        forall|i: int|
            0 <= i < nodes::some_of(e, site, rows).len() ==> rows.contains(
                #[trigger] nodes::some_of(e, site, rows)[i],
            ),
{
    let order = picked(e, site, rows.len() + 1);
    assert(is_order(order, (rows.len() + 1) as nat)) by {
        assert(is_order(Seq::new((rows.len() + 1) as nat, |i: int| i), (rows.len() + 1) as nat));
    }
    let end = order.index_of(rows.len() as int);
    let got = nodes::some_of(e, site, rows);
    if 0 < end <= rows.len() {
        lemma_order_has(order, (rows.len() + 1) as nat, rows.len() as int);
        assert(order[end] == rows.len() as int);
        let stay = order.take(end);
        assert forall|i: int| 0 <= i < stay.len() implies 0 <= #[trigger] stay[i] < rows.len() by {
            assert(stay[i] == order[i]);
            assert(order[i] != order[end]);
        }
        assert forall|a: int, b: int|
            0 <= a < got.len() && 0 <= b < got.len() && a != b implies got[a] != got[b] by {
            assert(stay[a] == order[a] && stay[b] == order[b]);
            assert(order[a] != order[b]);
        }
        assert forall|m: int| 0 <= m < got.len() implies rows.contains(#[trigger] got[m]) by {
            assert(got[m] == rows[stay[m]]);
        }
    } else {
        assert forall|m: int| 0 <= m < got.len() implies rows.contains(#[trigger] got[m]) by {}
    }
}

// ---- A row of the node
/// The place of a name that a record holds is one of the record's, with that name.
proof fn lemma_there(r: Record, name: Text)
    requires
        holds(r, name),
    ensures
        0 <= place(r, name) < r.len(),
        r[place(r, name)].0 == name,
    decreases r.len(),
{
    if r.len() > 0 && r.last().0 != name {
        lemma_there(r.drop_last(), name);
    }
}

/// A record of columns under names that are each once has each under its name, and no other.
proof fn lemma_named(r: Record)
    requires
        forall|i: int, j: int| 0 <= i < j < r.len() ==> (#[trigger] r[i]).0 != (#[trigger] r[j]).0,
    ensures
        forall|i: int| 0 <= i < r.len() ==> value_at(r, (#[trigger] r[i]).0) == r[i].1,
{
    assert forall|i: int| 0 <= i < r.len() implies value_at(r, (#[trigger] r[i]).0) == r[i].1 by {
        let name = r[i].0;
        lemma_listed(r, name);
        assert(holds(r, name));
        lemma_there(r, name);
        let at = place(r, name);
        assert(r[at].0 == name);
        if at < i {
            assert(r[at].0 != r[i].0);
        } else if i < at {
            assert(r[i].0 != r[at].0);
        }
    }
}

/// The row of a group holds its keys and what the aggregates give.
proof fn lemma_group_row(
    names: Seq<Text>,
    values: Seq<Value>,
    named: Seq<Text>,
    said: Seq<Value>,
    keys: Record,
    more: Record,
)
    requires
        (names + named).no_duplicates(),
        values.len() == names.len(),
        said.len() == named.len(),
        keys == Seq::new(names.len(), |c: int| (names[c], with_ints(values[c]))),
        more == Seq::new(named.len(), |k: int| (named[k], said[k])),
    ensures
        forall|c: int|
            0 <= c < names.len() ==> value_at(
                over(over(Seq::empty(), keys), more),
                #[trigger] names[c],
            ) == with_ints(values[c]),
        forall|k: int|
            0 <= k < named.len() ==> value_at(
                over(over(Seq::empty(), keys), more),
                #[trigger] named[k],
            ) == said[k],
        forall|name: Text|
            !names.contains(name) && !named.contains(name) ==> #[trigger] value_at(
                over(over(Seq::empty(), keys), more),
                name,
            ) == Value::Missing,
{
    let all = names + named;
    let row = over(over(Seq::empty(), keys), more);
    assert forall|i: int, j: int| 0 <= i < j < keys.len() implies (#[trigger] keys[i]).0 != (
    #[trigger] keys[j]).0 by {
        assert(all[i] == names[i] && all[j] == names[j]);
    }
    assert forall|i: int, j: int| 0 <= i < j < more.len() implies (#[trigger] more[i]).0 != (
    #[trigger] more[j]).0 by {
        assert(all[names.len() + i] == named[i] && all[names.len() + j] == named[j]);
    }
    lemma_named(keys);
    lemma_named(more);
    assert forall|name: Text| #![trigger value_at(row, name)]
        holds(more, name) == named.contains(name) && holds(keys, name) == names.contains(name)
            && value_at(row, name) == if holds(more, name) {
            value_at(more, name)
        } else {
            value_at(keys, name)
        } by {
        lemma_over(over(Seq::empty(), keys), more, name);
        lemma_over(Seq::empty(), keys, name);
        lemma_listed(more, name);
        lemma_listed(keys, name);
        lemma_listed(Seq::empty(), name);
        if named.contains(name) {
            let k = choose|k: int| 0 <= k < named.len() && named[k] == name;
            assert(more[k].0 == name);
        }
        if names.contains(name) {
            let c = choose|c: int| 0 <= c < names.len() && names[c] == name;
            assert(keys[c].0 == name);
        }
    }
    assert forall|c: int| 0 <= c < names.len() implies value_at(row, #[trigger] names[c])
        == with_ints(values[c]) by {
        assert(names.contains(names[c]));
        assert(!named.contains(names[c])) by {
            if named.contains(names[c]) {
                let k = choose|k: int| 0 <= k < named.len() && named[k] == names[c];
                assert(all[c] == names[c] && all[names.len() + k] == named[k]);
            }
        }
        assert(keys[c].0 == names[c]);
    }
    assert forall|k: int| 0 <= k < named.len() implies value_at(row, #[trigger] named[k])
        == said[k] by {
        assert(named.contains(named[k]));
        assert(more[k].0 == named[k]);
    }
    assert forall|name: Text| !names.contains(name) && !named.contains(name) implies #[trigger]
        value_at(row, name) == Value::Missing by {
        assert(value_at(row, name) == value_at(keys, name));
    }
}

/// Each aggregate gives a value of some rows of the table, and the row of the group has them.
#[verifier::spinoff_prover]
proof fn lemma_group_made(
    w: World,
    names: Seq<Text>,
    values: Seq<Value>,
    aggs: Seq<means::Aggregate>,
    rows: Table,
    read: Seq<int>,
    turn: Site,
    at: Scope,
) -> (row: Record)
    requires
        plain(at),
        (names + aggs_named(aggs)).no_duplicates(),
        values.len() == names.len(),
        are_rows(read, rows.len()),
        forall|k: int| 0 <= k < aggs.len() ==> always_gives(w, #[trigger] aggs[k], rows),
    ensures
        nodes::aggregates(w.env, opentide_semantics::meaning::aggs(w, aggs), rows, read, turn, at)
            matches Ok(more) && row == over(
            over(
                Seq::empty(),
                Seq::new(names.len(), |c: int| (names[c], with_ints(one(values[c])))),
            ),
            more,
        ),
        group_holds(w, names, values, aggs, rows, read, row),
{
    hide(aggregate);
    reveal(opentide_semantics::meaning::aggs);
    reveal(opentide_semantics::meaning::agg);
    let made = opentide_semantics::meaning::aggs(w, aggs);
    let f = |i: int| aggregate(w.env, made[i], rows, read, turn, at);
    assert forall|i: int| 0 <= i < aggs.len() implies (#[trigger] f(i)) is Ok by {
        assert(made[i] == opentide_semantics::meaning::agg(w, aggs[i]));
        assert(always_gives(w, aggs[i], rows));
    }
    lemma_each(aggs.len(), f);
    let said = each(aggs.len(), f)->Ok_0;
    let named = aggs_named(aggs);
    let more = Seq::new(named.len(), |k: int| (named[k], said[k]));
    assert(nodes::aggregates(w.env, made, rows, read, turn, at) matches Ok(got) && got
        =~= more) by {
        reveal(nodes::aggregates);
        assert(made.len() == aggs.len());
        assert forall|k: int| 0 <= k < aggs.len() implies (#[trigger] made[k]).agg.name
            == aggs[k].name by {
            assert(made[k] == opentide_semantics::meaning::agg(w, aggs[k]));
        }
    }
    let keys = Seq::new(names.len(), |c: int| (names[c], with_ints(one(values[c]))));
    let shown = ones(values);
    assert(keys =~= Seq::new(names.len(), |c: int| (names[c], with_ints(shown[c]))));
    lemma_group_row(names, shown, named, said, keys, more);
    let row = over(over(Seq::empty(), keys), more);
    assert forall|k: int| 0 <= k < aggs.len() implies gave(
        w,
        #[trigger] aggs[k],
        rows,
        read,
        value_at(row, aggs[k].name),
    ) by {
        assert(named[k] == aggs[k].name);
        assert(f(k) == Ok::<Value, Stop>(said[k]));
        assert(made[k] == opentide_semantics::meaning::agg(w, aggs[k]));
        assert(gave_at(w, aggs[k], rows, read, turn, at, said[k]));
    }
    row
}

// ---- The node
/// The keys of each row: one, of its values each as one value.
proof fn lemma_one_key_each(
    w: World,
    by: means::Keyed,
    at: Scope,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
)
    requires
        plain(at),
        forall|row: Record| #[trigger] keys(row) == seq![ones(values(row))],
        forall|row: Record| (#[trigger] values(row)).len() == by.terms.len(),
        by.terms.len() > 0 ==> taken(w.env, by.list) is Whole && (by.missing matches Some(
            missing,
        ) && taken(w.env, missing) is Same),
        forall|here: Scope, c: int|
            plain(here) && 0 <= c < by.terms.len() ==> #[trigger] term_gives(
                w,
                by.terms[c],
                here,
                values(here.row)[c],
            ),
    ensures
        forall|i: int|
            #![trigger rows[i]]
            0 <= i < rows.len() ==> row_keys(keyed(w, by), at.on(i as nat, rows[i].row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(keys(rows[i].row).map_values(|k: Seq<Value>| Some(k))),
{
    if by.terms.len() > 0 {
        let good = |row: Record| true;
        lemma_rows_keys(w, by, at, rows, values, good);
        assert forall|i: int| #![trigger rows[i]] 0 <= i < rows.len() implies row_keys(
            keyed(w, by),
            at.on(i as nat, rows[i].row),
        ) == Ok::<Seq<RowKey>, Stop>(
            keys(rows[i].row).map_values(|k: Seq<Value>| Some(k)),
        ) by {
            let row = rows[i].row;
            lemma_one_way(values(row));
            assert(crate::told::groups::keys_by(w.env, by, values)(row) =~= keys(row));
        }
    } else {
        reveal(keyed);
        reveal(opentide_semantics::meaning::reads);
        assert forall|i: int| #![trigger rows[i]] 0 <= i < rows.len() implies row_keys(
            keyed(w, by),
            at.on(i as nat, rows[i].row),
        ) == Ok::<Seq<RowKey>, Stop>(
            keys(rows[i].row).map_values(|k: Seq<Value>| Some(k)),
        ) by {
            let row = rows[i].row;
            let here = at.on(i as nat, row);
            let made = keyed(w, by);
            let empty = Seq::<Value>::empty();
            assert(values(row).len() == by.terms.len());
            assert(ones(values(row)) =~= empty);
            assert(keys(row).map_values(|k: Seq<Value>| Some(k)) =~= seq![Some(empty)]);
            let f = |t: int| (made.terms[t])(here.part(t as nat));
            lemma_each(made.terms.len(), f);
            assert(read_all(made.terms, here) matches Ok(got) && got =~= empty);
            assert(empty.map_values(|v: Value| choices(v, made.list)) =~= Seq::<
                Seq<Value>,
            >::empty());
            reveal_with_fuel(product, 2);
            reveal_with_fuel(different_keys, 3);
            let ways = seq![empty];
            assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
            assert(different_keys(ways) =~= ways);
            reveal_with_fuel(Seq::filter, 3);
            assert(keys_of(made, empty) =~= seq![Some(empty)]);
        }
    }
}

/// Whether these are the rows of a table by their values: each group has the rows that have the
/// keys of its first, no two have one, and every row is in one.
pub open spec fn parted(
    values: spec_fn(Record) -> Seq<Value>,
    rows: Table,
    groups: Seq<Group>,
) -> bool {
    &&& forall|g: int|
        0 <= g < groups.len() ==> {
            &&& are_rows((#[trigger] groups[g]).rows, rows.len())
            &&& rises(groups[g].rows)
            &&& groups[g].rows.len() > 0
            &&& 0 <= groups[g].rows[0] < rows.len()
            &&& groups[g].values == ones(values(rows[groups[g].rows[0]].row))
        }
    &&& forall|g: int, h: int|
        0 <= g < groups.len() && 0 <= h < groups.len() && g != h ==> !same_keys(
            values(rows[(#[trigger] groups[g]).rows[0]].row),
            values(rows[(#[trigger] groups[h]).rows[0]].row),
        )
    &&& forall|g: int, i: int|
        0 <= g < groups.len() && 0 <= i < rows.len() ==> (#[trigger] groups[g].rows.contains(i)
            <==> #[trigger] same_keys(values(rows[i].row), values(rows[groups[g].rows[0]].row)))
    &&& forall|i: int| 0 <= i < rows.len() ==> #[trigger] in_one(values, rows, groups, i)
}

/// Whether a row has the keys of one of the groups.
pub open spec fn in_one(
    values: spec_fn(Record) -> Seq<Value>,
    rows: Table,
    groups: Seq<Group>,
    i: int,
) -> bool {
    exists|g: int|
        0 <= g < groups.len() && same_keys(
            values(rows[i].row),
            values(rows[(#[trigger] groups[g]).rows[0]].row),
        )
}

/// The groups of rows that each have one key are [`parted`].
#[verifier::spinoff_prover]
proof fn lemma_parted(
    values: spec_fn(Record) -> Seq<Value>,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    rows: Table,
    groups: Seq<Group>,
)
    requires
        forall|row: Record| #[trigger] keys(row) == seq![ones(values(row))],
        is_grouped(rows, keys, groups),
    ensures
        parted(values, rows, groups),
{
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& are_rows((#[trigger] groups[g]).rows, rows.len())
        &&& rises(groups[g].rows)
        &&& groups[g].rows.len() > 0
        &&& 0 <= groups[g].rows[0] < rows.len()
        &&& groups[g].values == ones(values(rows[groups[g].rows[0]].row))
    } by {
        lemma_members(rows, keys, groups, g);
        let first = groups[g].rows[0];
        assert(0 <= groups[g].rows[0] < rows.len());
        assert(keys(rows[first].row).contains(groups[g].values));
    }
    assert forall|g: int, h: int|
        0 <= g < groups.len() && 0 <= h < groups.len() && g != h implies !same_keys(
        values(rows[(#[trigger] groups[g]).rows[0]].row),
        values(rows[(#[trigger] groups[h]).rows[0]].row),
    ) by {
        if g < h {
            assert(as_keys(groups[g].values) != as_keys(groups[h].values));
        } else {
            assert(as_keys(groups[h].values) != as_keys(groups[g].values));
        }
        lemma_same_as_keys(
            values(rows[groups[g].rows[0]].row),
            values(rows[groups[h].rows[0]].row),
        );
    }
    assert forall|g: int, i: int|
        0 <= g < groups.len() && 0 <= i < rows.len() implies (#[trigger] groups[g].rows.contains(i)
        <==> #[trigger] same_keys(values(rows[i].row), values(rows[groups[g].rows[0]].row))) by {
        lemma_same_as_keys(values(rows[i].row), values(rows[groups[g].rows[0]].row));
        let mine = keys(rows[i].row);
        assert(mine[0] == ones(values(rows[i].row)));
        if as_keys(mine[0]) == as_keys(groups[g].values) {
            assert(crate::told::groups::has_key(mine, groups[g].values));
        }
    }
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] in_one(
        values,
        rows,
        groups,
        i,
    ) by {
        let mine = keys(rows[i].row);
        assert(mine[0] == ones(values(rows[i].row)));
        assert(crate::told::groups::in_a_group(groups, mine[0]));
        let g = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(mine[0]);
        lemma_same_as_keys(values(rows[i].row), values(rows[groups[g].rows[0]].row));
    }
}

/// The groups that stay are each once, as many as there may be.
proof fn lemma_stays(e: opentide_semantics::env::Env, n: nat, most: Option<nat>, at: Scope)
    ensures
        ({
            let pick = stays(e, n, most, at);
            &&& pick.len() == match most {
                Some(most) if most < n => most,
                _ => n,
            }
            &&& forall|j: int| 0 <= j < pick.len() ==> 0 <= #[trigger] pick[j] < n
            &&& forall|j: int, k: int|
                0 <= j < pick.len() && 0 <= k < pick.len() && j != k ==> #[trigger] pick[j]
                    != #[trigger] pick[k]
        }),
        most matches Some(m) && m < n ==> exists|left: int|
            0 <= left < n && !(#[trigger] stays(e, n, most, at).contains(left)),
{
    let pick = stays(e, n, most, at);
    if let Some(m) = most {
        if m < n {
            let order = picked(e, at.site.at(Crumb::Part(1)), n);
            assert(is_order(order, n)) by {
                assert(is_order(Seq::new(n, |i: int| i), n));
            }
            assert forall|j: int| 0 <= j < pick.len() implies 0 <= #[trigger] pick[j] < n by {
                assert(pick[j] == order[j]);
            }
            assert forall|j: int, k: int|
                0 <= j < pick.len() && 0 <= k < pick.len() && j != k implies #[trigger] pick[j]
                != #[trigger] pick[k] by {
                assert(pick[j] == order[j] && pick[k] == order[k]);
            }
            let left = order[m as int];
            assert(0 <= order[m as int] < n);
            assert(!pick.contains(left)) by {
                if pick.contains(left) {
                    let j = choose|j: int| 0 <= j < pick.len() && pick[j] == left;
                    assert(order[j] != order[m as int]);
                }
            }
        }
    }
}

/// The groups that stay are apart; they are all of them where none was cut, and not else.
#[verifier::spinoff_prover]
proof fn lemma_kept(
    values: spec_fn(Record) -> Seq<Value>,
    rows: Table,
    groups: Seq<Group>,
    pick: Seq<int>,
    reps: Seq<int>,
    most: Option<nat>,
)
    requires
        parted(values, rows, groups),
        pick.len() == match most {
            Some(most) if most < groups.len() => most,
            _ => groups.len(),
        },
        forall|j: int| 0 <= j < pick.len() ==> 0 <= #[trigger] pick[j] < groups.len(),
        forall|j: int, k: int|
            0 <= j < pick.len() && 0 <= k < pick.len() && j != k ==> #[trigger] pick[j]
                != #[trigger] pick[k],
        !(most matches Some(most) && most < groups.len()) ==> pick == Seq::new(
            groups.len(),
            |i: int| i,
        ),
        most matches Some(most) && most < groups.len() ==> exists|left: int|
            0 <= left < groups.len() && !(#[trigger] pick.contains(left)),
        reps == Seq::new(pick.len(), |j: int| groups[pick[j]].rows[0]),
    ensures
        most matches Some(most) ==> reps.len() <= most,
        most is None || reps.len() < most->Some_0 ==> all_groups(values, rows, reps),
        forall|j: int| 0 <= j < reps.len() ==> 0 <= #[trigger] reps[j] < rows.len(),
        forall|j: int, k: int|
            0 <= j < k < reps.len() ==> !same_keys(
                values(rows[#[trigger] reps[j]].row),
                values(rows[#[trigger] reps[k]].row),
            ),
        past_most(values, rows, reps, most) <==> (most matches Some(most) && most < groups.len()),
{
    let cut = most matches Some(most) && most < groups.len();
    assert forall|j: int| 0 <= j < reps.len() implies 0 <= #[trigger] reps[j] < rows.len() by {
        let g = groups[pick[j]];
        assert(0 <= g.rows[0] < rows.len());
    }
    assert forall|j: int, k: int| 0 <= j < k < reps.len() implies !same_keys(
        values(rows[#[trigger] reps[j]].row),
        values(rows[#[trigger] reps[k]].row),
    ) by {
        let (g, h) = (pick[j], pick[k]);
        assert(g != h);
        assert(!same_keys(
            values(rows[groups[g].rows[0]].row),
            values(rows[groups[h].rows[0]].row),
        ));
    }
    if !cut {
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] has_group(
            values,
            rows,
            reps,
            i,
        ) by {
            assert(in_one(values, rows, groups, i));
            let g = choose|g: int|
                0 <= g < groups.len() && same_keys(
                    values(rows[i].row),
                    values(rows[(#[trigger] groups[g]).rows[0]].row),
                );
            assert(pick[g] == g);
            assert(reps[g] == groups[g].rows[0]);
        }
        assert(all_groups(values, rows, reps));
    } else {
        let left = choose|left: int|
            0 <= left < groups.len() && !(#[trigger] pick.contains(left));
        let i = groups[left].rows[0];
        assert(0 <= groups[left].rows[0] < rows.len());
        assert(!has_group(values, rows, reps, i)) by {
            if has_group(values, rows, reps, i) {
                let j = choose|j: int|
                    0 <= j < reps.len() && same_keys(
                        values(rows[i].row),
                        values(rows[#[trigger] reps[j]].row),
                    );
                let g = pick[j];
                assert(pick.contains(g));
                assert(g != left);
                assert(!same_keys(
                    values(rows[groups[left].rows[0]].row),
                    values(rows[groups[g].rows[0]].row),
                ));
            }
        }
        assert(!all_groups(values, rows, reps));
    }
}

/// One group gives its row.
#[verifier::spinoff_prover]
proof fn lemma_step(
    w: World,
    names: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
    aggs: Seq<means::Aggregate>,
    rows: Table,
    by: KeyedBy,
    at: Scope,
    kept: Seq<Group>,
    may_lack: bool,
    j: int,
) -> (row: Record)
    requires
        plain(at),
        (names + aggs_named(aggs)).no_duplicates(),
        forall|r: Record| (#[trigger] values(r)).len() == names.len(),
        forall|k: int| 0 <= k < aggs.len() ==> always_gives(w, #[trigger] aggs[k], rows),
        0 <= j < kept.len(),
        are_rows(kept[j].rows, rows.len()),
        kept[j].rows.len() > 0,
        kept[j].values == ones(values(rows[kept[j].rows[0]].row)),
    ensures
        group_taken(
            w.env,
            rows,
            names,
            by,
            opentide_semantics::meaning::aggs(w, aggs),
            at,
            kept,
            may_lack,
        )(j) matches Ok(made) && made.len() == 1 && made[0].row == row,
        group_holds(
            w,
            names,
            values(rows[kept[j].rows[0]].row),
            aggs,
            rows,
            taken_rows(w.env, kept[j], may_lack, at, j),
            row,
        ),
        are_rows(taken_rows(w.env, kept[j], may_lack, at, j), rows.len()),
        forall|k: int|
            0 <= k < taken_rows(w.env, kept[j], may_lack, at, j).len() ==> kept[j].rows.contains(
                #[trigger] taken_rows(w.env, kept[j], may_lack, at, j)[k],
            ),
{
    hide(aggregate);
    hide(nodes::aggregates);
    hide(group_holds);
    let g = kept[j];
    let read = taken_rows(w.env, g, may_lack, at, j);
    if may_lack {
        lemma_picked_some(w.env, at.part(2).part(j as nat).site, g.rows);
        assert forall|k: int| 0 <= k < read.len() implies 0 <= #[trigger] read[k] < rows.len() by {
            assert(g.rows.contains(read[k]));
        }
    }
    let shown = values(rows[g.rows[0]].row);
    assert(shown.len() == names.len());
    assert(g.values.len() == names.len());
    let own = at.part(3).part(j as nat);
    assert(plain(own));
    let row = lemma_group_made(w, names, shown, aggs, rows, read, at.part(3).site, own);
    assert(Seq::new(names.len(), |c: int| (names[c], with_ints(g.values[c]))) =~= Seq::new(
        names.len(),
        |c: int| (names[c], with_ints(one(shown[c]))),
    ));
    row
}

/// What the node reads of a group: rows of it, and all of them unless it may lack some.
proof fn lemma_rows_taken(
    values: spec_fn(Record) -> Seq<Value>,
    rows: Table,
    groups: Seq<Group>,
    g: int,
    lacks: bool,
    members: Seq<int>,
)
    requires
        parted(values, rows, groups),
        0 <= g < groups.len(),
        are_rows(members, rows.len()),
        !lacks ==> members == groups[g].rows,
        forall|k: int| 0 <= k < members.len() ==> groups[g].rows.contains(#[trigger] members[k]),
    ensures
        rows_taken(values, rows, lacks, groups[g].rows[0], members),
{
    let rep = groups[g].rows[0];
    assert(0 <= groups[g].rows[0] < rows.len());
    assert forall|k: int| 0 <= k < members.len() implies same_keys(
        values(rows[#[trigger] members[k]].row),
        values(rows[rep].row),
    ) by {
        let i = members[k];
        assert(0 <= members[k] < rows.len());
        assert(groups[g].rows.contains(i));
    }
    assert forall|i: int|
        !lacks && 0 <= i < rows.len() && #[trigger] same_keys(
            values(rows[i].row),
            values(rows[rep].row),
        ) implies members.contains(i) by {
        assert(groups[g].rows.contains(i));
    }
}

/// The rows of the groups that stay are what [`node_took`] says.
#[verifier::spinoff_prover]
proof fn lemma_node_rows(
    w: World,
    names: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
    aggs: Seq<means::Aggregate>,
    most: Option<nat>,
    rows: Table,
    by: KeyedBy,
    at: Scope,
    groups: Seq<Group>,
    kept: Seq<Group>,
    may_lack: bool,
) -> (made: (Seq<int>, Seq<Seq<int>>, Table))
    requires
        plain(at),
        (names + aggs_named(aggs)).no_duplicates(),
        forall|r: Record| (#[trigger] values(r)).len() == names.len(),
        forall|k: int| 0 <= k < aggs.len() ==> always_gives(w, #[trigger] aggs[k], rows),
        parted(values, rows, groups),
        most matches Some(most) ==> most > 1,
        may_lack == (most matches Some(most) && most < groups.len()),
        kept == stays(w.env, groups.len(), most, at).map_values(|g: int| groups[g]),
    ensures
        each_row(
            kept.len(),
            group_taken(
                w.env,
                rows,
                names,
                by,
                opentide_semantics::meaning::aggs(w, aggs),
                at,
                kept,
                may_lack,
            ),
        ) == Ok::<Table, Stop>(made.2),
        node_took(w, names, values, aggs, most, rows, made.0, made.1, made.2),
{
    hide(aggregate);
    hide(group_holds);
    hide(parted);
    let e = w.env;
    let n = groups.len();
    let pick = stays(e, n, most, at);
    lemma_stays(e, n, most, at);
    let step = group_taken(
        e,
        rows,
        names,
        by,
        opentide_semantics::meaning::aggs(w, aggs),
        at,
        kept,
        may_lack,
    );
    let m = kept.len();
    let reps = Seq::new(m, |j: int| kept[j].rows[0]);
    let subs = Seq::new(m, |j: int| taken_rows(e, kept[j], may_lack, at, j));
    let out = Seq::new(m, |j: int| step(j)->Ok_0[0]);
    assert forall|j: int| 0 <= j < m implies {
        &&& #[trigger] step(j) == Ok::<Table, Stop>(seq![out[j]])
        &&& group_holds(w, names, values(rows[reps[j]].row), aggs, rows, subs[j], out[j].row)
        &&& are_rows(subs[j], rows.len())
        &&& forall|k: int| 0 <= k < subs[j].len() ==> kept[j].rows.contains(#[trigger] subs[j][k])
    } by {
        let g = pick[j];
        assert(0 <= pick[j] < n);
        assert(kept[j] == groups[g]);
        lemma_one_part(values, rows, groups, g);
        let row = lemma_step(w, names, values, aggs, rows, by, at, kept, may_lack, j);
        assert(step(j)->Ok_0 =~= seq![out[j]]);
    }
    lemma_each_one(m, step, out);
    assert(out.take(m as int) =~= out);
    assert(reps =~= Seq::new(pick.len(), |j: int| groups[pick[j]].rows[0]));
    lemma_kept(values, rows, groups, pick, reps, most);
    let lacks = past_most(values, rows, reps, most);
    assert(lacks == may_lack);
    assert forall|j: int| 0 <= j < reps.len() implies rows_taken(
        values,
        rows,
        lacks,
        reps[j],
        #[trigger] subs[j],
    ) by {
        let g = pick[j];
        assert(0 <= pick[j] < n);
        assert(kept[j] == groups[g]);
        assert(step(j) == Ok::<Table, Stop>(seq![out[j]]));
        lemma_rows_taken(values, rows, groups, g, lacks, subs[j]);
    }
    assert forall|j: int| 0 <= j < out.len() implies group_holds(
        w,
        names,
        values(rows[reps[j]].row),
        aggs,
        rows,
        subs[j],
        (#[trigger] out[j]).row,
    ) by {
        assert(step(j) == Ok::<Table, Stop>(seq![out[j]]));
    }
    (reps, subs, out)
}

/// One group of [`parted`] rows.
proof fn lemma_one_part(
    values: spec_fn(Record) -> Seq<Value>,
    rows: Table,
    groups: Seq<Group>,
    g: int,
)
    requires
        parted(values, rows, groups),
        0 <= g < groups.len(),
    ensures
        are_rows(groups[g].rows, rows.len()),
        groups[g].rows.len() > 0,
        groups[g].values == ones(values(rows[groups[g].rows[0]].row)),
{
    assert(are_rows(groups[g].rows, rows.len()));
}

/// A `group` node gives a row for each of the groups that stay, and reads of each the rows that
/// [`node_took`] says.
#[verifier::spinoff_prover]
pub proof fn lemma_group_took(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    most: Option<nat>,
)
    requires
        plain(at),
        p matches means::Plan::Group { input, names, keys, aggs, max_groups, past, on_empty } && {
            &&& gives_table(w, *input, at.part(0)) is Ok
            &&& names.len() == keys.terms.len()
            &&& (names + aggs_named(aggs)).no_duplicates()
            &&& names.len() > 0 ==> taken(w.env, keys.list) is Whole && (keys.missing matches Some(
                missing,
            ) && taken(w.env, missing) is Same)
            &&& forall|here: Scope, c: int|
                plain(here) && 0 <= c < names.len() ==> #[trigger] term_gives(
                    w,
                    keys.terms[c],
                    here,
                    values(here.row)[c],
                )
            &&& forall|row: Record| (#[trigger] values(row)).len() == names.len()
            &&& forall|k: int|
                0 <= k < aggs.len() ==> always_gives(
                    w,
                    #[trigger] aggs[k],
                    gives_table(w, *input, at.part(0))->Ok_0,
                )
            &&& taken_if(w.env, max_groups) == most
            &&& most is Some ==> most->Some_0 > 1 && taken_if(w.env, past) == Some(
                PastGroups::Partial,
            )
            &&& !(taken_if(w.env, on_empty) == Some(OnEmpty::Row))
        },
    ensures
        p matches means::Plan::Group { input, names, aggs, .. } && gives_table(w, p, at) matches Ok(
            out,
        ) && exists|reps: Seq<int>, subs: Seq<Seq<int>>| #[trigger]
            node_took(
                w,
                names,
                values,
                aggs,
                most,
                gives_table(w, *input, at.part(0))->Ok_0,
                reps,
                subs,
                out,
            ),
{
    hide(grouped_by);
    hide(aggregate);
    hide(group_holds);
    hide(parted);
    let input = p->Group_input;
    let names = p->Group_names;
    let of = p->Group_keys;
    let aggs = p->Group_aggs;
    let max_groups = p->Group_max_groups;
    let past = p->Group_past;
    let on_empty = p->Group_on_empty;
    let rows = gives_table(w, *input, at.part(0))->Ok_0;
    let e = w.env;
    group_is(w, p, at);
    let top = at.part(9);
    let by = keyed(w, of);
    let made = opentide_semantics::meaning::aggs(w, aggs);
    let past = taken_if(e, past);
    let on_empty = taken_if(e, on_empty);
    let keys = |row: Record| seq![ones(values(row))];
    lemma_one_key_each(w, of, top.part(0), rows, values, keys);
    assert forall|row: Record| crate::told::groups::distinct_keys(#[trigger] keys(row)) by {}
    lemma_all_grouped(by, rows, top.part(0), keys);
    let found = grouped_by(by, rows, top.part(0), rows.len())->Ok_0;
    let groups = found.groups;
    lemma_parted(values, keys, rows, groups);
    let n = groups.len();
    let pick = stays(e, n, most, top);
    let kept = pick.map_values(|g: int| groups[g]);
    lemma_stays(e, n, most, top);
    assert(kept =~= match most {
        Some(most) if most < n => shuffled(e, top.site.at(Crumb::Part(1)), groups).take(
            most as int,
        ),
        _ => groups,
    });
    lemma_node_taken(e, rows, names, by, made, most, past, on_empty, top, found, kept);
    let may_lack = (most matches Some(most) && most < n) && past == Some(PastGroups::Partial);
    let (reps, subs, out) = lemma_node_rows(
        w,
        names,
        values,
        aggs,
        most,
        rows,
        by,
        top,
        groups,
        kept,
        may_lack,
    );
    assert(gives_table(w, p, at) == Ok::<Table, Stop>(out));
    assert(node_took(w, names, values, aggs, most, rows, reps, subs, out));
    assert(gives_table(w, p, at) matches Ok(got) && got == out);
}

// ---- The columns set before the node
/// The part of the query that a term of a column set before a node is the value of.
pub open spec fn part_of(names: Names, of: Hunting, terms: Seq<Term>, term: Term) -> Part {
    choose|x: Part| #[trigger]
        reads_written(x) && (is_kept(names, of, terms, term, x) || is_computed(
            names,
            of,
            terms,
            term,
            x,
        ))
}

/// What that part is worth on a row.
pub open spec fn set_value(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    term: Term,
    w: World,
    found: Seq<Value>,
    row: Record,
) -> Value {
    let x = part_of(names, of, terms, term);
    let q = on(hunted(ground(w), of), row, found);
    if is_kept(names, of, terms, term, x) {
        meaning::kept(q, x)
    } else {
        meaning::value(q, x)
    }
}

/// The row with the columns set beside it.
pub open spec fn row_set(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
    w: World,
    found: Seq<Value>,
    row: Record,
) -> Record {
    over(
        row,
        values_set(
            set,
            Seq::new(
                set.len(),
                |i: int| set_value(names, of, terms, set[i].1, w, found, row),
            ),
        ),
    )
}

/// A name that starts with `$value` is one of the lowering's own.
proof fn lemma_value_name(name: Text)
    requires
        starts(name, "$value"@),
    ensures
        is_ours(name),
        name.len() > 0,
        name[0] == '$',
        !starts(name, "$keep"@),
{
    reveal_strlit("$value");
    reveal_strlit("$time");
    reveal_strlit("$table");
    reveal_strlit("$agg");
    reveal_strlit("$keep");
    assert(name.take(6)[0] == name[0] && name.take(6)[1] == name[1]);
    assert(name[0] == '$' && name[1] == 'v');
    assert("$time"@[1] == 't' && "$table"@[1] == 't' && "$agg"@[1] == 'a' && "$keep"@[1] == 'k');
    if starts(name, "$table"@) {
        assert(name.take(6)[1] == "$table"@[1]);
    }
    if starts(name, "$agg"@) {
        assert(name.take(4)[1] == name[1]);
    }
    if starts(name, "$keep"@) {
        assert(name.take(5)[1] == name[1]);
    }
}

/// Columns under `$value` names leave what a row stands by.
proof fn lemma_values_rank(s: Hunted, k: Knows, row: Record, set: Record)
    requires
        neat(k),
        forall|i: int| 0 <= i < set.len() ==> starts((#[trigger] set[i]).0, "$value"@),
        forall|i: int| 0 <= i < set.len() ==> !(#[trigger] set[i]).0.contains('.'),
    ensures
        rank_of(s, k, over(row, set)) == rank_of(s, k, row),
{
    assert forall|name: Text| (is_plain(name) || (is_ours(name) && !name.contains('.') && !starts(
        name,
        "$value"@,
    ))) implies #[trigger] unread(set, name) by {
        assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0 != name && forall|
            at: int,
        |
            0 <= at < name.len() && name[at] == '.' ==> set[i].0 != #[trigger] name.take(at) by {
            lemma_value_name(set[i].0);
            if !is_plain(name) {
                assert forall|at: int| 0 <= at < name.len() implies name[at] != '.' by {
                    if name[at] == '.' {
                        assert(name.contains('.'));
                    }
                }
            } else {
                assert forall|at: int| 0 <= at < name.len() && name[at] == '.' implies set[i].0
                    != #[trigger] name.take(at) by {
                    if at > 0 {
                        assert(name.take(at)[0] == name[0]);
                    }
                }
            }
        }
    }
    if let Ordering::By(keys) = k.keys {
        assert forall|i: int| 0 <= i < keys.len() implies cell(
            over(row, set),
            (#[trigger] keys[i]).0,
        ) == cell(row, keys[i].0) by {
            assert(neat_key(keys[i].0, i));
            lemma_cell_over(row, set, keys[i].0);
        }
    }
    if let Ordering::Grouped(keys) = k.keys {
        assert forall|i: int| 0 <= i < keys.len() implies cell(
            over(row, set),
            (#[trigger] keys[i]).0,
        ) == cell(row, keys[i].0) by {
            assert(is_plain(keys[i].0));
            lemma_cell_over(row, set, keys[i].0);
        }
    }
    lemma_same_rank(s, k, over(row, set), row);
}

/// What the `map` of the columns set before a node makes of a table.
pub open spec fn set_step(of: Hunting, k: Knows, set: Seq<(String, Term)>) -> spec_fn(
    World,
    Seq<Value>,
    Table,
    Table,
) -> bool {
    |w: World, found: Seq<Value>, rows: Table, out: Table|
        beside(hunted(ground(w), of), k, k, rows, out) && all_set(w, set, out)
}

/// A term of a column set before a node is worth its value at a place.
proof fn lemma_set_value(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    term: Term,
    w: World,
    here: Scope,
    found: Seq<Value>,
)
    requires
        says_written(names, of, terms, term),
        carries(w, names),
        plain(here),
        found_at(w, terms, found),
    ensures
        worth(w, term, here, set_value(names, of, terms, term, w, found, here.row)),
        reads_written(part_of(names, of, terms, term)),
{
    hide(meaning::kept);
    hide(meaning::value);
    hide(reads_written);
    let x = part_of(names, of, terms, term);
    assert(reads_written(x) && (is_kept(names, of, terms, term, x) || is_computed(
        names,
        of,
        terms,
        term,
        x,
    )));
    let s = hunted(ground(w), of);
    if is_kept(names, of, terms, term, x) {
        assert(worth(w, term, here, meaning::kept(on(s, here.row, found), x)));
    } else {
        assert(worth(w, term, here, meaning::value(on(s, here.row, found), x)));
    }
}

/// The value is the same of a row that has columns of the lowering's own beside.
proof fn lemma_set_value_alike(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    term: Term,
    w: World,
    found: Seq<Value>,
    row: Record,
    added: Record,
)
    requires
        reads_written(part_of(names, of, terms, term)),
        forall|j: int| 0 <= j < added.len() ==> is_ours((#[trigger] added[j]).0),
    ensures
        set_value(names, of, terms, term, w, found, over(row, added)) == set_value(
            names,
            of,
            terms,
            term,
            w,
            found,
            row,
        ),
{
    hide(meaning::kept);
    hide(reads_written);
    let x = part_of(names, of, terms, term);
    let q = on(hunted(ground(w), of), row, found);
    lemma_alike_over(row, added);
    lemma_kept_alike(q, over(row, added), x);
    assert(of_row(q, over(row, added)) == on(hunted(ground(w), of), over(row, added), found));
}

/// One row of that `map`: the columns are beside, each is what its term is worth on the row itself,
/// and the row stands by what it did.
#[verifier::spinoff_prover]
proof fn lemma_row_set(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    set: Seq<(String, Term)>,
    w: World,
    found: Seq<Value>,
    row: Record,
)
    requires
        neat(k),
        sets_values(names, of, terms, set),
        carries(w, names),
        found_at(w, terms, found),
    ensures
        ({
            let new = row_set(names, of, terms, set, w, found, row);
            &&& has_set(w, set, new)
            &&& rank_of(hunted(ground(w), of), k, new) == rank_of(hunted(ground(w), of), k, row)
            &&& forall|name: Text| !is_ours(name) ==> #[trigger] value_at(new, name) == value_at(
                row,
                name,
            )
        }),
{
    hide(set_value);
    hide(says_written);
    hide(reads_written);
    hide(found_at);
    hide(carries);
    let s = hunted(ground(w), of);
    let values = Seq::new(set.len(), |i: int| set_value(names, of, terms, set[i].1, w, found, row));
    let added = values_set(set, values);
    let new = over(row, added);
    assert forall|j: int| 0 <= j < added.len() implies is_ours((#[trigger] added[j]).0) && starts(
        added[j].0,
        "$value"@,
    ) && !added[j].0.contains('.') by {
        assert(starts(set[j].0@, "$value"@) && !set[j].0@.contains('.'));
        lemma_value_name(set[j].0@);
    }
    lemma_values_rank(s, k, row, added);
    assert forall|name: Text| !is_ours(name) implies #[trigger] value_at(new, name) == value_at(
        row,
        name,
    ) by {
        lemma_over(row, added, name);
        lemma_listed(added, name);
        if holds(added, name) {
            let j = choose|j: int| 0 <= j < added.len() && (#[trigger] added[j]).0 == name;
            assert(is_ours(added[j].0));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < added.len() implies (#[trigger] added[i]).0 != (
    #[trigger] added[j]).0 by {
        assert(set[i].0@ != set[j].0@);
    }
    lemma_named(added);
    assert forall|i: int, here: Scope|
        #![trigger worth(w, set[i].1, here, value_at(new, set[i].0@))]
        0 <= i < set.len() && plain(here) && here.row == new implies worth(
        w,
        set[i].1,
        here,
        value_at(new, set[i].0@),
    ) by {
        assert(added[i].0 == set[i].0@);
        lemma_listed(added, set[i].0@);
        lemma_over(row, added, set[i].0@);
        assert(value_at(new, set[i].0@) == values[i]);
        assert(says_written(names, of, terms, set[i].1));
        lemma_set_value(names, of, terms, set[i].1, w, here, found);
        lemma_set_value_alike(names, of, terms, set[i].1, w, found, row, added);
    }
}

/// The `map` that sets them is read as one.
#[verifier::spinoff_prover]
proof fn lemma_values_map(
    bare: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
)
    requires
        sets_values(names, of, terms, set),
        is_node(bare, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]),
    ensures
        makes(
            bare,
            from,
            names,
            terms,
            mapped_by(
                |w: World, found: Seq<Value>, row: Record|
                    row_set(names, of, terms, set, w, found, row),
            ),
        ),
{
    hide(set_value);
    hide(says_written);
    hide(reads_written);
    let values = |w: World, found: Seq<Value>, row: Record|
        Seq::new(set.len(), |i: int| set_value(names, of, terms, set[i].1, w, found, row));
    let made = |w: World, found: Seq<Value>, row: Record|
        row_set(names, of, terms, set, w, found, row);
    assert forall|p: means::Plan| #[trigger] says_plan(bare, p) implies is_map(
        p,
        from,
        names,
        terms,
        values,
        made,
    ) by {
        lemma_map_node(bare, from, set, p);
        let sets = p->Map_set;
        assert forall|w: World, here: Scope, found: Seq<Value>, i: int|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= i
                < sets.len() implies #[trigger] gives_value_of(
            w,
            sets[i].1,
            here,
            values(w, found, here.row)[i],
        ) by {
            assert(says_written(names, of, terms, set[i].1));
            lemma_set_value(names, of, terms, set[i].1, w, here, found);
            assert(says_term(set[i].1.formal(), sets[i].1));
        }
        assert forall|w: World, found: Seq<Value>, row: Record| #[trigger]
            made(w, found, row) == set_on(
                row,
                sets,
                p->Map_keep,
                p->Map_drop,
                values(w, found, row),
            ) by {
            crate::s1ql::powerquery::order_told::lemma_stays(row, p->Map_drop);
            assert(Seq::new(sets.len(), |i: int| (sets[i].0, values(w, found, row)[i]))
                =~= values_set(set, values(w, found, row)));
        }
    }
    lemma_map_makes(bare, from, names, terms, values, made);
}

/// The rows of that `map` are the table's with the columns beside.
#[verifier::spinoff_prover]
proof fn lemma_values_rows(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    set: Seq<(String, Term)>,
    w: World,
    found: Seq<Value>,
    rows: Table,
    out: Table,
)
    requires
        neat(k),
        sets_values(names, of, terms, set),
        carries(w, names),
        found_at(w, terms, found),
        out == mapped(rows, |row: Record| row_set(names, of, terms, set, w, found, row)),
    ensures
        beside(hunted(ground(w), of), k, k, rows, out),
        all_set(w, set, out),
{
    hide(row_set);
    hide(has_set);
    hide(sets_values);
    hide(found_at);
    hide(carries);
    hide(neat);
    hide(rank_of);
    let s = hunted(ground(w), of);
    let (a, b) = (flow_of(s, k, rows), flow_of(s, k, out));
    assert forall|i: int| 0 <= i < out.len() implies (#[trigger] b.rows[i]).rank == a.rows[i].rank
        by {
        lemma_row_set(names, of, terms, k, set, w, found, rows[i].row);
    }
    assert forall|i: int| 0 <= i < out.len() implies has_set(w, set, (#[trigger] out[i]).row) by {
        lemma_row_set(names, of, terms, k, set, w, found, rows[i].row);
    }
    assert forall|i: int, name: Text|
        0 <= i < out.len() && !is_ours(name) implies #[trigger] value_at(out[i].row, name)
        == value_at(rows[i].row, name) by {
        lemma_row_set(names, of, terms, k, set, w, found, rows[i].row);
    }
    assert(b == (Flow { rows: b.rows, ..a }));
}

/// The columns that a command sets before a node are beside those of the table, and each row has
/// what their terms are worth on it.
#[verifier::spinoff_prover]
pub proof fn lemma_values_set(
    r: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    set: Seq<(String, Term)>,
)
    requires
        neat(k),
        sets_values(names, of, terms, set),
        set.len() == 0 ==> r == from,
        set.len() > 0 ==> exists|bare: formal::Json| #[trigger]
            dressed(r, bare) && is_node(
                bare,
                "map"@,
                seq![("input"@, from), ("set"@, each_pair(set))],
            ),
    ensures
        makes(r, from, names, terms, set_step(of, k, set)),
{
    hide(row_set);
    hide(has_set);
    hide(sets_values);
    hide(neat);
    hide(beside);
    let does = set_step(of, k, set);
    if set.len() == 0 {
        assert forall|w: World, found: Seq<Value>, rows: Table| #[trigger]
            does(w, found, rows, rows) by {
            reveal(beside);
            reveal(has_set);
        }
        lemma_itself(from, names, terms, does);
        return ;
    }
    let bare = choose|bare: formal::Json| #[trigger]
        dressed(r, bare) && is_node(bare, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]);
    let made = |w: World, found: Seq<Value>, row: Record|
        row_set(names, of, terms, set, w, found, row);
    lemma_values_map(bare, from, names, of, terms, set);
    lemma_placed(r, bare, from, names, terms, mapped_by(made));
    reveal(makes);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(r, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, from, found, does) by {
        assert(made_at(w, p, at, from, found, mapped_by(made)));
        let (q, here) = choose|q: means::Plan, here: Scope| #[trigger]
            says_plan(from, q) && plain(here) && (#[trigger] gives_table(w, q, here) matches Ok(
                rows,
            ) ==> (gives_table(w, p, at) matches Ok(out) && mapped_by(made)(w, found, rows, out)));
        if let Ok(rows) = gives_table(w, q, here) {
            let out = gives_table(w, p, at)->Ok_0;
            assert(out == mapped(
                rows,
                |row: Record| row_set(names, of, terms, set, w, found, row),
            ));
            lemma_values_rows(names, of, terms, k, set, w, found, rows, out);
            assert(does(w, found, rows, out));
        }
        assert(says_plan(from, q) && gives_table(w, q, here) == gives_table(w, q, here));
    }
}

// ---- The node as it is written
/// The members of a `group` of these keys and aggregates, before its limit.
pub open spec fn group_members(
    from: formal::Json,
    keys: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
) -> Seq<(Text, formal::Json)> {
    if keys.len() == 0 {
        seq![
            ("input"@, from),
            ("keys"@, each_pair(keys)),
            ("aggs"@, written(aggs)),
            ("on_empty"@, OnEmpty::None.formal()),
        ]
    } else {
        seq![
            ("input"@, from),
            ("keys"@, each_pair(keys)),
            ("missing_key"@, MissingKey::Same.formal()),
            ("list_key"@, ListKey::Whole.formal()),
            ("aggs"@, written(aggs)),
        ]
    }
}

/// Whether a plan is the `group` that the lowering writes of these.
pub open spec fn is_grouping(
    p: means::Plan,
    from: formal::Json,
    keys: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    most: Option<u32>,
) -> bool {
    p matches means::Plan::Group { input, names, keys: of, aggs: ms, max_groups, past, on_empty }
        && {
        &&& says_plan(from, *input)
        &&& names.len() == keys.len()
        &&& of.terms.len() == keys.len()
        &&& forall|k: int|
            0 <= k < keys.len() ==> #[trigger] names[k] == keys[k].0@
        &&& forall|k: int|
            0 <= k < keys.len() ==> says_term(keys[k].1.formal(), #[trigger] of.terms[k])
        &&& aggs_say(aggs, ms)
        &&& keys.len() > 0 ==> of.missing == Some(means::Choice::Set(MissingKey::Same)) && of.list
            == means::Choice::Set(ListKey::Whole)
        &&& max_groups == match most {
            Some(n) => Some(means::Choice::Set(n as nat)),
            None => None,
        }
        &&& most is Some ==> past == Some(means::Choice::Set(PastGroups::Partial))
        &&& on_empty matches Some(c) ==> c == means::Choice::Set(OnEmpty::None)
    }
}

/// The words of a `group` differ.
proof fn lemma_words()
    ensures
        ({
            let all = seq![
                "node"@,
                "input"@,
                "keys"@,
                "aggs"@,
                "on_empty"@,
                "missing_key"@,
                "list_key"@,
                "max_groups"@,
                "past"@,
            ];
            forall|i: int, j: int| 0 <= i < j < all.len() ==> #[trigger] all[i] != #[trigger] all[j]
        }),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("aggs");
    reveal_strlit("on_empty");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("max_groups");
    reveal_strlit("past");
    assert("node"@[0] == 'n' && "keys"@[0] == 'k' && "aggs"@[0] == 'a' && "past"@[0] == 'p');
}

/// What the lowering writes is read as that `group`.
#[verifier::spinoff_prover]
pub proof fn lemma_grouping(
    plain_node: formal::Json,
    bare: formal::Json,
    from: formal::Json,
    keys: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    most: Option<u32>,
    p: means::Plan,
)
    requires
        is_node(plain_node, "group"@, group_members(from, keys, aggs)),
        most matches Some(n) ==> adds(
            plain_node,
            bare,
            seq![
                ("max_groups"@, by_whom(n.formal(), From::Default)),
                ("past"@, PastGroups::Partial.formal()),
            ],
        ),
        most is None ==> bare == plain_node,
        says_plan(bare, p),
    ensures
        is_grouping(p, from, keys, aggs, most),
{
    lemma_words();
    let first = group_members(from, keys, aggs);
    let limits = match most {
        Some(n) => seq![
            ("max_groups"@, by_whom(n.formal(), From::Default)),
            ("past"@, PastGroups::Partial.formal()),
        ],
        None => Seq::empty(),
    };
    let members = first + limits;
    assert(members =~= first || most is Some);
    assert(is_node(bare, "group"@, members));
    assert forall|i: int| 0 <= i < members.len() implies (#[trigger] members[i]).0 != "node"@ by {}
    lemma_node(bare, "group"@, members);
    assert forall|i: int| 0 <= i < members.len() implies get(bare, (#[trigger] members[i]).0)
        == Some(members[i].1) by {
        assert forall|n: int| i < n < members.len() implies (#[trigger] members[n]).0
            != members[i].0 by {}
    }
    let at = first.len() as int;
    assert(get(bare, "input"@) == Some(from)) by {
        assert(members[0].0 == "input"@);
    }
    assert(get(bare, "keys"@) == Some(each_pair(keys))) by {
        assert(members[1].0 == "keys"@);
    }
    assert(get(bare, "aggs"@) == Some(written(aggs))) by {
        assert(members[if keys.len() == 0 {
            2int
        } else {
            4int
        }].0 == "aggs"@);
    }
    lemma_group_says(bare, p);
    let names = p->Group_names;
    let of = p->Group_keys;
    let ms = p->Group_aggs;
    let all = each_pair(keys)->List_0;
    let pairs = names.zip_with(of.terms);
    assert(all.len() == pairs.len());
    assert forall|k: int| 0 <= k < keys.len() implies #[trigger] names[k] == keys[k].0@ by {
        assert(all[k] == crate::made::pair(keys[k]));
        assert(pairs[k] == (names[k], of.terms[k]));
        assert(all[k]->List_0[0] == formal::Json::Str(names[k]));
    }
    assert forall|k: int| 0 <= k < keys.len() implies says_term(
        keys[k].1.formal(),
        #[trigger] of.terms[k],
    ) by {
        assert(all[k] == crate::made::pair(keys[k]));
        assert(pairs[k] == (names[k], of.terms[k]));
        assert(all[k]->List_0[1] == keys[k].1.formal());
    }
    assert(aggs_say(aggs, ms)) by {
        let list = written(aggs)->List_0;
        assert forall|i: int| 0 <= i < ms.len() implies says_aggregate(
            (#[trigger] aggs[i]).formal(),
            ms[i],
        ) by {
            assert(list[i] == aggs[i].formal());
        }
    }
    if keys.len() > 0 {
        assert(get(bare, "missing_key"@) == Some(MissingKey::Same.formal())) by {
            assert(members[2].0 == "missing_key"@);
        }
        assert(get(bare, "list_key"@) == Some(ListKey::Whole.formal())) by {
            assert(members[3].0 == "list_key"@);
        }
        assert(get(bare, "on_empty"@) is None);
        lemma_set::<MissingKey>(MissingKey::Same, of.missing->0);
        lemma_set::<ListKey>(ListKey::Whole, of.list);
    } else {
        assert(get(bare, "on_empty"@) == Some(OnEmpty::None.formal())) by {
            assert(members[3].0 == "on_empty"@);
        }
        lemma_set::<OnEmpty>(OnEmpty::None, p->Group_on_empty->0);
    }
    if let Some(n) = most {
        assert(get(bare, "max_groups"@) == Some(by_whom(n.formal(), From::Default))) by {
            assert(members[at].0 == "max_groups"@);
        }
        assert(get(bare, "past"@) == Some(PastGroups::Partial.formal())) by {
            assert(members[at + 1].0 == "past"@);
        }
        lemma_count(n, p->Group_max_groups->0);
        assert(form::count(by_whom(n.formal(), From::Default)) == Some(p->Group_max_groups->0));
        lemma_set::<PastGroups>(PastGroups::Partial, p->Group_past->0);
    } else {
        assert(get(bare, "max_groups"@) is None);
    }
}

// ---- The plan up to the node
/// The columns that a command sets, and the table that they are set in.
pub open spec fn before_node(
    of: Hunting,
    windows: Seq<Window>,
    k0: Knows,
    k: Knows,
    set: Seq<(String, Term)>,
) -> spec_fn(World, Seq<Value>, Table, Table) -> bool {
    |w: World, found: Seq<Value>, rows: Table, mid: Table|
        {
            let s = hunted(ground(w), of);
            &&& widened(s, windows, found, flow_of(s, k0, rows), flow_of(s, k, mid))
            &&& all_set(w, set, mid)
        }
}

/// The windows of a command, and then the columns that it sets before a node.
pub proof fn lemma_before_node(
    mid: formal::Json,
    wide: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    windows: Seq<Window>,
    k0: Knows,
    k: Knows,
    set: Seq<(String, Term)>,
)
    requires
        makes(wide, from, names, terms, widens(of, windows, k0, k)),
        windows_read(windows),
        neat(k),
        sets_values(names, of, terms, set),
        set.len() == 0 ==> mid == wide,
        set.len() > 0 ==> exists|bare: formal::Json| #[trigger]
            dressed(mid, bare) && is_node(
                bare,
                "map"@,
                seq![("input"@, wide), ("set"@, each_pair(set))],
            ),
    ensures
        makes(mid, from, names, terms, before_node(of, windows, k0, k, set)),
{
    lemma_values_set(mid, wide, names, of, terms, k, set);
    let (first, then, both) = (
        widens(of, windows, k0, k),
        set_step(of, k, set),
        before_node(of, windows, k0, k, set),
    );
    assert forall|i: int| 0 <= i < windows.len() implies !is_ours(
        (#[trigger] windows[i]).column@,
    ) by {
        assert(starts(windows[i].column@, "$table"@));
    }
    assert forall|w: World, found: Seq<Value>, rows: Table, some: Table, out: Table|
        carries(w, names) && #[trigger] first(w, found, rows, some) && #[trigger] then(
            w,
            found,
            some,
            out,
        ) implies both(w, found, rows, out) by {
        let s = hunted(ground(w), of);
        lemma_widened_beside(s, windows, found, k0, k, k, rows, some, out);
    }
    lemma_then(mid, wide, from, names, terms, first, then, both);
}

/// A `group` after the columns that it reads is [`grouped_so`].
#[verifier::spinoff_prover]
pub proof fn lemma_grouped_plan(
    r: formal::Json,
    plain_node: formal::Json,
    bare: formal::Json,
    mid: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    windows: Seq<Window>,
    by: Seq<Set>,
    k0: Knows,
    k: Knows,
    keys: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    most: Option<u32>,
)
    requires
        makes(mid, from, names, terms, before_node(of, windows, k0, k, set)),
        dressed(r, bare),
        is_node(plain_node, "group"@, group_members(mid, keys, aggs)),
        most matches Some(n) ==> n > 1 && adds(
            plain_node,
            bare,
            seq![
                ("max_groups"@, by_whom(n.formal(), From::Default)),
                ("past"@, PastGroups::Partial.formal()),
            ],
        ),
        most is None ==> bare == plain_node,
        keys.len() == by.len(),
        forall|b: int| 0 <= b < by.len() ==> (#[trigger] keys[b]).0@ == by[b].name@,
        forall|b: int, w: World, here: Scope, found: Seq<Value>|
            0 <= b < by.len() && carries(w, names) && plain(here) && #[trigger] found_at(
                w,
                terms,
                found,
            ) ==> #[trigger] worth(
                w,
                keys[b].1,
                here,
                meaning::kept(on(hunted(ground(w), of), here.row, found), by[b].value),
            ),
        fit_together(names, terms, by, set, aggs),
    ensures
        makes(
            r,
            from,
            names,
            terms,
            grouped_so(
                of,
                windows,
                by,
                k0,
                k,
                set,
                aggs,
                match most {
                    Some(n) => Some(n as nat),
                    None => None,
                },
            ),
        ),
{
    let first = before_node(of, windows, k0, k, set);
    let limit = match most {
        Some(n) => Some(n as nat),
        None => None::<nat>,
    };
    let does = grouped_so(of, windows, by, k0, k, set, aggs, limit);
    reveal(makes);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(r, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, from, found, does) by {
        lemma_dressed_plan(r, bare, p);
        lemma_grouping(plain_node, bare, mid, keys, aggs, most, p);
        let input = *p->Group_input;
        let below = at.part(0);
        assert(plain(below));
        assert(made_at(w, input, below, from, found, first));
        let (q, here) = choose|q: means::Plan, here: Scope| #[trigger]
            says_plan(from, q) && plain(here) && (#[trigger] gives_table(w, q, here) matches Ok(
                rows,
            ) ==> (gives_table(w, input, below) matches Ok(out) && first(w, found, rows, out)));
        if let Ok(rows) = gives_table(w, q, here) {
            let table = gives_table(w, input, below)->Ok_0;
            assert(first(w, found, rows, table));
            let s = hunted(ground(w), of);
            let ms = p->Group_aggs;
            let keyed_by = p->Group_keys;
            let columns = p->Group_names;
            let values = keys_read(s, by, found);
            assert(found_at(w, terms, found) && aggs_say(aggs, ms));
            assert(columns =~= set_names(by));
            assert forall|here: Scope, c: int|
                plain(here) && 0 <= c < columns.len() implies #[trigger] term_gives(
                w,
                keyed_by.terms[c],
                here,
                values(here.row)[c],
            ) by {
                assert(worth(
                    w,
                    keys[c].1,
                    here,
                    meaning::kept(on(s, here.row, found), by[c].value),
                ));
                assert(says_term(keys[c].1.formal(), keyed_by.terms[c]));
            }
            assert forall|i: int| 0 <= i < ms.len() implies always_gives(
                w,
                #[trigger] ms[i],
                table,
            ) by {
                assert(all_set(w, set, table));
            }
            lemma_group_node(w, p, at, values, limit);
            let out = gives_table(w, p, at)->Ok_0;
            let (reps, subs) = choose|reps: Seq<int>, subs: Seq<Seq<int>>| #[trigger]
                node_gave(w, columns, values, ms, limit, table, reps, subs, out);
            assert(grouped_at(
                w,
                of,
                windows,
                by,
                k0,
                k,
                set,
                aggs,
                limit,
                found,
                rows,
                out,
                table,
                ms,
                reps,
                subs,
            ));
            assert(does(w, found, rows, out));
        }
        assert(says_plan(from, q) && gives_table(w, q, here) == gives_table(w, q, here));
    }
}

} // verus!
