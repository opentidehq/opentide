//! What the first row of each group is, in an order: one of its rows that no other stands
//! before (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6015
use opentide_semantics::env::Table;
use opentide_semantics::env::{Env, taken};
use opentide_semantics::json as formal;
use opentide_semantics::keys::{Group, as_keys, those};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Value};
use opentide_semantics::words::{Dir, KeepTies, ListKey, MissingKey, PastKeep, Place};
use vstd::prelude::*;

use super::groups::{has_key, in_a_group, is_grouped, is_some_of, keys_by, rises};
use super::parts::{is_first_of_each, lemma_keep_first_of_each_on, upto};
use super::plans::lemma_node;
use super::rows::{directions, is_sorted, lemma_stands_order, stands, within};
use super::*;
use crate::form::{From, Order, Term, Value as _};
use crate::made::nodes::{
    by_whom, is_node, lemma_count, lemma_keep_says, lemma_order, lemma_set, order_key,
    says_order_key,
};
use crate::made::{each, says_plan, says_term};

verus! {

/// A `keep` of the first row of each group of rows that are the same by some terms, missing
/// values being one of them, in an order, is read as that.
pub proof fn lemma_best_node(
    j: formal::Json,
    input: formal::Json,
    n: formal::Json,
    per: Seq<Term>,
    same: formal::Json,
    order: Order,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, n),
                ("per"@, each(per)),
                ("missing_key"@, same),
                ("order"@, order.formal()),
            ],
        ),
        // What `Limit::by(From::Engine, 1)` and `MissingKey::Same` write.
        n == by_whom(1u32.formal(), From::Engine),
        same == MissingKey::Same.formal(),
        says_plan(j, p),
    ensures
        p matches means::Plan::Keep { input: q, n: count, per: by, order: said, ties, past }
            && says_plan(input, *q) && by.terms.len() == per.len() && (forall|k: int|
            0 <= k < per.len() ==> says_term(per[k].formal(), #[trigger] by.terms[k])) && ties
            == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(PastKeep::Cut) && (
        said matches means::Choice::Set(keys) && keys.len() == order.0@.len() && forall|i: int|
            0 <= i < keys.len() ==> says_order_key(order_key(order.0@[i]), #[trigger] keys[i])),
        p matches means::Plan::Keep { per: by, .. } && by.missing == Some(
            means::Choice::Set(MissingKey::Same),
        ) && by.list == means::Choice::Set(ListKey::Whole),
        p matches means::Plan::Keep { n: count, per: by, .. } && forall|e: Env|
            {
                &&& #[trigger] taken(e, count) == 1
                &&& by.missing matches Some(missing) ==> !(taken(e, missing) is Alone)
                &&& !(taken(e, by.list) is Every)
            },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("ties");
    reveal_strlit("past");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    let members = seq![
        ("input"@, input),
        ("n"@, n),
        ("per"@, each(per)),
        ("missing_key"@, same),
        ("order"@, order.formal()),
    ];
    lemma_node(j, "keep"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "n"@ && members[2].0 == "per"@
        && members[3].0 == "missing_key"@ && members[4].0 == "order"@);
    lemma_keep_says(j, p);
    if let means::Plan::Keep { n: count, per: by, order: said, ties, past, .. } = p {
        lemma_count(1u32, count);
        lemma_set::<MissingKey>(MissingKey::Same, by.missing->0);
        lemma_order(order, said);
        assert forall|k: int| 0 <= k < per.len() implies says_term(
            per[k].formal(),
            #[trigger] by.terms[k],
        ) by {
            assert(each(per)->List_0[k] == per[k].formal());
        }
    }
}

/// The same of a `keep` with no terms of `per` and nothing said of a missing key: all rows are
/// one group.
pub proof fn lemma_best_node_all(
    j: formal::Json,
    input: formal::Json,
    n: formal::Json,
    order: Order,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, n),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
        // What `Limit::by(From::Engine, 1)` and `MissingKey::Same` write.
        n == by_whom(1u32.formal(), From::Engine),
        says_plan(j, p),
    ensures
        p matches means::Plan::Keep { input: q, per: by, order: said, ties, past, .. } && says_plan(
            input,
            *q,
        ) && by.terms.len() == 0 && by.missing is None && by.list == means::Choice::Set(
            ListKey::Whole,
        ) && ties == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(PastKeep::Cut)
            && (said matches means::Choice::Set(keys) && keys.len() == order.0@.len() && forall|
            i: int,
        |
            0 <= i < keys.len() ==> says_order_key(order_key(order.0@[i]), #[trigger] keys[i])),
        p matches means::Plan::Keep { n: count, .. } && forall|e: Env| #[trigger]
            taken(e, count) == 1,
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("ties");
    reveal_strlit("past");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    let members = seq![
        ("input"@, input),
        ("n"@, n),
        ("per"@, each(Seq::<Term>::empty())),
        ("order"@, order.formal()),
    ];
    lemma_node(j, "keep"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "n"@ && members[2].0 == "per"@
        && members[3].0 == "order"@);
    lemma_keep_says(j, p);
    if let means::Plan::Keep { n: count, per: by, order: said, ties, past, .. } = p {
        lemma_count(1u32, count);
        lemma_order(order, said);
    }
}

/// Whether each group gives one of its rows that no other of it stands before.
pub open spec fn is_best_of_each(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    picks: Seq<int>,
    out: Table,
) -> bool {
    &&& is_grouped(rows, keys, groups)
    &&& picks.len() == groups.len()
    &&& forall|g: int| 0 <= g < groups.len() ==> groups[g].rows.contains(#[trigger] picks[g])
    &&& forall|g: int, k: int|
        0 <= g < groups.len() && 0 <= k < groups[g].rows.len() ==> !(stands(
            by,
            as_keys(values(rows[#[trigger] picks[g]].row)),
            as_keys(values(rows[#[trigger] groups[g].rows[k]].row)),
            by.len(),
        ) is After)
    &&& out == those(rows, picks)
}

/// Lists of one each, put together, are their elements.
proof fn lemma_flatten_ones(lists: Seq<Seq<int>>, picks: Seq<int>)
    requires
        lists.len() == picks.len(),
        forall|g: int| 0 <= g < lists.len() ==> #[trigger] lists[g] == seq![picks[g]],
    ensures
        lists.flatten() == picks,
    decreases lists.len(),
{
    if lists.len() > 0 {
        let rest = lists.drop_first();
        let left = picks.drop_first();
        assert forall|g: int| 0 <= g < rest.len() implies #[trigger] rest[g] == seq![left[g]] by {
            assert(rest[g] == lists[g + 1]);
        }
        lemma_flatten_ones(rest, left);
        assert(lists.first() == seq![picks[0]]);
        assert(lists.flatten() =~= picks);
    } else {
        assert(lists.flatten() =~= picks);
    }
}

/// As many numbers as there are, each once and each one of them, are all of them.
proof fn lemma_all_taken(turn: Seq<int>, of: Seq<int>)
    requires
        turn.len() == of.len(),
        turn.no_duplicates(),
        of.no_duplicates(),
        forall|i: int| 0 <= i < turn.len() ==> of.contains(#[trigger] turn[i]),
    ensures
        forall|k: int| 0 <= k < of.len() ==> turn.contains(#[trigger] of[k]),
{
    turn.unique_seq_to_set();
    of.unique_seq_to_set();
    assert forall|x: int| turn.to_set().contains(x) implies of.to_set().contains(x) by {
        let i = choose|i: int| 0 <= i < turn.len() && turn[i] == x;
        assert(of.contains(turn[i]));
    }
    vstd::set_lib::lemma_subset_equality(turn.to_set(), of.to_set());
    assert forall|k: int| 0 <= k < of.len() implies turn.contains(#[trigger] of[k]) by {
        assert(of.to_set().contains(of[k]));
        assert(turn.to_set().contains(of[k]));
    }
}

/// The first row of each group is such a one.
pub proof fn lemma_first_is_best(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    out: Table,
)
    requires
        is_first_of_each(rows, keys, by, values, 1, out),
        // A row of a table is in a group where it has a key at all.
        forall|i: int| 0 <= i < rows.len() ==> keys(#[trigger] rows[i].row).len() == 1,
    ensures
        exists|groups: Seq<Group>, picks: Seq<int>| #[trigger]
            is_best_of_each(rows, keys, by, values, groups, picks, out),
{
    let (groups, turns) = choose|groups: Seq<Group>, turns: Seq<Seq<int>>|
        #![trigger groups.len(), turns.len()]
        {
            &&& is_grouped(rows, keys, groups)
            &&& turns.len() == groups.len()
            &&& forall|g: int|
                0 <= g < groups.len() ==> is_some_of(
                    #[trigger] turns[g],
                    groups[g].rows,
                    groups[g].rows.len(),
                ) && is_sorted(rows, turns[g], by, values)
            &&& out == those(rows, Seq::new(groups.len(), |g: int| upto(turns[g], 1)).flatten())
        };
    let picks = Seq::new(groups.len(), |g: int| turns[g][0]);
    let lists = Seq::new(groups.len(), |g: int| upto(turns[g], 1));
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& #[trigger] lists[g] == seq![picks[g]]
        &&& groups[g].rows.contains(picks[g])
    } by {
        assert(groups[g].rows.len() > 0);
        assert(is_some_of(turns[g], groups[g].rows, groups[g].rows.len()));
        assert(lists[g] =~= seq![picks[g]]);
        assert(groups[g].rows.contains(turns[g][0]));
    }
    lemma_flatten_ones(lists, picks);
    assert forall|g: int, k: int| 0 <= g < groups.len() && 0 <= k < groups[g].rows.len() implies !(
    stands(
        by,
        as_keys(values(rows[#[trigger] picks[g]].row)),
        as_keys(values(rows[#[trigger] groups[g].rows[k]].row)),
        by.len(),
    ) is After) by {
        let turn = turns[g];
        let members = groups[g].rows;
        assert(is_some_of(turn, members, members.len()));
        assert(is_sorted(rows, turn, by, values));
        assert(rises(members));
        assert(members.no_duplicates()) by {
            assert forall|a: int, b: int|
                0 <= a < members.len() && 0 <= b < members.len() && a != b implies members[a]
                != members[b] by {
                if a < b {
                    assert(members[a] < members[b]);
                } else {
                    assert(members[b] < members[a]);
                }
            }
        }
        assert(turn.no_duplicates());
        lemma_all_taken(turn, members);
        assert(turn.contains(members[k]));
        let m = choose|m: int| 0 <= m < turn.len() && turn[m] == members[k];
        let best = as_keys(values(rows[picks[g]].row));
        if m == 0 {
            lemma_stands_order(by, best, best, best);
        } else {
            assert(!(stands(
                by,
                as_keys(values(rows[turn[0]].row)),
                as_keys(values(rows[turn[m]].row)),
                by.len(),
            ) is After));
        }
    }
    assert(is_best_of_each(rows, keys, by, values, groups, picks, out));
}

/// A `keep` of one row of each group, where each row has one key, gives one of each group that no
/// other of it stands before. The premises are those of [`lemma_keep_first_of_each_on`].
pub proof fn lemma_best_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Value>,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Keep { per, order, ties, past, .. } && {
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& order is Set
            &&& !(taken(w.env, per.list) is Every)
            &&& per.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < per.terms.len() ==> #[trigger] gives(
                    w,
                    per.terms[k],
                    here,
                    keys(here.row)[k],
                )
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < order->Set_0.len()
                    ==> #[trigger] gives(w, order->Set_0[k].by, here, values(here.row)[k])
            &&& forall|row: Record| (#[trigger] keys(row)).len() == per.terms.len()
            &&& forall|row: Record| (#[trigger] values(row)).len() == order->Set_0.len()
        },
        table(w, *p->Keep_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        taken(w.env, p->Keep_n) == 1,
        forall|row: Record| (#[trigger] keys_by(w.env, p->Keep_per, keys)(row)).len() == 1,
    ensures
        p matches means::Plan::Keep { input, per, order, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|
                groups: Seq<Group>,
                picks: Seq<int>,
            | #[trigger]
                is_best_of_each(
                    rows,
                    keys_by(w.env, per, keys),
                    directions(w.env, order->Set_0),
                    values,
                    groups,
                    picks,
                    out,
                ),
        },
{
    lemma_keep_first_of_each_on(w, p, at, keys, values, good);
    if let means::Plan::Keep { input, per, order, .. } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            if let Ok(out) = table(w, p, at) {
                lemma_first_is_best(
                    rows,
                    keys_by(w.env, per, keys),
                    directions(w.env, order->Set_0),
                    values,
                    out,
                );
            }
        }
    }
}

/// Whether a row of a table is one that no other of it stands before.
pub open spec fn is_best_row(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    pick: int,
) -> bool {
    &&& 0 <= pick < rows.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> !(stands(
            by,
            as_keys(values(rows[pick].row)),
            as_keys(values((#[trigger] rows[i]).row)),
            by.len(),
        ) is After)
}

/// Where all rows have the same one key, the best of each group is the best of all rows.
pub proof fn lemma_one_group(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    picks: Seq<int>,
    out: Table,
    one: Seq<Value>,
)
    requires
        is_best_of_each(rows, keys, by, values, groups, picks, out),
        forall|i: int| 0 <= i < rows.len() ==> keys(#[trigger] rows[i].row) == seq![one],
    ensures
        out.len() == (if rows.len() == 0 {
            0int
        } else {
            1
        }),
        rows.len() > 0 ==> exists|pick: int| #[trigger]
            is_best_row(rows, by, values, pick) && out[0] == rows[pick],
{
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] groups[g]).values == one
        && rows.len() > 0 by {
        let first = groups[g].rows[0];
        assert(groups[g].rows.contains(first));
        assert(keys(rows[first].row) == seq![one]);
        assert(keys(rows[first].row).contains(groups[g].values));
    }
    if groups.len() > 1 {
        assert(groups[0].values == one && groups[1].values == one);
        assert(as_keys(groups[0].values) != as_keys(groups[1].values));
    }
    if rows.len() == 0 {
        if groups.len() > 0 {
            assert(groups[0].values == one);
        }
        assert(out =~= Seq::empty());
    } else {
        assert(keys(rows[0].row) == seq![one]);
        assert(keys(rows[0].row)[0] == one);
        assert(in_a_group(groups, keys(rows[0].row)[0]));
        assert(groups.len() == 1);
        let members = groups[0].rows;
        let pick = picks[0];
        assert(members.contains(pick));
        assert(groups[0].values == one);
        assert forall|i: int| 0 <= i < rows.len() implies !(stands(
            by,
            as_keys(values(rows[pick].row)),
            as_keys(values((#[trigger] rows[i]).row)),
            by.len(),
        ) is After) by {
            assert(keys(rows[i].row) == seq![one]);
            assert(keys(rows[i].row)[0] == one);
            assert(has_key(keys(rows[i].row), one));
            assert(members.contains(i));
            let k = choose|k: int| 0 <= k < members.len() && members[k] == i;
            assert(groups[0].rows[k] == i);
        }
        assert(is_best_row(rows, by, values, pick));
        assert(out[0] == rows[pick]);
    }
}

} // verus!
