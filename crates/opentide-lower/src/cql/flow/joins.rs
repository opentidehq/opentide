//! What the stages of one family do to a flow (S-D: sequences, joins and tables): an
//! inner `join()` without `include`, by one field.
//!
//! The module keeps the first rows of the subquery, up to `limit`, sets the text of the
//! key in a column of its own, keeps one row of each key, and joins the rows of the query
//! with those. So it gives each event that has a row with its key, once.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::stages::joins::{each_makes, no_better, takes, within_limit};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::chain::searched;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::joins::joined;
#[cfg(verus_keep_ghost)]
use super::super::stages::{self, Event, Events, in_any_order, joins};
#[cfg(verus_keep_ghost)]
use super::chain::first_layout;
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_field_settled, lemma_reads};
#[cfg(verus_keep_ghost)]
use super::layouts::{lemma_fields_set, lemma_last, of_the_event, sets, sets_in};
#[cfg(verus_keep_ghost)]
use super::maps::{lemma_projects, lemma_then_holds, says_map};
#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, Stage, alike, all_alike, asked, event_of, events, fit, flows, sits, sound,
};
#[cfg(verus_keep_ghost)]
use super::{arranged, behind, in_turn};
#[cfg(verus_keep_ghost)]
use crate::form::{From, Order, Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    by_whom, is_node, lemma_count, lemma_join_says, lemma_keep_says, lemma_order, lemma_set,
};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_equal, equal};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, each, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{
    has_key, in_a_group, is_grouped, is_some_of, keys_by, keys_in, lemma_keep_each_on,
    lemma_keep_each_tells, lemma_one_key_in, rises,
};
#[cfg(verus_keep_ghost)]
use crate::told::joined::{
    is_pair, lacks_key, lemma_join_pairs, lemma_pair_columns, missing_is, pairs_for, pairs_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_node, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_on, set_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};
#[cfg(verus_keep_ghost)]
use crate::words::{JoinKind, MissingKey};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Group, as_keys, lacks, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, key, one, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    Clash, Fraction, JoinKind as Kinds, KeepTies, Kind, ListKey, MissingKey as Missing, PastKeep,
};
use vstd::prelude::*;

verus! {

/// The key of a row by a field: its text.
pub open spec fn key_of(g: Ground, s: Shape, by: Text, row: Record) -> Value {
    cast(field(asked(g, s.query, s.cols, row), by), Kind::Str, None, Fraction::Cut)
}

/// What the key's term says of a row: its field, as a text.
pub open spec fn key_says(by: Text) -> spec_fn(Asked) -> Value {
    |q: Asked| cast(field(q, by), Kind::Str, None, Fraction::Cut)
}

/// What a term that is worth something at every row of a flow is worth at one.
pub(in crate::cql) proof fn lemma_there(
    w: World,
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    by: Text,
    here: Scope,
)
    requires
        super::worth_there(names, query, cols, term, key_says(by)),
        has_plans(w, names),
        sound(ground(w), query, cols, here.row),
    ensures
        worth(
            w,
            term,
            here,
            cast(
                field(asked(ground(w), query, cols, here.row), by),
                Kind::Str,
                None,
                Fraction::Cut,
            ),
        ),
{
    let q = asked(ground(w), query, cols, here.row);
    assert(worth(w, term, here, (key_says(by))(q)));
}

/// What the key's column of a row holds, as a term reads it.
pub open spec fn key_read(row: Record) -> Value {
    one(column(Value::Map(row), "$k0"@))
}

/// The rows of the right side of the join: one of each key that the first rows of the
/// subquery have, up to `limit`, and nothing but the key.
pub open spec fn right_side(
    g: Ground,
    t: Shape,
    by: Text,
    sub: Table,
    first: Seq<int>,
    right: Table,
) -> bool {
    &&& first.no_duplicates()
    &&& forall|x: int| 0 <= x < first.len() ==> 0 <= #[trigger] first[x] < sub.len()
    &&& first.len() == if sub.len() < 100000 {
        sub.len()
    } else {
        100000
    }
    &&& forall|r: int|
        0 <= r < right.len() ==> {
            &&& forall|c: Text|
                c != "$k0"@ ==> #[trigger] value_at((#[trigger] right[r]).row, c) is Missing
            &&& !(key_read(right[r].row) is Missing)
            &&& exists|x: int|
                0 <= x < first.len() && key_read(right[r].row) == key_of(
                    g,
                    t,
                    by,
                    sub[#[trigger] first[x]].row,
                )
        }
    &&& forall|x: int|
        0 <= x < first.len() && !(key_of(g, t, by, sub[#[trigger] first[x]].row) is Missing)
            ==> exists|r: int|
            0 <= r < right.len() && key(key_read((#[trigger] right[r]).row)) == key(
                key_of(g, t, by, sub[first[x]].row),
            )
    &&& forall|a: int, b: int|
        0 <= a < b < right.len() ==> key(key_read((#[trigger] right[a]).row)) != key(
            key_read((#[trigger] right[b]).row),
        )
}

/// The three nodes over the subquery: its first rows, the key set on each, and one row of
/// each key.
pub open spec fn nodes_of_right(
    b_first: formal::Json,
    j_first: formal::Json,
    j_sub: formal::Json,
    j_set: formal::Json,
    b_one: formal::Json,
    j_one: formal::Json,
    of: Seq<(String, Term)>,
    held: Term,
    order: Order,
) -> bool {
    &&& order.0@.len() == 0
    &&& of.len() == 1
    &&& of[0].0@ == "$k0"@
    &&& forall|p: means::Plan| #[trigger] says_plan(j_first, p) ==> says_plan(b_first, p)
    &&& is_node(
        b_first,
        "keep"@,
        seq![
            ("input"@, j_sub),
            ("n"@, by_whom(100000u32.formal(), From::Default)),
            ("per"@, each(Seq::<Term>::empty())),
            ("order"@, order.formal()),
        ],
    )
    &&& forall|p: means::Plan| #[trigger]
        says_plan(j_set, p) ==> says_map(p, j_first, of, Some(Seq::<Text>::empty()), Seq::empty())
    &&& forall|p: means::Plan| #[trigger] says_plan(j_one, p) ==> says_plan(b_one, p)
    &&& is_node(
        b_one,
        "keep"@,
        seq![
            ("input"@, j_set),
            ("n"@, by_whom(1u32.formal(), From::Default)),
            ("per"@, each(seq![held])),
            ("missing_key"@, MissingKey::Drop.formal()),
            ("order"@, order.formal()),
        ],
    )
    &&& forall|x: means::Term| #[trigger]
        says_term(held.formal(), x) ==> x == means::Term::Field("$k0"@, None)
}

/// The key's column of a row that has no column of a field is what stands under it.
proof fn lemma_key_read(g: Ground, query: Text, cols: Layout, row: Record)
    requires
        forall|c: Text| !own(c) ==> #[trigger] value_at(row, c) is Missing,
    ensures
        key_read(row) == one(value_at(row, "$k0"@)),
{
    reveal_strlit("$k0");
    lemma_reads(g, query, cols, row, "$k0"@);
}

/// Parts of one each, one after another.
proof fn lemma_ones<A>(of: Seq<Seq<A>>)
    requires
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).len() == 1,
    ensures
        of.flatten() == Seq::new(of.len(), |i: int| of[i][0]),
    decreases of.len(),
{
    let ones = Seq::new(of.len(), |i: int| of[i][0]);
    if of.len() == 0 {
        assert(of.flatten() =~= ones);
    } else {
        let rest = of.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).len() == 1 by {
            assert(rest[i] == of[i + 1]);
        }
        lemma_ones(rest);
        assert(of.flatten() == of.first() + rest.flatten());
        assert(of.flatten() =~= ones);
    }
}

/// The places below a number that are taken, in their order.
pub open spec fn places(n: nat, taken: spec_fn(int) -> bool) -> Seq<int>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else if taken(n - 1) {
        places((n - 1) as nat, taken).push(n - 1)
    } else {
        places((n - 1) as nat, taken)
    }
}

/// Parts of one or none are the ones of the places that are taken.
proof fn lemma_some<A>(of: Seq<Seq<A>>, has: spec_fn(int) -> bool, is: spec_fn(int) -> A)
    requires
        forall|i: int|
            0 <= i < of.len() ==> #[trigger] of[i] == if has(i) {
                seq![is(i)]
            } else {
                Seq::<A>::empty()
            },
    ensures
        of.flatten() == places(of.len(), has).map_values(is),
        forall|k: int|
            0 <= k < places(of.len(), has).len() ==> 0 <= #[trigger] places(of.len(), has)[k]
                < of.len() && has(places(of.len(), has)[k]),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.flatten() =~= places(of.len(), has).map_values(is));
    } else {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] == if has(i) {
            seq![is(i)]
        } else {
            Seq::<A>::empty()
        } by {
            assert(rest[i] == of[i]);
        }
        lemma_some(rest, has, is);
        rest.lemma_flatten_push(of.last());
        assert(rest.push(of.last()) =~= of);
        let n = (of.len() - 1) as int;
        assert(of.last() == of[n]);
        assert(of.flatten() =~= places(of.len(), has).map_values(is));
    }
}

/// What the module's node for the first rows says.
proof fn lemma_first_node(b: formal::Json, input: formal::Json, order: Order, p: means::Plan)
    requires
        says_plan(b, p),
        order.0@.len() == 0,
        is_node(
            b,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, by_whom(100000u32.formal(), From::Default)),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        p matches means::Plan::Keep { input: q, n, per, order: said, ties, past } && says_plan(
            input,
            *q,
        ) && n == means::Choice::Set(100000nat) && per.terms.len() == 0 && per.missing is None
            && per.list == means::Choice::Set(ListKey::Whole) && said == means::Choice::Set(
            Seq::<means::OrderKey>::empty(),
        ) && ties == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(
            PastKeep::Cut,
        ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("ties");
    reveal_strlit("past");
    let of = seq![
        ("input"@, input),
        ("n"@, by_whom(100000u32.formal(), From::Default)),
        ("per"@, each(Seq::<Term>::empty())),
        ("order"@, order.formal()),
    ];
    lemma_node(b, "keep"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "n"@ && of[2].0 == "per"@ && of[3].0 == "order"@);
    lemma_keep_says(b, p);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "missing_key"@) is None);
    assert(get(b, "ties"@) is None);
    assert(get(b, "past"@) is None);
    lemma_count(100000u32, p->Keep_n);
    lemma_order(order, p->Keep_order);
    assert(p->Keep_order->Set_0 =~= Seq::<means::OrderKey>::empty());
}

/// And the one for one row of each key.
proof fn lemma_one_node(
    b: formal::Json,
    input: formal::Json,
    held: Term,
    order: Order,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        order.0@.len() == 0,
        is_node(
            b,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, by_whom(1u32.formal(), From::Default)),
                ("per"@, each(seq![held])),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        p matches means::Plan::Keep { input: q, n, per, order: said, ties, past } && says_plan(
            input,
            *q,
        ) && n == means::Choice::Set(1nat) && per.terms.len() == 1 && says_term(
            held.formal(),
            per.terms[0],
        ) && per.missing == Some(means::Choice::Set(Missing::Drop)) && per.list
            == means::Choice::Set(ListKey::Whole) && said == means::Choice::Set(
            Seq::<means::OrderKey>::empty(),
        ) && ties == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(
            PastKeep::Cut,
        ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("ties");
    reveal_strlit("past");
    let of = seq![
        ("input"@, input),
        ("n"@, by_whom(1u32.formal(), From::Default)),
        ("per"@, each(seq![held])),
        ("missing_key"@, MissingKey::Drop.formal()),
        ("order"@, order.formal()),
    ];
    lemma_node(b, "keep"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "n"@ && of[2].0 == "per"@ && of[3].0 == "missing_key"@
        && of[4].0 == "order"@);
    lemma_keep_says(b, p);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "ties"@) is None);
    assert(get(b, "past"@) is None);
    lemma_count(1u32, p->Keep_n);
    lemma_order(order, p->Keep_order);
    assert(p->Keep_order->Set_0 =~= Seq::<means::OrderKey>::empty());
    if let Some(c) = p->Keep_per.missing {
        lemma_set(Missing::Drop, c);
    }
    assert(get(b, "missing_key"@) is Some);
    let all = each(seq![held])->List_0;
    assert(all.len() == 1 && all[0] == held.formal());
    assert(says_term(all[0], p->Keep_per.terms[0]));
}

/// A row whose key is missing has no key, and any other has that one.
proof fn lemma_drop_key(row: Record)
    ensures
        keys_in(Missing::Drop, ListKey::Whole, seq![key_read(row)]) == if key_read(row) is Missing {
            Seq::<Seq<Value>>::empty()
        } else {
            seq![seq![key_read(row)]]
        },
{
    let v = key_read(row);
    lemma_one_key_in(seq![v]);
    crate::called::lemma_one_again(column(Value::Map(row), "$k0"@));
    assert(crate::told::windowed::ones(seq![v]) =~= seq![v]);
    let found = keys_in(Missing::Same, ListKey::Whole, seq![v]);
    assert(found == seq![seq![v]]);
    assert(lacks(seq![v]) <==> v is Missing) by {
        assert(seq![v][0] == v);
    }
    reveal_with_fuel(Seq::filter, 3);
    assert(found.drop_last() =~= Seq::<Seq<Value>>::empty());
    assert(found.last() == seq![v]);
    assert(found.filter(|k: Seq<Value>| !lacks(k)) =~= if v is Missing {
        Seq::<Seq<Value>>::empty()
    } else {
        found
    });
}

/// Of rows that all are one group, the ones picked are the first of them in number.
#[verifier::spinoff_prover]
proof fn lemma_all_of_one(
    w: World,
    all: means::Keyed,
    sub: Table,
    groups: Seq<Group>,
    picked: Seq<Seq<int>>,
    nothing: spec_fn(Record) -> Seq<Value>,
) -> (first: Seq<int>)
    requires
        all.terms.len() == 0,
        all.missing is None,
        all.list == means::Choice::Set(ListKey::Whole),
        forall|r: Record| #[trigger] nothing(r) == Seq::<Value>::empty(),
        is_grouped(sub, keys_by(w.env, all, nothing), groups),
        picked.len() == groups.len(),
        forall|k: int|
            0 <= k < groups.len() ==> is_some_of(#[trigger] picked[k], groups[k].rows, 100000),
    ensures
        first == picked.flatten(),
        first.no_duplicates(),
        forall|x: int| 0 <= x < first.len() ==> 0 <= #[trigger] first[x] < sub.len(),
        first.len() == if sub.len() < 100000 {
            sub.len()
        } else {
            100000
        },
{
    let keys = keys_by(w.env, all, nothing);
    let none = Seq::<Value>::empty();
    assert forall|i: int| 0 <= i < sub.len() implies #[trigger] keys(sub[i].row) == seq![none] by {
        assert(nothing(sub[i].row) == none);
        lemma_one_key_in(none);
        assert(crate::told::windowed::ones(none) =~= none);
    }
    assert forall|g: int| 0 <= g < groups.len() implies as_keys((#[trigger] groups[g]).values)
        == as_keys(none) by {
        let i = groups[g].rows[0];
        assert(groups[g].rows.contains(i));
        assert(has_key(keys(sub[i].row), groups[g].values));
    }
    if sub.len() == 0 {
        assert(groups.len() == 0) by {
            if groups.len() > 0 {
                let i = groups[0].rows[0];
                assert(groups[0].rows.contains(i));
            }
        }
        assert(picked.flatten() =~= Seq::<int>::empty());
        picked.flatten()
    } else {
        assert(has_key(keys(sub[0].row), none)) by {
            assert(keys(sub[0].row)[0] == none);
        }
        assert(in_a_group(groups, keys(sub[0].row)[0]));
        assert(groups.len() == 1) by {
            if groups.len() > 1 {
                assert(as_keys(groups[0].values) == as_keys(groups[1].values));
            }
        }
        let rows = groups[0].rows;
        assert(rows.no_duplicates()) by {
            assert(rises(rows));
        }
        let numbers = vstd::set_lib::set_int_range(0, sub.len() as int);
        assert(rows.to_set() =~= numbers) by {
            assert forall|i: int| rows.to_set().contains(i) == numbers.contains(i) by {
                assert(rows.contains(i) <==> 0 <= i < sub.len() && has_key(
                    keys(sub[i].row),
                    groups[0].values,
                ));
                if 0 <= i < sub.len() {
                    assert(keys(sub[i].row)[0] == none);
                }
            }
        }
        rows.unique_seq_to_set();
        vstd::set_lib::lemma_int_range(0, sub.len() as int);
        assert(rows.len() == sub.len());
        lemma_one_part(picked);
        let first = picked[0];
        assert(is_some_of(picked[0], rows, 100000));
        assert forall|x: int| 0 <= x < first.len() implies 0 <= #[trigger] first[x] < sub.len() by {
            assert(rows.contains(first[x]));
            assert(rows.to_set().contains(first[x]));
        }
        first
    }
}

proof fn lemma_one_part<A>(of: Seq<Seq<A>>)
    requires
        of.len() == 1,
    ensures
        of.flatten() == of[0],
{
    let rest = of.drop_first();
    assert(rest =~= Seq::<Seq<A>>::empty());
    assert(rest.flatten() =~= Seq::<A>::empty());
    assert(of.flatten() == of.first() + rest.flatten());
    assert(of.flatten() =~= of[0]);
}

/// The first rows of the subquery, up to the limit.
#[verifier::spinoff_prover]
proof fn lemma_first_rows(
    w: World,
    j_sub: formal::Json,
    b_first: formal::Json,
    names: Names,
    t: Shape,
    sub_may: May,
    order: Order,
    p: means::Plan,
    at: Scope,
) -> (r: (Table, Seq<int>))
    requires
        flows(j_sub, names, t, sub_may),
        has_plans(w, names),
        says_plan(b_first, p),
        order.0@.len() == 0,
        is_node(
            b_first,
            "keep"@,
            seq![
                ("input"@, j_sub),
                ("n"@, by_whom(100000u32.formal(), From::Default)),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        sits(ground(w), t, sub_may, r.0),
        table(w, p, at) == Ok::<Table, Stop>(those(r.0, r.1)),
        r.1.no_duplicates(),
        forall|x: int| 0 <= x < r.1.len() ==> 0 <= #[trigger] r.1[x] < r.0.len(),
        r.1.len() == if r.0.len() < 100000 {
            r.0.len()
        } else {
            100000
        },
{
    hide(sits);
    lemma_first_node(b_first, j_sub, order, p);
    let (p_sub, most, all) = (*p->Keep_input, p->Keep_n, p->Keep_per);
    let sat = |g: Ground, rows: Table| sits(g, t, sub_may, rows);
    assert(table_of(j_sub, names, sat)) by {
        reveal(table_of);
    }
    lemma_table_of(w, j_sub, p_sub, at.part(0), names, sat);
    let sub = table(w, p_sub, at.part(0))->Ok_0;
    let nothing = |r: Record| Seq::<Value>::empty();
    lemma_keep_each_tells(w, p, at, nothing);
    let out = table(w, p, at)->Ok_0;
    let (groups, picked) = choose|groups: Seq<Group>, picked: Seq<Seq<int>>|
        #![trigger groups.len(), picked.len()]
        {
            &&& is_grouped(sub, keys_by(w.env, all, nothing), groups)
            &&& picked.len() == groups.len()
            &&& forall|k: int|
                0 <= k < groups.len() ==> is_some_of(
                    #[trigger] picked[k],
                    groups[k].rows,
                    taken(w.env, most),
                )
            &&& out == those(sub, picked.flatten())
        };
    let first = lemma_all_of_one(w, all, sub, groups, picked, nothing);
    (sub, first)
}

/// A row with nothing kept but the key has that under it, and nothing elsewhere.
#[verifier::spinoff_prover]
proof fn lemma_only_key(row: Record, set: Seq<(Text, means::Term)>, v: Value, c: Text)
    requires
        set.len() == 1,
        set[0].0 == "$k0"@,
    ensures
        value_at(
            set_on(
                row,
                set,
                Some(means::Naming { names: Seq::empty(), like: Seq::empty() }),
                means::Naming { names: Seq::empty(), like: Seq::empty() },
                seq![v],
            ),
            c,
        ) == if c == "$k0"@ {
            v
        } else {
            Value::Missing
        },
{
    let columns = seq!["$k0"@];
    lemma_then_holds(row, set, columns, seq![v], Some(Seq::empty()), Seq::empty(), c);
    reveal_with_fuel(super::maps::last_of, 2);
    assert(columns.drop_last() =~= Seq::<Text>::empty());
}

/// The key set on each of the first rows.
#[verifier::spinoff_prover]
proof fn lemma_key_set(
    w: World,
    j_first: formal::Json,
    names: Names,
    t: Shape,
    by: Text,
    of: Seq<(String, Term)>,
    p: means::Plan,
    at: Scope,
    rows: Table,
) -> (made: Table)
    requires
        has_plans(w, names),
        says_map(p, j_first, of, Some(Seq::<Text>::empty()), Seq::empty()),
        of.len() == 1,
        of[0].0@ == "$k0"@,
        super::worth_there(names, t.query, t.cols, of[0].1, key_says(by)),
        table(w, *p->Map_input, at.part(0)) == Ok::<Table, Stop>(rows),
        forall|i: int|
            0 <= i < rows.len() ==> sound(ground(w), t.query, t.cols, #[trigger] rows[i].row),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(made),
        made.len() == rows.len(),
        forall|i: int, c: Text|
            0 <= i < made.len() && c != "$k0"@ ==> #[trigger] value_at(made[i].row, c) is Missing,
        forall|i: int|
            0 <= i < made.len() ==> #[trigger] value_at(made[i].row, "$k0"@) == key_of(
                ground(w),
                t,
                by,
                rows[i].row,
            ),
{
    hide(sound);
    hide(field);
    hide(asked);
    hide(cast);
    let g = ground(w);
    let (set, stay, go) = (p->Map_set, p->Map_keep, p->Map_drop);
    assert(set.len() == 1 && set[0].0 == "$k0"@) by {
        assert(of[0].0@ == "$k0"@);
    }
    assert(go == means::Naming { names: Seq::empty(), like: Seq::empty() });
    assert(stay == Some(means::Naming { names: Seq::empty(), like: Seq::empty() }));
    assert(says_term(of[0].1.formal(), set[0].1));
    let values = |r: Record| seq![key_of(g, t, by, r)];
    let good = |r: Record| sound(g, t.query, t.cols, r);
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] gives(
        w,
        set[k].1,
        here,
        values(here.row)[k],
    ) by {
        lemma_there(w, names, t.query, t.cols, of[0].1, by, here);
    }
    lemma_map_on(w, p, at, values, good);
    let made = rows.map_values(
        |u: Tuple| Tuple { row: set_on(u.row, set, stay, go, values(u.row)), ..u },
    );
    assert forall|i: int, c: Text| 0 <= i < made.len() implies #[trigger] value_at(made[i].row, c)
        == if c == "$k0"@ {
        key_of(g, t, by, rows[i].row)
    } else {
        Value::Missing
    } by {
        lemma_only_key(rows[i].row, set, key_of(g, t, by, rows[i].row), c);
    }
    made
}

/// The key of each row that has no column of a field.
proof fn lemma_keys_read(g: Ground, t: Shape, by: Text, sub: Table, first: Seq<int>, made: Table)
    requires
        made.len() == first.len(),
        forall|i: int, c: Text|
            0 <= i < made.len() && c != "$k0"@ ==> #[trigger] value_at(made[i].row, c) is Missing,
        forall|i: int|
            0 <= i < made.len() ==> #[trigger] value_at(made[i].row, "$k0"@) == key_of(
                g,
                t,
                by,
                sub[first[i]].row,
            ),
    ensures
        forall|i: int|
            0 <= i < made.len() ==> key_read(#[trigger] made[i].row) == one(
                key_of(g, t, by, sub[first[i]].row),
            ),
{
    hide(key_of);
    reveal_strlit("$k0");
    assert forall|i: int| 0 <= i < made.len() implies key_read(#[trigger] made[i].row) == one(
        key_of(g, t, by, sub[first[i]].row),
    ) by {
        assert forall|c: Text| !own(c) implies #[trigger] value_at(made[i].row, c) is Missing by {
            assert(c != "$k0"@);
        }
        lemma_key_read(g, t.query, t.cols, made[i].row);
    }
}

/// And what it is read as is one value.
proof fn lemma_key_is_one(g: Ground, t: Shape, by: Text, row: Record)
    ensures
        one(key_of(g, t, by, row)) == key_of(g, t, by, row),
{
}

/// A row that is one of some rows, one with a key.
pub open spec fn came_from(made: Table, right: Table, r: int) -> bool {
    exists|i: int|
        0 <= i < made.len() && right[r] == #[trigger] made[i] && !(key_read(made[i].row) is Missing)
}

/// A row whose key one of some rows has.
pub open spec fn stands_for(made: Table, right: Table, i: int) -> bool {
    exists|r: int|
        0 <= r < right.len() && key(key_read((#[trigger] right[r]).row)) == key(
            key_read(made[i].row),
        )
}

/// One row of each key that some rows of nothing but keys have.
pub open spec fn one_each(made: Table, right: Table) -> bool {
    &&& forall|r: int| 0 <= r < right.len() ==> #[trigger] came_from(made, right, r)
    &&& forall|i: int|
        0 <= i < made.len() && !(key_read(made[i].row) is Missing) ==> #[trigger] stands_for(
            made,
            right,
            i,
        )
    &&& forall|a: int, b: int|
        0 <= a < b < right.len() ==> key(key_read((#[trigger] right[a]).row)) != key(
            key_read((#[trigger] right[b]).row),
        )
}

#[verifier::spinoff_prover]
proof fn lemma_one_of_each(w: World, p: means::Plan, at: Scope, held: Term, made: Table) -> (right:
    Table)
    requires
        p matches means::Plan::Keep { n, per, order, ties, past, .. } && n == means::Choice::Set(
            1nat,
        ) && per.terms.len() == 1 && says_term(held.formal(), per.terms[0]) && per.missing == Some(
            means::Choice::Set(Missing::Drop),
        ) && per.list == means::Choice::Set(ListKey::Whole) && order == means::Choice::Set(
            Seq::<means::OrderKey>::empty(),
        ) && ties == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(
            PastKeep::Cut,
        ),
        forall|x: means::Term| #[trigger]
            says_term(held.formal(), x) ==> x == means::Term::Field("$k0"@, None),
        table(w, *p->Keep_input, at.part(0)) == Ok::<Table, Stop>(made),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(right),
        one_each(made, right),
{
    hide(keys_in);
    hide(key_read);
    hide(is_grouped);
    let (n, per) = (p->Keep_n, p->Keep_per);
    let held_of = |r: Record| seq![key_read(r)];
    let any = |r: Record| true;
    assert forall|here: Scope, k: int|
        within(here, at) && any(here.row) && 0 <= k < per.terms.len() implies #[trigger] gives(
        w,
        per.terms[k],
        here,
        held_of(here.row)[k],
    ) by {
        lemma_held_gives(w, per.terms[k], here);
    }
    lemma_keep_each_on(w, p, at, held_of, any);
    let right = table(w, p, at)->Ok_0;
    let (kept, chosen) = choose|groups: Seq<Group>, picked: Seq<Seq<int>>|
        #![trigger groups.len(), picked.len()]
        {
            &&& is_grouped(made, keys_by(w.env, per, held_of), groups)
            &&& picked.len() == groups.len()
            &&& forall|k: int|
                0 <= k < groups.len() ==> is_some_of(
                    #[trigger] picked[k],
                    groups[k].rows,
                    taken(w.env, n),
                )
            &&& right == those(made, picked.flatten())
        };
    let keys = keys_by(w.env, per, held_of);
    assert forall|i: int| 0 <= i < made.len() implies #[trigger] keys(made[i].row) == if key_read(
        made[i].row,
    ) is Missing {
        Seq::<Seq<Value>>::empty()
    } else {
        seq![seq![key_read(made[i].row)]]
    } by {
        lemma_drop_key(made[i].row);
    }
    lemma_grouped_facts(made, keys, kept);
    lemma_picked_ones(made, keys, kept, chosen, right);
    right
}

proof fn lemma_held_gives(w: World, x: means::Term, here: Scope)
    requires
        x == means::Term::Field("$k0"@, None),
    ensures
        gives(w, x, here, key_read(here.row)),
{
    lemma_plain_gives(w, x, here, key_read(here.row));
}

/// What the groups of some rows by their keys are.
proof fn lemma_grouped_facts(
    made: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    kept: Seq<Group>,
)
    requires
        is_grouped(made, keys, kept),
    ensures
        forall|k: int| 0 <= k < kept.len() ==> (#[trigger] kept[k]).rows.len() > 0,
        forall|k: int, i: int|
            0 <= k < kept.len() && #[trigger] kept[k].rows.contains(i) ==> 0 <= i < made.len()
                && has_key(keys(made[i].row), kept[k].values),
        forall|a: int, b: int|
            0 <= a < b < kept.len() ==> as_keys((#[trigger] kept[a]).values) != as_keys(
                (#[trigger] kept[b]).values,
            ),
        forall|i: int, j: int|
            0 <= i < made.len() && 0 <= j < keys(made[i].row).len() ==> in_a_group(
                kept,
                #[trigger] keys(made[i].row)[j],
            ),
{
}

/// What is picked, one of each group.
#[verifier::spinoff_prover]
proof fn lemma_picked_places(
    made: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    kept: Seq<Group>,
    chosen: Seq<Seq<int>>,
) -> (places: Seq<int>)
    requires
        forall|i: int|
            0 <= i < made.len() ==> #[trigger] keys(made[i].row) == if key_read(
                made[i].row,
            ) is Missing {
                Seq::<Seq<Value>>::empty()
            } else {
                seq![seq![key_read(made[i].row)]]
            },
        forall|k: int| 0 <= k < kept.len() ==> (#[trigger] kept[k]).rows.len() > 0,
        forall|k: int, i: int|
            0 <= k < kept.len() && #[trigger] kept[k].rows.contains(i) ==> 0 <= i < made.len()
                && has_key(keys(made[i].row), kept[k].values),
        chosen.len() == kept.len(),
        forall|k: int| 0 <= k < kept.len() ==> is_some_of(#[trigger] chosen[k], kept[k].rows, 1),
    ensures
        places == chosen.flatten(),
        places.len() == kept.len(),
        forall|k: int|
            0 <= k < places.len() ==> {
                let i = #[trigger] places[k];
                &&& 0 <= i < made.len()
                &&& !(key_read(made[i].row) is Missing)
                &&& as_keys(kept[k].values) == as_keys(seq![key_read(made[i].row)])
            },
{
    hide(key_read);
    assert forall|k: int| 0 <= k < chosen.len() implies (#[trigger] chosen[k]).len() == 1 by {
        assert(is_some_of(chosen[k], kept[k].rows, 1));
    }
    lemma_ones(chosen);
    let places = chosen.flatten();
    assert forall|k: int| 0 <= k < places.len() implies {
        let i = #[trigger] places[k];
        &&& 0 <= i < made.len()
        &&& !(key_read(made[i].row) is Missing)
        &&& as_keys(kept[k].values) == as_keys(seq![key_read(made[i].row)])
    } by {
        let i = places[k];
        assert(i == chosen[k][0]);
        assert(is_some_of(chosen[k], kept[k].rows, 1));
        assert(kept[k].rows.contains(chosen[k][0]));
        let found = keys(made[i].row);
        assert(has_key(found, kept[k].values));
        let j = choose|j: int|
            0 <= j < found.len() && as_keys(#[trigger] found[j]) == as_keys(kept[k].values);
        assert(found.len() > 0);
    }
    places
}

/// One row of each group of rows by their keys.
#[verifier::spinoff_prover]
proof fn lemma_picked_ones(
    made: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    kept: Seq<Group>,
    chosen: Seq<Seq<int>>,
    right: Table,
)
    requires
        forall|i: int|
            0 <= i < made.len() ==> #[trigger] keys(made[i].row) == if key_read(
                made[i].row,
            ) is Missing {
                Seq::<Seq<Value>>::empty()
            } else {
                seq![seq![key_read(made[i].row)]]
            },
        forall|k: int| 0 <= k < kept.len() ==> (#[trigger] kept[k]).rows.len() > 0,
        forall|k: int, i: int|
            0 <= k < kept.len() && #[trigger] kept[k].rows.contains(i) ==> 0 <= i < made.len()
                && has_key(keys(made[i].row), kept[k].values),
        forall|a: int, b: int|
            0 <= a < b < kept.len() ==> as_keys((#[trigger] kept[a]).values) != as_keys(
                (#[trigger] kept[b]).values,
            ),
        forall|i: int, j: int|
            0 <= i < made.len() && 0 <= j < keys(made[i].row).len() ==> in_a_group(
                kept,
                #[trigger] keys(made[i].row)[j],
            ),
        chosen.len() == kept.len(),
        forall|k: int| 0 <= k < kept.len() ==> is_some_of(#[trigger] chosen[k], kept[k].rows, 1),
        right == those(made, chosen.flatten()),
    ensures
        one_each(made, right),
{
    hide(key_read);
    let at_of = lemma_picked_places(made, keys, kept, chosen);
    assert(right.len() == at_of.len());
    assert forall|r: int| 0 <= r < right.len() implies #[trigger] came_from(made, right, r) by {
        let i = at_of[r];
        assert(right[r] == made[i]);
    }
    assert forall|i: int|
        0 <= i < made.len() && !(key_read(made[i].row) is Missing) implies #[trigger] stands_for(
        made,
        right,
        i,
    ) by {
        let found = keys(made[i].row);
        assert(found.len() == 1);
        assert(in_a_group(kept, found[0]));
        let r = choose|r: int|
            0 <= r < kept.len() && as_keys((#[trigger] kept[r]).values) == as_keys(found[0]);
        let a = at_of[r];
        assert(right[r] == made[a]);
        assert(as_keys(seq![key_read(made[a].row)])[0] == as_keys(found[0])[0]);
    }
    assert forall|a: int, b: int| 0 <= a < b < right.len() implies key(
        key_read((#[trigger] right[a]).row),
    ) != key(key_read((#[trigger] right[b]).row)) by {
        assert(as_keys(kept[a].values) != as_keys(kept[b].values));
        let (i, j) = (at_of[a], at_of[b]);
        assert(right[a] == made[i] && right[b] == made[j]);
        if key(key_read(right[a].row)) == key(key_read(right[b].row)) {
            assert(as_keys(seq![key_read(made[i].row)]) =~= as_keys(seq![key_read(made[j].row)]));
        }
    }
}

/// The rows of the right side, from the three nodes over the subquery. Each node is given
/// with its place (`j_first`, `j_set`, `j_one`) and as it was written before it had one.
#[verifier::spinoff_prover]
proof fn lemma_right(
    w: World,
    j_sub: formal::Json,
    b_first: formal::Json,
    j_first: formal::Json,
    j_set: formal::Json,
    b_one: formal::Json,
    j_one: formal::Json,
    names: Names,
    t: Shape,
    sub_may: May,
    by: Text,
    of: Seq<(String, Term)>,
    held: Term,
    order: Order,
    p: means::Plan,
    at: Scope,
) -> (r: (Table, Seq<int>, Table))
    requires
        flows(j_sub, names, t, sub_may),
        has_plans(w, names),
        says_plan(j_one, p),
        nodes_of_right(b_first, j_first, j_sub, j_set, b_one, j_one, of, held, order),
        super::worth_there(names, t.query, t.cols, of[0].1, key_says(by)),
    ensures
        sits(ground(w), t, sub_may, r.0),
        table(w, p, at) == Ok::<Table, Stop>(r.2),
        right_side(ground(w), t, by, r.0, r.1, r.2),
{
    hide(sits);
    hide(sound);
    let g = ground(w);
    assert(says_plan(b_one, p));
    lemma_one_node(b_one, j_set, held, order, p);
    let p_set = *p->Keep_input;
    assert(says_map(p_set, j_first, of, Some(Seq::<Text>::empty()), Seq::empty()));
    assert(p_set is Map);
    let p_first = *p_set->Map_input;
    assert(says_plan(b_first, p_first));
    let (sub, first) = lemma_first_rows(
        w,
        j_sub,
        b_first,
        names,
        t,
        sub_may,
        order,
        p_first,
        at.part(0).part(0),
    );
    let out = those(sub, first);
    assert forall|i: int| 0 <= i < out.len() implies sound(
        g,
        t.query,
        t.cols,
        #[trigger] out[i].row,
    ) by {
        lemma_sound_row(g, t, sub_may, sub, first[i]);
        assert(out[i] == sub[first[i]]);
    }
    let made = lemma_key_set(w, j_first, names, t, by, of, p_set, at.part(0), out);
    lemma_keys_read(g, t, by, sub, first, made);
    assert forall|i: int| 0 <= i < made.len() implies key_read(#[trigger] made[i].row) == key_of(
        g,
        t,
        by,
        sub[first[i]].row,
    ) by {
        lemma_key_is_one(g, t, by, sub[first[i]].row);
    }
    let right = lemma_one_of_each(w, p, at, held, made);
    lemma_side(g, t, by, sub, first, made, right);
    (sub, first, right)
}

proof fn lemma_sound_row(g: Ground, t: Shape, may: May, rows: Table, i: int)
    requires
        sits(g, t, may, rows),
        0 <= i < rows.len(),
    ensures
        sound(g, t.query, t.cols, rows[i].row),
{
    assert(fit(g, t, rows[i].row));
}

#[verifier::spinoff_prover]
proof fn lemma_side(
    g: Ground,
    t: Shape,
    by: Text,
    sub: Table,
    first: Seq<int>,
    made: Table,
    right: Table,
)
    requires
        first.no_duplicates(),
        forall|x: int| 0 <= x < first.len() ==> 0 <= #[trigger] first[x] < sub.len(),
        first.len() == if sub.len() < 100000 {
            sub.len()
        } else {
            100000
        },
        made.len() == first.len(),
        forall|i: int, c: Text|
            0 <= i < made.len() && c != "$k0"@ ==> #[trigger] value_at(made[i].row, c) is Missing,
        forall|i: int|
            0 <= i < made.len() ==> key_read(#[trigger] made[i].row) == key_of(
                g,
                t,
                by,
                sub[first[i]].row,
            ),
        one_each(made, right),
    ensures
        right_side(g, t, by, sub, first, right),
{
    hide(key_read);
    hide(key_of);
    assert forall|r: int| 0 <= r < right.len() implies {
        &&& forall|c: Text|
            c != "$k0"@ ==> #[trigger] value_at((#[trigger] right[r]).row, c) is Missing
        &&& !(key_read(right[r].row) is Missing)
        &&& exists|x: int|
            0 <= x < first.len() && key_read(right[r].row) == key_of(
                g,
                t,
                by,
                sub[#[trigger] first[x]].row,
            )
    } by {
        assert(came_from(made, right, r));
        let i = choose|i: int|
            0 <= i < made.len() && right[r] == #[trigger] made[i] && !(key_read(
                made[i].row,
            ) is Missing);
        assert(key_read(made[i].row) == key_of(g, t, by, sub[first[i]].row));
    }
    assert forall|x: int|
        0 <= x < first.len() && !(key_of(
            g,
            t,
            by,
            sub[#[trigger] first[x]].row,
        ) is Missing) implies exists|r: int|
        0 <= r < right.len() && key(key_read((#[trigger] right[r]).row)) == key(
            key_of(g, t, by, sub[first[x]].row),
        ) by {
        assert(key_read(made[x].row) == key_of(g, t, by, sub[first[x]].row));
        assert(stands_for(made, right, x));
    }
}

/// The stage of an inner join of one field.
pub open spec fn inner_stage(query: Text, sub: Stage, field_: Text, by: Text) -> Stage {
    joined(
        searched(query, first_layout()),
        sub,
        seq![field_],
        seq![by],
        Seq::empty(),
        1,
        100000,
        false,
        false,
    )
}

/// What the module's `join` node says.
#[verifier::spinoff_prover]
proof fn lemma_pair_node(
    b: formal::Json,
    left: formal::Json,
    right: formal::Json,
    main_key: Term,
    held: Term,
    w: World,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        is_node(
            b,
            "join"@,
            seq![
                ("kind"@, JoinKind::Inner.formal()),
                ("left"@, left),
                ("right"@, right),
                ("on"@, each_equal(seq![(main_key, held)])),
                ("missing_key"@, MissingKey::Drop.formal()),
            ],
        ),
    ensures
        p matches means::Plan::Join {
            kind,
            left: l,
            right: r,
            on,
            missing,
            list,
            condition,
            names,
            ..
        } && kind == Kinds::Inner && says_plan(left, *l) && says_plan(right, *r) && on.len() == 1
            && says_term(main_key.formal(), on[0].0) && says_term(held.formal(), on[0].1)
            && missing_is(w, missing, Missing::Drop) && taken(w.env, list) is Whole
            && condition is None && names == Map::<Text, Text>::empty(),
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
        ("kind"@, JoinKind::Inner.formal()),
        ("left"@, left),
        ("right"@, right),
        ("on"@, each_equal(seq![(main_key, held)])),
        ("missing_key"@, MissingKey::Drop.formal()),
    ];
    lemma_node(b, "join"@, members);
    assert(members[0].0 == "kind"@ && members[1].0 == "left"@ && members[2].0 == "right"@
        && members[3].0 == "on"@ && members[4].0 == "missing_key"@);
    lemma_join_says(b, p);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "where"@) is None);
    assert(get(b, "names"@) is None);
    assert(p->Join_kind == Kinds::Inner) by {
        Kinds::Inner.lemma_reads();
    }
    if let Some(c) = p->Join_missing {
        lemma_set(Missing::Drop, c);
    }
    let pairs = each_equal(seq![(main_key, held)]);
    assert(pairs->List_0.len() == 1);
    assert(pairs->List_0[0] == equal((main_key, held)));
}

/// What the `join` node gives of its two sides is their pairs by these keys.
#[verifier::spinoff_prover]
proof fn lemma_join_table(
    w: World,
    p: means::Plan,
    at: Scope,
    names: Names,
    s: Shape,
    field_: Text,
    main_key: Term,
    held: Term,
    a: Table,
    b: Table,
)
    requires
        has_plans(w, names),
        p matches means::Plan::Join {
            kind,
            left,
            right,
            on,
            missing,
            list,
            condition,
            names: n,
            ..
        } && kind == Kinds::Inner && on.len() == 1 && says_term(main_key.formal(), on[0].0)
            && says_term(held.formal(), on[0].1) && missing_is(w, missing, Missing::Drop) && taken(
            w.env,
            list,
        ) is Whole && condition is None && n == Map::<Text, Text>::empty() && table(
            w,
            *left,
            at.part(0),
        ) == Ok::<Table, Stop>(a) && table(w, *right, at.part(1)) == Ok::<Table, Stop>(b),
        forall|x: means::Term| #[trigger]
            says_term(held.formal(), x) ==> x == means::Term::Field("$k0"@, None),
        super::worth_there(names, s.query, s.cols, main_key, key_says(field_)),
        forall|i: int| 0 <= i < a.len() ==> sound(ground(w), s.query, s.cols, #[trigger] a[i].row),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(
            pairs_of(
                Missing::Drop,
                a,
                b,
                |r: Record| seq![key_of(ground(w), s, field_, r)],
                |r: Record| seq![key_read(r)],
                taken(w.env, p->Join_clash),
            ),
        ),
{
    hide(sound);
    hide(field);
    hide(asked);
    hide(cast);
    let g = ground(w);
    let on = p->Join_on;
    let lv = |r: Record| seq![key_of(g, s, field_, r)];
    let rv = |r: Record| seq![key_read(r)];
    let good_left = |r: Record| sound(g, s.query, s.cols, r);
    let good_right = |r: Record| true;
    assert forall|here: Scope, k: int|
        within(here, at) && good_left(here.row) && 0 <= k < on.len() implies #[trigger] gives(
        w,
        on[k].0,
        here,
        lv(here.row)[k],
    ) by {
        lemma_there(w, names, s.query, s.cols, main_key, field_, here);
    }
    assert forall|here: Scope, k: int|
        within(here, at) && good_right(here.row) && 0 <= k < on.len() implies #[trigger] gives(
        w,
        on[k].1,
        here,
        rv(here.row)[k],
    ) by {
        lemma_plain_gives(w, on[k].1, here, key_read(here.row));
    }
    lemma_join_pairs(w, p, at, Missing::Drop, lv, rv, good_left, good_right);
}

/// The `join` node over the rows of the query and one row of each key of the subquery
/// is the stage of an inner join by that field.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_inner_join(
    b_join: formal::Json,
    j: formal::Json,
    j_main: formal::Json,
    j_sub: formal::Json,
    b_first: formal::Json,
    j_first: formal::Json,
    j_set: formal::Json,
    b_one: formal::Json,
    j_one: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    t: Shape,
    sub_may: May,
    sub: Stage,
    field_: Text,
    by: Text,
    main_key: Term,
    other: Term,
    of: Seq<(String, Term)>,
    held: Term,
    order: Order,
)
    requires
        flows(j_main, names, s, may),
        flows(j_sub, names, t, sub_may),
        field_.len() > 0,
        by.len() > 0,
        forall|g: Ground, a: Record, b: Record| #[trigger] (s.by)(g, a, b),
        forall|g: Ground, a: Record, b: Record|
            #![trigger (s.also)(g, a), (s.also)(g, b)]
            (s.also)(g, a) && (forall|c: Text|
                c != "$k0"@ ==> value_at(b, c) == #[trigger] value_at(a, c)) ==> (s.also)(g, b),
        forall|g: Ground, read: Events| #[trigger]
            sub_may(g, read) ==> exists|source: Events, result: Events|
                #![trigger sub(g, source, result)]
                searched(s.query, first_layout())(g, source) && sub(g, source, result) && all_alike(
                    result,
                    read,
                ),
        nodes_of_right(b_first, j_first, j_sub, j_set, b_one, j_one, of, held, order),
        forall|x: means::Term| #[trigger]
            says_term(other.formal(), x) ==> x == means::Term::Field("$k0"@, None),
        super::worth_there(names, t.query, t.cols, of[0].1, key_says(by)),
        super::worth_there(names, s.query, s.cols, main_key, key_says(field_)),
        forall|p: means::Plan| #[trigger] says_plan(j, p) ==> says_plan(b_join, p),
        is_node(
            b_join,
            "join"@,
            seq![
                ("kind"@, JoinKind::Inner.formal()),
                ("left"@, j_main),
                ("right"@, j_one),
                ("on"@, each_equal(seq![(main_key, other)])),
                ("missing_key"@, MissingKey::Drop.formal()),
            ],
        ),
    ensures
        flows(j, names, s, behind(may, inner_stage(s.query, sub, field_, by))),
{
    hide(sits);
    hide(joined);
    hide(sound);
    let stage = inner_stage(s.query, sub, field_, by);
    let last = |g: Ground, rows: Table| sits(g, s, behind(may, stage), rows);
    let main_sat = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert(table_of(j_main, names, main_sat)) by {
        reveal(table_of);
    }
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert(says_plan(b_join, p));
        lemma_pair_node(b_join, j_main, j_one, main_key, other, w, p);
        let (left, right) = (*p->Join_left, *p->Join_right);
        let (on, clash) = (p->Join_on, p->Join_clash);
        lemma_table_of(w, j_main, left, at.part(0), names, main_sat);
        let a = table(w, left, at.part(0))->Ok_0;
        let (under, first, b) = lemma_right(
            w,
            j_sub,
            b_first,
            j_first,
            j_set,
            b_one,
            j_one,
            names,
            t,
            sub_may,
            by,
            of,
            held,
            order,
            right,
            at.part(1),
        );

        assert forall|i: int| 0 <= i < a.len() implies sound(
            g,
            s.query,
            s.cols,
            #[trigger] a[i].row,
        ) by {
            lemma_sound_row(g, s, may, a, i);
        }
        let lv = |r: Record| seq![key_of(g, s, field_, r)];
        let rv = |r: Record| seq![key_read(r)];
        lemma_join_table(w, p, at, names, s, field_, main_key, other, a, b);
        let way = taken(w.env, clash);
        let out = pairs_of(Missing::Drop, a, b, lv, rv, way);
        assert(table(w, p, at) == Ok::<Table, Stop>(out));
        lemma_joined_sits(g, s, may, t, sub_may, sub, field_, by, a, under, first, b, lv, rv, way);
    }
    reveal(table_of);
}

/// Whether a row of the query has a row of the right side with its key.
pub open spec fn has_one(
    a: Table,
    b: Table,
    lv: spec_fn(Record) -> Seq<Value>,
    rv: spec_fn(Record) -> Seq<Value>,
) -> spec_fn(int) -> bool {
    |i: int|
        exists|r: int|
            0 <= r < b.len() && is_pair(Missing::Drop, lv(a[i].row), rv((#[trigger] b[r]).row))
}

/// The pairs are the rows of the query that have one, each as the event it was.
#[verifier::spinoff_prover]
proof fn lemma_paired(
    g: Ground,
    s: Shape,
    may: May,
    a: Table,
    b: Table,
    lv: spec_fn(Record) -> Seq<Value>,
    rv: spec_fn(Record) -> Seq<Value>,
    way: Clash,
) -> (out: Table)
    requires
        sits(g, s, may, a),
        forall|r: int, c: Text|
            0 <= r < b.len() && c != "$k0"@ ==> #[trigger] value_at(b[r].row, c) is Missing,
        forall|x: int, y: int|
            0 <= x < y < b.len() ==> key(key_read((#[trigger] b[x]).row)) != key(
                key_read((#[trigger] b[y]).row),
            ),
        forall|r: Record| #[trigger] rv(r) == seq![key_read(r)],
        forall|g: Ground, x: Record, y: Record|
            #![trigger (s.also)(g, x), (s.also)(g, y)]
            (s.also)(g, x) && (forall|c: Text|
                c != "$k0"@ ==> value_at(y, c) == #[trigger] value_at(x, c)) ==> (s.also)(g, y),
    ensures
        out == pairs_of(Missing::Drop, a, b, lv, rv, way),
        out.len() == places(a.len(), has_one(a, b, lv, rv)).len(),
        forall|m: int|
            0 <= m < out.len() ==> 0 <= #[trigger] places(a.len(), has_one(a, b, lv, rv))[m]
                < a.len(),
        forall|m: int|
            0 <= m < out.len() ==> fit(g, s, (#[trigger] out[m]).row) && alike(
                event_of(g, s.query, s.cols, a[places(a.len(), has_one(a, b, lv, rv))[m]].row),
                event_of(g, s.query, s.cols, out[m].row),
            ),
{
    hide(sound);
    let out = pairs_of(Missing::Drop, a, b, lv, rv, way);
    let has = has_one(a, b, lv, rv);
    let found = |i: int|
        choose|r: int|
            0 <= r < b.len() && is_pair(Missing::Drop, lv(a[i].row), rv((#[trigger] b[r]).row));
    let pair = |i: int|
        Tuple {
            row: opentide_semantics::nodes::paired(a[i].row, b[found(i)].row, way),
            behind: a[i].behind.union(b[found(i)].behind),
        };
    let parts = Seq::new(a.len(), |i: int| pairs_for(Missing::Drop, a[i], b, lv, rv, way));
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] parts[i] == if has(i) {
        seq![pair(i)]
    } else {
        Seq::<Tuple>::empty()
    } by {
        let meets = |x: Tuple| is_pair(Missing::Drop, lv(a[i].row), rv(x.row));
        let met = |row: Record| is_pair(Missing::Drop, lv(a[i].row), rv(row));
        assert(crate::told::kept(b, met) =~= b.filter(meets)) by {
            assert((|x: Tuple| met(x.row)) =~= meets);
        }
        assert forall|x: int, y: int| 0 <= x < y < b.len() && meets(b[x]) implies !meets(b[y]) by {
            if meets(b[y]) {
                assert(rv(b[x].row) == seq![key_read(b[x].row)]);
                assert(rv(b[y].row) == seq![key_read(b[y].row)]);
                assert(as_keys(rv(b[x].row))[0] == key(key_read(b[x].row)));
                assert(as_keys(rv(b[y].row))[0] == key(key_read(b[y].row)));
            }
        }
        lemma_at_most_one(b, meets);
        if has(i) {
            assert(meets(b[found(i)]));
        } else {
            assert forall|r: int| 0 <= r < b.len() implies !meets(#[trigger] b[r]) by {}
        }
        assert(parts[i] =~= if has(i) {
            seq![pair(i)]
        } else {
            Seq::<Tuple>::empty()
        });
    }
    lemma_some(parts, has, pair);
    let at = places(a.len(), has);
    assert(out == at.map_values(pair));
    assert forall|m: int| 0 <= m < out.len() implies fit(g, s, (#[trigger] out[m]).row) && alike(
        event_of(g, s.query, s.cols, a[at[m]].row),
        event_of(g, s.query, s.cols, out[m].row),
    ) by {
        let i = at[m];
        let r = found(i);
        assert(has(i));
        let (x, y) = (a[i].row, out[m].row);
        assert forall|c: Text| c != "$k0"@ implies value_at(y, c) == #[trigger] value_at(x, c) by {
            lemma_pair_columns(x, b[r].row, way, c);
            assert(value_at(b[r].row, c) is Missing);
        }
        lemma_row_stays(g, s, may, a, i, y);
    }
    out
}

/// A row of a flow with another column of the key is one of the flow, and the same event.
#[verifier::spinoff_prover]
proof fn lemma_row_stays(g: Ground, s: Shape, may: May, a: Table, i: int, y: Record)
    requires
        sits(g, s, may, a),
        0 <= i < a.len(),
        forall|c: Text| c != "$k0"@ ==> value_at(y, c) == #[trigger] value_at(a[i].row, c),
        forall|g: Ground, x: Record, y: Record|
            #![trigger (s.also)(g, x), (s.also)(g, y)]
            (s.also)(g, x) && (forall|c: Text|
                c != "$k0"@ ==> value_at(y, c) == #[trigger] value_at(x, c)) ==> (s.also)(g, y),
    ensures
        fit(g, s, y),
        alike(event_of(g, s.query, s.cols, a[i].row), event_of(g, s.query, s.cols, y)),
{
    hide(sound);
    let x = a[i].row;
    assert(fit(g, s, x));
    reveal_strlit("$k0");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    assert(sets(x, y, Seq::empty(), Seq::empty())) by {
        assert(super::layouts::columns_of(Seq::<(Text, bool)>::empty()) =~= Seq::<Text>::empty());
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(y, c)
            == value_at(x, c) by {
            assert(c != "$k0"@);
            assert(value_at(y, c) == value_at(x, c));
        }
    }
    lemma_unmade(g, s.query, s.cols, x, y);
    assert((s.also)(g, x) && (s.also)(g, y));
}

/// The first rows of what the subquery gives, as events.
#[verifier::spinoff_prover]
proof fn lemma_sub_rows(
    g: Ground,
    query: Text,
    t: Shape,
    sub_may: May,
    sub: Stage,
    by: Text,
    under: Table,
    first: Seq<int>,
) -> (r: (Events, Events, Events))
    requires
        sits(g, t, sub_may, under),
        by.len() > 0,
        first.no_duplicates(),
        forall|x: int| 0 <= x < first.len() ==> 0 <= #[trigger] first[x] < under.len(),
        first.len() == if under.len() < 100000 {
            under.len()
        } else {
            100000
        },
        forall|g: Ground, read: Events| #[trigger]
            sub_may(g, read) ==> exists|source: Events, result: Events|
                #![trigger sub(g, source, result)]
                searched(query, first_layout())(g, source) && sub(g, source, result) && all_alike(
                    result,
                    read,
                ),
    ensures
        searched(query, first_layout())(g, r.0),
        sub(g, r.0, r.1),
        within_limit(r.1, 100000, r.2),
        r.2.len() == first.len(),
        forall|k: int|
            0 <= k < first.len() ==> one_string((#[trigger] r.2[k])(by)) && key_of(
                g,
                t,
                by,
                under[first[k]].row,
            ) == cast(r.2[k](by), Kind::Str, None, Fraction::Cut),
{
    hide(sound);
    let turn = choose|turn: Seq<int>| #[trigger] in_turn(g, t.by, under, turn);
    let read = arranged(events(g, t, under), turn);
    assert(sub_may(g, read));
    let (source, result) = choose|source: Events, result: Events|
        #![trigger sub(g, source, result)]
        searched(query, first_layout())(g, source) && sub(g, source, result) && all_alike(
            result,
            read,
        );
    assert(is_order(turn, under.len()));
    let place = first.map_values(|x: int| turn.index_of(x));
    assert forall|k: int| 0 <= k < first.len() implies 0 <= #[trigger] place[k] < turn.len()
        && turn[place[k]] == first[k] by {
        lemma_holds_all(turn, under.len(), first[k]);
    }
    let rows = place.map_values(|p: int| result[p]);
    assert(takes(place, result.len(), |j: int| true, no_better(), 100000)) by {
        assert forall|x: int, y: int| 0 <= x < y < place.len() implies #[trigger] place[x]
            != #[trigger] place[y] by {
            assert(turn[place[x]] == first[x] && turn[place[y]] == first[y]);
        }
        assert forall|j: int| 0 <= j < result.len() && !place.contains(j) implies place.len()
            == 100000 by {
            if under.len() < 100000 {
                let x = turn[j];
                lemma_holds_all(first, under.len(), x);
                let k = first.index_of(x);
                assert(place[k] == j) by {
                    assert(turn[place[k]] == turn[j]);
                }
                assert(place.contains(place[k]));
            }
        }
    }
    assert(within_limit(result, 100000, rows)) by {
        assert(rows =~= place.map_values(|j: int| result[j]));
    }
    assert forall|k: int| 0 <= k < first.len() implies one_string((#[trigger] rows[k])(by))
        && key_of(g, t, by, under[first[k]].row) == cast(
        rows[k](by),
        Kind::Str,
        None,
        Fraction::Cut,
    ) by {
        let u = under[first[k]].row;
        lemma_sound_row(g, t, sub_may, under, first[k]);
        lemma_field_settled(g, t.query, t.cols, u, by);
        assert(turn[place[k]] == first[k]);
        assert(read[place[k]] == events(g, t, under)[first[k]]);
        assert(alike(result[place[k]], read[place[k]]));
        assert(rows[k] == result[place[k]]);
        assert(rows[k](by) == read[place[k]](by));
    }
    (source, result, rows)
}

/// A row of the query has a row with its key where, and only where, one of the first rows
/// of the subquery has the value of its field.
#[verifier::spinoff_prover]
proof fn lemma_meets(
    g: Ground,
    s: Shape,
    t: Shape,
    field_: Text,
    by: Text,
    x: Record,
    e: Event,
    under: Table,
    first: Seq<int>,
    b: Table,
    rows: Events,
    lv: spec_fn(Record) -> Seq<Value>,
    rv: spec_fn(Record) -> Seq<Value>,
)
    requires
        sound(g, s.query, s.cols, x),
        field_.len() > 0,
        e == event_of(g, s.query, s.cols, x),
        right_side(g, t, by, under, first, b),
        rows.len() == first.len(),
        forall|k: int|
            0 <= k < first.len() ==> one_string((#[trigger] rows[k])(by)) && key_of(
                g,
                t,
                by,
                under[first[k]].row,
            ) == cast(rows[k](by), Kind::Str, None, Fraction::Cut),
        forall|r: Record| #[trigger] lv(r) == seq![key_of(g, s, field_, r)],
        forall|r: Record| #[trigger] rv(r) == seq![key_read(r)],
    ensures
        (exists|r: int|
            0 <= r < b.len() && is_pair(Missing::Drop, lv(x), rv((#[trigger] b[r]).row))) == (
        exists|j: int|
            0 <= j < rows.len() && joins::keys_meet(e, seq![field_], #[trigger] rows[j], seq![by])),
{
    hide(sound);
    lemma_field_settled(g, s.query, s.cols, x, field_);
    let v = e(field_);
    assert(v == field(asked(g, s.query, s.cols, x), field_));
    let l = key_of(g, s, field_, x);
    assert(lv(x) == seq![l]);
    assert(one(l) == l);
    assert(seq![field_][0] == field_ && seq![by][0] == by);
    if exists|r: int| 0 <= r < b.len() && is_pair(Missing::Drop, lv(x), rv((#[trigger] b[r]).row)) {
        let r = choose|r: int|
            0 <= r < b.len() && is_pair(Missing::Drop, lv(x), rv((#[trigger] b[r]).row));
        assert(rv(b[r].row) == seq![key_read(b[r].row)]);
        assert(as_keys(lv(x))[0] == key(l));
        assert(as_keys(rv(b[r].row))[0] == key(key_read(b[r].row)));
        let k = choose|k: int|
            0 <= k < first.len() && key_read(b[r].row) == key_of(
                g,
                t,
                by,
                under[#[trigger] first[k]].row,
            );
        let u = rows[k](by);
        lemma_keys_of_texts(v, u);
        assert(!(l is Missing)) by {
            assert(lv(x)[0] == l);
        }
        assert forall|f: int| 0 <= f < seq![field_].len() implies joins::both_have(
            e(#[trigger] seq![field_][f]),
            rows[k](seq![by][f]),
        ) by {
            assert(seq![field_][f] == field_ && seq![by][f] == by);
        }
        assert(joins::keys_meet(e, seq![field_], rows[k], seq![by]));
    }
    if exists|j: int|
        0 <= j < rows.len() && joins::keys_meet(e, seq![field_], #[trigger] rows[j], seq![by]) {
        let k = choose|j: int|
            0 <= j < rows.len() && joins::keys_meet(e, seq![field_], #[trigger] rows[j], seq![by]);
        assert(joins::both_have(e(seq![field_][0]), rows[k](seq![by][0])));
        let u = rows[k](by);
        lemma_keys_of_texts(v, u);
        let y = under[first[k]].row;
        assert(!(key_of(g, t, by, y) is Missing));
        let r = choose|r: int|
            0 <= r < b.len() && key(key_read((#[trigger] b[r]).row)) == key(
                key_of(g, t, by, under[first[k]].row),
            );
        assert(rv(b[r].row) == seq![key_read(b[r].row)]);
        assert(as_keys(lv(x)) =~= as_keys(rv(b[r].row)));
        assert(!lacks_key(lv(x))) by {
            assert forall|i: int| 0 <= i < lv(x).len() implies !(one(
                #[trigger] lv(x)[i],
            ) is Missing) by {}
        }
        assert(is_pair(Missing::Drop, lv(x), rv(b[r].row)));
    }
}

/// What the meaning's join makes of events of which some have a row is those, in any
/// order.
#[verifier::spinoff_prover]
proof fn lemma_makes(
    before: Events,
    rows: Events,
    field_: Text,
    by: Text,
    has: spec_fn(int) -> bool,
    o: Seq<int>,
) -> (gives: Events)
    requires
        forall|i: int|
            0 <= i < before.len() ==> #[trigger] has(i) == (exists|j: int|
                0 <= j < rows.len() && joins::keys_meet(
                    before[i],
                    seq![field_],
                    #[trigger] rows[j],
                    seq![by],
                )),
        is_order(o, places(before.len(), has).len()),
    ensures
        gives.len() == o.len(),
        forall|m: int|
            0 <= m < o.len() ==> #[trigger] gives[m] == before[places(before.len(), has)[o[m]]],
        each_makes(
            before,
            |e: Event, made: Events|
                joins::join_event(rows, seq![field_], seq![by], Seq::empty(), 1, false, e, made),
            gives,
        ),
{
    let made = Seq::new(
        before.len(),
        |i: int|
            if has(i) {
                seq![before[i]]
            } else {
                Seq::<Event>::empty()
            },
    );
    let kept = |i: int| before[i];
    lemma_some(made, has, kept);
    let at = places(before.len(), has);
    let flat = made.flatten();
    assert(flat == at.map_values(kept));
    let gives = o.map_values(|m: int| flat[m]);
    assert(in_any_order(flat, gives)) by {
        assert(is_order(o, flat.len()));
        assert(gives =~= o.map_values(|i: int| flat[i]));
    }
    assert forall|i: int| 0 <= i < before.len() implies joins::join_event(
        rows,
        seq![field_],
        seq![by],
        Seq::empty(),
        1,
        false,
        before[i],
        #[trigger] made[i],
    ) by {
        let e = before[i];
        let meets = |j: int| joins::keys_meet(e, seq![field_], rows[j], seq![by]);
        let one_at = if has(i) {
            seq![choose|j: int| 0 <= j < rows.len() && #[trigger] meets(j)]
        } else {
            Seq::<int>::empty()
        };
        if has(i) {
            let j = choose|j: int|
                0 <= j < rows.len() && joins::keys_meet(
                    e,
                    seq![field_],
                    #[trigger] rows[j],
                    seq![by],
                );
            assert(meets(j));
        } else {
            assert forall|j: int| 0 <= j < rows.len() implies !#[trigger] meets(j) by {
                assert(!joins::keys_meet(e, seq![field_], rows[j], seq![by]));
            }
        }
        assert(takes(
            one_at,
            rows.len(),
            |j: int| joins::keys_meet(e, seq![field_], rows[j], seq![by]),
            no_better(),
            1,
        )) by {
            if has(i) {
                assert(meets(one_at[0]));
            }
        }
        if has(i) {
            assert(joins::joined(e, rows[one_at[0]], Seq::empty()) =~= e);
            assert(made[i] =~= one_at.map_values(|j: int| joins::joined(e, rows[j], Seq::empty())));
        } else {
            assert(made[i] =~= Seq::<Event>::empty());
        }
    }
    gives
}

/// The stage gives what the witnesses say it does.
proof fn lemma_stage(
    g: Ground,
    query: Text,
    sub: Stage,
    field_: Text,
    by: Text,
    before: Events,
    source: Events,
    result: Events,
    rows: Events,
    after: Events,
)
    requires
        searched(query, first_layout())(g, source),
        sub(g, source, result),
        within_limit(result, 100000, rows),
        each_makes(
            before,
            |e: Event, made: Events|
                joins::join_event(rows, seq![field_], seq![by], Seq::empty(), 1, false, e, made),
            after,
        ),
    ensures
        inner_stage(query, sub, field_, by)(g, before, after),
{
    let under = |x: Events, y: Events| sub(g, x, y);
    assert(under(source, result));
    assert(joins::join(
        rows_asked(g),
        before,
        source,
        under,
        seq![field_],
        seq![by],
        Seq::empty(),
        1,
        100000,
        false,
        after,
    ));
}

/// The pairs of the rows of the query with one row of each key are what the stage gives.
#[verifier::spinoff_prover]
proof fn lemma_joined_sits(
    g: Ground,
    s: Shape,
    may: May,
    t: Shape,
    sub_may: May,
    sub: Stage,
    field_: Text,
    by: Text,
    a: Table,
    under: Table,
    first: Seq<int>,
    b: Table,
    lv: spec_fn(Record) -> Seq<Value>,
    rv: spec_fn(Record) -> Seq<Value>,
    way: Clash,
)
    requires
        sits(g, s, may, a),
        sits(g, t, sub_may, under),
        right_side(g, t, by, under, first, b),
        field_.len() > 0,
        by.len() > 0,
        forall|r: Record| #[trigger] lv(r) == seq![key_of(g, s, field_, r)],
        forall|r: Record| #[trigger] rv(r) == seq![key_read(r)],
        forall|g: Ground, x: Record, y: Record| #[trigger] (s.by)(g, x, y),
        forall|g: Ground, x: Record, y: Record|
            #![trigger (s.also)(g, x), (s.also)(g, y)]
            (s.also)(g, x) && (forall|c: Text|
                c != "$k0"@ ==> value_at(y, c) == #[trigger] value_at(x, c)) ==> (s.also)(g, y),
        forall|g: Ground, read: Events| #[trigger]
            sub_may(g, read) ==> exists|source: Events, result: Events|
                #![trigger sub(g, source, result)]
                searched(s.query, first_layout())(g, source) && sub(g, source, result) && all_alike(
                    result,
                    read,
                ),
    ensures
        sits(
            g,
            s,
            behind(may, inner_stage(s.query, sub, field_, by)),
            pairs_of(Missing::Drop, a, b, lv, rv, way),
        ),
{
    hide(joined);
    hide(sound);
    hide(right_side);
    let stage = inner_stage(s.query, sub, field_, by);
    lemma_side_facts(g, t, by, under, first, b);
    let out = lemma_paired(g, s, may, a, b, lv, rv, way);
    let has = has_one(a, b, lv, rv);
    let at = places(a.len(), has);
    let before = events(g, s, a);
    let same = Seq::new(a.len(), |i: int| i);
    assert(in_turn(g, s.by, a, same));
    assert(arranged(before, same) =~= before);
    assert(may(g, before)) by {
        reveal(sits);
    }
    let (source, result, rows) = lemma_sub_rows(g, s.query, t, sub_may, sub, by, under, first);
    assert forall|i: int| 0 <= i < before.len() implies #[trigger] has(i) == (exists|j: int|
        0 <= j < rows.len() && joins::keys_meet(
            before[i],
            seq![field_],
            #[trigger] rows[j],
            seq![by],
        )) by {
        lemma_sound_row(g, s, may, a, i);
        lemma_meets(g, s, t, field_, by, a[i].row, before[i], under, first, b, rows, lv, rv);
    }
    let order = Seq::new(out.len(), |i: int| i);
    assert(in_turn(g, s.by, out, order));
    assert forall|o: Seq<int>| #[trigger] in_turn(g, s.by, out, o) implies behind(may, stage)(
        g,
        arranged(events(g, s, out), o),
    ) by {
        let gives = lemma_makes(before, rows, field_, by, has, o);
        lemma_stage(g, s.query, sub, field_, by, before, source, result, rows, gives);
        assert(all_alike(gives, arranged(events(g, s, out), o))) by {
            assert forall|m: int| 0 <= m < gives.len() implies alike(
                #[trigger] gives[m],
                arranged(events(g, s, out), o)[m],
            ) by {
                let k = o[m];
                assert(gives[m] == before[at[k]]);
                assert(fit(g, s, out[k].row));
            }
        }
        assert(may(g, before) && stage(g, before, gives));
    }
}

proof fn lemma_side_facts(g: Ground, t: Shape, by: Text, under: Table, first: Seq<int>, b: Table)
    requires
        right_side(g, t, by, under, first, b),
    ensures
        first.no_duplicates(),
        forall|x: int| 0 <= x < first.len() ==> 0 <= #[trigger] first[x] < under.len(),
        first.len() == if under.len() < 100000 {
            under.len()
        } else {
            100000
        },
        forall|r: int, c: Text|
            0 <= r < b.len() && c != "$k0"@ ==> #[trigger] value_at(b[r].row, c) is Missing,
        forall|x: int, y: int|
            0 <= x < y < b.len() ==> key(key_read((#[trigger] b[x]).row)) != key(
                key_read((#[trigger] b[y]).row),
            ),
{
    assert forall|r: int, c: Text| 0 <= r < b.len() && c != "$k0"@ implies #[trigger] value_at(
        b[r].row,
        c,
    ) is Missing by {
        let row = b[r];
    }
}

/// An order has each number below its length.
proof fn lemma_holds_all(of: Seq<int>, n: nat, x: int)
    requires
        of.no_duplicates(),
        of.len() == n,
        forall|i: int| 0 <= i < of.len() ==> 0 <= #[trigger] of[i] < n,
        0 <= x < n,
    ensures
        of.contains(x),
{
    let numbers = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    of.unique_seq_to_set();
    assert(of.to_set().subset_of(numbers)) by {
        assert forall|y: int| of.to_set().contains(y) implies numbers.contains(y) by {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == y;
        }
    }
    vstd::set_lib::lemma_subset_equality(of.to_set(), numbers);
    assert(numbers.contains(x));
    assert(of.to_set().contains(x));
}

/// Of some where no two are, at most one passes.
proof fn lemma_at_most_one<A>(of: Seq<A>, meets: spec_fn(A) -> bool)
    requires
        forall|x: int, y: int| 0 <= x < y < of.len() && meets(of[x]) ==> !meets(of[y]),
    ensures
        forall|r: int|
            0 <= r < of.len() && #[trigger] meets(of[r]) ==> of.filter(meets) == seq![of[r]],
        (forall|r: int| 0 <= r < of.len() ==> !meets(#[trigger] of[r])) ==> of.filter(meets)
            == Seq::<A>::empty(),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|x: int, y: int| 0 <= x < y < rest.len() && meets(rest[x]) implies !meets(
            rest[y],
        ) by {
            assert(rest[x] == of[x] && rest[y] == of[y]);
        }
        lemma_at_most_one(rest, meets);
        let n = of.len() - 1;
        assert forall|r: int| 0 <= r < of.len() && #[trigger] meets(of[r]) implies of.filter(meets)
            == seq![of[r]] by {
            if r < n {
                assert(rest[r] == of[r]);
                assert(!meets(of[n]));
                assert(of.filter(meets) =~= seq![of[r]]);
            } else {
                assert forall|q: int| 0 <= q < rest.len() implies !meets(#[trigger] rest[q]) by {
                    assert(rest[q] == of[q]);
                }
                assert(of.filter(meets) =~= seq![of[r]]);
            }
        }
        if forall|r: int| 0 <= r < of.len() ==> !meets(#[trigger] of[r]) {
            assert forall|q: int| 0 <= q < rest.len() implies !meets(#[trigger] rest[q]) by {
                assert(rest[q] == of[q]);
            }
            assert(!meets(of[n]));
            assert(of.filter(meets) =~= Seq::<A>::empty());
        }
    } else {
        assert(of.filter(meets) =~= Seq::<A>::empty());
    }
}

/// A row that differs from another only in columns of the module's own that no field
/// reads is as sound, and the same event.
proof fn lemma_unmade(g: Ground, query: Text, cols: Layout, row: Record, new: Record)
    requires
        sound(g, query, cols, row),
        sets(row, new, Seq::empty(), Seq::empty()),
    ensures
        sound(g, query, cols, new),
        alike(event_of(g, query, cols, row), event_of(g, query, cols, new)),
{
    let none = Seq::<(Text, bool)>::empty();
    let values = Seq::<Value>::empty();
    lemma_fields_set(g, query, cols, row, new, none, values);
    assert(sets_in(cols, none) == cols);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, cols, new);
    assert forall|n: Text| n.len() > 0 implies #[trigger] x(n) == #[trigger] y(n) by {
        assert(super::layouts::columns_of(none) =~= Seq::<Text>::empty());
        lemma_last(super::layouts::columns_of(none), column_of(n));
        assert(y(n) == super::layouts::with_all(x, none, values)(n));
    }
}

/// Two values that are one string each have one key exactly when they are one value, and
/// the text of one is nothing exactly where it is.
pub(in crate::cql) proof fn lemma_keys_of_texts(a: Value, b: Value)
    requires
        one_string(a),
        one_string(b),
    ensures
        (key(cast(a, Kind::Str, None, Fraction::Cut)) == key(
            cast(b, Kind::Str, None, Fraction::Cut),
        )) == stages::same(a, b),
        (cast(a, Kind::Str, None, Fraction::Cut) is Missing) == (a is Missing),
{
    assert(one(a) == a && one(b) == b);
}

} // verus!
