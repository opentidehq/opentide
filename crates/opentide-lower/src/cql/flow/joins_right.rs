//! The rows of the right side of a `join()` of any number of fields: those that
//! [`joins_all`](super::joins_all) says, from the three nodes over the subquery.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::included::{held, lemma_held, lemma_undotted_column};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::there;
#[cfg(verus_keep_ghost)]
use super::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::joins::key_of;
#[cfg(verus_keep_ghost)]
use super::joins_all::{Joining, carries, has_keys, joinable, kept_rows, keyed, mark, one_key};
#[cfg(verus_keep_ghost)]
use super::joins_all::{first_plan, included_says, or_empty, right_plan, sets_right};
#[cfg(verus_keep_ghost)]
use super::layouts::lemma_last;
#[cfg(verus_keep_ghost)]
use super::maps::{last_of, lemma_then_holds, says_map};
#[cfg(verus_keep_ghost)]
use super::{May, Shape, asked, fit, flows, sits, sound, worth_there};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as Part};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::told::groups::{in_a_group, is_grouped, is_some_of, keys_by, keys_in};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{lemma_keep_each_on, lemma_keep_each_tells, lemma_one_key_in, rises};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_on, set_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::windowed::{lemma_filter_once, ones};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};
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
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{KeepTies, ListKey, MissingKey, PastKeep};
use vstd::prelude::*;

verus! {

/// A column of a key is the module's own, has no dot, and is not the mark.
proof fn lemma_keyed(i: int)
    requires
        i >= 0,
    ensures
        own(keyed(i)),
        forall|k: int| 0 <= k < keyed(i).len() ==> #[trigger] keyed(i)[k] != '.',
        keyed(i) != mark(),
{
    reveal_strlit("$hit");
    lemma_held(i, i);
    let (c, h) = (keyed(i), held(i));
    assert(c[0] == '$' && c[1] == 'k');
    assert(mark()[1] == 'h');
    assert forall|k: int| 0 <= k < c.len() implies #[trigger] c[k] != '.' by {
        if k >= 2 {
            assert(h[k] != '.');
            assert(c[k] == h[k]);
        }
    }
}

/// No two keys have one column.
proof fn lemma_keyed_apart(i: int, j: int)
    requires
        i >= 0,
        j >= 0,
        keyed(i) == keyed(j),
    ensures
        i == j,
{
    lemma_held(i, j);
    assert(decimal(i as nat) =~= keyed(i).skip(2));
    assert(decimal(j as nat) =~= keyed(j).skip(2));
    assert(held(i) =~= held(j));
}

/// The names of the columns that are set.
pub open spec fn set_columns(of: Seq<(String, Term)>) -> Seq<Text> {
    Seq::new(of.len(), |i: int| of[i].0@)
}

/// The column set at a place: a key's, an included field's, or the mark.
pub open spec fn column_at(a: Joining, i: int) -> Text {
    if i < a.by.len() {
        keyed(i)
    } else if i < a.by.len() + a.inc.len() {
        column_of(a.inc[i - a.by.len()])
    } else {
        mark()
    }
}

/// The value set at a place, for a row of the subquery.
pub open spec fn value_set(g: Ground, t: Shape, a: Joining, u: Record, i: int) -> Value {
    if i < a.by.len() {
        key_of(g, t, a.by[i], u)
    } else if i < a.by.len() + a.inc.len() {
        or_empty(field(asked(g, t.query, t.cols, u), a.inc[i - a.by.len()]))
    } else {
        Value::Bool(true)
    }
}

/// How many columns are set.
pub open spec fn width(a: Joining) -> int {
    a.by.len() + a.inc.len() + if a.hit {
        1int
    } else {
        0
    }
}

/// No two places set one column.
proof fn lemma_column_once(a: Joining, i: int, j: int)
    requires
        joinable(a),
        0 <= i < width(a),
        0 <= j < width(a),
        column_at(a, i) == column_at(a, j),
    ensures
        i == j,
{
    let (n, m) = (a.by.len() as int, a.inc.len() as int);
    if i < n {
        lemma_keyed(i);
    }
    if j < n {
        lemma_keyed(j);
    }
    reveal_strlit("$hit");
    assert(own(mark()));
    if n <= i < n + m {
        lemma_columns_apart(a.inc[i - n], a.inc[i - n]);
    }
    if n <= j < n + m {
        lemma_columns_apart(a.inc[j - n], a.inc[j - n]);
    }
    if i < n && j < n {
        lemma_keyed_apart(i, j);
    } else if n <= i < n + m && n <= j < n + m {
        lemma_columns_apart(a.inc[i - n], a.inc[j - n]);
        assert(a.inc[i - n] == a.inc[j - n]);
    }
}

/// The names set are those of their places.
proof fn lemma_set_columns(names: Names, t: Shape, a: Joining, of: Seq<(String, Term)>)
    requires
        sets_right(names, t, a, of),
    ensures
        of.len() == width(a),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] set_columns(of)[i] == column_at(a, i),
{
    let (n, m) = (a.by.len() as int, a.inc.len() as int);
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] set_columns(of)[i] == column_at(
        a,
        i,
    ) by {
        if i < n {
            assert(of[i].0@ == keyed(i));
        } else if i < n + m {
            assert(of[a.by.len() + (i - n)].0@ == column_of(a.inc[i - n]));
        } else {
            assert(of[i] == of.last());
        }
    }
}

/// What the term at a place is worth at a row of the flow.
proof fn lemma_term_there(
    w: World,
    names: Names,
    t: Shape,
    a: Joining,
    of: Seq<(String, Term)>,
    here: Scope,
    i: int,
)
    requires
        sets_right(names, t, a, of),
        has_plans(w, names),
        sound(ground(w), t.query, t.cols, here.row),
        0 <= i < of.len(),
    ensures
        worth(w, of[i].1, here, value_set(ground(w), t, a, here.row, i)),
{
    hide(sound);
    hide(field);
    let (n, m) = (a.by.len() as int, a.inc.len() as int);
    let q = asked(ground(w), t.query, t.cols, here.row);
    if i < n {
        assert(of[i].0@ == keyed(i));
        assert(worth(w, of[i].1, here, (super::joins::key_says(a.by[i]))(q)));
    } else if i < n + m {
        let j = i - n;
        assert(of[a.by.len() + j].0@ == column_of(a.inc[j]));
        assert(worth(w, of[i].1, here, (included_says(a.inc[j]))(q)));
    } else {
        assert(of[i] == of.last());
        let yes = |q: super::super::meaning::Asked| Value::Bool(true);
        assert(worth_there(names, t.query, t.cols, of.last().1, yes)) by {
            assert(yes =~= (|q: super::super::meaning::Asked| Value::Bool(true)));
        }
        assert(worth(w, of[i].1, here, yes(q)));
    }
}

/// A row with the values set on it, and nothing else kept, carries its source row.
proof fn lemma_carries(
    g: Ground,
    t: Shape,
    a: Joining,
    u: Record,
    set: Seq<(Text, means::Term)>,
    columns: Seq<Text>,
    values: Seq<Value>,
    r: Record,
)
    requires
        joinable(a),
        set.len() == columns.len() == values.len() == width(a),
        forall|i: int| 0 <= i < columns.len() ==> (#[trigger] set[i]).0 == columns[i],
        forall|i: int| 0 <= i < columns.len() ==> #[trigger] columns[i] == column_at(a, i),
        forall|i: int| 0 <= i < values.len() ==> #[trigger] values[i] == value_set(g, t, a, u, i),
        r == set_on(
            u,
            set,
            Some(means::Naming { names: Seq::empty(), like: Seq::empty() }),
            means::Naming { names: Seq::empty(), like: Seq::empty() },
            values,
        ),
    ensures
        carries(g, t, a, u, r),
{
    hide(value_set);
    hide(column_at);
    let none = Seq::<Text>::empty();
    assert forall|c: Text| #[trigger]
        value_at(r, c) == if last_of(columns, c) >= 0 {
            values[last_of(columns, c)]
        } else {
            Value::Missing
        } by {
        lemma_then_holds(u, set, columns, values, Some(none), none, c);
        lemma_last(columns, c);
    }
    assert forall|i: int| 0 <= i < width(a) implies value_at(r, #[trigger] column_at(a, i))
        == value_set(g, t, a, u, i) by {
        let c = column_at(a, i);
        lemma_last(columns, c);
        assert(columns[i] == c);
        assert(columns.contains(c));
        let j = last_of(columns, c);
        assert(columns[j] == column_at(a, j));
        lemma_column_once(a, i, j);
        assert(values[i] == value_set(g, t, a, u, i));
    }
    assert forall|i: int| 0 <= i < a.by.len() implies value_at(r, #[trigger] keyed(i)) == key_of(
        g,
        t,
        a.by[i],
        u,
    ) by {
        reveal(column_at);
        reveal(value_set);
        assert(value_at(r, column_at(a, i)) == value_set(g, t, a, u, i));
    }
    assert forall|i: int| 0 <= i < a.inc.len() implies value_at(r, column_of(#[trigger] a.inc[i]))
        == or_empty(field(asked(g, t.query, t.cols, u), a.inc[i])) by {
        reveal(column_at);
        reveal(value_set);
        let k = a.by.len() + i;
        assert(value_at(r, column_at(a, k)) == value_set(g, t, a, u, k));
    }
    if a.hit {
        reveal(column_at);
        reveal(value_set);
        let k = width(a) - 1;
        assert(value_at(r, column_at(a, k)) == value_set(g, t, a, u, k));
    }
    assert forall|c: Text|
        (forall|i: int| 0 <= i < a.by.len() ==> c != #[trigger] keyed(i)) && (forall|i: int|
            0 <= i < a.inc.len() ==> c != column_of(#[trigger] a.inc[i])) && !(a.hit && c
            == mark()) implies #[trigger] value_at(r, c) is Missing by {
        lemma_last(columns, c);
        let j = last_of(columns, c);
        if j >= 0 {
            reveal(column_at);
            assert(columns[j] == column_at(a, j));
            if j < a.by.len() {
                assert(c == keyed(j));
            } else if j < a.by.len() + a.inc.len() {
                assert(c == column_of(a.inc[j - a.by.len()]));
            }
        }
    }
}

/// The values set on each row that is read.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_right_set(
    w: World,
    j_first: formal::Json,
    names: Names,
    t: Shape,
    a: Joining,
    of: Seq<(String, Term)>,
    p: means::Plan,
    at: Scope,
    rows: Table,
) -> (made: Table)
    requires
        has_plans(w, names),
        joinable(a),
        says_map(p, j_first, of, Some(Seq::<Text>::empty()), Seq::empty()),
        sets_right(names, t, a, of),
        table(w, *p->Map_input, at.part(0)) == Ok::<Table, Stop>(rows),
        forall|i: int|
            0 <= i < rows.len() ==> sound(ground(w), t.query, t.cols, #[trigger] rows[i].row),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(made),
        made.len() == rows.len(),
        forall|i: int|
            0 <= i < made.len() ==> carries(ground(w), t, a, rows[i].row, #[trigger] made[i].row),
{
    hide(sound);
    hide(carries);
    hide(value_set);
    hide(column_at);
    hide(sets_right);
    let g = ground(w);
    let (set, stay, go) = (p->Map_set, p->Map_keep, p->Map_drop);
    lemma_set_columns(names, t, a, of);
    assert(go == means::Naming { names: Seq::empty(), like: Seq::empty() });
    assert(stay == Some(means::Naming { names: Seq::empty(), like: Seq::empty() }));
    let values = |r: Record| Seq::new(of.len(), |i: int| value_set(g, t, a, r, i));
    let good = |r: Record| sound(g, t.query, t.cols, r);
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] gives(
        w,
        set[k].1,
        here,
        values(here.row)[k],
    ) by {
        lemma_term_there(w, names, t, a, of, here, k);
        assert(says_term(of[k].1.formal(), set[k].1));
    }
    lemma_map_on(w, p, at, values, good);
    let made = rows.map_values(
        |u: Tuple| Tuple { row: set_on(u.row, set, stay, go, values(u.row)), ..u },
    );
    assert forall|i: int| 0 <= i < made.len() implies carries(
        g,
        t,
        a,
        rows[i].row,
        #[trigger] made[i].row,
    ) by {
        let u = rows[i].row;
        let columns = set_columns(of);
        assert forall|k: int| 0 <= k < columns.len() implies (#[trigger] set[k]).0
            == columns[k] by {
            assert(set[k].0 == of[k].0@);
        }
        lemma_carries(g, t, a, u, set, columns, values(u), made[i].row);
    }
    made
}

/// The one part of a sequence of one part is the whole.
proof fn lemma_single(of: Seq<Seq<int>>)
    requires
        of.len() == 1,
    ensures
        of.flatten() == of[0],
{
    let rest = of.drop_first();
    assert(rest =~= Seq::<Seq<int>>::empty());
    assert(rest.flatten() =~= Seq::<int>::empty());
    assert(of.flatten() == of.first() + rest.flatten());
    assert(of.flatten() =~= of[0]);
}

/// Of rows that all are one group, the ones picked are the first of them in number.
#[verifier::spinoff_prover]
proof fn lemma_first_of_all(
    w: World,
    all: means::Keyed,
    sub: Table,
    groups: Seq<Group>,
    picked: Seq<Seq<int>>,
    nothing: spec_fn(Record) -> Seq<Value>,
    limit: nat,
) -> (first: Seq<int>)
    requires
        all.terms.len() == 0,
        all.missing is None,
        all.list == means::Choice::Set(ListKey::Whole),
        forall|r: Record| #[trigger] nothing(r) == Seq::<Value>::empty(),
        is_grouped(sub, keys_by(w.env, all, nothing), groups),
        picked.len() == groups.len(),
        forall|k: int|
            0 <= k < groups.len() ==> is_some_of(#[trigger] picked[k], groups[k].rows, limit),
    ensures
        first == picked.flatten(),
        first.no_duplicates(),
        forall|x: int| 0 <= x < first.len() ==> 0 <= #[trigger] first[x] < sub.len(),
        first.len() == if sub.len() < limit {
            sub.len()
        } else {
            limit
        },
{
    let keys = keys_by(w.env, all, nothing);
    let none = Seq::<Value>::empty();
    assert forall|i: int| 0 <= i < sub.len() implies #[trigger] keys(sub[i].row) == seq![none] by {
        assert(nothing(sub[i].row) == none);
        lemma_one_key_in(none);
        assert(ones(none) =~= none);
    }
    assert forall|g: int| 0 <= g < groups.len() implies as_keys((#[trigger] groups[g]).values)
        == as_keys(none) by {
        let i = groups[g].rows[0];
        assert(groups[g].rows.contains(i));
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
        assert(keys(sub[0].row)[0] == none);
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
            assert forall|i: int| rows.to_set().contains(i) == #[trigger] numbers.contains(i) by {
                assert(rows.contains(i) <==> 0 <= i < sub.len() && crate::told::groups::has_key(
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
        lemma_single(picked);
        let first = picked[0];
        assert(is_some_of(picked[0], rows, limit));
        assert forall|x: int| 0 <= x < first.len() implies 0 <= #[trigger] first[x] < sub.len() by {
            assert(rows.contains(first[x]));
            assert(rows.to_set().contains(first[x]));
        }
        first
    }
}

/// The first rows of the subquery, up to the limit.
#[verifier::spinoff_prover]
proof fn lemma_first(
    w: World,
    j_sub: formal::Json,
    names: Names,
    t: Shape,
    sub_may: May,
    limit: nat,
    p: means::Plan,
    at: Scope,
) -> (r: (Table, Seq<int>))
    requires
        flows(j_sub, names, t, sub_may),
        has_plans(w, names),
        first_plan(p, j_sub, limit),
    ensures
        sits(ground(w), t, sub_may, r.0),
        table(w, p, at) == Ok::<Table, Stop>(those(r.0, r.1)),
        r.1.no_duplicates(),
        forall|x: int| 0 <= x < r.1.len() ==> 0 <= #[trigger] r.1[x] < r.0.len(),
        r.1.len() == if r.0.len() < limit {
            r.0.len()
        } else {
            limit
        },
{
    hide(sits);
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
    let first = lemma_first_of_all(w, all, sub, groups, picked, nothing, limit);
    (sub, first)
}

/// Parts that share nothing, one after another, hold each number once: those of the parts.
proof fn lemma_parts(of: Seq<Seq<int>>)
    requires
        forall|g: int| 0 <= g < of.len() ==> (#[trigger] of[g]).no_duplicates(),
        forall|g: int, h: int, y: int|
            0 <= g < h < of.len() && #[trigger] of[g].contains(y) ==> !#[trigger] of[h].contains(y),
    ensures
        of.flatten().no_duplicates(),
        forall|y: int| #[trigger]
            of.flatten().contains(y) <==> exists|g: int|
                0 <= g < of.len() && (#[trigger] of[g]).contains(y),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.flatten() =~= Seq::<int>::empty());
    } else {
        let (head, rest) = (of.first(), of.drop_first());
        assert forall|g: int| 0 <= g < rest.len() implies (#[trigger] rest[g]) == of[g + 1] by {}
        assert forall|g: int, h: int, y: int|
            0 <= g < h < rest.len() && #[trigger] rest[g].contains(
                y,
            ) implies !#[trigger] rest[h].contains(y) by {
            assert(rest[g] == of[g + 1] && rest[h] == of[h + 1]);
        }
        lemma_parts(rest);
        let tail = rest.flatten();
        let all = of.flatten();
        assert(all == head + tail);
        assert(head == of[0]);
        assert forall|y: int| head.contains(y) implies !tail.contains(y) by {
            if tail.contains(y) {
                let g = choose|g: int| 0 <= g < rest.len() && (#[trigger] rest[g]).contains(y);
                assert(of[g + 1].contains(y));
                assert(of[0].contains(y));
            }
        }
        assert forall|i: int, j: int|
            0 <= i < all.len() && 0 <= j < all.len() && i != j implies all[i] != all[j] by {
            if i < head.len() && j >= head.len() {
                assert(head.contains(all[i]));
                assert(tail[j - head.len()] == all[j]);
                assert(tail.contains(all[j]));
            } else if j < head.len() && i >= head.len() {
                assert(head.contains(all[j]));
                assert(tail[i - head.len()] == all[i]);
                assert(tail.contains(all[i]));
            }
        }
        assert forall|y: int| #[trigger] all.contains(y) implies exists|g: int|
            0 <= g < of.len() && (#[trigger] of[g]).contains(y) by {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == y;
            if i < head.len() {
                assert(of[0].contains(y));
            } else {
                assert(tail[i - head.len()] == y);
                assert(tail.contains(y));
                let g = choose|g: int| 0 <= g < rest.len() && (#[trigger] rest[g]).contains(y);
                assert(of[g + 1].contains(y));
            }
        }
        assert forall|y: int|
            (exists|g: int|
                0 <= g < of.len() && (#[trigger] of[g]).contains(y)) implies all.contains(y) by {
            let g = choose|g: int| 0 <= g < of.len() && (#[trigger] of[g]).contains(y);
            if g == 0 {
                let i = choose|i: int| 0 <= i < head.len() && head[i] == y;
                assert(all[i] == y);
            } else {
                assert(rest[g - 1] == of[g]);
                assert(tail.contains(y));
                let i = choose|i: int| 0 <= i < tail.len() && tail[i] == y;
                assert(all[head.len() + i] == y);
            }
        }
    }
}

/// What is taken of one class: at most `max`, and `max` where one of the class is left out.
proof fn lemma_one_class(
    at: Seq<int>,
    part: Seq<int>,
    class: Seq<int>,
    max: nat,
    alike: spec_fn(int) -> bool,
    x: int,
)
    requires
        at.no_duplicates(),
        class.no_duplicates(),
        class.contains(x),
        is_some_of(part, class, max),
        forall|y: int|
            #![trigger alike(y)]
            #![trigger part.contains(y)]
            (at.contains(y) && alike(y)) == part.contains(y),
    ensures
        at.filter(alike).len() <= max,
        !at.contains(x) ==> at.filter(alike).len() == max,
{
    let of = at.filter(alike);
    lemma_filter_once(at, alike);
    assert(part.no_duplicates());
    assert(of.to_set() =~= part.to_set()) by {
        assert forall|y: int| of.to_set().contains(y) == part.to_set().contains(y) by {
            assert(of.contains(y) <==> at.contains(y) && alike(y));
            assert(at.contains(y) && alike(y) <==> part.contains(y));
        }
    }
    of.unique_seq_to_set();
    part.unique_seq_to_set();
    if !at.contains(x) && part.len() == class.len() {
        class.unique_seq_to_set();
        assert(part.to_set().subset_of(class.to_set())) by {
            assert forall|y: int| part.to_set().contains(y) implies class.to_set().contains(y) by {
                let i = choose|i: int| 0 <= i < part.len() && part[i] == y;
                assert(class.contains(part[i]));
            }
        }
        vstd::set_lib::lemma_subset_equality(part.to_set(), class.to_set());
        assert(part.to_set().contains(x));
        assert(part.contains(x));
    }
}

/// The texts of the keys of a row, as the terms of the second `keep` read them.
pub open spec fn row_key(n: nat) -> spec_fn(Record) -> Seq<Value> {
    |r: Record| Seq::new(n, |i: int| one(column(Value::Map(r), keyed(i))))
}

/// A row that lacks a value of its key has no key, and any other has that one.
proof fn lemma_dropped(n: nat, r: Record)
    ensures
        keys_in(MissingKey::Drop, ListKey::Whole, (row_key(n))(r)) == if lacks((row_key(n))(r)) {
            Seq::<Seq<Value>>::empty()
        } else {
            seq![(row_key(n))(r)]
        },
{
    let v = (row_key(n))(r);
    lemma_one_key_in(v);
    assert(ones(v) =~= v) by {
        assert forall|i: int| 0 <= i < v.len() implies one(#[trigger] v[i]) == v[i] by {
            crate::called::lemma_one_again(column(Value::Map(r), keyed(i)));
        }
    }
    let found = keys_in(MissingKey::Same, ListKey::Whole, v);
    assert(found == seq![v]);
    reveal_with_fuel(Seq::filter, 3);
    assert(found.drop_last() =~= Seq::<Seq<Value>>::empty());
    assert(found.last() == v);
    assert(found.filter(|k: Seq<Value>| !lacks(k)) =~= if lacks(v) {
        Seq::<Seq<Value>>::empty()
    } else {
        found
    });
}

/// What is taken where `vals` is the key of a row and `taken_at` the places of the rows
/// that are kept: none without its key, at most `max` of one key, and `max` of it where
/// one is left out.
pub open spec fn by_classes(
    made: Table,
    vals: spec_fn(Record) -> Seq<Value>,
    max: nat,
    taken_at: Seq<int>,
) -> bool {
    &&& taken_at.no_duplicates()
    &&& forall|r: int|
        0 <= r < taken_at.len() ==> 0 <= #[trigger] taken_at[r] < made.len() && !lacks(
            vals(made[taken_at[r]].row),
        )
    &&& forall|x: int, alike: spec_fn(int) -> bool| #[trigger]
        is_class(made, vals, x, alike) ==> taken_of(max, taken_at, x, alike)
}

/// Whether `alike` picks the rows that have the key of the row at `x`, which has one.
pub open spec fn is_class(
    made: Table,
    vals: spec_fn(Record) -> Seq<Value>,
    x: int,
    alike: spec_fn(int) -> bool,
) -> bool {
    &&& 0 <= x < made.len()
    &&& !lacks(vals(made[x].row))
    &&& forall|y: int|
        0 <= y < made.len() ==> #[trigger] alike(y) == (!lacks(vals(made[y].row)) && as_keys(
            vals(made[y].row),
        ) == as_keys(vals(made[x].row)))
}

/// What is taken of the class of `x`: at most `max`, and `max` where `x` is left out.
pub open spec fn taken_of(
    max: nat,
    taken_at: Seq<int>,
    x: int,
    alike: spec_fn(int) -> bool,
) -> bool {
    &&& taken_at.filter(alike).len() <= max
    &&& !taken_at.contains(x) ==> taken_at.filter(alike).len() == max
}

/// What is picked of each group of rows by their keys.
#[verifier::spinoff_prover]
proof fn lemma_by_classes(
    made: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    vals: spec_fn(Record) -> Seq<Value>,
    max: nat,
    groups: Seq<Group>,
    picked: Seq<Seq<int>>,
)
    requires
        forall|i: int|
            0 <= i < made.len() ==> #[trigger] keys(made[i].row) == if lacks(vals(made[i].row)) {
                Seq::<Seq<Value>>::empty()
            } else {
                seq![vals(made[i].row)]
            },
        is_grouped(made, keys, groups),
        picked.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_some_of(#[trigger] picked[g], groups[g].rows, max),
    ensures
        by_classes(made, vals, max, picked.flatten()),
{
    assert forall|g: int, i: int| 0 <= g < groups.len() implies (#[trigger] groups[g].rows.contains(
        i,
    ) <==> 0 <= i < made.len() && !lacks(vals(made[i].row)) && as_keys(vals(made[i].row))
        == as_keys(groups[g].values)) by {
        if 0 <= i < made.len() {
            let found = keys(made[i].row);
            if !lacks(vals(made[i].row)) {
                assert(found[0] == vals(made[i].row));
            }
        }
    }
    assert forall|g: int| 0 <= g < picked.len() implies (#[trigger] picked[g]).no_duplicates() by {
        assert(is_some_of(picked[g], groups[g].rows, max));
    }
    assert forall|g: int, y: int|
        0 <= g < picked.len() && #[trigger] picked[g].contains(y) implies groups[g].rows.contains(
        y,
    ) by {
        assert(is_some_of(picked[g], groups[g].rows, max));
        let i = choose|i: int| 0 <= i < picked[g].len() && picked[g][i] == y;
        assert(groups[g].rows.contains(picked[g][i]));
    }
    assert forall|g: int, h: int, y: int|
        0 <= g < h < picked.len() && #[trigger] picked[g].contains(
            y,
        ) implies !#[trigger] picked[h].contains(y) by {
        if picked[h].contains(y) {
            assert(groups[g].rows.contains(y));
            assert(groups[h].rows.contains(y));
            assert(as_keys(groups[g].values) != as_keys(groups[h].values));
        }
    }
    lemma_parts(picked);
    let taken_at = picked.flatten();
    assert forall|r: int| 0 <= r < taken_at.len() implies 0 <= #[trigger] taken_at[r] < made.len()
        && !lacks(vals(made[taken_at[r]].row)) by {
        let y = taken_at[r];
        assert(taken_at.contains(y));
        let g = choose|g: int| 0 <= g < picked.len() && (#[trigger] picked[g]).contains(y);
        assert(groups[g].rows.contains(y));
    }
    assert forall|x: int, alike: spec_fn(int) -> bool| #[trigger]
        is_class(made, vals, x, alike) implies taken_of(max, taken_at, x, alike) by {
        assert(keys(made[x].row)[0] == vals(made[x].row));
        assert(in_a_group(groups, keys(made[x].row)[0]));
        let g = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(
                keys(made[x].row)[0],
            );
        let (class, part) = (groups[g].rows, picked[g]);
        assert(class.contains(x));
        assert(class.no_duplicates()) by {
            assert(rises(class));
        }
        assert(is_some_of(part, class, max));
        assert forall|y: int|
            #![trigger alike(y)]
            #![trigger part.contains(y)]
            (taken_at.contains(y) && alike(y)) == part.contains(y) by {
            if part.contains(y) {
                assert(class.contains(y));
                assert(alike(y));
                assert(taken_at.contains(y));
            }
            if taken_at.contains(y) && alike(y) {
                let h = choose|h: int| 0 <= h < picked.len() && (#[trigger] picked[h]).contains(y);
                assert(groups[h].rows.contains(y));
                assert(class.contains(y));
                if h != g {
                    assert(as_keys(groups[g].values) != as_keys(groups[h].values));
                }
            }
        }
        lemma_one_class(taken_at, part, class, max, alike, x);
    }
}

/// The second `keep`: `max` rows of each key, a row without a key dropped.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_max_of_each(
    w: World,
    p: means::Plan,
    at: Scope,
    n: nat,
    max: nat,
    made: Table,
) -> (r: (Seq<int>, Table))
    requires
        p matches means::Plan::Keep { n: most, per, order, ties, past, .. } && most
            == means::Choice::Set(max) && per.terms == Seq::new(
            n,
            |i: int| means::Term::Field(keyed(i), None),
        ) && per.missing == Some(means::Choice::Set(MissingKey::Drop)) && per.list
            == means::Choice::Set(ListKey::Whole) && order == means::Choice::Set(
            Seq::<means::OrderKey>::empty(),
        ) && ties == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(
            PastKeep::Cut,
        ),
        table(w, *p->Keep_input, at.part(0)) == Ok::<Table, Stop>(made),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(r.1),
        r.1 == those(made, r.0),
        by_classes(made, row_key(n), max, r.0),
{
    hide(by_classes);
    hide(is_grouped);
    let (most, per) = (p->Keep_n, p->Keep_per);
    let vals = row_key(n);
    let any = |r: Record| true;
    assert forall|here: Scope, k: int|
        within(here, at) && any(here.row) && 0 <= k < per.terms.len() implies #[trigger] gives(
        w,
        per.terms[k],
        here,
        vals(here.row)[k],
    ) by {
        lemma_plain_gives(w, per.terms[k], here, vals(here.row)[k]);
    }
    lemma_keep_each_on(w, p, at, vals, any);
    let right = table(w, p, at)->Ok_0;
    let (groups, picked) = choose|groups: Seq<Group>, picked: Seq<Seq<int>>|
        #![trigger groups.len(), picked.len()]
        {
            &&& is_grouped(made, keys_by(w.env, per, vals), groups)
            &&& picked.len() == groups.len()
            &&& forall|k: int|
                0 <= k < groups.len() ==> is_some_of(
                    #[trigger] picked[k],
                    groups[k].rows,
                    taken(w.env, most),
                )
            &&& right == those(made, picked.flatten())
        };
    let keys = keys_by(w.env, per, vals);
    assert forall|i: int| 0 <= i < made.len() implies #[trigger] keys(made[i].row) == if lacks(
        vals(made[i].row),
    ) {
        Seq::<Seq<Value>>::empty()
    } else {
        seq![vals(made[i].row)]
    } by {
        lemma_dropped(n, made[i].row);
    }
    lemma_by_classes(made, keys, vals, max, groups, picked);
    (picked.flatten(), right)
}

/// The key that a row made from a row of the subquery is read with is that row's.
proof fn lemma_read_key(g: Ground, t: Shape, a: Joining, u: Record, r: Record)
    requires
        carries(g, t, a, u, r),
    ensures
        (row_key(a.by.len()))(r) =~= Seq::new(a.by.len(), |i: int| key_of(g, t, a.by[i], u)),
        lacks((row_key(a.by.len()))(r)) <==> !has_keys(g, t, a.by, u),
{
    let v = (row_key(a.by.len()))(r);
    assert forall|i: int| 0 <= i < a.by.len() implies #[trigger] v[i] == key_of(
        g,
        t,
        a.by[i],
        u,
    ) by {
        lemma_keyed(i);
        lemma_undotted_column(r, keyed(i));
        assert(value_at(r, keyed(i)) == key_of(g, t, a.by[i], u));
    }
    if lacks(v) {
        let i = choose|i: int| 0 <= i < v.len() && (#[trigger] v[i]) is Missing;
        assert(!there(key_of(g, t, a.by[i], u)));
    }
    if !has_keys(g, t, a.by, u) {
        let i = choose|i: int| 0 <= i < a.by.len() && !there(key_of(g, t, #[trigger] a.by[i], u));
        assert(v[i] is Missing);
    }
}

/// Two rows are read with one key exactly when the rows they are from have one.
proof fn lemma_same_key(g: Ground, t: Shape, by: Seq<Text>, u: Record, v: Record)
    ensures
        (as_keys(Seq::new(by.len(), |i: int| key_of(g, t, by[i], u))) == as_keys(
            Seq::new(by.len(), |i: int| key_of(g, t, by[i], v)),
        )) == one_key(g, t, by, u, v),
{
    let x = Seq::new(by.len(), |i: int| key_of(g, t, by[i], u));
    let y = Seq::new(by.len(), |i: int| key_of(g, t, by[i], v));
    if as_keys(x) == as_keys(y) {
        assert forall|i: int| 0 <= i < by.len() implies key_of(g, t, #[trigger] by[i], u) == key_of(
            g,
            t,
            by[i],
            v,
        ) by {
            assert(as_keys(x)[i] == opentide_semantics::value::key(x[i]));
            assert(as_keys(y)[i] == opentide_semantics::value::key(y[i]));
            lemma_text_key(g, t, by[i], u, v);
        }
    }
    if one_key(g, t, by, u, v) {
        assert forall|i: int| 0 <= i < by.len() implies x[i] == y[i] by {
            assert(key_of(g, t, by[i], u) == key_of(g, t, by[i], v));
        }
        assert(x =~= y);
    }
}

/// The texts of a key are one where their keys are.
proof fn lemma_text_key(g: Ground, t: Shape, by: Text, u: Record, v: Record)
    ensures
        opentide_semantics::value::key(key_of(g, t, by, u)) == opentide_semantics::value::key(
            key_of(g, t, by, v),
        ) ==> key_of(g, t, by, u) == key_of(g, t, by, v),
{
    hide(field);
}

/// The kept places, said of the rows of the subquery.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_kept(
    g: Ground,
    t: Shape,
    a: Joining,
    sub: Table,
    first: Seq<int>,
    made: Table,
    at: Seq<int>,
    right: Table,
)
    requires
        first.no_duplicates(),
        forall|x: int| 0 <= x < first.len() ==> 0 <= #[trigger] first[x] < sub.len(),
        first.len() == if sub.len() < a.limit {
            sub.len()
        } else {
            a.limit
        },
        made.len() == first.len(),
        forall|i: int|
            0 <= i < made.len() ==> carries(g, t, a, sub[first[i]].row, #[trigger] made[i].row),
        right == those(made, at),
        by_classes(made, row_key(a.by.len()), a.max, at),
    ensures
        kept_rows(g, t, a, sub, first, at, right),
{
    hide(carries);
    hide(has_keys);
    hide(one_key);
    hide(key_of);
    hide(row_key);
    let vals = row_key(a.by.len());
    assert forall|i: int| 0 <= i < made.len() implies {
        let u = sub[first[i]].row;
        &&& #[trigger] vals(made[i].row) == Seq::new(a.by.len(), |k: int| key_of(g, t, a.by[k], u))
        &&& lacks(vals(made[i].row)) <==> !has_keys(g, t, a.by, u)
    } by {
        lemma_read_key(g, t, a, sub[first[i]].row, made[i].row);
    }
    assert forall|r: int| 0 <= r < at.len() implies 0 <= #[trigger] at[r] < first.len() && carries(
        g,
        t,
        a,
        sub[first[at[r]]].row,
        right[r].row,
    ) && has_keys(g, t, a.by, sub[first[at[r]]].row) by {
        assert(right[r] == made[at[r]]);
        assert(!lacks(vals(made[at[r]].row)));
    }
    assert forall|x: int|
        0 <= x < first.len() && has_keys(g, t, a.by, sub[#[trigger] first[x]].row) implies {
        let of = at.filter(|y: int| one_key(g, t, a.by, sub[first[x]].row, sub[first[y]].row));
        of.len() <= a.max && (!at.contains(x) ==> of.len() == a.max)
    } by {
        let same = |y: int| one_key(g, t, a.by, sub[first[x]].row, sub[first[y]].row);
        let alike = |y: int|
            !lacks(vals(made[y].row)) && as_keys(vals(made[y].row)) == as_keys(vals(made[x].row));
        assert(!lacks(vals(made[x].row)));
        assert(is_class(made, vals, x, alike));
        assert(taken_of(a.max, at, x, alike));
        assert forall|i: int| 0 <= i < at.len() implies same(#[trigger] at[i]) == alike(at[i]) by {
            let y = at[i];
            assert(!lacks(vals(made[y].row)));
            lemma_same_key(g, t, a.by, sub[first[x]].row, sub[first[y]].row);
            lemma_same_one(g, t, a.by, sub[first[x]].row, sub[first[y]].row);
        }
        lemma_filter_same(at, same, alike);
    }
}

/// Where two rows have one key, and one has each field of it, so has the other.
proof fn lemma_same_one(g: Ground, t: Shape, by: Seq<Text>, u: Record, v: Record)
    ensures
        one_key(g, t, by, u, v) && has_keys(g, t, by, u) ==> has_keys(g, t, by, v),
{
    if one_key(g, t, by, u, v) && has_keys(g, t, by, u) {
        assert forall|i: int| 0 <= i < by.len() implies there(
            key_of(g, t, #[trigger] by[i], v),
        ) by {
            assert(there(key_of(g, t, by[i], u)));
            assert(key_of(g, t, by[i], u) == key_of(g, t, by[i], v));
        }
    }
}

/// Filters that agree on the elements leave the same.
proof fn lemma_filter_same(of: Seq<int>, f: spec_fn(int) -> bool, h: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> f(#[trigger] of[i]) == h(of[i]),
    ensures
        of.filter(f) == of.filter(h),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies f(#[trigger] rest[i]) == h(rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_filter_same(rest, f, h);
        assert(of.last() == of[of.len() - 1]);
    }
}

/// The rows of the right side, from the nodes over the subquery: the subquery's table,
/// the places of its rows that are read, those of the rows that are kept, and the rows.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_right_rows(
    w: World,
    j_sub: formal::Json,
    names: Names,
    t: Shape,
    sub_may: May,
    a: Joining,
    of: Seq<(String, Term)>,
    p: means::Plan,
    at: Scope,
) -> (r: (Table, Seq<int>, Seq<int>, Table))
    requires
        flows(j_sub, names, t, sub_may),
        has_plans(w, names),
        joinable(a),
        right_plan(p, j_sub, a, of),
        sets_right(names, t, a, of),
    ensures
        sits(ground(w), t, sub_may, r.0),
        table(w, p, at) == Ok::<Table, Stop>(r.3),
        kept_rows(ground(w), t, a, r.0, r.1, r.2, r.3),
{
    hide(sits);
    hide(sound);
    hide(carries);
    hide(kept_rows);
    hide(by_classes);
    hide(sets_right);
    let g = ground(w);
    let input = *p->Keep_input;
    let j_first = choose|j_first: formal::Json|
        #![trigger says_map(input, j_first, of, Some(Seq::<Text>::empty()), Seq::empty())]
        says_map(input, j_first, of, Some(Seq::<Text>::empty()), Seq::empty()) && forall|
            q: means::Plan,
        | #[trigger]
            says_plan(j_first, q) ==> first_plan(q, j_sub, a.limit);
    let p_first = *input->Map_input;
    assert(says_plan(j_first, p_first));
    let (sub, first) = lemma_first(
        w,
        j_sub,
        names,
        t,
        sub_may,
        a.limit,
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
    let made = lemma_right_set(w, j_first, names, t, a, of, input, at.part(0), out);
    assert forall|i: int| 0 <= i < made.len() implies carries(
        g,
        t,
        a,
        sub[first[i]].row,
        #[trigger] made[i].row,
    ) by {
        assert(out[i] == sub[first[i]]);
    }
    let (taken_at, right) = lemma_max_of_each(w, p, at, a.by.len(), a.max, made);
    lemma_kept(g, t, a, sub, first, made, taken_at, right);
    (sub, first, taken_at, right)
}

/// Each row of a flow is sound.
proof fn lemma_sound_row(g: Ground, t: Shape, may: May, rows: Table, i: int)
    requires
        sits(g, t, may, rows),
        0 <= i < rows.len(),
    ensures
        sound(g, t.query, t.cols, rows[i].row),
{
    assert(fit(g, t, rows[i].row));
}

} // verus!
