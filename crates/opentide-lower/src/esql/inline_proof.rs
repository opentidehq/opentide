//! What an `INLINE STATS` of which no key is a list gives: the statement that
//! [`Lower::inline_window`](super::expr::Lower::inline_window) owes, and what it asks. Not proved
//! yet: `one_window`, which it calls, is trusted with it, and nothing proved calls either.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5242
use opentide_esql::reading::Stats;
use opentide_semantics::env::{Env, Site, Table, Tuple, is_order};
use opentide_semantics::function::present;
use opentide_semantics::json::Json;
use opentide_semantics::keys::{Group, as_keys};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, in_order, listed, one, over, value_at};
use vstd::prelude::*;

use super::columns_proof::{
    apart, flat, flat_row, known_to, lemma_doubled_one, lemma_over_flat, lemma_sort_own,
    lemma_stored_kinds, lemma_unmarked_names, tidy_row, unmarked,
};
use super::expr::Lower;
use super::fits::cols_of;
use super::meaning::{Columns, stored};
use super::sorted_proof::{Turns, allowed, in_turn, turn_values, turned, ways};
use super::staged::{How, then};
use super::stages::{
    Flow, Told, field_is, group_values, in_any_order, inline_command, key_columns, keyed_row,
    of_its_groups, on, put_all, read_values, reordered, shaped, stats_groups, titles,
};
use super::stats_named::inline::looked::{lemma_based_at, lemma_over_at};
use super::stats_over_proof::{lemma_put_all_at, lemma_rendered_at, reads_alike};
use super::stats_proof::{
    call_in, differs, estimates_ok, is_key, key_values, lemma_field_is, lemma_groups, rendered,
    stats_ready, stats_row_ok,
};
use super::stats_whole::wide::is_of_field;
use super::stats_whole::{covers_stats, quiet_keys};
use super::value::doubled;
use crate::told::applied::{lemma_staying_dropped, less};
use crate::told::groups::each::beside::{is_beside, is_of_groups};
use crate::told::groups::each::is_told;
use crate::told::groups::{counted, has_key, is_grouped, keys_by};
use crate::told::rows::set_on;
use crate::told::rows::stands;
use crate::told::windowed::{lemma_one_key, lemma_whole_ways, ones};
use crate::words::{ListKey, MissingKey};

verus! {

/// Rows that read as those that `inline_command` says of the rows before: the same columns,
/// series and number of rows, and each row reads alike, behind the same events.
pub(super) open spec fn inline_step(t: Told, of: Stats) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        exists|bare: Flow|
            {
                &&& #[trigger] inline_command(t, of.by@, of.gives@, before, bare)
                &&& after.cols == bare.cols
                &&& after.series == bare.series
                &&& after.rows.len() == bare.rows.len()
                &&& forall|i: int|
                    0 <= i < after.rows.len() ==> reads_alike(
                        (#[trigger] after.rows[i]).row,
                        bare.rows[i].row,
                        Seq::empty(),
                    ) && after.rows[i].behind == bare.rows[i].behind
            }
}

/// Held of the engine, where an `INLINE STATS` has a `COUNT_DISTINCT`: it counts the values of
/// a group once and gives each row of the group that number, where a module's `window` takes
/// the estimate of each row at a place of its own. So the place makes no difference.
pub(super) open spec fn counts_once(t: Told, of: Stats) -> bool {
    (exists|i: int| 0 <= i < of.gives@.len() && differs(call_in((#[trigger] of.gives@[i]).value)))
        ==> forall|a: Site, b: Site, v: Value|
        #![trigger (t.env.estimates)(a, v), (t.env.estimates)(b, v)]
        (t.env.estimates)(a, v) == (t.env.estimates)(b, v)
}

/// What is asked of the query, of the rows that come in and of the engine: what a `STATS` asks,
/// and [`counts_once`]. Nothing is asked of a plan that is only said to exist.
pub(super) open spec fn window_ready(h: How, l: Lower<'_>, input: Json, of: Stats) -> bool {
    let cols = cols_of(l.env);
    &&& h.t.text == l.text@
    &&& h.named == l.s.named()
    &&& stats_ready(h.t, cols, of)
    &&& quiet_keys(h.t, cols, of)
    &&& covers_stats(input, h, cols, of)
    &&& counts_once(h.t, of)
}

/// One row of the window: the groups of its partition are those of the `STATS`, and what
/// stands beside a row is what the fields say of a group that holds it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_row(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    partition: means::Keyed,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    groups: Seq<Group>,
    i: int,
    row: Tuple,
) -> (r: (int, Seq<Value>))
    requires
        t.env == e,
        estimates_ok(t, cols, of, rows),
        stats_ready(t, cols, of),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        reads.len() == aggs.len() && onlys.len() == aggs.len(),
        place.len() == of.gives@.len(),
        forall|n: int|
            0 <= n < place.len() ==> is_of_field(
                t,
                cols,
                of,
                aggs,
                reads,
                onlys,
                n,
                #[trigger] place[n],
            ),
        partition.missing == Some(means::Choice::Set(MissingKey::Same)),
        partition.list == means::Choice::Set(ListKey::Whole),
        forall|n: int, k: int|
            #![trigger rows[n], of.by@[k]]
            0 <= n < rows.len() && 0 <= k < of.by@.len() ==> !(on(
                t,
                cols,
                rows[n].row,
                of.by@[k].value,
            ) is List),
        is_grouped(rows, keys_by(e, partition, key_values(t, cols, of.by@)), groups),
        0 <= i < rows.len(),
        is_of_groups(e, rows, aggs, reads, onlys, groups, i, row),
    ensures
        stats_groups(t, cols, rows, of.by@, of.gives@, groups),
        0 <= r.0 < groups.len(),
        groups[r.0].rows.contains(i),
        r.1.len() == aggs.len(),
        row.behind == rows[i].behind,
        row.row == over(rows[i].row, Seq::new(aggs.len(), |k: int| (aggs[k].name, r.1[k]))),
        group_values(
            t,
            cols,
            rows,
            of.by@,
            of.gives@,
            groups[r.0],
            Seq::new(of.gives@.len(), |n: int| one(r.1[place[n]])),
        ),
{
    hide(stats_ready);
    hide(estimates_ok);
    hide(stats_row_ok);
    hide(is_told);
    let values = key_values(t, cols, of.by@);
    let keys = if of.by@.len() == 0 {
        means::Keyed { terms: partition.terms, missing: None, list: partition.list }
    } else {
        partition
    };
    assert(keys_by(e, keys, values) =~= keys_by(e, partition, values));
    lemma_groups(t, cols, of, rows, e, keys, of.by@.len() == 0, groups);
    let g = choose|g: int|
        0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(i) && is_beside(
            e,
            rows,
            aggs,
            reads,
            onlys,
            groups[g].rows,
            i,
            row,
        );
    let group = groups[g];
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_told(
                e,
                aggs[k],
                rows,
                counted(rows, group.rows, onlys[k]),
                reads[k],
                #[trigger] said[k],
            )) && row.row == over(
            rows[i].row,
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert forall|k: int| 0 <= k < group.rows.len() implies 0 <= #[trigger] group.rows[k]
        < rows.len() by {
        assert(groups[g].rows.contains(group.rows[k]));
    }
    let key_row = put_all(Seq::empty(), titles(t, of.by@), group.values);
    let members = group.rows.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row));
    let got = Seq::new(of.gives@.len(), |n: int| one(said[place[n]]));
    assert forall|n: int| 0 <= n < of.gives@.len() implies field_is(
        t,
        key_columns(t, cols, of.by@, false, cols),
        of.by@,
        of.gives@[n],
        members,
        key_row,
        #[trigger] got[n],
    ) by {
        let m = place[n];
        assert(is_of_field(t, cols, of, aggs, reads, onlys, n, m));
        assert(is_told(e, aggs[m], rows, counted(rows, group.rows, onlys[m]), reads[m], said[m]));
        lemma_field_is(t, cols, of, rows, e, aggs[m], n, group.rows, key_row, said[m]);
    }
    (g, said)
}

/// A value read as one is no list of one.
proof fn lemma_one_no_single(v: Value)
    ensures
        one(v) matches Value::List(items) ==> items.len() != 1,
    decreases v,
{
    if v is List && v->List_0.len() == 1 {
        lemma_one_no_single(v->List_0[0]);
    }
}

/// Of the numbers below `n`, those that only `g` is among.
proof fn lemma_only(n: nat, has: spec_fn(int) -> bool, g: int)
    requires
        forall|h: int| 0 <= h < n ==> (#[trigger] has(h) <==> h == g),
    ensures
        Seq::new(n, |h: int| h).filter(has) == if 0 <= g < n {
            seq![g]
        } else {
            Seq::<int>::empty()
        },
    decreases n,
{
    reveal_with_fuel(Seq::filter, 1);
    let all = Seq::new(n, |h: int| h);
    if n > 0 {
        assert(all.drop_last() =~= Seq::new((n - 1) as nat, |h: int| h));
        assert(has(n - 1) <==> n - 1 == g);
        lemma_only((n - 1) as nat, has, g);
        assert(all.filter(has) =~= if 0 <= g < n {
            seq![g]
        } else {
            Seq::<int>::empty()
        });
    } else {
        assert(all.filter(has) =~= Seq::<int>::empty());
    }
}

/// Values of which none is missing are all present.
proof fn lemma_all_present(of: Seq<Value>)
    requires
        forall|n: int| 0 <= n < of.len() ==> !(#[trigger] of[n] is Missing),
    ensures
        present(of) == of,
    decreases of.len(),
{
    reveal_with_fuel(Seq::filter, 1);
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|n: int| 0 <= n < less.len() implies !(#[trigger] less[n] is Missing) by {
            assert(less[n] == of[n]);
        }
        lemma_all_present(less);
        assert(present(of) =~= of);
    } else {
        assert(present(of) =~= of);
    }
}

/// A row of the window is in one group only, so what its groups give under a field is what
/// that group gives, read as one value.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_in_one_group(
    rows: Table,
    e: Env,
    partition: means::Keyed,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    i: int,
    g: int,
    k: int,
)
    requires
        partition.list == means::Choice::Set(ListKey::Whole),
        is_grouped(rows, keys_by(e, partition, values), groups),
        0 <= i < rows.len(),
        0 <= g < groups.len(),
        groups[g].rows.contains(i),
        one(said[g][k]) != Value::List(Seq::empty()),
        one(said[g][k]) matches Value::List(items) ==> forall|n: int|
            0 <= n < items.len() ==> !(#[trigger] items[n] is Missing),
    ensures
        forall|h: int| 0 <= h < groups.len() && (#[trigger] groups[h]).rows.contains(i) ==> h == g,
        in_any_order(of_its_groups(groups, said, i, k), one(said[g][k])),
{
    let keys = keys_by(e, partition, values);
    let row = rows[i].row;
    lemma_whole_ways(ListKey::Whole, values(row));
    lemma_one_key(ones(values(row)));
    assert(keys(row).len() == 1);
    assert forall|h: int| 0 <= h < groups.len() && (#[trigger] groups[h]).rows.contains(i) implies h
        == g by {
        assert(has_key(keys(row), groups[h].values));
        assert(has_key(keys(row), groups[g].values));
        assert(as_keys(groups[h].values) == as_keys(groups[g].values));
    }
    let has = |h: int| groups[h].rows.contains(i);
    lemma_only(groups.len(), has, g);
    let mine = Seq::new(groups.len(), |h: int| h).filter(has).map_values(|h: int| said[h][k]);
    assert(mine =~= seq![said[g][k]]);
    let v = one(said[g][k]);
    let read = read_values(mine);
    assert(mine.drop_last() =~= Seq::<Value>::empty());
    assert(read_values(Seq::<Value>::empty()) =~= Seq::<Value>::empty()) by {
        reveal_with_fuel(read_values, 1);
    }
    assert(read =~= if v is Missing {
        Seq::<Value>::empty()
    } else {
        listed(v)
    }) by {
        reveal_with_fuel(read_values, 2);
    }
    lemma_all_present(read);
    assert(of_its_groups(groups, said, i, k) == read);
    lemma_one_no_single(said[g][k]);
    assert(shaped(read) == v);
    let places = Seq::new(read.len(), |n: int| n);
    assert(is_order(places, read.len()));
    assert(read =~= places.map_values(|n: int| read[n]));
    assert(reordered(read, read));
}

/// Whether one of the columns that a `map` sets has this name and reads as this value.
pub(super) open spec fn set_to(
    set: Seq<(Text, means::Term)>,
    vals: Seq<Value>,
    name: Text,
    v: Value,
) -> bool {
    exists|j: int| 0 <= j < set.len() && (#[trigger] set[j]).0 == name && one(vals[j]) == one(v)
}

/// The `map` after the window: a row reads like the input's row with the keys and then the
/// fields put on it, where it sets each field, sets each key or finds it there already, and
/// drops the columns of the aggregates.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_mapped(
    r: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    vals: Seq<Value>,
    drop: means::Naming,
    by: Seq<Text>,
    own: Seq<Value>,
    gives: Seq<Text>,
    values: Seq<Value>,
)
    requires
        in_order(r),
        by.len() == own.len(),
        gives.len() == values.len(),
        set.len() == vals.len(),
        more.len() == said.len(),
        forall|i: int, j: int| 0 <= i < j < more.len() ==> #[trigger] more[i] != #[trigger] more[j],
        forall|i: int, j: int|
            0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0,
        forall|i: int, j: int|
            0 <= i < j < by.len() ==> doubled(#[trigger] by[i]) != doubled(#[trigger] by[j]),
        forall|i: int, j: int|
            0 <= i < j < gives.len() ==> doubled(#[trigger] gives[i]) != doubled(
                #[trigger] gives[j],
            ),
        forall|b: int, k: int|
            0 <= b < by.len() && 0 <= k < gives.len() ==> doubled(#[trigger] by[b]) != doubled(
                #[trigger] gives[k],
            ),
        forall|k: int|
            0 <= k < gives.len() ==> set_to(set, vals, doubled(#[trigger] gives[k]), values[k]),
        forall|b: int|
            0 <= b < by.len() ==> set_to(set, vals, doubled(#[trigger] by[b]), own[b]) || {
                &&& forall|j: int| 0 <= j < set.len() ==> (#[trigger] set[j]).0 != doubled(by[b])
                &&& one(value_at(r, doubled(by[b]))) == one(own[b])
                &&& !drop.names.contains(doubled(by[b]))
            },
        forall|j: int|
            0 <= j < set.len() ==> (exists|b: int|
                0 <= b < by.len() && doubled(#[trigger] by[b]) == (#[trigger] set[j]).0) || (exists|
                k: int,
            |
                0 <= k < gives.len() && doubled(#[trigger] gives[k]) == set[j].0),
        drop.like.len() == 0,
        forall|i: int| 0 <= i < more.len() ==> drop.names.contains(#[trigger] more[i]),
        forall|s: Text| #[trigger]
            drop.names.contains(s) ==> value_at(r, s) is Missing && (forall|b: int|
                0 <= b < by.len() ==> doubled(#[trigger] by[b]) != s) && (forall|k: int|
                0 <= k < gives.len() ==> doubled(#[trigger] gives[k]) != s),
    ensures
        reads_alike(
            set_on(
                over(r, Seq::new(more.len(), |k: int| (more[k], said[k]))),
                set,
                None,
                drop,
                vals,
            ),
            put_all(put_all(r, by, own), gives, values),
            Seq::empty(),
        ),
{
    let beside = over(r, Seq::new(more.len(), |k: int| (more[k], said[k])));
    let mapped = set_on(beside, set, None, drop, vals);
    let meant = put_all(put_all(r, by, own), gives, values);
    let names = Seq::new(set.len(), |j: int| set[j].0);
    assert forall|s: Text| #[trigger]
        one(value_at(mapped, s)) == one(value_at(rendered(meant, Seq::empty()), s)) by {
        lemma_rendered_at(meant, Seq::empty(), s);
        assert(!is_key(Seq::empty(), s));
        lemma_over_at(r, more, said, s);
        lemma_based_at(beside, names, vals, drop.names, set, drop, s);
        lemma_put_all_at(r, by, own, s);
        lemma_put_all_at(put_all(r, by, own), gives, values, s);
        if exists|j: int| 0 <= j < set.len() && (#[trigger] set[j]).0 == s {
            let j = choose|j: int| 0 <= j < set.len() && (#[trigger] set[j]).0 == s;
            assert(names[j] == s);
            assert(value_at(mapped, s) == vals[j]);
            if exists|k: int| 0 <= k < gives.len() && doubled(#[trigger] gives[k]) == s {
                let k = choose|k: int| 0 <= k < gives.len() && doubled(#[trigger] gives[k]) == s;
                assert(set_to(set, vals, doubled(gives[k]), values[k]));
                assert(value_at(meant, s) == values[k]);
            } else {
                let b = choose|b: int| 0 <= b < by.len() && doubled(#[trigger] by[b]) == set[j].0;
                assert(set_to(set, vals, doubled(by[b]), own[b]));
                assert(value_at(meant, s) == own[b]);
            }
        } else {
            assert forall|j: int| 0 <= j < names.len() implies #[trigger] names[j] != s by {
                assert(set[j].0 != s);
            }
            assert forall|k: int| 0 <= k < gives.len() implies doubled(#[trigger] gives[k])
                != s by {
                assert(set_to(set, vals, doubled(gives[k]), values[k]));
            }
            if exists|b: int| 0 <= b < by.len() && doubled(#[trigger] by[b]) == s {
                let b = choose|b: int| 0 <= b < by.len() && doubled(#[trigger] by[b]) == s;
                assert(!set_to(set, vals, doubled(by[b]), own[b]));
                assert(!drop.names.contains(s));
                assert(value_at(meant, s) == own[b]);
                assert forall|i: int| 0 <= i < more.len() implies #[trigger] more[i] != s by {
                    assert(drop.names.contains(more[i]));
                }
            } else if drop.names.contains(s) {
            } else {
                assert forall|i: int| 0 <= i < more.len() implies #[trigger] more[i] != s by {
                    assert(drop.names.contains(more[i]));
                }
            }
        }
    }
}

/// The order of the rows that a `SORT` before put them in. A window gives its rows in any
/// order, `p`, and neither it nor the `map` after it touches the columns of the keys: so an
/// order that those allow of the rows given is one they allow of the rows that came in, and
/// `may`, which holds of the rows in each such order, holds of the rows the command is said of.
pub(super) proof fn lemma_window_turned(
    turns: Turns,
    may: spec_fn(Flow) -> bool,
    step: spec_fn(Flow, Flow) -> bool,
    before: Flow,
    after: Flow,
    p: Seq<int>,
)
    requires
        turned(turns, may)(before),
        is_order(p, before.rows.len()),
        after.rows.len() == before.rows.len(),
        forall|k: int|
            0 <= k < after.rows.len() ==> turn_values(turns)((#[trigger] after.rows[k]).row)
                == turn_values(turns)(before.rows[p[k]].row),
        forall|f: Seq<int>| #[trigger]
            is_order(f, after.rows.len()) ==> step(
                Flow { rows: in_turn(before.rows, Seq::new(f.len(), |k: int| p[f[k]])), ..before },
                Flow { rows: in_turn(after.rows, f), ..after },
            ),
    ensures
        turned(turns, then(may, step))(after),
{
    assert forall|f: Seq<int>| #[trigger] allowed(turns, after.rows, f) implies then(may, step)(
        Flow { rows: in_turn(after.rows, f), ..after },
    ) by {
        let n = before.rows.len();
        let g = Seq::new(f.len(), |k: int| p[f[k]]);
        assert(is_order(g, n)) by {
            assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] g[i]
                != #[trigger] g[j] by {
                assert(f[i] != f[j]);
                if f[i] < f[j] {
                    assert(p[f[i]] != p[f[j]]);
                } else {
                    assert(p[f[j]] != p[f[i]]);
                }
            }
        }
        assert forall|i: int, j: int| #![trigger g[i], g[j]] 0 <= i < j < g.len() implies !(stands(
            ways(turns),
            as_keys(turn_values(turns)(before.rows[g[i]].row)),
            as_keys(turn_values(turns)(before.rows[g[j]].row)),
            ways(turns).len(),
        ) is After) by {
            let (a, b) = (f[i], f[j]);
            assert(turn_values(turns)(after.rows[a].row) == turn_values(turns)(
                before.rows[p[a]].row,
            ));
            assert(turn_values(turns)(after.rows[b].row) == turn_values(turns)(
                before.rows[p[b]].row,
            ));
        }
        assert(allowed(turns, before.rows, g));
        let was = Flow { rows: in_turn(before.rows, g), ..before };
        assert(may(was));
        assert(step(was, Flow { rows: in_turn(after.rows, f), ..after }));
    }
}

/// The columns after are those before with each of `named` under its own name.
pub(super) open spec fn with_named(cols: Columns, after: Columns, named: Seq<Text>) -> bool {
    &&& after.open == cols.open
    &&& after.clock == cols.clock
    &&& forall|n: Text| #[trigger]
        named.contains(n) ==> after.known.contains_key(n) && after.known[n].stored == doubled(n)
    &&& forall|n: Text|
        !named.contains(n) ==> (#[trigger] after.known.contains_key(n) <==> cols.known.contains_key(
            n,
        ))
    &&& forall|n: Text|
        !named.contains(n) && cols.known.contains_key(n) ==> #[trigger] after.known[n]
            == cols.known[n]
}

/// Columns with such names are apart where those before were.
proof fn lemma_window_apart(cols: Columns, after: Columns, named: Seq<Text>)
    requires
        apart(cols),
        with_named(cols, after, named),
    ensures
        apart(after),
{
    assert forall|a: Text, b: Text| #[trigger]
        stored(after, a) == #[trigger] stored(after, b) implies a == b by {
        lemma_doubled_one(a, b);
        assert(named.contains(a) ==> stored(after, a) == doubled(a));
        assert(named.contains(b) ==> stored(after, b) == doubled(b));
        assert(!named.contains(a) ==> stored(after, a) == stored(cols, a));
        assert(!named.contains(b) ==> stored(after, b) == stored(cols, b));
        if named.contains(a) && !named.contains(b) {
            assert(stored(cols, b) == doubled(a));
            lemma_stored_kinds(cols, b);
            lemma_sort_own(stored(cols, b));
            lemma_doubled_one(b, a);
        } else if named.contains(b) && !named.contains(a) {
            assert(stored(cols, a) == doubled(b));
            lemma_stored_kinds(cols, a);
            lemma_sort_own(stored(cols, a));
            lemma_doubled_one(a, b);
        }
    }
}

/// The row the window and its `map` leave is tidy where the row that came in was, and what is
/// set is flat.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_tidy(
    cols: Columns,
    after: Columns,
    named: Seq<Text>,
    r: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    vals: Seq<Value>,
    drop: means::Naming,
)
    requires
        apart(cols),
        with_named(cols, after, named),
        tidy_row(cols, r),
        set.len() == vals.len(),
        more.len() == said.len(),
        forall|i: int, j: int| 0 <= i < j < more.len() ==> #[trigger] more[i] != #[trigger] more[j],
        forall|i: int, j: int|
            0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0,
        forall|j: int|
            0 <= j < set.len() ==> exists|k: int|
                0 <= k < named.len() && doubled(#[trigger] named[k]) == (#[trigger] set[j]).0,
        forall|k: int| 0 <= k < said.len() ==> flat(#[trigger] said[k]),
        forall|j: int| 0 <= j < vals.len() ==> flat(#[trigger] vals[j]),
        drop.like.len() == 0,
        forall|i: int| 0 <= i < more.len() ==> drop.names.contains(#[trigger] more[i]),
    ensures
        apart(after),
        tidy_row(
            after,
            set_on(
                over(r, Seq::new(more.len(), |k: int| (more[k], said[k]))),
                set,
                None,
                drop,
                vals,
            ),
        ),
{
    lemma_window_apart(cols, after, named);
    let added = Seq::new(more.len(), |k: int| (more[k], said[k]));
    let beside = over(r, added);
    let mapped = set_on(beside, set, None, drop, vals);
    let names = Seq::new(set.len(), |j: int| set[j].0);
    assert(flat_row(mapped)) by {
        assert forall|k: int| 0 <= k < added.len() implies flat((#[trigger] added[k]).1) by {
            assert(flat(said[k]));
        }
        lemma_over_flat(r, added);
        let gone = |name: Text| drop.names.contains(name);
        lemma_staying_dropped(beside, drop);
        let left = less(beside, gone);
        let stays = |c: (Text, Value)| !gone(c.0);
        assert(left == beside.filter(stays));
        assert forall|i: int| 0 <= i < left.len() implies flat((#[trigger] left[i]).1) by {
            assert(beside.filter(stays).contains(left[i]));
            beside.lemma_filter_contains_rev(stays, left[i]);
            let at = choose|at: int| 0 <= at < beside.len() && beside[at] == left[i];
            assert(flat(beside[at].1));
        }
        let sets = Seq::new(set.len(), |k: int| (set[k].0, vals[k]));
        assert forall|k: int| 0 <= k < sets.len() implies flat((#[trigger] sets[k]).1) by {
            assert(flat(vals[k]));
        }
        lemma_over_flat(left, sets);
    }
    // A name that no column is set under reads as it came, but for those dropped.
    assert forall|s: Text|
        (forall|k: int| 0 <= k < named.len() ==> doubled(#[trigger] named[k]) != s) && value_at(
            r,
            s,
        ) is Missing implies #[trigger] value_at(mapped, s) is Missing by {
        lemma_over_at(r, more, said, s);
        lemma_based_at(beside, names, vals, drop.names, set, drop, s);
        assert forall|j: int| 0 <= j < names.len() implies #[trigger] names[j] != s by {
            let k = choose|k: int| 0 <= k < named.len() && doubled(#[trigger] named[k]) == set[j].0;
        }
        if !drop.names.contains(s) {
            assert forall|i: int| 0 <= i < more.len() implies #[trigger] more[i] != s by {
                assert(drop.names.contains(more[i]));
            }
        }
    }
    assert(unmarked(mapped)) by {
        lemma_unmarked_names();
        assert forall|c: Text| "$lookup."@.is_prefix_of(c) implies #[trigger] value_at(
            mapped,
            c,
        ) is Missing by {
            assert(value_at(r, c) is Missing);
        }
    }
    assert forall|name: Text|
        !known_to(after, name) || stored(after, name) != doubled(name) implies value_at(
        mapped,
        #[trigger] doubled(name),
    ) is Missing by {
        assert(!named.contains(name));
        assert(value_at(r, doubled(name)) is Missing);
        assert forall|k: int| 0 <= k < named.len() implies doubled(#[trigger] named[k]) != doubled(
            name,
        ) by {
            lemma_doubled_one(named[k], name);
        }
    }
}

} // verus!
