//! The rows of a `GROUP-BY` with the columns that its `SELECT` shows, and what
//! `ORDER-BY` sorts them by, as `results` has them.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::Selected;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table, Tuple, as_map};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, in_order, one, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::given::{How, given, is_read, knows, lowers, setting};
#[cfg(verus_keep_ghost)]
use super::grouped_columns::{are_counted, listed_names, names_apart};
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::grouped_sorted::is_carried;
#[cfg(verus_keep_ghost)]
use super::grouped_told::apart;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Named, lower, starts, value_of};
#[cfg(verus_keep_ghost)]
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::results::{self, Known};
#[cfg(verus_keep_ghost)]
use super::select::{Listed, column_want, is_set, keeps, none_beside, projected, read_want};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_map_says};
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair, lemma_absent, lemma_there, pair, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::applied::{
    lemma_column_there, lemma_less_map, lemma_less_over, lemma_over_in_order, lemma_over_map,
    lemma_staying_less, less, not_listed,
};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_tells, set_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};

verus! {

// ---- The `map` over the group
/// Whether something is wanted of a term that is set.
pub open spec fn has_want(of: Lower<'_, '_>, set: Term) -> bool {
    exists|want: spec_fn(Asked) -> Value| #[trigger] is_set(of, set, want)
}

/// Whether a term that is set has the value of this column.
pub open spec fn set_reads(of: Lower<'_, '_>, set: Term, from: Named) -> bool {
    is_set(of, set, read_want(from))
}

/// What the terms of a `map` give on a row.
pub open spec fn set_values(w: World, set: Seq<(Seq<char>, means::Term)>, at: Scope) -> spec_fn(
    Record,
) -> Seq<Value> {
    |row: Record| Seq::new(set.len(), |i: int| term(w, set[i].1, Scope { row, ..at })->Ok_0)
}

/// A term that is set gives a value wherever it is read, which is the one wanted.
proof fn lemma_set_value(
    of: Lower<'_, '_>,
    how: How,
    w: World,
    at: Scope,
    k: Known,
    x: means::Term,
    set: Term,
    want: spec_fn(Asked) -> Value,
    row: Record,
)
    requires
        is_set(of, set, want),
        says_term(set.formal(), x),
        lowers(of, how),
        is_read(how, w, at),
        knows(*of.shown, k),
    ensures
        term(w, x, Scope { row, ..at }) matches Ok(v) && one(v) == want(
            results::asked(setting(how, w, at), k, row),
        ) && forall|here: Scope|
            within(here, at) && here.row == row ==> #[trigger] gives(w, x, here, v),
{
    let there = Scope { row, ..at };
    let q = results::asked(setting(how, w, at), k, row);
    assert(of.on_row(q, w, there));
    let v = choose|v: Value| #[trigger] worth(w, set, there, v) && one(v) == want(q);
    assert(gives(w, x, there, v));
    reveal(gives);
    assert(crate::told::alike(there, there));
    assert forall|here: Scope| within(here, at) && here.row == row implies #[trigger] gives(
        w,
        x,
        here,
        v,
    ) by {
        assert forall|other: Scope| #[trigger] crate::told::alike(other, here) implies (term(
            w,
            x,
            other,
        ) matches Ok(u) && u == v) by {
            assert(crate::told::alike(other, there));
        }
    }
}

/// The `map` with a `keep` is read as it was made, and gives each row of its input
/// with the columns that stay and those that are set.
pub(super) proof fn lemma_map_runs(
    of: Lower<'_, '_>,
    how: How,
    w: World,
    at: Scope,
    k: Known,
    p: means::Plan,
    node: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    keep: Seq<String>,
)
    requires
        says_plan(node, p),
        is_node(
            node,
            "map"@,
            seq![("input"@, input), ("set"@, each_pair(set)), ("keep"@, each(keep))],
        ),
        lowers(of, how),
        is_read(how, w, at),
        knows(*of.shown, k),
        forall|i: int| 0 <= i < set.len() ==> has_want(of, (#[trigger] set[i]).1),
    ensures
        p matches means::Plan::Map { input: inner, set: ps, keep: kp, drop } && {
            &&& says_plan(input, *inner)
            &&& ps.len() == set.len()
            &&& forall|i: int| 0 <= i < set.len() ==> (#[trigger] ps[i]).0 == set[i].0@
            &&& kp matches Some(kn) && kn.names =~= keep.map_values(|n: String| n@) && kn.like.len()
                == 0
            &&& drop.names.len() == 0
            &&& drop.like.len() == 0
            &&& table(w, *inner, at.part(0)) matches Ok(rows) ==> table(w, p, at) == Ok::<
                Table,
                opentide_semantics::env::Stop,
            >(
                rows.map_values(
                    |t: Tuple|
                        Tuple {
                            row: set_on(t.row, ps, kp, drop, set_values(w, ps, at)(t.row)),
                            ..t
                        },
                ),
            )
            &&& forall|i: int, row: Record, want: spec_fn(Asked) -> Value|
                0 <= i < set.len() && #[trigger] is_set(of, set[i].1, want) ==> one(
                    #[trigger] set_values(w, ps, at)(row)[i],
                ) == want(results::asked(setting(how, w, at), k, row))
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    reveal_strlit("map");
    let members = seq![("input"@, input), ("set"@, each_pair(set)), ("keep"@, each(keep))];
    let all = seq![
        ("node"@, formal::Json::Str("map"@)),
        ("input"@, input),
        ("set"@, each_pair(set)),
        ("keep"@, each(keep)),
    ];
    assert(seq![("node"@, formal::Json::Str("map"@))] + members =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    assert(get(node, "node"@) == member(all, "node"@));
    assert(get(node, "input"@) == member(all, "input"@));
    assert(get(node, "set"@) == member(all, "set"@));
    assert(get(node, "keep"@) == member(all, "keep"@));
    assert(get(node, "keep_like"@) == member(all, "keep_like"@));
    assert(get(node, "drop"@) == member(all, "drop"@));
    assert(get(node, "drop_like"@) == member(all, "drop_like"@));
    lemma_map_says(node, p);
    if let means::Plan::Map { input: inner, set: ps, keep: kp, drop } = p {
        let kn = kp->0;
        let written = keep.map_values(|n: String| n@);
        assert(kn.names =~= written) by {
            let list = each(keep)->List_0;
            assert(form::names(each(keep)) == Some(kn.names));
            assert forall|i: int| 0 <= i < keep.len() implies #[trigger] form::a_name(
                list[i],
            ) is Some by {}
            assert forall|i: int| 0 <= i < keep.len() implies #[trigger] kn.names[i]
                == written[i] by {
                assert(list[i] == formal::Json::Str(keep[i]@));
                assert(form::a_name(list[i]) is Some);
            }
        }
        let list = each_pair(set)->List_0;
        assert(list.len() == ps.len());
        assert forall|i: int| 0 <= i < set.len() implies (#[trigger] ps[i]).0 == set[i].0@
            && says_term(set[i].1.formal(), ps[i].1) by {
            assert(list[i] == pair(set[i]));
            let two = list[i]->List_0;
            assert(two[0] == formal::Json::Str(set[i].0@));
            assert(two[1] == set[i].1.formal());
        }
        let values = set_values(w, ps, at);
        assert forall|here: Scope, i: int|
            within(here, at) && 0 <= i < ps.len() implies #[trigger] gives(
            w,
            ps[i].1,
            here,
            values(here.row)[i],
        ) by {
            assert(has_want(of, set[i].1));
            let want = choose|want: spec_fn(Asked) -> Value| #[trigger] is_set(of, set[i].1, want);
            assert(ps[i].0 == set[i].0@);
            lemma_set_value(of, how, w, at, k, ps[i].1, set[i].1, want, here.row);
        }
        lemma_map_tells(w, p, at, values);
        assert forall|i: int, row: Record, want: spec_fn(Asked) -> Value|
            0 <= i < set.len() && #[trigger] is_set(of, set[i].1, want) implies one(
            #[trigger] values(row)[i],
        ) == want(results::asked(setting(how, w, at), k, row)) by {
            assert(ps[i].0 == set[i].0@);
            lemma_set_value(of, how, w, at, k, ps[i].1, set[i].1, want, row);
        }
    }
}

/// What stands under each name of a row that a `map` with a `keep` makes.
proof fn lemma_set_on(
    row: Record,
    set: Seq<(Seq<char>, means::Term)>,
    keep: means::Naming,
    drop: means::Naming,
    values: Seq<Value>,
)
    requires
        in_order(row),
        keep.like.len() == 0,
        drop.names.len() == 0,
        drop.like.len() == 0,
        values.len() == set.len(),
    ensures
        ({
            let after = set_on(row, set, Some(keep), drop, values);
            &&& in_order(after)
            &&& forall|name: Seq<char>| #[trigger]
                as_map(after).contains_key(name) ==> (exists|i: int|
                    0 <= i < set.len() && (#[trigger] set[i]).0 == name) || (as_map(
                    row,
                ).contains_key(name) && keep.names.contains(name))
            &&& forall|name: Seq<char>|
                as_map(row).contains_key(name) && keep.names.contains(name) && (forall|i: int|
                    0 <= i < set.len() ==> (#[trigger] set[i]).0 != name) ==> #[trigger] as_map(
                    after,
                ).contains_key(name) && as_map(after)[name] == as_map(row)[name]
            &&& (forall|i: int, j: int|
                0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0)
                ==> forall|i: int|
                0 <= i < set.len() ==> as_map(after).contains_key((#[trigger] set[i]).0) && as_map(
                    after,
                )[set[i].0] == values[i]
        }),
{
    let gone = not_listed(keep);
    let left = less(row, gone);
    let pairs = Seq::new(set.len(), |i: int| (set[i].0, values[i]));
    let after = set_on(row, set, Some(keep), drop, values);
    lemma_staying_less(row, keep, drop);
    assert(after == over(left, pairs));
    lemma_less_over(row, Seq::empty(), gone);
    lemma_less_map(row, gone);
    lemma_over_in_order(left, pairs);
    lemma_over_map(left, pairs);
    super::grouped_runs::lemma_record_map(pairs);
    assert forall|name: Seq<char>| #[trigger] as_map(after).contains_key(name) implies (exists|
        i: int,
    |
        0 <= i < set.len() && (#[trigger] set[i]).0 == name) || (as_map(row).contains_key(name)
        && keep.names.contains(name)) by {
        if as_map(pairs).contains_key(name) {
            let i = choose|i: int| 0 <= i < pairs.len() && (#[trigger] pairs[i]).0 == name;
            assert(set[i].0 == name);
        } else {
            assert(as_map(left).contains_key(name));
        }
    }
    assert forall|name: Seq<char>|
        as_map(row).contains_key(name) && keep.names.contains(name) && (forall|i: int|
            0 <= i < set.len() ==> (#[trigger] set[i]).0 != name) implies #[trigger] as_map(
        after,
    ).contains_key(name) && as_map(after)[name] == as_map(row)[name] by {
        assert(!gone(name));
        assert(as_map(left).contains_key(name));
        if as_map(pairs).contains_key(name) {
            let i = choose|i: int| 0 <= i < pairs.len() && (#[trigger] pairs[i]).0 == name;
            assert(set[i].0 != name);
        }
    }
    if forall|i: int, j: int|
        0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0 {
        assert(super::grouped_runs::once_each(pairs)) by {
            assert forall|i: int, j: int| 0 <= i < j < pairs.len() implies (#[trigger] pairs[i]).0
                != (#[trigger] pairs[j]).0 by {
                assert(set[i].0 != set[j].0);
            }
        }
        assert forall|i: int| 0 <= i < set.len() implies as_map(after).contains_key(
            (#[trigger] set[i]).0,
        ) && as_map(after)[set[i].0] == values[i] by {
            assert(pairs[i].0 == set[i].0);
        }
    }
}

// ---- The row of the result
/// Whether a column of the result has this name.
pub open spec fn out_named(out: Seq<(Seq<char>, Named)>, name: Seq<char>) -> bool {
    exists|e: int| 0 <= e < out.len() && (#[trigger] out[e]).0 == name
}

/// Whether a row has the columns of the result of a group and what the functions say,
/// and no other that a query could name. `grouped` is the row of the group.
pub open spec fn is_result_row(
    e: Env,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    said: Seq<Value>,
    grouped: Record,
    after: Record,
) -> bool {
    &&& in_order(after)
    &&& forall|i: int|
        0 <= i < out.len() ==> as_map(after).contains_key((#[trigger] out[i]).0) && one(
            as_map(after)[out[i].0],
        ) == value_of(super::given::row_alone(e, grouped), out[i].1)
    &&& forall|n: int|
        0 <= n < counted.len() ==> as_map(after).contains_key(#[trigger] counted[n]) && as_map(
            after,
        )[counted[n]] == said[n]
    &&& forall|name: Seq<char>| #[trigger]
        as_map(after).contains_key(name) ==> results::hidden(name) || out_named(out, name)
            || counted.contains(name)
}

/// A name of the module's own for a column that is sorted by.
pub open spec fn sort_name(n: nat) -> Seq<char> {
    seq!['$', 's'] + decimal(n)
}

/// Such a name is hidden, and starts with `$`.
pub(super) proof fn lemma_sort_name(n: nat)
    ensures
        results::hidden(sort_name(n)),
        starts(sort_name(n), "$"@),
{
    reveal_strlit("$");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    reveal_strlit("$before");
    reveal_strlit("$before$time");
    reveal_strlit("$before$arrived");
    lemma_decimal(n);
    let name = sort_name(n);
    assert(name[0] == '$');
    assert(name[1] == 's');
    assert('0' <= decimal(n)[0] <= '9');
    assert(name[2] == decimal(n)[0]);
    assert("$source"@[2] == 'o');
    assert("$time"@[1] == 't');
    assert("$arrived"@[1] == 'a');
    assert("$id"@[1] == 'i');
    assert("$before"@[1] == 'b');
    assert("$before$time"@[1] == 'b');
    assert("$before$arrived"@[1] == 'b');
    assert(name.take(1) =~= "$"@);
}

/// Names with different numbers are different.
pub proof fn lemma_sort_names_apart(a: nat, b: nat)
    requires
        a != b,
    ensures
        sort_name(a) != sort_name(b),
{
    lemma_decimal(a);
    lemma_decimal(b);
    if sort_name(a) == sort_name(b) {
        assert(sort_name(a).skip(2) =~= decimal(a));
        assert(sort_name(b).skip(2) =~= decimal(b));
    }
}

/// Whether these set terms are `base` and more, each under a name of the module's own.
pub open spec fn is_extended(
    of: Lower<'_, '_>,
    base: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    n: int,
) -> bool {
    &&& base.len() <= set.len()
    &&& set.take(base.len() as int) =~= base
    &&& forall|p: int|
        base.len() <= p < set.len() ==> has_want(of, (#[trigger] set[p]).1) && exists|j: nat|
            j < n && set[p].0@ == #[trigger] sort_name(j)
    &&& forall|p: int, r: int|
        base.len() <= p < r < set.len() ==> (#[trigger] set[p]).0@ != (#[trigger] set[r]).0@
}

/// Whether the names of these columns are of no module's own.
pub open spec fn are_plain(out: Seq<(Seq<char>, Named)>) -> bool {
    forall|e: int| 0 <= e < out.len() ==> !starts((#[trigger] out[e]).0, "$"@)
}

/// Every set term has something wanted of it.
pub(super) proof fn lemma_all_wanted(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    beside: Seq<bool>,
    base: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Seq<String>,
    set: Seq<(String, Term)>,
    n: int,
)
    requires
        projected(of, out, beside, out.len() as int, base, wants, keep),
        is_extended(of, base, set, n),
    ensures
        forall|i: int| 0 <= i < set.len() ==> has_want(of, (#[trigger] set[i]).1),
{
    assert forall|i: int| 0 <= i < set.len() implies has_want(of, (#[trigger] set[i]).1) by {
        if i < base.len() {
            assert(set.take(base.len() as int)[i] == set[i]);
            assert(set[i] == base[i]);
            assert(is_set(of, base[i].1, wants[i]));
        }
    }
}

/// The row that the `map` makes of the row of a group is the row of the result.
pub(super) proof fn lemma_projected_row(
    of: Lower<'_, '_>,
    q: Asked,
    out: Seq<Listed>,
    base: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep0: Seq<String>,
    set: Seq<(String, Term)>,
    n_sorted: int,
    keep: Seq<String>,
    counted: Seq<Seq<char>>,
    said: Seq<Value>,
    grouped: Record,
    ps: Seq<(Seq<char>, means::Term)>,
    kn: means::Naming,
    drop: means::Naming,
    values: Seq<Value>,
)
    requires
        projected(of, out, none_beside(out.len()), out.len() as int, base, wants, keep0),
        is_extended(of, base, set, n_sorted),
        keep.len() == keep0.len() + counted.len(),
        forall|j: int| 0 <= j < keep0.len() ==> (#[trigger] keep[j])@ == keep0[j]@,
        forall|n: int| 0 <= n < counted.len() ==> (#[trigger] keep[keep0.len() + n])@ == counted[n],
        names_apart(listed_names(out)),
        are_plain(listed_names(out)),
        forall|e: int, n: int|
            0 <= e < out.len() && 0 <= n < counted.len() ==> (#[trigger] out[e]).name@
                != #[trigger] counted[n],
        are_counted(counted),
        in_order(grouped),
        forall|e: int|
            0 <= e < out.len() && (#[trigger] out[e]).from.means().unsaid is None ==> as_map(
                grouped,
            ).contains_key(out[e].from.means().name),
        forall|e: int|
            0 <= e < out.len() && (#[trigger] out[e]).from.means().unsaid is None
                ==> out[e].from.means().other is None,
        said.len() == counted.len(),
        forall|n: int|
            0 <= n < counted.len() ==> as_map(grouped).contains_key(#[trigger] counted[n])
                && as_map(grouped)[counted[n]] == said[n],
        ps.len() == set.len(),
        forall|i: int| 0 <= i < set.len() ==> (#[trigger] ps[i]).0 == set[i].0@,
        kn.names =~= keep.map_values(|n: String| n@),
        kn.like.len() == 0,
        drop.names.len() == 0,
        drop.like.len() == 0,
        values.len() == set.len(),
        forall|i: int, want: spec_fn(Asked) -> Value|
            0 <= i < set.len() && #[trigger] is_set(of, set[i].1, want) ==> one(values[i]) == want(
                q,
            ),
        q.row == grouped,
    ensures
        ({
            let after = set_on(grouped, ps, Some(kn), drop, values);
            &&& is_result_row(q.env, listed_names(out), counted, said, grouped, after)
            &&& forall|p: int, from: Named|
                base.len() <= p < set.len() && #[trigger] set_reads(of, set[p].1, from) ==> as_map(
                    after,
                ).contains_key(set[p].0@) && one(as_map(after)[set[p].0@]) == value_of(
                    super::given::row_alone(q.env, grouped),
                    from,
                )
        }),
{
    let after = set_on(grouped, ps, Some(kn), drop, values);
    let named = listed_names(out);
    let beside = none_beside(out.len());
    lemma_set_on(grouped, ps, kn, drop, values);
    assert forall|i: int| 0 <= i < base.len() implies #[trigger] set[i] == base[i] by {
        assert(set.take(base.len() as int)[i] == set[i]);
    }
    assert forall|i: int| 0 <= i < base.len() implies !starts((#[trigger] ps[i]).0, "$"@) by {
        assert(set[i] == base[i]);
        assert(is_set(of, base[i].1, wants[i]));
        let k = choose|k: int|
            0 <= k < out.len() && base[i].0@ == (#[trigger] out[k]).name@ && wants[i]
                == column_want(out[k], beside[k]);
        assert(named[k].0 == out[k].name@);
    }
    assert forall|i: int| base.len() <= i < set.len() implies starts((#[trigger] ps[i]).0, "$"@)
        && results::hidden(ps[i].0) by {
        assert(ps[i].0 == set[i].0@);
        assert(has_want(of, set[i].1));
        let j = choose|j: nat| j < n_sorted && set[i].0@ == #[trigger] sort_name(j);
        lemma_sort_name(j);
    }
    assert forall|i: int, j: int| 0 <= i < j < ps.len() implies (#[trigger] ps[i]).0 != (
    #[trigger] ps[j]).0 by {
        assert(ps[i].0 == set[i].0@);
        assert(ps[j].0 == set[j].0@);
        if j < base.len() {
            assert(set[i] == base[i]);
            assert(set[j] == base[j]);
        } else if i >= base.len() {
            assert(set[i].0@ != set[j].0@);
        } else {
            assert(!starts(ps[i].0, "$"@));
            assert(starts(ps[j].0, "$"@));
        }
    }
    assert forall|i: int| 0 <= i < named.len() implies as_map(after).contains_key(
        (#[trigger] named[i]).0,
    ) && one(as_map(after)[named[i].0]) == value_of(
        super::given::row_alone(q.env, grouped),
        named[i].1,
    ) by {
        let name = out[i].name@;
        assert(named[i] == (name, out[i].from.means()));
        if exists|p: int| 0 <= p < base.len() && (#[trigger] base[p]).0@ == out[i].name@ {
            let p = choose|p: int| 0 <= p < base.len() && (#[trigger] base[p]).0@ == out[i].name@;
            assert(is_set(of, base[p].1, wants[p]));
            let k = choose|k: int|
                0 <= k < out.len() && base[p].0@ == (#[trigger] out[k]).name@ && wants[p]
                    == column_want(out[k], beside[k]);
            if k != i {
                assert(named[k].0 == out[k].name@);
                assert(lower(named[k].0) == lower(named[i].0));
            }
            assert(set[p] == base[p]);
            assert(ps[p].0 == set[p].0@);
            assert(as_map(after)[ps[p].0] == values[p]);
            assert(is_set(of, set[p].1, wants[p]));
            assert(one(values[p]) == wants[p](q));
        } else {
            assert(keeps(of, out[i], beside[i]) && exists|j: int|
                0 <= j < keep0.len() && (#[trigger] keep0[j])@ == out[i].name@);
            let j = choose|j: int| 0 <= j < keep0.len() && (#[trigger] keep0[j])@ == out[i].name@;
            assert(keep[j]@ == name);
            assert(kn.names[j] == name);
            assert(out[i].from.means().name == name);
            assert(out[i].from.means().unsaid is None);
            assert(as_map(grouped).contains_key(name));
            assert forall|p: int| 0 <= p < ps.len() implies (#[trigger] ps[p]).0 != name by {
                if p < base.len() {
                    assert(set[p] == base[p]);
                    assert(base[p].0@ != out[i].name@);
                } else {
                    assert(starts(ps[p].0, "$"@));
                }
            }
            assert(as_map(after).contains_key(name));
            lemma_column_there(grouped, name);
        }
    }
    assert forall|n: int| 0 <= n < counted.len() implies as_map(after).contains_key(
        #[trigger] counted[n],
    ) && as_map(after)[counted[n]] == said[n] by {
        let name = counted[n];
        reveal_strlit("$f");
        reveal_strlit("$s");
        assert(keep[keep0.len() + n]@ == name);
        assert(kn.names[keep0.len() + n] == name);
        assert forall|p: int| 0 <= p < ps.len() implies (#[trigger] ps[p]).0 != name by {
            if p < base.len() {
                assert(set[p] == base[p]);
                assert(is_set(of, base[p].1, wants[p]));
                let k = choose|k: int|
                    0 <= k < out.len() && base[p].0@ == (#[trigger] out[k]).name@ && wants[p]
                        == column_want(out[k], beside[k]);
                assert(out[k].name@ != counted[n]);
            } else {
                assert(starts(ps[p].0, "$"@));
                assert(ps[p].0 == set[p].0@);
                assert(has_want(of, set[p].1));
                let j = choose|j: nat| j < n_sorted && set[p].0@ == #[trigger] sort_name(j);
                if ps[p].0 == name {
                    reveal_strlit("$");
                    assert(sort_name(j)[1] == 's');
                    assert(starts(counted[n], "$f"@));
                    assert(counted[n].take(2)[1] == counted[n][1]);
                }
            }
        }
        assert(as_map(after).contains_key(name));
    }
    assert forall|name: Seq<char>| #[trigger]
        as_map(after).contains_key(name) implies results::hidden(name) || out_named(named, name)
        || counted.contains(name) by {
        if exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).0 == name {
            let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).0 == name;
            if i < base.len() {
                assert(set[i] == base[i]);
                assert(is_set(of, base[i].1, wants[i]));
                let k = choose|k: int|
                    0 <= k < out.len() && base[i].0@ == (#[trigger] out[k]).name@ && wants[i]
                        == column_want(out[k], beside[k]);
                assert(named[k].0 == name);
            }
        } else {
            let j = choose|j: int| 0 <= j < kn.names.len() && kn.names[j] == name;
            assert(keep[j]@ == name);
            if j < keep0.len() {
                assert(keep0[j]@ == name);
                let k = choose|k: int|
                    0 <= k < out.len() && (#[trigger] keep0[j])@ == (#[trigger] out[k]).name@;
                assert(named[k].0 == name);
            } else {
                let n = j - keep0.len();
                assert(keep[keep0.len() + n]@ == counted[n]);
                assert(counted[n] == name);
            }
        }
    }
    assert forall|p: int, from: Named|
        base.len() <= p < set.len() && #[trigger] set_reads(of, set[p].1, from) implies as_map(
        after,
    ).contains_key(set[p].0@) && one(as_map(after)[set[p].0@]) == value_of(
        super::given::row_alone(q.env, grouped),
        from,
    ) by {
        assert(ps[p].0 == set[p].0@);
        assert(as_map(after)[ps[p].0] == values[p]);
        assert(is_set(of, set[p].1, read_want(from)));
        assert(one(values[p]) == read_want(from)(q));
    }
}

// ---- What the lowering collects
/// Columns whose names are apart are so as `SELECT` has them too.
pub proof fn lemma_listed_apart(out: Seq<Listed>)
    requires
        names_apart(listed_names(out)),
    ensures
        super::select::apart(out),
{
    let named = listed_names(out);
    assert forall|i: int, j: int| 0 <= i < j < out.len() implies lower((#[trigger] out[i]).name@)
        != lower((#[trigger] out[j]).name@) by {
        assert(named[i].0 == out[i].name@);
        assert(named[j].0 == out[j].name@);
        assert(lower(named[i].0) != lower(named[j].0));
    }
}

/// More terms set are still `base` and more.
pub proof fn lemma_extended_more(
    of: Lower<'_, '_>,
    base: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    n: int,
)
    requires
        is_extended(of, base, set, n) || is_extended(of, base, set, n + 1),
    ensures
        is_extended(of, base, set, n as int + 1),
{
    assert forall|p: int| base.len() <= p < set.len() implies has_want(of, (#[trigger] set[p]).1)
        && exists|j: nat| j < n + 1 && set[p].0@ == #[trigger] sort_name(j) by {
        assert(has_want(of, set[p].1));
    }
}

/// What carrying a read for the order leaves: the column sorts by it, and at most one
/// term more is set, under the name of this place.
pub proof fn lemma_carried(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    from: Named,
    n: nat,
    by: Named,
    before: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    base: Seq<(String, Term)>,
)
    requires
        is_extended(of, base, before, n as int),
        from.unsaid is Some ==> by == from && set == before,
        from.unsaid is None ==> {
            ||| set == before && exists|k: int|
                0 <= k < out.len() && (#[trigger] out[k]).from.means().unsaid is None
                    && out[k].from.means().name == from.name && by == (Named {
                    name: out[k].name@,
                    holds: from.holds,
                    unsaid: None,
                    other: None,
                })
            ||| by == (Named { name: sort_name(n), holds: from.holds, unsaid: None, other: None })
                && set.len() == before.len() + 1 && set.drop_last() == before && set.last().0@
                == by.name && is_set(of, set.last().1, read_want(from))
        },
    ensures
        is_carried(of, listed_names(out), from, n, by, set),
        is_extended(of, base, set, n as int + 1),
        before.is_prefix_of(set),
{
    let named = listed_names(out);
    lemma_extended_more(of, base, before, n as int);
    if set == before {
        if from.unsaid is None {
            let k = choose|k: int|
                0 <= k < out.len() && (#[trigger] out[k]).from.means().unsaid is None
                    && out[k].from.means().name == from.name && by == (Named {
                    name: out[k].name@,
                    holds: from.holds,
                    unsaid: None,
                    other: None,
                });
            assert(named[k] == (out[k].name@, out[k].from.means()));
        }
    } else {
        let last = set.len() - 1;
        assert(set.drop_last() =~= before);
        assert forall|p: int| 0 <= p < before.len() implies #[trigger] set[p] == before[p] by {
            assert(set.drop_last()[p] == set[p]);
        }
        assert(before.is_prefix_of(set));
        assert(set[last].0@ == sort_name(n));
        assert(set_reads(of, set[last].1, from));
        assert(has_want(of, set[last].1));
        assert(set.take(base.len() as int) =~= base) by {
            assert(before.take(base.len() as int) =~= base);
            assert forall|p: int| 0 <= p < base.len() implies set.take(base.len() as int)[p]
                == #[trigger] base[p] by {
                assert(set[p] == before[p]);
                assert(before.take(base.len() as int)[p] == before[p]);
            }
        }
        assert forall|p: int| base.len() <= p < set.len() implies has_want(
            of,
            (#[trigger] set[p]).1,
        ) && exists|j: nat| j < n + 1 && set[p].0@ == #[trigger] sort_name(j) by {
            if p < last {
                assert(set[p] == before[p]);
                assert(has_want(of, before[p].1));
            } else {
                assert(set[p].0@ == sort_name(n));
            }
        }
        assert forall|p: int, r: int| base.len() <= p < r < set.len() implies (#[trigger] set[p]).0@
            != (#[trigger] set[r]).0@ by {
            assert(set[p] == before[p]);
            if r < last {
                assert(set[r] == before[r]);
                assert(before[p].0@ != before[r].0@);
            } else {
                let j = choose|j: nat| j < n && before[p].0@ == #[trigger] sort_name(j);
                lemma_sort_names_apart(j, n);
            }
        }
    }
}

} // verus!
