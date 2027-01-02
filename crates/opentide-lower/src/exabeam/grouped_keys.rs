//! The keys of a group that it shows with the value of one of its rows, where case may
//! put texts together: what the group groups by then, and the function that picks the
//! value under the key's own name.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::{Selected, Shows};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::{Holds, lemma_raw, raw};
#[cfg(verus_keep_ghost)]
use super::grouped_columns::are_counted;
#[cfg(verus_keep_ghost)]
use super::grouped_columns::{agg_places, is_made_agg};
#[cfg(verus_keep_ghost)]
use super::grouped_rows::is_of_function;
#[cfg(verus_keep_ghost)]
use super::grouped_runs::{agg_values, are_aggregates, lemma_aggs_read};
#[cfg(verus_keep_ghost)]
use super::grouped_told::apart;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Named, lower, starts, value_of};
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, lemma_aggregate_says, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_absent, lemma_there, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{is_said, is_simple, read_by};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};

verus! {

// ---- The names
/// Whether the group shows the value of one of its rows for the `j`th key, not the key.
pub open spec fn shows(keys: Seq<Named>, j: int) -> bool {
    (keys[j].holds is Text || keys[j].holds is Unknown) && !results::has_list(keys)
}

/// The name of the module's own that such a key is grouped by.
pub open spec fn g_name(j: nat) -> Seq<char> {
    seq!['$', 'g'] + decimal(j)
}

/// The names of the first `n` keys, one after the other.
pub open spec fn joined(keys: Seq<Named>, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 || n > keys.len() {
        Seq::empty()
    } else {
        joined(keys, n - 1) + keys[n - 1].name
    }
}

/// Whether a key has a name that begins as those of the module do.
pub open spec fn has_such_name(keys: Seq<Named>) -> bool {
    exists|j: int| 0 <= j < keys.len() && starts((#[trigger] keys[j]).name, "$g"@)
}

/// What follows the names of the module's own, so that no key has one of them.
pub open spec fn name_end(keys: Seq<Named>) -> Seq<char> {
    if has_such_name(keys) {
        joined(keys, keys.len() as int)
    } else {
        Seq::empty()
    }
}

/// What the `j`th key is grouped by.
pub open spec fn grouped_as(keys: Seq<Named>, j: int) -> Seq<char> {
    if shows(keys, j) {
        g_name(j as nat) + name_end(keys)
    } else {
        keys[j].name
    }
}

/// The names that a group groups its keys by.
pub open spec fn group_names(keys: Seq<Named>) -> Seq<Seq<char>> {
    Seq::new(keys.len(), |j: int| grouped_as(keys, j))
}

/// The names of all the keys are no longer than one after the other.
proof fn lemma_joined_long(keys: Seq<Named>, n: int, j: int)
    requires
        0 <= j < n <= keys.len(),
    ensures
        keys[j].name.len() <= joined(keys, n).len(),
    decreases n,
{
    if j < n - 1 {
        lemma_joined_long(keys, n - 1, j);
    }
}

/// A name of the module's own is hidden, no key's, and another's for another key.
pub proof fn lemma_group_names(keys: Seq<Named>)
    ensures
        group_names(keys).len() == keys.len(),
        forall|j: int|
            0 <= j < keys.len() && shows(keys, j) ==> results::hidden(
                #[trigger] group_names(keys)[j],
            ),
        forall|j: int|
            0 <= j < keys.len() && shows(keys, j) ==> (#[trigger] group_names(keys)[j]).len() >= 2
                && group_names(keys)[j][0] == '$' && group_names(keys)[j][1] == 'g',
        forall|i: int, j: int|
            0 <= i < keys.len() && 0 <= j < keys.len() && i != j && shows(keys, i) && shows(keys, j)
                ==> #[trigger] group_names(keys)[i] != #[trigger] group_names(keys)[j],
        forall|i: int, j: int|
            0 <= i < keys.len() && 0 <= j < keys.len() && shows(keys, i) ==> #[trigger] group_names(
                keys,
            )[i] != (#[trigger] keys[j]).name,
{
    let names = group_names(keys);
    let end = name_end(keys);
    assert forall|j: int| 0 <= j < keys.len() && shows(keys, j) implies results::hidden(
        #[trigger] names[j],
    ) && names[j].len() >= 2 && names[j][0] == '$' && names[j][1] == 'g' by {
        let name = names[j];
        assert(name == g_name(j as nat) + end);
        assert(name[0] == '$' && name[1] == 'g');
        reveal_strlit("$time");
        reveal_strlit("$arrived");
        reveal_strlit("$id");
        reveal_strlit("$source");
        reveal_strlit("$before");
        reveal_strlit("$before$time");
        reveal_strlit("$before$arrived");
        assert("$time"@[1] == 't');
        assert("$arrived"@[1] == 'a');
        assert("$id"@[1] == 'i');
        assert("$source"@[1] == 's');
        assert("$before"@[1] == 'b');
        assert("$before$time"@[1] == 'b');
        assert("$before$arrived"@[1] == 'b');
    }
    assert forall|i: int, j: int|
        0 <= i < keys.len() && 0 <= j < keys.len() && i != j && shows(keys, i) && shows(
            keys,
            j,
        ) implies #[trigger] names[i] != #[trigger] names[j] by {
        if names[i] == names[j] {
            lemma_decimal(i as nat);
            lemma_decimal(j as nat);
            let (a, b) = (g_name(i as nat), g_name(j as nat));
            assert(a.len() == b.len()) by {
                assert(names[i].len() == a.len() + end.len());
                assert(names[j].len() == b.len() + end.len());
            }
            assert(a =~= b) by {
                assert forall|k: int| 0 <= k < a.len() implies a[k] == b[k] by {
                    assert((a + end)[k] == a[k]);
                    assert((b + end)[k] == b[k]);
                }
            }
            assert(a.skip(2) =~= decimal(i as nat));
            assert(b.skip(2) =~= decimal(j as nat));
        }
    }
    assert forall|i: int, j: int|
        0 <= i < keys.len() && 0 <= j < keys.len() && shows(keys, i) implies #[trigger] names[i]
        != (#[trigger] keys[j]).name by {
        lemma_decimal(i as nat);
        if has_such_name(keys) {
            lemma_joined_long(keys, keys.len() as int, j);
            assert(names[i].len() > keys[j].name.len());
        } else if names[i] == keys[j].name {
            reveal_strlit("$g");
            assert(keys[j].name.take(2) =~= "$g"@);
            assert(starts(keys[j].name, "$g"@));
        }
    }
}

// ---- The keys that are shown
/// The keys before the `n`th that the group shows a row's value of.
pub open spec fn any_places(keys: Seq<Named>, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if shows(keys, n - 1) {
        any_places(keys, n - 1).push(n - 1)
    } else {
        any_places(keys, n - 1)
    }
}

/// All such keys.
pub open spec fn shown_places(keys: Seq<Named>) -> Seq<int> {
    any_places(keys, keys.len() as int)
}

/// Their names, under which the functions that pick a value give it.
pub open spec fn any_names(keys: Seq<Named>) -> Seq<Seq<char>> {
    shown_places(keys).map_values(|j: int| keys[j].name)
}

/// What the group shows of them, of what it shows of each key.
pub open spec fn shown_anys(keys: Seq<Named>, shown: Seq<Value>) -> Seq<Value> {
    shown_places(keys).map_values(|j: int| shown[j])
}

/// Each place is that of such a key, each of those has one, and they go up.
pub proof fn lemma_any_places(keys: Seq<Named>, n: int)
    requires
        0 <= n <= keys.len(),
    ensures
        forall|m: int|
            0 <= m < any_places(keys, n).len() ==> 0 <= #[trigger] any_places(keys, n)[m] < n
                && shows(keys, any_places(keys, n)[m]),
        forall|j: int|
            0 <= j < n && #[trigger] shows(keys, j) ==> exists|m: int|
                0 <= m < any_places(keys, n).len() && #[trigger] any_places(keys, n)[m] == j,
        forall|a: int, b: int|
            0 <= a < b < any_places(keys, n).len() ==> #[trigger] any_places(keys, n)[a]
                < #[trigger] any_places(keys, n)[b],
    decreases n,
{
    if n > 0 {
        lemma_any_places(keys, n - 1);
        let before = any_places(keys, n - 1);
        let now = any_places(keys, n);
        assert forall|m: int| 0 <= m < now.len() implies 0 <= #[trigger] now[m] < n && shows(
            keys,
            now[m],
        ) by {
            if m < before.len() {
                assert(now[m] == before[m]);
            }
        }
        assert forall|j: int| 0 <= j < n && #[trigger] shows(keys, j) implies exists|m: int|
            0 <= m < now.len() && #[trigger] now[m] == j by {
            if j < n - 1 {
                let m = choose|m: int| 0 <= m < before.len() && #[trigger] before[m] == j;
                assert(now[m] == j);
            } else {
                assert(now[before.len() as int] == j);
            }
        }
        assert forall|a: int, b: int| 0 <= a < b < now.len() implies #[trigger] now[a]
            < #[trigger] now[b] by {
            assert(now[a] == before[a]);
            if b < before.len() {
                assert(now[b] == before[b]);
            }
        }
    }
}

/// The columns of a group have each a name of their own: what it groups by, and what
/// its functions give.
pub proof fn lemma_columns_apart(keys: Seq<Named>, counted: Seq<Seq<char>>)
    requires
        apart(keys),
        forall|a: int, b: int|
            0 <= a < b < counted.len() ==> #[trigger] counted[a] != #[trigger] counted[b],
        forall|j: int, n: int|
            0 <= j < keys.len() && 0 <= n < counted.len() ==> lower((#[trigger] keys[j]).name)
                != lower(#[trigger] counted[n]),
        are_counted(counted),
    ensures
        forall|a: int, b: int|
            0 <= a < b < group_names(keys).len() ==> group_names(keys)[a] != group_names(keys)[b],
        ({
            let all = counted + any_names(keys);
            &&& forall|a: int, b: int| 0 <= a < b < all.len() ==> all[a] != all[b]
            &&& forall|j: int, n: int|
                0 <= j < keys.len() && 0 <= n < all.len() ==> #[trigger] group_names(keys)[j]
                    != #[trigger] all[n]
        }),
{
    let names = group_names(keys);
    let places = shown_places(keys);
    let all = counted + any_names(keys);
    lemma_group_names(keys);
    lemma_any_places(keys, keys.len() as int);
    assert forall|a: int, b: int| 0 <= a < b < keys.len() implies (#[trigger] keys[a]).name != (
    #[trigger] keys[b]).name by {
        assert(lower(keys[a].name) != lower(keys[b].name));
    }
    assert forall|a: int, b: int| 0 <= a < b < names.len() implies names[a] != names[b] by {
        if !shows(keys, a) && !shows(keys, b) {
            assert(names[a] == keys[a].name);
            assert(names[b] == keys[b].name);
        } else if !shows(keys, a) {
            assert(names[a] == keys[a].name);
        } else if !shows(keys, b) {
            assert(names[b] == keys[b].name);
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < all.len() implies all[a] != all[b] by {
        if b < counted.len() {
            assert(all[a] == counted[a] && all[b] == counted[b]);
        } else {
            let j = places[b - counted.len()];
            assert(all[b] == keys[j].name);
            if a < counted.len() {
                assert(all[a] == counted[a]);
                assert(lower(keys[j].name) != lower(counted[a]));
            } else {
                let i = places[a - counted.len()];
                assert(all[a] == keys[i].name);
                assert(i < j);
                assert(keys[i].name != keys[j].name);
            }
        }
    }
    assert forall|j: int, n: int|
        0 <= j < keys.len() && 0 <= n < all.len() implies #[trigger] names[j]
        != #[trigger] all[n] by {
        if n < counted.len() {
            assert(all[n] == counted[n]);
            if shows(keys, j) {
                reveal_strlit("$");
                reveal_strlit("$f");
                reveal_strlit("$g");
                assert(names[j].take(1) =~= "$"@);
                assert(names[j][1] == 'g');
                if names[j] == counted[n] {
                    assert(starts(counted[n], "$f"@));
                    assert(counted[n].take(2)[1] == counted[n][1]);
                }
            } else {
                assert(names[j] == keys[j].name);
                assert(lower(keys[j].name) != lower(counted[n]));
            }
        } else {
            let i = places[n - counted.len()];
            assert(all[n] == keys[i].name);
            if !shows(keys, j) {
                assert(names[j] == keys[j].name);
                assert(shows(keys, i));
                assert(i != j);
                if i < j {
                    assert(keys[i].name != keys[j].name);
                } else {
                    assert(keys[j].name != keys[i].name);
                }
            }
        }
    }
}

// ---- The values that are shown
/// Whether these are what a group may show of its keys: `results` has each, and each is
/// one value.
pub open spec fn are_shown(
    s: Setting,
    k: Known,
    rows: Seq<Row>,
    members: Seq<int>,
    keys: Seq<Named>,
    key: Seq<Value>,
    shown: Seq<Value>,
) -> bool {
    &&& shown.len() == keys.len()
    &&& forall|j: int|
        0 <= j < keys.len() ==> results::is_shown_key(
            s,
            k,
            rows,
            members,
            keys,
            j,
            key[j],
            #[trigger] shown[j],
        ) && one(shown[j]) == shown[j]
}

/// Whether an aggregate, as read, picks one value of a key's column, under its name.
pub open spec fn is_any_agg(key: Named, a: means::Aggregate) -> bool {
    &&& a.name == key.name
    &&& is_simple(a)
    &&& a.agg is Any
    &&& a.of is Some
    &&& forall|w: World, here: Scope|
        admits(w.module, w.env) ==> #[trigger] gives(w, a.of->0, here, raw(w.env, key, here.row))
}

/// Whether an aggregate, as made, is that one.
pub open spec fn is_any_made(key: Named, made: formal::Json) -> bool {
    exists|of: Term| #[trigger]
        dressed(made, aggregate_json(key.name, Agg::Any(of))) && forall|w: World, here: Scope|
            admits(w.module, w.env) ==> #[trigger] worth(w, of, here, raw(w.env, key, here.row))
}

/// An aggregate as made is read as one that picks a value of its key.
pub proof fn lemma_any_read(key: Named, made: formal::Json, a: means::Aggregate)
    requires
        is_any_made(key, made),
        says_aggregate(made, a),
    ensures
        is_any_agg(key, a),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("skip_missing");
    reveal_strlit("empty");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("any");
    let of = choose|of: Term| #[trigger]
        dressed(made, aggregate_json(key.name, Agg::Any(of))) && forall|w: World, here: Scope|
            admits(w.module, w.env) ==> #[trigger] worth(w, of, here, raw(w.env, key, here.row));
    let plain = aggregate_json(key.name, Agg::Any(of));
    let members = plain->Object_0;
    lemma_absent(members);
    assert(Agg::Any(of).says().1 =~= Seq::<(Seq<char>, formal::Json)>::empty());
    assert(members =~= seq![
        ("name"@, formal::Json::Str(key.name)),
        ("agg"@, formal::Json::Str("any"@)),
        ("of"@, of.formal()),
    ]);
    lemma_there(members, 0);
    lemma_there(members, 1);
    lemma_there(members, 2);
    assert(get(made, "name"@) == get(plain, "name"@));
    assert(get(made, "agg"@) == get(plain, "agg"@));
    assert(get(made, "of"@) == get(plain, "of"@));
    assert(get(made, "where"@) == get(plain, "where"@));
    assert(get(made, "elements"@) == get(plain, "elements"@));
    assert(get(made, "skip_missing"@) == get(plain, "skip_missing"@));
    assert(get(made, "order"@) == get(plain, "order"@));
    assert(get(made, "max"@) == get(plain, "max"@));
    assert(get(made, "estimate"@) == get(plain, "estimate"@));
    lemma_aggregate_says(made, a);
    reveal(opentide_semantics::form::agg);
    assert(a.of is Some);
    assert forall|w: World, here: Scope| admits(w.module, w.env) implies #[trigger] gives(
        w,
        a.of->0,
        here,
        raw(w.env, key, here.row),
    ) by {
        assert(says_term(of.formal(), a.of->0));
        assert(worth(w, of, here, raw(w.env, key, here.row)));
    }
}

/// What the aggregates that pick a value read of a row.
pub open spec fn any_values(e: opentide_semantics::env::Env, keys: Seq<Named>) -> Seq<
    Option<spec_fn(Record) -> Value>,
> {
    shown_places(keys).map_values(|j: int| Some(|row: Record| raw(e, keys[j], row)))
}

/// What one of them says of the rows of a group is the value of one of those.
pub proof fn lemma_any_said(
    s: Setting,
    k: Known,
    key: Named,
    a: means::Aggregate,
    rows: Table,
    before: Seq<Row>,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
    v: Value,
)
    requires
        a.agg is Any,
        forall|row: Record| #[trigger] value(row) == raw(s.env, key, row),
        is_said(s.env, a, rows, members, Some(value), v),
        before.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] before[i]).row == rows[i].row,
        forall|m: int| 0 <= m < members.len() ==> 0 <= #[trigger] members[m] < rows.len(),
        members.len() > 0,
    ensures
        exists|n: int|
            0 <= n < members.len() && v == value_of(
                results::asked(s, k, before[#[trigger] members[n]].row),
                key,
            ),
        one(v) == v,
{
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, members.len()) && {
            let every = order.map_values(|i: int| one(value(rows[members[i]].row)));
            v == opentide_semantics::aggregate::aggregated(s.env, a, every, present(every))
        };
    let every = order.map_values(|i: int| one(value(rows[members[i]].row)));
    let read = present(every);
    assert forall|i: int| 0 <= i < order.len() implies #[trigger] every[i] == value_of(
        results::asked(s, k, before[members[order[i]]].row),
        key,
    ) && one(every[i]) == every[i] by {
        let m = order[i];
        assert(0 <= m < members.len());
        let row = before[members[m]].row;
        assert(row == rows[members[m]].row);
        lemma_raw(results::asked(s, k, row), key);
    }
    let there = |v: Value| !(v is Missing);
    assert(read == every.filter(there));
    let i: int = if read.len() == 0 {
        assert(v == Value::Missing);
        assert(every.len() > 0);
        if !(every[0] is Missing) {
            every.lemma_filter_contains(there, 0);
        }
        0
    } else {
        assert(v == read[0]);
        every.lemma_filter_contains_rev(there, read[0]);
        choose|i: int| 0 <= i < every.len() && every[i] == read[0]
    };
    assert(v == every[i]);
    let n = order[i];
    assert(v == value_of(results::asked(s, k, before[members[n]].row), key));
}

/// The functions of a group, and those that pick a value of a key, read what they are
/// said to.
pub(super) proof fn lemma_all_read(
    w: World,
    at: Scope,
    q: Asked,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    counted: Seq<Seq<char>>,
    aggs: Seq<formal::Json>,
    made: Seq<means::Aggregate>,
)
    requires
        admits(w.module, w.env),
        are_aggregates(q, keys, columns, counted, aggs),
        made.len() == aggs.len() + shown_places(keys).len(),
        forall|n: int| 0 <= n < aggs.len() ==> says_aggregate(aggs[n], #[trigger] made[n]),
        forall|m: int|
            0 <= m < shown_places(keys).len() ==> is_any_agg(
                keys[#[trigger] shown_places(keys)[m]],
                made[aggs.len() + m],
            ),
    ensures
        read_by(w, made, at, agg_values(w.env, q, columns) + any_values(w.env, keys)),
        forall|n: int|
            0 <= n < counted.len() ==> {
                let column = columns[agg_places(columns, columns.len() as int)[n]];
                &&& (#[trigger] made.take(counted.len() as int)[n]).name == counted[n]
                &&& made.take(counted.len() as int)[n].empty == Some(Value::Missing)
                &&& column.shows matches Shows::Aggregate(function, field) && (field is None
                    ==> made.take(counted.len() as int)[n].agg is Count) && (field is Some
                    ==> is_of_function(made.take(counted.len() as int)[n].agg, function))
            },
        Seq::new(made.len(), |n: int| made[n].name) =~= counted + any_names(keys),
{
    let n = counted.len() as int;
    let first = made.take(n);
    assert forall|k: int| 0 <= k < first.len() implies says_aggregate(
        aggs[k],
        #[trigger] first[k],
    ) by {
        assert(first[k] == made[k]);
    }
    lemma_aggs_read(w, at, q, keys, columns, counted, aggs, first);
    let counted_values = agg_values(w.env, q, columns);
    let picked_values = any_values(w.env, keys);
    let read = counted_values + picked_values;
    assert(counted_values.len() == n);
    assert(read.len() == made.len());
    assert forall|k: int| 0 <= k < made.len() implies {
        &&& is_simple(#[trigger] made[k])
        &&& (made[k].of is None <==> read[k] is None)
        &&& made[k].of is None ==> made[k].agg is Count
        &&& made[k].name == (counted + any_names(keys))[k]
    } by {
        if k < n {
            assert(made[k] == first[k]);
            assert(read[k] == counted_values[k]);
        } else {
            let m = k - n;
            assert(is_any_agg(keys[shown_places(keys)[m]], made[aggs.len() + m]));
            assert(read[k] == picked_values[m]);
        }
    }
    assert forall|here: Scope, k: int|
        #![trigger crate::told::rows::within(here, at), made[k]]
        crate::told::rows::within(here, at) && 0 <= k < made.len() implies (made[k].of matches Some(
        x,
    ) ==> gives(w, x, here, (read[k]->Some_0)(here.row))) by {
        if k < n {
            assert(made[k] == first[k]);
            assert(read[k] == counted_values[k]);
        } else {
            let m = k - n;
            let key = keys[shown_places(keys)[m]];
            assert(is_any_agg(key, made[aggs.len() + m]));
            assert(read[k] == picked_values[m]);
            assert(gives(w, made[k].of->0, here, raw(w.env, key, here.row)));
        }
    }
}

/// What the group shows of each key: what its function picked, else the key.
pub open spec fn picked(keys: Seq<Named>, values: Seq<Value>, anys: Seq<Value>) -> Seq<Value> {
    Seq::new(
        keys.len(),
        |j: int|
            if shows(keys, j) {
                anys[choose|m: int|
                    0 <= m < shown_places(keys).len() && #[trigger] shown_places(keys)[m] == j]
            } else {
                values[j]
            },
    )
}

/// What a group shows of its keys is what `results` may, and what its functions picked.
pub(super) proof fn lemma_picked(
    w: World,
    s: Setting,
    k: Known,
    keys: Seq<Named>,
    counted: Seq<Seq<char>>,
    made: Seq<means::Aggregate>,
    rows: Table,
    before: Seq<Row>,
    group: opentide_semantics::keys::Group,
    got: Seq<Value>,
)
    requires
        s.env == w.env,
        made.len() == counted.len() + shown_places(keys).len(),
        got.len() == made.len(),
        forall|m: int|
            0 <= m < shown_places(keys).len() ==> is_any_agg(
                keys[#[trigger] shown_places(keys)[m]],
                made[counted.len() + m],
            ),
        forall|m: int|
            0 <= m < shown_places(keys).len() ==> is_said(
                w.env,
                made[counted.len() + m],
                rows,
                group.rows,
                #[trigger] any_values(w.env, keys)[m],
                got[counted.len() + m],
            ),
        before.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] before[i]).row == rows[i].row,
        forall|m: int| 0 <= m < group.rows.len() ==> 0 <= #[trigger] group.rows[m] < rows.len(),
        keys.len() > 0 ==> group.rows.len() > 0,
        group.values.len() == keys.len(),
        forall|j: int| 0 <= j < keys.len() ==> one(#[trigger] group.values[j]) == group.values[j],
    ensures
        are_shown(
            s,
            k,
            before,
            group.rows,
            keys,
            group.values,
            picked(keys, group.values, got.skip(counted.len() as int)),
        ),
        shown_anys(keys, picked(keys, group.values, got.skip(counted.len() as int))) =~= got.skip(
            counted.len() as int,
        ),
{
    let n = counted.len() as int;
    let anys = got.skip(n);
    let places = shown_places(keys);
    let shown = picked(keys, group.values, anys);
    lemma_any_places(keys, keys.len() as int);
    assert forall|m: int| 0 <= m < places.len() implies shown[#[trigger] places[m]] == anys[m] by {
        let j = places[m];
        assert(shows(keys, j));
        let other = choose|o: int| 0 <= o < places.len() && #[trigger] places[o] == j;
        if other < m {
            assert(places[other] < places[m]);
        }
        if m < other {
            assert(places[m] < places[other]);
        }
    }
    assert forall|j: int| 0 <= j < keys.len() implies results::is_shown_key(
        s,
        k,
        before,
        group.rows,
        keys,
        j,
        group.values[j],
        #[trigger] shown[j],
    ) && one(shown[j]) == shown[j] by {
        if shows(keys, j) {
            let m = choose|m: int| 0 <= m < places.len() && #[trigger] places[m] == j;
            assert(shown[j] == anys[m]);
            assert(anys[m] == got[n + m]);
            assert(is_any_agg(keys[places[m]], made[counted.len() + m]));
            let value = any_values(w.env, keys)[m]->Some_0;
            assert(is_said(
                w.env,
                made[counted.len() + m],
                rows,
                group.rows,
                any_values(w.env, keys)[m],
                got[counted.len() + m],
            ));
            assert forall|row: Record| #[trigger] value(row) == raw(s.env, keys[j], row) by {}
            lemma_any_said(s, k, keys[j], made[n + m], rows, before, group.rows, value, anys[m]);
        } else {
            assert(shown[j] == group.values[j]);
        }
    }
    assert(shown_anys(keys, shown) =~= anys);
}

} // verus!
