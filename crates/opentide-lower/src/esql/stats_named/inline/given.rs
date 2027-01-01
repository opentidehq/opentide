//! What the `apply` of an `INLINE STATS` gives: the rows of the input, each with its keys as
//! columns and what [`stages::inline_command`](super::super::super::stages::inline_command) says of
//! its groups.
//!
//! Verus: proved in #5242
//!
//! Of an `apply` over a plan whose rows read as the input's with the keys set and the names gone
//! ([`reads_based`]), and a plan that finds the groups. That those two plans are what [`Lower::inline_stats`] writes is
//! not said here.
//!
//! Only ghost code: a normal build has none of it.
//!
//! [`Lower::inline_stats`]: super::super::super::expr::Lower::inline_stats
use opentide_esql::reading::Stats;
use opentide_semantics::env::{Scope, Stop, Table, Tuple, as_map, behind};
use opentide_semantics::keys::{Group, choices, different_keys, product, those, with_ints};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::merged;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over, value_at, with};
use opentide_semantics::words::{Clash, ListKey, MissingKey};
use vstd::prelude::*;

use super::super::super::columns_proof::{flat, flat_row, lemma_doubled_one, lemma_flat_reads};
use super::super::super::meaning::Columns;
use super::super::super::stages::{
    Flow, Told, behind_inline, given_columns, group_values, in_any_order, inline_command,
    key_columns, keyed_row, of_its_groups, put_all, row_keys_of, single_keys, stats_command,
    stats_groups, titles,
};
use super::super::super::stats_over_proof::{lemma_bared_at, reads_alike};
use super::super::super::stats_proof::{alike_rows, bared, named_in_order, rendered, stats_step};
use super::found::{at_name, is_finding, is_found, lemma_finding, places_of, values_at};
use super::looked::{
    are_those, key_values, lemma_behind_one, lemma_filtered_within, lemma_group_keys,
    lemma_group_reads, lemma_of_groups, lemma_places, lemma_row_reads, lemma_titles, stored_all,
    well_named,
};
use crate::told::applied::{beside, lemma_all_rows_given, lemma_keys, lemma_with_map, passed_in};
use crate::told::groups::{is_grouped, keys_in, lemma_different};
use crate::told::joined::{lemma_apply_runs, lemma_pair_columns, run_gives, run_place};
use crate::told::rows::set_on;
use crate::told::unordered::lemma_product_has;
use crate::told::{gives, lemma_plain_gives};

verus! {

// The groups that the `STATS` gives ------------------------------------------------------
/// The rows of the proven `STATS` are those that the meaning says, as the join reads them.
pub(super) proof fn lemma_stats_those(t: Told, cols: Columns, of: Stats, before: Flow, after: Flow)
    requires
        before.cols == cols,
        stats_step(t, of)(before, after),
        named_in_order(after.rows),
        forall|g: int| 0 <= g < after.rows.len() ==> flat_row((#[trigger] after.rows[g]).row),
    ensures
        exists|groups: Seq<Group>, said: Seq<Seq<Value>>| #[trigger]
            are_those(t, cols, before.rows, of, groups, said, after.rows),
{
    hide(rendered);
    let bare = choose|bare: Flow| #[trigger]
        stats_command(t, of.by@, of.gives@, before, bare) && after.cols == bare.cols && after.series
            == bare.series && alike_rows(after.rows, bare.rows, titles(t, of.by@));
    let groups = choose|groups: Seq<Group>|
        {
            &&& #[trigger] stats_groups(t, cols, before.rows, of.by@, of.gives@, groups)
            &&& bare.rows.len() == groups.len()
            &&& forall|g: int|
                0 <= g < groups.len() ==> {
                    &&& (#[trigger] bare.rows[g]).behind == behind(
                        those(before.rows, groups[g].rows),
                    )
                    &&& exists|values: Seq<Value>|
                        {
                            &&& #[trigger] group_values(
                                t,
                                cols,
                                before.rows,
                                of.by@,
                                of.gives@,
                                groups[g],
                                values,
                            )
                            &&& bare.rows[g].row == put_all(
                                put_all(Seq::empty(), titles(t, of.by@), groups[g].values),
                                titles(t, of.gives@),
                                values,
                            )
                        }
                }
        };
    let said = Seq::new(
        groups.len(),
        |g: int|
            choose|values: Seq<Value>|
                {
                    &&& #[trigger] group_values(
                        t,
                        cols,
                        before.rows,
                        of.by@,
                        of.gives@,
                        groups[g],
                        values,
                    )
                    &&& bare.rows[g].row == put_all(
                        put_all(Seq::empty(), titles(t, of.by@), groups[g].values),
                        titles(t, of.gives@),
                        values,
                    )
                },
    );
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& group_values(t, cols, before.rows, of.by@, of.gives@, groups[g], #[trigger] said[g])
        &&& after.rows[g].behind == behind(those(before.rows, groups[g].rows))
        &&& flat_row(after.rows[g].row)
        &&& reads_alike(
            after.rows[g].row,
            put_all(
                put_all(Seq::empty(), titles(t, of.by@), groups[g].values),
                titles(t, of.gives@),
                said[g],
            ),
            titles(t, of.by@),
        )
    } by {
        assert(bare.rows[g].behind == behind(those(before.rows, groups[g].rows)));
        let row = after.rows[g].row;
        assert(in_order(row));
        assert(rendered(bare.rows[g].row, titles(t, of.by@)) == bared(row));
        assert forall|name: Text| #[trigger]
            one(value_at(row, name)) == one(
                value_at(rendered(bare.rows[g].row, titles(t, of.by@)), name),
            ) by {
            lemma_bared_at(row, name);
            opentide_semantics::value::lemma_one_is_the_same_key(value_at(row, name));
            super::super::super::columns_proof::lemma_one_one(value_at(row, name));
        }
    }
    assert(are_those(t, cols, before.rows, of, groups, said, after.rows));
}

// What a row is given --------------------------------------------------------------------
/// What is passed in for a row: what it has under the names of the keys.
pub(super) open spec fn handed(keys: Seq<Text>, row: Record) -> Seq<Value> {
    Seq::new(keys.len(), |k: int| at_name(keys[k])(row))
}

/// The parameters that an `apply` passes in are there under their names.
proof fn lemma_passed_map(names: Seq<Text>, values: Seq<Value>)
    requires
        names.len() <= values.len(),
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
    ensures
        forall|k: int|
            0 <= k < names.len() ==> {
                &&& as_map(
                    over(Seq::empty(), Seq::new(names.len(), |i: int| (names[i], values[i]))),
                ).contains_key(#[trigger] names[k])
                &&& as_map(
                    over(Seq::empty(), Seq::new(names.len(), |i: int| (names[i], values[i]))),
                )[names[k]] == values[k]
            },
    decreases names.len(),
{
    if names.len() > 0 {
        let n = names.len() - 1;
        let fewer = names.drop_last();
        let all = Seq::new(names.len(), |i: int| (names[i], values[i]));
        let less = Seq::new(fewer.len(), |i: int| (fewer[i], values[i]));
        assert(all.drop_last() =~= less);
        assert forall|i: int, j: int| 0 <= i < j < fewer.len() implies #[trigger] fewer[i]
            != #[trigger] fewer[j] by {
            assert(names[i] != names[j]);
        }
        lemma_passed_map(fewer, values);
        let none: Record = Seq::empty();
        assert(over(none, all) == with(over(none, less), names[n], values[n]));
        lemma_with_map(over(none, less), names[n], values[n]);
        assert forall|k: int| 0 <= k < names.len() implies {
            &&& as_map(over(none, all)).contains_key(#[trigger] names[k])
            &&& as_map(over(none, all))[names[k]] == values[k]
        } by {
            if k < n {
                assert(fewer[k] == names[k]);
                assert(names[k] != names[n]);
            }
        }
    }
}

/// No value of a key of a group is a list, where no column of a row holds lists of lists.
proof fn lemma_group_single(
    t: Told,
    cols: Columns,
    rows: Table,
    of: Stats,
    groups: Seq<Group>,
    g: int,
    c: int,
)
    requires
        of.by@.len() > 0,
        stats_groups(t, cols, rows, of.by@, of.gives@, groups),
        0 <= g < groups.len(),
        0 <= c < of.by@.len(),
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < of.by@.len() ==> flat(
                #[trigger] key_values(t, cols, of.by@, rows[i].row)[k],
            ),
        well_named(t, of),
    ensures
        !(groups[g].values[c] is List),
{
    let keys = |r: Record| row_keys_of(t, cols, rows, of.by@, r);
    assert(is_grouped(rows, keys, groups));
    let first = groups[g].rows[0];
    assert(groups[g].rows.contains(first));
    let own = key_values(t, cols, of.by@, rows[first].row);
    super::looked::lemma_key_terms(t, cols, rows, of, rows[first].row);
    assert(keys(rows[first].row) == keys_in(MissingKey::Same, ListKey::Each, own));
    assert(keys(rows[first].row).contains(groups[g].values));
    let columns = own.map_values(|v: Value| choices(v, ListKey::Each));
    let ways = product(columns);
    let found = different_keys(ways);
    assert(found == keys_in(MissingKey::Same, ListKey::Each, own));
    lemma_different(ways);
    let w = groups[g].values;
    let i = choose|i: int| 0 <= i < found.len() && found[i] == w;
    assert(ways.contains(found[i]));
    lemma_product_has(columns, w);
    assert(columns[c].contains(w[c]));
    assert(flat(own[c]));
    assert(columns[c] == choices(own[c], ListKey::Each));
    let taken = choices(own[c], ListKey::Each);
    let n = choose|n: int| 0 <= n < taken.len() && taken[n] == w[c];
    reveal_with_fuel(one, 2);
    assert(!(taken[n] is List)) by {
        if own[c] is List && own[c]->List_0.len() > 0 && one(own[c]) is List {
            let x = one(own[c])->List_0[n];
            assert(taken[n] == one(x));
        }
    }
}

/// Values of one each give nothing else.
proof fn lemma_one_each<T>(of: Seq<T>)
    ensures
        Seq::new(of.len(), |i: int| seq![of[i]]).flatten() == of,
    decreases of.len(),
{
    let singles = Seq::new(of.len(), |i: int| seq![of[i]]);
    if of.len() > 0 {
        let less = of.drop_last();
        let few = Seq::new(less.len(), |i: int| seq![less[i]]);
        lemma_one_each(less);
        few.lemma_flatten_push(seq![of.last()]);
        assert(few.push(seq![of.last()]) =~= singles);
        assert(less + seq![of.last()] =~= of);
    } else {
        assert(singles =~= Seq::empty());
    }
}

// The rows --------------------------------------------------------------------------------
/// What is asked of the rows that come in: their names stand in order, no column holds a map
/// or lists of lists, also not as the key that it is, and a key is no empty list and no list
/// of one.
pub(super) open spec fn rows_asked(t: Told, cols: Columns, rows: Table, of: Stats) -> bool {
    &&& named_in_order(rows)
    &&& forall|i: int, k: int|
        0 <= i < rows.len() && 0 <= k < of.by@.len() ==> {
            let v = #[trigger] key_values(t, cols, of.by@, rows[i].row)[k];
            flat(v) && one(v) == v && v != Value::List(Seq::empty())
        }
}

/// Each row of the input with its keys set and the names that are given gone.
pub(super) open spec fn based(
    t: Told,
    cols: Columns,
    rows: Table,
    of: Stats,
    set: Seq<(Text, means::Term)>,
    drop: means::Naming,
) -> Table {
    Seq::new(
        rows.len(),
        |i: int|
            Tuple {
                row: set_on(rows[i].row, set, None, drop, key_values(t, cols, of.by@, rows[i].row)),
                behind: rows[i].behind,
            },
    )
}

/// Whether a row reads under every name as one of [`based`], behind the same events. A row of
/// the plan need not be the same record: it has no column for a key that is its own and that
/// the row lacks, where `based` has a null.
pub(super) open spec fn reads_based(row: Tuple, of: Tuple) -> bool {
    &&& row.behind == of.behind
    &&& forall|s: Text| #[trigger] value_at(row.row, s) == value_at(of.row, s)
}

/// A row that has the columns of another reads as it does beside what is found.
proof fn lemma_beside_alike(a: Record, b: Record, more: Record, bare: Record)
    requires
        forall|s: Text| #[trigger] value_at(a, s) == value_at(b, s),
        reads_alike(merged(b, more), bare, Seq::empty()),
    ensures
        reads_alike(merged(a, more), bare, Seq::empty()),
{
    assert forall|s: Text| #[trigger]
        one(value_at(merged(a, more), s)) == one(value_at(rendered(bare, Seq::empty()), s)) by {
        lemma_pair_columns(a, more, Clash::Right, s);
        lemma_pair_columns(b, more, Clash::Right, s);
        assert(value_at(a, s) == value_at(b, s));
        assert(one(value_at(merged(b, more), s)) == one(value_at(rendered(bare, Seq::empty()), s)));
    }
}

/// The row that the `apply` gives for a row of the input.
#[verifier::spinoff_prover]
proof fn lemma_one_row(
    t: Told,
    cols: Columns,
    rows: Table,
    of: Stats,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    given: Table,
    i: int,
    w: World,
    find: means::Plan,
    input: means::Plan,
    at: Scope,
    base: Tuple,
    set: Seq<(Text, means::Term)>,
    drop: means::Naming,
) -> (out: (Tuple, Seq<Value>))
    requires
        of.by@.len() > 0,
        well_named(t, of),
        rows_asked(t, cols, rows, of),
        are_those(t, cols, rows, of, groups, said, given),
        0 <= i < rows.len(),
        is_finding(find, input, stored_all(titles(t, of.by@)), stored_all(titles(t, of.gives@))),
        forall|there: Scope| #[trigger] table(w, input, there) == Ok::<Table, Stop>(given),
        set.len() == of.by@.len(),
        forall|k: int|
            0 <= k < set.len() ==> (#[trigger] set[k]).0 == stored_all(titles(t, of.by@))[k],
        drop.names == stored_all(titles(t, of.gives@)) && drop.like.len() == 0,
        reads_based(base, based(t, cols, rows, of, set, drop)[i]),
        flat_row(base.row),
    ensures
        run_gives(
            w,
            find,
            at,
            i,
            base,
            passed_in(
                Seq::new(
                    of.by@.len(),
                    |k: int|
                        (
                            stored_all(titles(t, of.by@))[k],
                            means::Term::Param(stored_all(titles(t, of.by@))[k]),
                        ),
                ),
                handed(stored_all(titles(t, of.by@)), base.row),
            ),
            true,
        ) == Ok::<Table, Stop>(seq![out.0]),
        out.1.len() == of.gives@.len(),
        forall|k: int|
            0 <= k < of.gives@.len() ==> in_any_order(
                of_its_groups(groups, said, i, k),
                #[trigger] out.1[k],
            ),
        reads_alike(
            out.0.row,
            put_all(keyed_row(t, cols, rows, of.by@, rows[i].row), titles(t, of.gives@), out.1),
            Seq::empty(),
        ),
        behind_inline(rows, groups, i, out.0.behind),
{
    hide(reads_alike);
    hide(are_those);
    hide(is_found);
    lemma_titles(t, of);
    let (by, gives_names) = (titles(t, of.by@), titles(t, of.gives@));
    let (keys, names) = (stored_all(by), stored_all(gives_names));
    let own = key_values(t, cols, of.by@, rows[i].row);
    let params = Seq::new(of.by@.len(), |k: int| (keys[k], means::Term::Param(keys[k])));
    let values = handed(keys, base.row);
    assert forall|a: int, b: int| 0 <= a < b < keys.len() implies #[trigger] keys[a]
        != #[trigger] keys[b] by {
        lemma_doubled_one(by[a], by[b]);
    }
    assert(values =~= own) by {
        assert forall|k: int| 0 <= k < keys.len() implies #[trigger] values[k] == own[k] by {
            super::looked::lemma_based_at(rows[i].row, keys, own, names, set, drop, keys[k]);
            lemma_flat_reads(base.row, keys[k]);
            assert(value_at(base.row, keys[k]) == value_at(
                based(t, cols, rows, of, set, drop)[i].row,
                keys[k],
            ));
            assert(flat(own[k]) && one(own[k]) == own[k]);
        }
    }
    let passed = passed_in(params, values);
    let there = run_place(at, i, base.row, passed);
    assert(passed == over(Seq::empty(), Seq::new(keys.len(), |k: int| (keys[k], values[k])))) by {
        assert(Seq::new(params.len(), |k: int| (params[k].0, values[k])) =~= Seq::new(
            keys.len(),
            |k: int| (keys[k], values[k]),
        ));
    }
    lemma_passed_map(keys, values);
    assert forall|k: int| 0 <= k < keys.len() implies there.params.contains_key(#[trigger] keys[k])
        && there.params[keys[k]] == own[k] && one(own[k]) != Value::List(Seq::empty()) by {
        assert(values[k] == own[k]);
        assert(flat(own[k]) && one(own[k]) == own[k]);
    }
    assert forall|g: int, k: int| 0 <= g < given.len() && 0 <= k < keys.len() implies !(
    #[trigger] at_name(keys[k])(given[g].row) is List) by {
        reveal(are_those);
        lemma_group_keys(t, cols, rows, of, groups, g);
        assert(group_values(t, cols, rows, of.by@, of.gives@, groups[g], said[g]));
        lemma_group_reads(t, of, groups[g].values, said[g], given[g].row);
        lemma_group_single(t, cols, rows, of, groups, g, k);
        assert(at_name(keys[k])(given[g].row) == one(with_ints(groups[g].values[k])));
    }
    assert forall|g: int, k: int| 0 <= g < given.len() && 0 <= k < names.len() implies flat(
        #[trigger] at_name(names[k])(given[g].row),
    ) by {
        reveal(are_those);
        assert(group_values(t, cols, rows, of.by@, of.gives@, groups[g], said[g]));
        assert(flat_row(given[g].row));
        lemma_flat_reads(given[g].row, names[k]);
        reveal_with_fuel(one, 2);
        assert(flat(one(value_at(given[g].row, names[k]))));
    }
    let found = lemma_finding(w, find, input, keys, names, there, given, own);
    let places = places_of(given, keys, own);
    let all_said = choose|s: Seq<Value>| #[trigger]
        is_found(given, places, names, s) && found.row == over(
            over(Seq::empty(), Seq::empty()),
            Seq::new(names.len(), |k: int| (names[k], s[k])),
        );
    assert(all_said.len() == of.gives@.len() && (forall|k: int|
        0 <= k < names.len() ==> super::found::has_these(
            values_at(given, places, names[k]),
            #[trigger] all_said[k],
        ))) by {
        reveal(is_found);
    }
    let meant = Seq::new(
        of.gives@.len(),
        |k: int|
            choose|x: Value| #[trigger]
                in_any_order(of_its_groups(groups, said, i, k), x) && one(x) == one(all_said[k]),
    );
    assert forall|k: int| 0 <= k < of.gives@.len() implies in_any_order(
        of_its_groups(groups, said, i, k),
        #[trigger] meant[k],
    ) && one(meant[k]) == one(all_said[k]) by {
        assert(super::found::has_these(values_at(given, places, names[k]), all_said[k]));
        lemma_of_groups(t, cols, rows, of, groups, said, given, i, k, all_said[k]);
    }
    let out = Tuple { row: merged(base.row, found.row), behind: base.behind.union(found.behind) };
    assert(run_gives(w, find, at, i, base, passed, true) == Ok::<Table, Stop>(seq![out])) by {
        assert(beside(base, seq![found]) =~= seq![out]);
    }
    assert(in_order(rows[i].row));
    lemma_row_reads(t, cols, rows, of, rows[i].row, all_said, meant, set, drop);
    lemma_beside_alike(
        base.row,
        based(t, cols, rows, of, set, drop)[i].row,
        found.row,
        put_all(keyed_row(t, cols, rows, of.by@, rows[i].row), titles(t, of.gives@), meant),
    );
    assert(behind_inline(rows, groups, i, out.behind)) by {
        reveal(are_those);
        lemma_places(t, cols, rows, of, groups, said, given, i);
        let every = Seq::new(groups.len(), |g: int| g);
        let has = |g: int| groups[g].rows.contains(i);
        lemma_filtered_within(every, has);
        broadcast use vstd::seq_lib::group_filter_ensures;

        assert forall|e: Text| #[trigger] out.behind.contains(e) implies rows[i].behind.contains(e)
            || exists|g: int|
            0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(i) && behind(
                those(rows, groups[g].rows),
            ).contains(e) by {
            if !rows[i].behind.contains(e) {
                assert(found.behind.contains(e));
                let of_places = places.map_values(|g: int| given[g]);
                lemma_behind_one(of_places, e);
                let m = choose|m: int|
                    0 <= m < of_places.len() && (#[trigger] of_places[m]).behind.contains(e);
                let g = places[m];
                assert(every.contains(g));
                assert(has(g));
                assert(group_values(t, cols, rows, of.by@, of.gives@, groups[g], said[g]));
                assert(given[g].behind == behind(those(rows, groups[g].rows)));
            }
        }
    }
    (out, meant)
}

/// The `apply` of an `INLINE STATS` with `BY` gives the rows of the input, in their order, each
/// as [`inline_command`] says.
pub(super) proof fn lemma_inline_rows(
    t: Told,
    of: Stats,
    before: Flow,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    given: Table,
    w: World,
    p: means::Plan,
    at: Scope,
    set: Seq<(Text, means::Term)>,
    drop: means::Naming,
    base: Table,
)
    requires
        of.by@.len() > 0,
        well_named(t, of),
        rows_asked(t, before.cols, before.rows, of),
        are_those(t, before.cols, before.rows, of, groups, said, given),
        set.len() == of.by@.len(),
        forall|k: int|
            0 <= k < set.len() ==> (#[trigger] set[k]).0 == stored_all(titles(t, of.by@))[k],
        drop.names == stored_all(titles(t, of.gives@)) && drop.like.len() == 0,
        base.len() == before.rows.len(),
        forall|i: int|
            0 <= i < base.len() ==> flat_row((#[trigger] base[i]).row) && reads_based(
                base[i],
                based(t, before.cols, before.rows, of, set, drop)[i],
            ),
        p matches means::Plan::Apply { input, params, plan, left, max, .. } && {
            &&& left
            &&& max is None
            &&& params == Seq::new(
                of.by@.len(),
                |k: int|
                    (
                        stored_all(titles(t, of.by@))[k],
                        means::Term::Field(stored_all(titles(t, of.by@))[k], None),
                    ),
            )
            &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(base)
            &&& exists|groups_plan: means::Plan|
                {
                    &&& #[trigger] is_finding(
                        *plan,
                        groups_plan,
                        stored_all(titles(t, of.by@)),
                        stored_all(titles(t, of.gives@)),
                    )
                    &&& forall|there: Scope| #[trigger]
                        table(w, groups_plan, there) == Ok::<Table, Stop>(given)
                }
        },
    ensures
        table(w, p, at) matches Ok(out) && exists|bare: Flow|
            {
                &&& #[trigger] inline_command(t, of.by@, of.gives@, before, bare)
                &&& out.len() == bare.rows.len()
                &&& forall|i: int|
                    0 <= i < out.len() ==> reads_alike(
                        (#[trigger] out[i]).row,
                        bare.rows[i].row,
                        Seq::empty(),
                    ) && out[i].behind == bare.rows[i].behind
            },
{
    hide(reads_alike);
    hide(are_those);
    hide(rows_asked);
    let (cols, rows) = (before.cols, before.rows);
    let keys = stored_all(titles(t, of.by@));
    let params = p->Apply_params;
    let find = *p->Apply_plan;
    let groups_plan = choose|groups_plan: means::Plan|
        {
            &&& #[trigger] is_finding(find, groups_plan, keys, stored_all(titles(t, of.gives@)))
            &&& forall|there: Scope| #[trigger]
                table(w, groups_plan, there) == Ok::<Table, Stop>(given)
        };
    let values = |r: Record| handed(keys, r);
    let every = |r: Record| true;
    assert forall|here: Scope, k: int|
        crate::told::rows::within(here, at) && every(here.row) && 0 <= k
            < params.len() implies #[trigger] gives(w, params[k].1, here, values(here.row)[k]) by {
        lemma_plain_gives(w, params[k].1, here, values(here.row)[k]);
    }
    assert forall|r: Record| (#[trigger] values(r)).len() == params.len() by {}
    lemma_apply_runs(w, p, at, values, every);
    let passing = Seq::new(of.by@.len(), |k: int| (keys[k], means::Term::Param(keys[k])));
    let run = |i: int|
        run_gives(w, find, at, i, base[i], passed_in(params, values(base[i].row)), true);
    let one_of = |i: int, o: (Tuple, Seq<Value>)|
        {
            &&& run(i) == Ok::<Table, Stop>(seq![o.0])
            &&& o.1.len() == of.gives@.len()
            &&& forall|k: int|
                0 <= k < of.gives@.len() ==> in_any_order(
                    of_its_groups(groups, said, i, k),
                    #[trigger] o.1[k],
                )
            &&& reads_alike(
                o.0.row,
                put_all(keyed_row(t, cols, rows, of.by@, rows[i].row), titles(t, of.gives@), o.1),
                Seq::empty(),
            )
            &&& behind_inline(rows, groups, i, o.0.behind)
        };
    assert forall|i: int| #![trigger run(i)] 0 <= i < rows.len() implies exists|
        o: (Tuple, Seq<Value>),
    | #[trigger]
        one_of(i, o) by {
        assert(flat_row(base[i].row) && reads_based(
            base[i],
            based(t, cols, rows, of, set, drop)[i],
        ));
        let o = lemma_one_row(
            t,
            cols,
            rows,
            of,
            groups,
            said,
            given,
            i,
            w,
            find,
            groups_plan,
            at,
            base[i],
            set,
            drop,
        );
        assert(passed_in(params, values(base[i].row)) =~= passed_in(
            passing,
            handed(keys, base[i].row),
        )) by {
            assert(Seq::new(params.len(), |k: int| (params[k].0, values(base[i].row)[k]))
                =~= Seq::new(passing.len(), |k: int| (passing[k].0, handed(keys, base[i].row)[k])));
        }
        assert(one_of(i, o));
    }
    let made = Seq::new(
        rows.len(),
        |i: int| choose|o: (Tuple, Seq<Value>)| #[trigger] one_of(i, o),
    );
    let out = Seq::new(rows.len(), |i: int| made[i].0);
    let singles = Seq::new(out.len(), |i: int| seq![out[i]]);
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] run(i) == Ok::<Table, Stop>(
        singles[i],
    ) by {
        assert(one_of(i, made[i]));
    }
    lemma_all_rows_given(rows.len(), run, singles);
    assert(singles.take(rows.len() as int) =~= singles);
    lemma_one_each(out);
    assert(table(w, p, at) == Ok::<Table, Stop>(out)) by {
        opentide_semantics::reading::each_row_same(
            base.len(),
            |i: int|
                run_gives(w, find, at, i, base[i], passed_in(params, values(base[i].row)), true),
            run,
        );
    }
    let bare = Flow {
        cols: given_columns(
            t,
            key_columns(t, cols, of.by@, false, cols),
            of.gives@,
            single_keys(cols, of.by@),
            key_columns(t, cols, of.by@, false, cols),
        ),
        series: before.series,
        rows: Seq::new(
            rows.len(),
            |i: int|
                Tuple {
                    row: put_all(
                        keyed_row(t, cols, rows, of.by@, rows[i].row),
                        titles(t, of.gives@),
                        made[i].1,
                    ),
                    behind: made[i].0.behind,
                },
        ),
    };
    assert forall|i: int| 0 <= i < out.len() implies reads_alike(
        (#[trigger] out[i]).row,
        bare.rows[i].row,
        Seq::empty(),
    ) && out[i].behind == bare.rows[i].behind by {
        assert(one_of(i, made[i]));
    }
    assert(inline_command(t, of.by@, of.gives@, before, bare)) by {
        reveal(are_those);
        assert(stats_groups(t, cols, rows, of.by@, of.gives@, groups));
        assert forall|i: int| 0 <= i < bare.rows.len() implies {
            &&& behind_inline(rows, groups, i, (#[trigger] bare.rows[i]).behind)
            &&& exists|values: Seq<Value>|
                {
                    &&& #[trigger] values.len() == of.gives@.len()
                    &&& forall|k: int|
                        0 <= k < of.gives@.len() ==> if of.by@.len() == 0 {
                            #[trigger] values[k] == said[0][k]
                        } else {
                            in_any_order(of_its_groups(groups, said, i, k), values[k])
                        }
                    &&& bare.rows[i].row == put_all(
                        keyed_row(t, cols, rows, of.by@, rows[i].row),
                        titles(t, of.gives@),
                        values,
                    )
                }
        } by {
            assert(one_of(i, made[i]));
            let v = made[i].1;
            assert(v.len() == of.gives@.len());
        }
    }
}

} // verus!
