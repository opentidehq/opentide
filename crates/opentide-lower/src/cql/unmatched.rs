//! The nodes of `!match()` over a file, by one key in exact mode.
//!
//! What is proved: a filter by what `no_hit` makes, over a left `apply` whose plan
//! keeps one of the rows of a reference that `exact_key` takes and marks it, gives
//! exactly the input's rows that no row of the reference meets, each once, in
//! their order ([`lemma_unmatched`]).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple, as_map, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::reference_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{merged, staying, unbacked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::lemma_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, over, place, texts, value_at, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case as Folding, KeepTies, PastKeep};

#[cfg(verus_keep_ghost)]
use super::keyed_all::{keys_all, lemma_all_passed, lemma_rows_met, meets_all, param};
#[cfg(verus_keep_ghost)]
use super::keyed_test::{How, folding};
#[cfg(verus_keep_ghost)]
use super::keyed_test::{cell_of, keeps_unmet, lemma_unmet_rows, unmet};
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::stages::joins::{Mode, meets_cell};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::told::applied::{is_run_of, passed_in};
#[cfg(verus_keep_ghost)]
use crate::told::joined::{laid, lemma_apply_known};
#[cfg(verus_keep_ghost)]
use crate::told::lookup::rows_of;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{
    lemma_filter_on, lemma_keep_sorted_tells, lemma_map_tells, set_on, within,
};
#[cfg(verus_keep_ghost)]
use crate::told::{first_in, gives, kept, tells, true_when};

verus! {

/// Whether a row of the table meets the value.
pub open spec fn meets(mode: Mode, case: Folding, v: Value, column: Text, row: Record) -> bool {
    meets_cell(mode, case, v, cell_of(row, column))
}

/// Whether some row of the table meets the values, each the column of its number.
pub open spec fn has_meeting(
    mode: Mode,
    case: Folding,
    rows: Seq<Record>,
    columns: Seq<Text>,
    vs: Seq<Value>,
) -> bool {
    exists|k: int| 0 <= k < rows.len() && meets_all(mode, case, vs, columns, #[trigger] rows[k])
}

/// The row that the apply's plan gives for a row found.
pub open spec fn mark() -> Record {
    seq![("$hit"@, Value::Bool(true))]
}

/// Whether a plan marks one of the rows of the reference `file` whose `column`
/// the test `cond` takes for the value passed in as `name`.
pub open spec fn marks(w: World, p: means::Plan, cond: Predicate, file: Text) -> bool {
    picks(w, p, cond, file, mark())
}

/// Whether these columns are what gives the row `found`: the mark, or nothing.
pub open spec fn sets_for(set: Seq<(Text, means::Term)>, found: Record) -> bool {
    if found == mark() {
        set.len() == 1 && set[0].0 == "$hit"@ && set[0].1 == means::Term::Const(Value::Bool(true))
    } else {
        found == Seq::<(Text, Value)>::empty() && set.len() == 0
    }
}

/// The same of a plan that gives `found` for the row it takes.
pub open spec fn picks(
    w: World,
    p: means::Plan,
    cond: Predicate,
    file: Text,
    found: Record,
) -> bool {
    p matches means::Plan::Map { input, set, keep, drop } && {
        &&& sets_for(set, found)
        &&& keep matches Some(names) && names.names.len() == 0 && names.like.len() == 0
        &&& drop.names.len() == 0 && drop.like.len() == 0
        &&& *input matches means::Plan::Keep { input, n, per, order, ties, past } && {
            &&& per.terms.len() == 0
            &&& order is Set && order->Set_0.len() == 0
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& taken(w.env, n) == 1
            &&& *input matches means::Plan::Filter { input, condition } && {
                &&& says(cond.formal(), condition)
                &&& *input matches means::Plan::Reference { name, .. } && name == file
            }
        }
    }
}

/// What the plan gives where `v` is passed in: a mark where a row meets, and
/// nothing else.
pub open spec fn marked(
    w: World,
    h: How,
    file: Text,
    columns: Seq<Text>,
    vs: Seq<Value>,
    found: Record,
) -> Table {
    if has_meeting(h.mode, folding(h, w.env), rows_of(w, file), columns, vs) {
        seq![Tuple { row: found, behind: Set::empty() }]
    } else {
        Seq::empty()
    }
}

/// What the apply's plan gives.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub proof fn lemma_marked(
    h: How,
    w: World,
    p: means::Plan,
    at: Scope,
    cond: Predicate,
    columns: Seq<Text>,
    file: Text,
    vs: Seq<Value>,
    found: Record,
)
    requires
        keys_all(h, cond, columns),
        picks(w, p, cond, file, found),
        vs.len() == columns.len(),
        forall|k: int|
            0 <= k < columns.len() ==> at.params.contains_pair(param(k), #[trigger] vs[k])
                && one_string(vs[k]),
        forall|i: int, k: int|
            0 <= i < rows_of(w, file).len() && 0 <= k < columns.len() ==> one_string(
                cell_of(#[trigger] rows_of(w, file)[i], #[trigger] columns[k]),
            ),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(marked(w, h, file, columns, vs, found)),
{
    let keep = *p->Map_input;
    let filtered = *keep->Keep_input;
    let all = rows_of(w, file);
    let holds = |row: Record| meets_all(h.mode, folding(h, w.env), vs, columns, row);
    let place = at.part(0).part(0);
    assert forall|k: int| 0 <= k < columns.len() implies place.params.contains_pair(
        param(k),
        #[trigger] vs[k],
    ) && one_string(vs[k]) by {
        assert(at.params.contains_pair(param(k), vs[k]));
    }
    lemma_rows_met(h, w, filtered, place, cond, columns, file, vs);
    let taken_rows = kept(unbacked(all), holds);
    lemma_some_met(all, holds);

    let nothing = |row: Record| Seq::<Value>::empty();
    lemma_keep_sorted_tells(w, keep, at.part(0), nothing);
    let first = table(w, keep, at.part(0))->Ok_0;
    assert(first.len() == if taken_rows.len() == 0 {
        0int
    } else {
        1int
    });

    let set = p->Map_set;
    let values = |row: Record| Seq::new(set.len(), |k: int| Value::Bool(true));
    assert forall|here: Scope, k: int|
        within(here, at) && 0 <= k < set.len() implies #[trigger] gives(
        w,
        set[k].1,
        here,
        values(here.row)[k],
    ) by {
        crate::told::lemma_plain_gives(w, set[k].1, here, Value::Bool(true));
    }
    lemma_map_tells(w, p, at, values);
    let drop = p->Map_drop;
    let stays = p->Map_keep;
    assert forall|t: Tuple| #[trigger] set_on(t.row, set, stays, drop, values(t.row)) == found by {
        if found == mark() {
            lemma_only_mark(t.row, set, stays, drop);
            assert(values(t.row) =~= seq![Value::Bool(true)]);
        } else {
            lemma_nothing_set(t.row, set, stays, drop, values(t.row));
        }
    }
    let made = table(w, p, at)->Ok_0;
    assert(made.len() == first.len());
    if made.len() > 0 {
        // The row kept is one of the reference's, which has no events behind it.
        let found = choose|found: Seq<int>| #[trigger]
            is_order(found, taken_rows.len()) && first == first_in(taken_rows, found, 1);
        let one = taken_rows[found[0]];
        assert(first[0] == one);
        assert(taken_rows.contains(one));
        unbacked(all).lemma_filter_contains_rev(|t: Tuple| holds(t.row), one);
        assert(one.behind == Set::<Seq<char>>::empty());
    }
    assert(made =~= marked(w, h, file, columns, vs, found));
}

/// Some row is kept exactly when some row meets.
proof fn lemma_some_met(all: Seq<Record>, holds: spec_fn(Record) -> bool)
    ensures
        kept(unbacked(all), holds).len() > 0 <==> exists|k: int|
            0 <= k < all.len() && holds(#[trigger] all[k]),
{
    let pred = |one: Tuple| holds(one.row);
    let of = unbacked(all);
    assert(kept(of, holds) == of.filter(pred));
    broadcast use vstd::seq_lib::group_filter_ensures;

    if exists|k: int| 0 <= k < all.len() && holds(#[trigger] all[k]) {
        let k = choose|k: int| 0 <= k < all.len() && holds(#[trigger] all[k]);
        assert(of.filter(pred).contains(of[k])) by {
            of.lemma_filter_contains(pred, k);
        }
    }
    if of.filter(pred).len() > 0 {
        let one = of.filter(pred)[0];
        assert(of.filter(pred).contains(one));
        of.lemma_filter_contains_rev(pred, one);
        let k = choose|k: int| 0 <= k < of.len() && of[k] == one;
        assert(holds(all[k]));
    }
}

/// A `map` that sets the mark and keeps nothing gives the mark alone.
proof fn lemma_only_mark(
    row: Record,
    set: Seq<(Text, means::Term)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
)
    requires
        set.len() == 1,
        set[0].0 == "$hit"@,
        keep matches Some(names) && names.names.len() == 0 && names.like.len() == 0,
        drop.names.len() == 0 && drop.like.len() == 0,
    ensures
        set_on(row, set, keep, drop, seq![Value::Bool(true)]) == mark(),
{
    let left = staying(row, keep, drop);
    broadcast use vstd::seq_lib::group_filter_ensures;

    if left.len() > 0 {
        let c = left[0];
        assert(left.contains(c));
    }
    assert(left =~= Seq::<(Text, Value)>::empty());
    reveal_with_fuel(opentide_semantics::value::over, 2);
    let added = Seq::new(set.len(), |k: int| (set[k].0, seq![Value::Bool(true)][k]));
    assert(added.drop_last() =~= Seq::<(Text, Value)>::empty());
    assert(over(left, added) =~= mark());
}

/// A `map` that sets nothing and keeps nothing gives the empty row.
pub proof fn lemma_nothing_set(
    row: Record,
    set: Seq<(Text, means::Term)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    values: Seq<Value>,
)
    requires
        set.len() == 0,
        keep matches Some(names) && names.names.len() == 0 && names.like.len() == 0,
        drop.names.len() == 0 && drop.like.len() == 0,
    ensures
        set_on(row, set, keep, drop, values) == Seq::<(Text, Value)>::empty(),
{
    let left = staying(row, keep, drop);
    broadcast use vstd::seq_lib::group_filter_ensures;

    if left.len() > 0 {
        let c = left[0];
        assert(left.contains(c));
    }
    assert(left =~= Seq::<(Text, Value)>::empty());
    reveal_with_fuel(opentide_semantics::value::over, 2);
    let added = Seq::new(set.len(), |k: int| (set[k].0, values[k]));
    assert(added =~= Seq::<(Text, Value)>::empty());
    assert(over(left, added) =~= Seq::<(Text, Value)>::empty());
}

/// The place of a name is one of the record's.
proof fn lemma_place_in(r: Record, name: Text)
    ensures
        place(r, name) < r.len(),
    decreases r.len(),
{
    reveal_with_fuel(place, 2);
    if r.len() > 0 && r.last().0 != name {
        lemma_place_in(r.drop_last(), name);
    }
}

/// A column that is set is read from where it was set, whatever order the names
/// of the record stand in.
proof fn lemma_set_is_read(r: Record, name: Text, v: Value)
    ensures
        opentide_semantics::value::holds(with(r, name, v), name),
        value_at(with(r, name, v), name) == v,
    decreases r.len(),
{
    let all = with(r, name, v);
    reveal_with_fuel(place, 2);
    if r.len() > 0 && texts(r.last().0, name) is After {
        lemma_set_is_read(r.drop_last(), name, v);
        lemma_texts(r.last().0, name);
        assert(r.last().0 != name);
        assert(all.drop_last() =~= with(r.drop_last(), name, v));
        let rest = all.drop_last();
        lemma_place_in(rest, name);
        assert(place(all, name) == place(rest, name));
        assert(all[place(rest, name)] == rest[place(rest, name)]);
    } else {
        assert(all.last() == (name, v));
        assert(place(all, name) == all.len() - 1);
    }
}

/// A row that a mark is laid over has it.
proof fn lemma_has_mark(row: Record)
    ensures
        !unmet(merged(row, mark())),
{
    let m = mark();
    let wins = |c: (Text, Value)|
        !(value_at(m, c.0) is Missing) || !opentide_semantics::value::holds(row, c.0);
    reveal_with_fuel(place, 2);
    assert(place(m, "$hit"@) == 0);
    assert(value_at(m, "$hit"@) == Value::Bool(true));
    assert(wins(m[0]));
    broadcast use vstd::seq_lib::group_filter_ensures;

    reveal_with_fuel(Seq::filter, 2);
    assert(m.filter(wins) =~= m);
    reveal_with_fuel(over, 2);
    assert(m.drop_last() =~= Seq::<(Text, Value)>::empty());
    let made = with(row, "$hit"@, Value::Bool(true));
    assert(merged(row, m) == made);
    lemma_set_is_read(row, "$hit"@, Value::Bool(true));
    reveal(column);
    assert(column(Value::Map(made), "$hit"@) == Value::Bool(true));
}

/// What one row of the input leaves behind the apply and the filter: itself where
/// no row was found for it, and else nothing.
proof fn lemma_one_left(one: Tuple, found: bool)
    requires
        unmet(one.row),
    ensures
        kept(
            laid(
                one,
                if found {
                    seq![Tuple { row: mark(), behind: Set::empty() }]
                } else {
                    Seq::empty()
                },
                true,
            ),
            |row: Record| unmet(row),
        ) == if found {
            Seq::<Tuple>::empty()
        } else {
            seq![one]
        },
{
    let pred = |t: Tuple| unmet(t.row);
    let table = laid(
        one,
        if found {
            seq![Tuple { row: mark(), behind: Set::empty() }]
        } else {
            Seq::empty()
        },
        true,
    );
    assert(table.len() == 1);
    assert(table.drop_last() =~= Seq::<Tuple>::empty());
    reveal_with_fuel(Seq::filter, 2);
    if found {
        lemma_has_mark(one.row);
        assert(table[0].row == merged(one.row, mark()));
    } else {
        assert(table[0] == one);
    }
    assert(kept(table, |row: Record| unmet(row)) == table.filter(pred));
}

/// Row by row: of what is laid for each, the rows for which none was found stay.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
proof fn lemma_all_left(rows: Table, found: spec_fn(Record) -> bool)
    requires
        forall|i: int| 0 <= i < rows.len() ==> unmet((#[trigger] rows[i]).row),
    ensures
        kept(
            Seq::new(
                rows.len(),
                |i: int|
                    laid(
                        rows[i],
                        if found(rows[i].row) {
                            seq![Tuple { row: mark(), behind: Set::empty() }]
                        } else {
                            Seq::empty()
                        },
                        true,
                    ),
            ).flatten(),
            |row: Record| unmet(row),
        ) == kept(rows, |row: Record| !found(row)),
    decreases rows.len(),
{
    let pred = |t: Tuple| unmet(t.row);
    let other = |t: Tuple| !found(t.row);
    let each = |rows: Table|
        Seq::new(
            rows.len(),
            |i: int|
                laid(
                    rows[i],
                    if found(rows[i].row) {
                        seq![Tuple { row: mark(), behind: Set::empty() }]
                    } else {
                        Seq::empty()
                    },
                    true,
                ),
        );
    reveal_with_fuel(Seq::filter, 2);
    if rows.len() == 0 {
        assert(each(rows).flatten() =~= Seq::<Tuple>::empty());
        assert(rows.filter(other) =~= Seq::<Tuple>::empty());
    } else {
        let rest = rows.drop_last();
        let last = rows.last();
        lemma_all_left(rest, found);
        assert(each(rows) =~= each(rest).push(each(rows).last()));
        each(rest).lemma_flatten_push(each(rows).last());
        Seq::filter_distributes_over_add(each(rest).flatten(), each(rows).last(), pred);
        assert(unmet(rows[rows.len() - 1].row));
        lemma_one_left(last, found(last.row));
        assert(rows =~= rest + seq![last]);
        Seq::filter_distributes_over_add(rest, seq![last], other);
        assert(seq![last].drop_last() =~= Seq::<Tuple>::empty());
        assert(seq![last].filter(other) =~= if found(last.row) {
            Seq::<Tuple>::empty()
        } else {
            seq![last]
        });
    }
}

/// A filter by what `no_hit` makes, over a left `apply` that marks a row of the
/// file that meets the key, keeps the rows of the input that no row meets.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub proof fn lemma_unmatched(
    h: How,
    w: World,
    p: means::Plan,
    at: Scope,
    r: Predicate,
    cond: Predicate,
    columns: Seq<Text>,
    file: Text,
    key: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        keeps_unmet(r),
        forall|row: Record| #[trigger]
            good(row) ==> unmet(row) && key(row).len() == columns.len() && (forall|k: int|
                0 <= k < columns.len() ==> one_string(#[trigger] key(row)[k])),
        p matches means::Plan::Filter { input, condition } && {
            &&& says(r.formal(), condition)
            &&& *input matches means::Plan::Apply { input: read, params, plan, left, max, .. } && {
                &&& left
                &&& max is None
                &&& params.len() == columns.len()
                &&& forall|i: int| 0 <= i < params.len() ==> (#[trigger] params[i]).0 == param(i)
                &&& keys_all(h, cond, columns)
                &&& marks(w, *plan, cond, file)
                &&& forall|here: Scope| #[trigger]
                    within(here, at.part(0)) && good(here.row) ==> forall|i: int|
                        0 <= i < params.len() ==> #[trigger] gives(
                            w,
                            params[i].1,
                            here,
                            key(here.row)[i],
                        )
                &&& table(w, *read, at.part(0).part(0)) matches Ok(rows) ==> forall|i: int|
                    0 <= i < rows.len() ==> good((#[trigger] rows[i]).row)
            }
        },
        forall|i: int, k: int|
            0 <= i < rows_of(w, file).len() && 0 <= k < columns.len() ==> one_string(
                cell_of(#[trigger] rows_of(w, file)[i], #[trigger] columns[k]),
            ),
    ensures
        p matches means::Plan::Filter { input, .. } && {
            &&& *input matches means::Plan::Apply { input: read, .. } && table(w, p, at)
                == match table(w, *read, at.part(0).part(0)) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok::<Table, Stop>(
                    kept(
                        rows,
                        |row: Record|
                            !has_meeting(
                                h.mode,
                                folding(h, w.env),
                                rows_of(w, file),
                                columns,
                                key(row),
                            ),
                    ),
                ),
            }
        },
{
    let apply = *p->Filter_input;
    let read = *apply->Apply_input;
    let params = apply->Apply_params;
    let plan = *apply->Apply_plan;
    let values = |row: Record| Seq::new(params.len(), |k: int| key(row)[k]);
    let inner = |given: Record|
        marked(
            w,
            h,
            file,
            columns,
            Seq::new(columns.len(), |k: int| as_map(given)[param(k)]),
            mark(),
        );
    let place = at.part(0);
    assert forall|here: Scope, k: int|
        within(here, place) && good(here.row) && 0 <= k < params.len() implies #[trigger] gives(
        w,
        params[k].1,
        here,
        values(here.row)[k],
    ) by {
        assert(gives(w, params[k].1, here, key(here.row)[k]));
    }
    assert forall|here: Scope, row: Record|
        good(row) && #[trigger] is_run_of(
            here,
            place,
            passed_in(params, values(row)),
        ) implies table(w, plan, here) == Ok::<Table, Stop>(
        inner(passed_in(params, values(row))),
    ) by {
        let v = values(row);
        assert(v =~= key(row));
        lemma_keys_passed_on(params, v);
        let given = passed_in(params, v);
        assert(Seq::new(columns.len(), |k: int| as_map(given)[param(k)]) =~= v);
        assert forall|k: int| 0 <= k < columns.len() implies here.params.contains_pair(
            param(k),
            #[trigger] v[k],
        ) && one_string(v[k]) by {
            assert(as_map(given).contains_pair(param(k), v[k]));
        }
        lemma_marked(h, w, plan, here, cond, columns, file, v, mark());
    }
    lemma_apply_known(w, apply, place, values, good, inner);
    lemma_unmet_rows(w, p, at, r);
    let found = |row: Record|
        has_meeting(h.mode, folding(h, w.env), rows_of(w, file), columns, key(row));
    if let Ok(rows) = table(w, read, place.part(0)) {
        let made = table(w, apply, place)->Ok_0;
        let want = Seq::new(
            rows.len(),
            |i: int|
                laid(
                    rows[i],
                    if found(rows[i].row) {
                        seq![Tuple { row: mark(), behind: Set::empty() }]
                    } else {
                        Seq::empty()
                    },
                    true,
                ),
        );
        let got = Seq::new(
            rows.len(),
            |i: int| laid(rows[i], inner(passed_in(params, values(rows[i].row))), true),
        );
        assert forall|i: int| 0 <= i < rows.len() implies got[i] == #[trigger] want[i] by {
            let v = values(rows[i].row);
            assert(v =~= key(rows[i].row));
            lemma_keys_passed_on(params, v);
            let given = passed_in(params, v);
            assert(Seq::new(columns.len(), |k: int| as_map(given)[param(k)]) =~= v);
        }
        assert(got =~= want);
        assert(made == want.flatten());
        assert forall|i: int| 0 <= i < rows.len() implies unmet((#[trigger] rows[i]).row) by {
            assert(good(rows[i].row));
        }
        lemma_all_left(rows, found);
        let short = |row: Record| !found(row);
        let long = |row: Record|
            !has_meeting(h.mode, folding(h, w.env), rows_of(w, file), columns, key(row));
        assert(short =~= long);
    }
}

/// What is passed in by one parameter is its value, under its name.
pub proof fn lemma_one_passed(params: Seq<(Text, means::Term)>, v: Value)
    requires
        params.len() == 1,
    ensures
        passed_in(params, seq![v]) == seq![(params[0].0, v)],
        as_map(passed_in(params, seq![v])).contains_pair(params[0].0, v),
{
    reveal_with_fuel(opentide_semantics::value::over, 2);
    reveal_with_fuel(as_map, 2);
    let set = Seq::new(params.len(), |k: int| (params[k].0, seq![v][k]));
    assert(set.drop_last() =~= Seq::<(Text, Value)>::empty());
    assert(passed_in(params, seq![v]) =~= seq![(params[0].0, v)]);
    assert(seq![(params[0].0, v)].drop_last() =~= Seq::<(Text, Value)>::empty());
}

/// Keys passed in under the parameters of their numbers are had by the plan run for them.
proof fn lemma_keys_passed_on(params: Seq<(Text, means::Term)>, vs: Seq<Value>)
    requires
        params.len() == vs.len(),
        forall|i: int| 0 <= i < params.len() ==> (#[trigger] params[i]).0 == param(i),
    ensures
        forall|i: int|
            0 <= i < params.len() ==> as_map(passed_in(params, vs)).contains_pair(
                param(i),
                #[trigger] vs[i],
            ),
{
    lemma_all_passed(params, vs);
}

} // verus!
