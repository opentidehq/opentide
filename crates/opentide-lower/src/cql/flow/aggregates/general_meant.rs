//! The rows that the node of `general` writes are what `meaning`'s `group_by` says of the
//! function that stands in `groupBy()`: its groups, the fields of their keys, and the
//! function's own row of the events that each read. A plan of that node over a flow is then a
//! flow of the stage ([`lemma_general_flows`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Group, as_keys, those, with_ints};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, over, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{self, Function};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::joins::{both_have, keyed, keys_meet, no_better, takes};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{Reading, alone, as_function};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events, in_any_order, same, there};
#[cfg(verus_keep_ghost)]
use super::super::folds::{Said, row_event, row_of};
#[cfg(verus_keep_ghost)]
use super::super::folds_list::{columns_named, lemma_in_list_row, stands};
#[cfg(verus_keep_ghost)]
use super::super::ways::by_keys;
#[cfg(verus_keep_ghost)]
use super::super::{
    May, Shape, alike, all_alike, arranged, behind, events, fit, flows, in_turn, sits, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::general::{
    general_gave, general_node, general_row, got_says, key_part, lemma_general_node, of_group,
    said_part, some_rows,
};
#[cfg(verus_keep_ghost)]
use super::groups::{
    can_group, key_values, keys_held, labels_of, lemma_few_kinds, lemma_keys_held, lemma_parts,
    lemma_text_same, text_keys, text_said,
};
#[cfg(verus_keep_ghost)]
use super::members::says_in;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{each_pair, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{has_key, in_a_group, is_grouped, rises};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, table_of};

verus! {

// ---- The row
/// A record with one more list of values put over it, and then another, has both at once.
proof fn lemma_over_twice(r: Record, a: Record, b: Record)
    ensures
        over(over(r, a), b) == over(r, a + b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_over_twice(r, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// The values of a key as they stand in a row.
pub open spec fn written(values: Seq<Value>) -> Seq<Value> {
    values.map_values(|v: Value| with_ints(v))
}

/// The row of a group has the values of its key under the fields, what the aggregates gave
/// under their columns, and nothing else.
pub proof fn lemma_general_stands(
    fields: Seq<Text>,
    values: Seq<Value>,
    names: Seq<Text>,
    got: Seq<Value>,
)
    requires
        (fields + names).no_duplicates(),
        values.len() == fields.len(),
        got.len() == names.len(),
    ensures
        stands(fields + names, written(values) + got, general_row(fields, values, names, got)),
{
    let all = fields + names;
    let both = written(values) + got;
    let keys = Seq::new(fields.len(), |c: int| (column_of(fields[c]), with_ints(values[c])));
    let columns = columns_named(all);
    lemma_over_twice(Seq::empty(), keys, said_part(names, got));
    assert(keys + said_part(names, got) =~= Seq::new(
        columns.len(),
        |k: int| (columns[k], both[k]),
    ));
    assert(general_row(fields, values, names, got) == row_of(columns, both));
    lemma_in_list_row(all, both);
}

// ---- The function
/// Whether the function that stands in `groupBy()` gives a row of the events of a group whose
/// key and aggregates are those of the row that the node writes, and that row is one of the
/// flow behind the node.
pub open spec fn answered(
    g: Ground,
    t: Shape,
    fields: Seq<Text>,
    names: Seq<Text>,
    said: Seq<Said>,
    of: Function,
    values: Seq<Value>,
    got: Seq<Value>,
    read: Events,
) -> bool {
    let row = general_row(fields, values, names, got);
    let made = row_event(g, t, row);
    (values.len() == fields.len() && got.len() == names.len() && read.len() > 0 && (forall|f: int|
        0 <= f < values.len() ==> (#[trigger] values[f]) is Str || values[f] is Missing) && (forall|
        j: int,
    |
        0 <= j < names.len() ==> (#[trigger] said[j])(g.env, read, got[j]))) ==> {
        &&& fit(g, t, row)
        &&& forall|n: Text| n.len() > 0 ==> #[trigger] made(n) == value_at(row, column_of(n))
        &&& exists|rows: Events| #[trigger]
            of(read, rows) && aggregates::labelled(made_label(fields, made), rows, seq![made])
    }
}

/// The fields of the key, as the row of a group has them.
pub open spec fn made_label(fields: Seq<Text>, made: Event) -> Event {
    |n: Text|
        if fields.contains(n) {
            made(n)
        } else {
            Value::Missing
        }
}

/// [`answered`], of every group.
pub open spec fn answers(
    g: Ground,
    t: Shape,
    fields: Seq<Text>,
    names: Seq<Text>,
    said: Seq<Said>,
    of: Function,
) -> bool {
    forall|values: Seq<Value>, got: Seq<Value>, read: Events| #[trigger]
        answered(g, t, fields, names, said, of, values, got, read)
}

// ---- The rows of a group, in their order
/// Those of the rows of a group that were read, in the order of the input.
pub open spec fn in_input_order(of: Seq<int>, members: Seq<int>) -> Seq<int> {
    of.filter(|m: int| members.contains(m))
}

/// What a filter leaves of a rising sequence rises, and is what the sequence has that meets
/// the test.
proof fn lemma_filtered(of: Seq<int>, p: spec_fn(int) -> bool)
    requires
        rises(of),
    ensures
        rises(of.filter(p)),
        forall|x: int| #[trigger] of.filter(p).contains(x) <==> of.contains(x) && p(x),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        let last = of.last();
        assert(rises(rest)) by {
            assert forall|i: int, j: int| 0 <= i < j < rest.len() implies #[trigger] rest[i]
                < #[trigger] rest[j] by {
                assert(rest[i] == of[i] && rest[j] == of[j]);
            }
        }
        lemma_filtered(rest, p);
        let before = rest.filter(p);
        let after = of.filter(p);
        assert(after =~= if p(last) {
            before.push(last)
        } else {
            before
        });
        assert forall|x: int| #[trigger] of.contains(x) <==> rest.contains(x) || x == last by {
            if of.contains(x) {
                let i = choose|i: int| 0 <= i < of.len() && of[i] == x;
                if i < rest.len() {
                    assert(rest[i] == x);
                }
            }
            if rest.contains(x) {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == x;
                assert(of[i] == x);
            }
            if x == last {
                assert(of[of.len() - 1] == x);
            }
        }
        if p(last) {
            assert forall|i: int| 0 <= i < before.len() implies #[trigger] before[i] < last by {
                assert(before.contains(before[i]));
                assert(rest.contains(before[i]));
                let k = choose|k: int| 0 <= k < rest.len() && rest[k] == before[i];
                assert(of[k] == before[i] && of[of.len() - 1] == last);
            }
            assert forall|i: int, j: int| 0 <= i < j < after.len() implies #[trigger] after[i]
                < #[trigger] after[j] by {
                assert(after[i] == before[i]);
                if j < before.len() {
                    assert(after[j] == before[j]);
                }
            }
            assert forall|x: int| #[trigger]
                after.contains(x) <==> before.contains(x) || x == last by {
                if after.contains(x) {
                    let i = choose|i: int| 0 <= i < after.len() && after[i] == x;
                    if i < before.len() {
                        assert(before[i] == x);
                    }
                }
                if before.contains(x) {
                    let i = choose|i: int| 0 <= i < before.len() && before[i] == x;
                    assert(after[i] == x);
                }
                if x == last {
                    assert(after[before.len() as int] == x);
                }
            }
        }
    }
}

/// The rows of a group that were read stand in the order of the input as they are: the same
/// rows, as many, in places that rise.
proof fn lemma_in_input_order(of: Seq<int>, members: Seq<int>)
    requires
        rises(of),
        some_rows(members, of),
    ensures
        ({
            let taken = in_input_order(of, members);
            let turn = Seq::new(taken.len(), |i: int| members.index_of(taken[i]));
            &&& rises(taken)
            &&& taken.len() == members.len()
            &&& forall|x: int| #[trigger] taken.contains(x) <==> members.contains(x)
            &&& forall|i: int| 0 <= i < taken.len() ==> of.contains(#[trigger] taken[i])
            &&& is_order(turn, members.len())
            &&& forall|i: int| 0 <= i < taken.len() ==> members[#[trigger] turn[i]] == taken[i]
        }),
{
    let taken = in_input_order(of, members);
    lemma_filtered(of, |m: int| members.contains(m));
    assert forall|x: int| #[trigger] taken.contains(x) <==> members.contains(x) by {
        if members.contains(x) {
            let i = choose|i: int| 0 <= i < members.len() && members[i] == x;
            assert(of.contains(members[i]));
        }
    }
    assert(taken.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < taken.len() && 0 <= j < taken.len() && i != j implies taken[i] != taken[j] by {
            if i < j {
                assert(taken[i] < taken[j]);
            } else {
                assert(taken[j] < taken[i]);
            }
        }
    }
    taken.unique_seq_to_set();
    members.unique_seq_to_set();
    assert(taken.to_set() =~= members.to_set());
    let turn = Seq::new(taken.len(), |i: int| members.index_of(taken[i]));
    assert forall|i: int| 0 <= i < taken.len() implies 0 <= #[trigger] turn[i] < members.len()
        && members[turn[i]] == taken[i] by {
        assert(taken.contains(taken[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < turn.len() implies turn[i] != turn[j] by {
        assert(taken[i] < taken[j]);
    }
    assert forall|i: int| 0 <= i < taken.len() implies of.contains(#[trigger] taken[i]) by {
        assert(taken.contains(taken[i]));
    }
}

// ---- The meaning
/// The rows that each row of an output read, as places in the input.
pub open spec fn places_of(
    groups: Seq<Group>,
    pick: Seq<int>,
    members: Seq<Seq<int>>,
    o: Seq<int>,
) -> Seq<Seq<int>> {
    Seq::new(o.len(), |k: int| in_input_order(groups[pick[o[k]]].rows, members[o[k]]))
}

/// The events of an output in an order of it.
pub open spec fn made_of_rows(g: Ground, t: Shape, out: Table, o: Seq<int>) -> Events {
    Seq::new(o.len(), |k: int| row_event(g, t, out[o[k]].row))
}

/// What one row of the output is: the function's own row of the events that it read, under
/// the fields of its key.
pub open spec fn row_answers(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    of: Function,
    rows: Table,
    taken: Seq<int>,
    made: Event,
) -> bool {
    &&& exists|got: Events| #[trigger]
        of(aggregates::at_places(events(g, s, rows), taken), got) && aggregates::labelled(
            made_label(fields, made),
            got,
            seq![made],
        )
    &&& aggregates::key_row(made_label(fields, made), events(g, s, rows)[taken[0]], fields)
}

/// One row of the output.
#[verifier::spinoff_prover]
proof fn lemma_one_row_meant(
    g: Ground,
    s: Shape,
    t: Shape,
    fields: Seq<Text>,
    names: Seq<Text>,
    said: Seq<Said>,
    rows: Table,
    groups: Seq<Group>,
    of: Function,
    j: int,
    members: Seq<int>,
    got: Seq<Value>,
    row: Record,
)
    requires
        can_group(fields),
        (fields + names).no_duplicates(),
        said.len() == names.len(),
        keys_held(g, s, fields, rows, groups),
        0 <= j < groups.len(),
        groups[j].values.len() == fields.len(),
        of_group(g, s, fields, names, said, rows, groups[j], members, got, row),
        answers(g, t, fields, names, said, of),
    ensures
        ({
            let taken = in_input_order(groups[j].rows, members);
            &&& row_answers(g, s, fields, of, rows, taken, row_event(g, t, row))
            &&& fit(g, t, row)
            &&& forall|n: Text|
                n.len() > 0 ==> #[trigger] row_event(g, t, row)(n) == value_at(row, column_of(n))
            &&& rises(taken)
            &&& taken.len() > 0
            &&& forall|i: int| 0 <= i < taken.len() ==> groups[j].rows.contains(#[trigger] taken[i])
            &&& forall|x: int| #[trigger] taken.contains(x) <==> members.contains(x)
        }),
{
    hide(fit);
    hide(answered);
    let group = groups[j];
    let all = events(g, s, rows);
    let values = group.values;
    let first_row = group.rows[0];
    assert(group.rows.len() > 0 && rises(group.rows) && 0 <= first_row < rows.len() && values
        == key_values(g, s, fields, rows[first_row].row));
    let taken = in_input_order(group.rows, members);
    lemma_in_input_order(group.rows, members);
    let turn = Seq::new(taken.len(), |i: int| members.index_of(taken[i]));
    assert forall|i: int| 0 <= i < group.rows.len() implies 0 <= #[trigger] group.rows[i]
        < rows.len() by {}
    assert forall|i: int| 0 <= i < members.len() implies 0 <= #[trigger] members[i]
        < rows.len() by {
        assert(group.rows.contains(members[i]));
    }
    let sub = those(rows, members);
    let read = aggregates::at_places(all, taken);
    assert(read =~= arranged(events(g, s, sub), turn)) by {
        assert forall|i: int| 0 <= i < taken.len() implies read[i] == #[trigger] arranged(
            events(g, s, sub),
            turn,
        )[i] by {
            assert(members[turn[i]] == taken[i]);
            assert(sub[turn[i]] == rows[taken[i]]);
            assert(group.rows.contains(taken[i]));
        }
    }
    assert forall|k: int| 0 <= k < names.len() implies (#[trigger] said[k])(
        g.env,
        read,
        got[k],
    ) by {
        assert(got_says(g, s, rows, members, said[k], got[k]));
        assert(is_order(turn, members.len()));
    }
    assert forall|f: int| 0 <= f < values.len() implies (#[trigger] values[f]) is Str
        || values[f] is Missing by {
        assert(values[f] == cast(all[first_row](fields[f]), Kind::Str, None, Fraction::Cut));
        assert(crate::cql::seen::one_string(all[first_row](fields[f])));
    }
    assert(answered(g, t, fields, names, said, of, values, got, read));
    assert(row == general_row(fields, values, names, got));
    let made = row_event(g, t, row);
    assert(fit(g, t, row) && (forall|n: Text|
        n.len() > 0 ==> #[trigger] made(n) == value_at(row, column_of(n))) && exists|r: Events|
     #[trigger]
        of(read, r) && aggregates::labelled(made_label(fields, made), r, seq![made])) by {
        reveal(answered);
    }
    // The fields of the key are those of the first of the events that it read.
    let first = taken[0];
    assert(group.rows.contains(taken[0]));
    let m = choose|m: int| 0 <= m < group.rows.len() && group.rows[m] == first;
    assert(0 <= group.rows[m] < rows.len() && as_keys(
        key_values(g, s, fields, rows[group.rows[m]].row),
    ) == as_keys(values));
    assert(aggregates::same_keys(all[first_row], all[first], fields));
    lemma_general_stands(fields, values, names, got);
    let label = made_label(fields, made);
    assert forall|n: Text|
        if fields.contains(n) {
            same(#[trigger] label(n), all[first](n))
        } else {
            !there(label(n))
        } by {
        if fields.contains(n) {
            let f = fields.index_of(n);
            assert(fields[f] == n);
            assert(n.len() > 0);
            assert(made(n) == value_at(row, column_of(n)));
            assert((fields + names)[f] == n);
            assert((written(values) + got)[f] == with_ints(values[f]));
            assert(value_at(row, column_of((fields + names)[f])) == with_ints(values[f]));
            assert(crate::cql::seen::one_string(all[first_row](fields[f])));
            lemma_text_same(all[first_row](n));
            assert(same(all[first_row](fields[f]), all[first](fields[f])));
        }
    }
}

/// Where every group is kept or the keys are as many as the limit, the groups that the rows of
/// the output read are those that `groupBy()` may give.
#[verifier::spinoff_prover]
proof fn lemma_meant_fits(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    pick: Seq<int>,
    members: Seq<Seq<int>>,
    most: nat,
    o: Seq<int>,
)
    requires
        most >= 1,
        keys_held(g, s, fields, rows, groups),
        is_grouped(rows, text_keys(g, s, fields), groups),
        pick.len() == if most < groups.len() {
            most
        } else {
            groups.len()
        },
        members.len() == pick.len(),
        most >= groups.len() ==> forall|k: int|
            0 <= k < pick.len() ==> #[trigger] pick[k] == k && members[k] == groups[k].rows,
        is_order(o, pick.len()),
        forall|k: int, x: int|
            0 <= k < o.len() ==> (#[trigger] places_of(groups, pick, members, o)[k].contains(x)
                <==> members[o[k]].contains(x)),
    ensures
        if aggregates::fits(events(g, s, rows), fields, most) {
            aggregates::complete(events(g, s, rows), places_of(groups, pick, members, o))
        } else {
            0 < places_of(groups, pick, members, o).len() <= most
        },
{
    hide(in_input_order);
    let read = events(g, s, rows);
    let taken = places_of(groups, pick, members, o);
    let keys = text_keys(g, s, fields);
    let firsts = Seq::new(groups.len(), |i: int| groups[i].rows);
    if aggregates::fits(read, fields, most) {
        let kinds = choose|kinds: Seq<Event>|
            kinds.len() <= most && #[trigger] aggregates::all_of_kinds(read, fields, kinds);
        assert forall|i: int| 0 <= i < firsts.len() implies (#[trigger] firsts[i]).len() > 0 && 0
            <= firsts[i][0] < read.len() by {
            assert(groups[i].rows.len() > 0);
        }
        assert forall|i: int, j: int| 0 <= i < j < firsts.len() implies !aggregates::same_keys(
            read[(#[trigger] firsts[i])[0]],
            read[(#[trigger] firsts[j])[0]],
            fields,
        ) by {
            assert(as_keys(groups[i].values) != as_keys(groups[j].values));
            assert(groups[i].rows.len() > 0 && groups[j].rows.len() > 0);
        }
        lemma_few_kinds(read, fields, firsts, kinds);
        assert(groups.len() <= most);
        assert forall|i: int| 0 <= i < read.len() implies #[trigger] aggregates::in_a_group(
            taken,
            i,
        ) by {
            let mine = key_values(g, s, fields, rows[i].row);
            assert(keys(rows[i].row)[0] == mine);
            assert(in_a_group(groups, keys(rows[i].row)[0]));
            let j = choose|j: int|
                0 <= j < groups.len() && as_keys((#[trigger] groups[j]).values) == as_keys(mine);
            assert(has_key(keys(rows[i].row), groups[j].values)) by {
                assert(as_keys(keys(rows[i].row)[0]) == as_keys(groups[j].values));
            }
            assert(groups[j].rows.contains(i));
            crate::cql::flow::folds::lemma_order_hits(o, pick.len());
            assert(o.contains(j));
            let k = choose|k: int| 0 <= k < o.len() && o[k] == j;
            assert(pick[j] == j && members[j] == groups[j].rows);
            assert(taken[k].contains(i));
        }
    } else {
        if read.len() == 0 {
            assert(aggregates::all_of_kinds(read, fields, Seq::empty()));
            assert(Seq::<Event>::empty().len() <= most);
        }
        assert(read.len() > 0);
        assert(keys(rows[0].row)[0] == key_values(g, s, fields, rows[0].row));
        assert(in_a_group(groups, keys(rows[0].row)[0]));
    }
}

/// The groups that the rows of an output read are each of one key, no two of the same.
#[verifier::spinoff_prover]
proof fn lemma_meant_alike(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    of: Seq<int>,
    taken: Seq<Seq<int>>,
)
    requires
        keys_held(g, s, fields, rows, groups),
        of.len() == taken.len(),
        of.no_duplicates(),
        forall|k: int| 0 <= k < of.len() ==> 0 <= #[trigger] of[k] < groups.len(),
        forall|k: int| 0 <= k < taken.len() ==> (#[trigger] taken[k]).len() > 0 && rises(taken[k]),
        forall|k: int, i: int|
            0 <= k < taken.len() && 0 <= i < taken[k].len() ==> groups[of[k]].rows.contains(
                #[trigger] taken[k][i],
            ),
    ensures
        aggregates::grouping(events(g, s, rows), aggregates::by_fields(fields), taken),
{
    let read = events(g, s, rows);
    assert forall|k: int, i: int| 0 <= k < taken.len() && 0 <= i < taken[k].len() implies 0
        <= #[trigger] taken[k][i] < rows.len() && as_keys(
        key_values(g, s, fields, rows[taken[k][i]].row),
    ) == as_keys(groups[of[k]].values) by {
        let j = of[k];
        assert(0 <= of[k] < groups.len());
        assert(groups[j].rows.contains(taken[k][i]));
        let m = choose|m: int| 0 <= m < groups[j].rows.len() && groups[j].rows[m] == taken[k][i];
        assert(0 <= groups[j].rows[m] < rows.len());
    }
    assert forall|k: int| 0 <= k < taken.len() implies (#[trigger] taken[k]).len() > 0
        && aggregates::places(taken[k], read.len()) by {
        assert forall|i: int| 0 <= i < taken[k].len() implies 0 <= #[trigger] taken[k][i]
            < read.len() by {}
        assert(rises(taken[k]));
        assert forall|a: int, b: int| 0 <= a < b < taken[k].len() implies #[trigger] taken[k][a]
            < #[trigger] taken[k][b] by {}
    }
    assert forall|k: int, i: int| 0 <= k < taken.len() && 0 <= i < taken[k].len() implies (
    aggregates::by_fields(fields))(read[#[trigger] taken[k][i]], read[taken[k][0]]) by {
        assert(taken[k].len() > 0);
        assert(0 <= taken[k][0] < rows.len());
        assert(aggregates::same_keys(read[taken[k][i]], read[taken[k][0]], fields));
    }
    assert forall|k: int, h: int| 0 <= k < h < taken.len() implies !(aggregates::by_fields(fields))(
        read[(#[trigger] taken[k])[0]],
        read[(#[trigger] taken[h])[0]],
    ) by {
        assert(taken[k].len() > 0 && taken[h].len() > 0);
        assert(0 <= taken[k][0] < rows.len() && 0 <= taken[h][0] < rows.len());
        assert(of[k] != of[h]);
        let (a, b) = (of[k], of[h]);
        assert(0 <= of[k] < groups.len() && 0 <= of[h] < groups.len());
        assert(as_keys(groups[a].values) != as_keys(groups[b].values));
    }
}

/// The rows of an output, in any order, are what `groupBy()` with that function gives of the
/// events of the input.
#[verifier::spinoff_prover]
pub proof fn lemma_general_meant(
    g: Ground,
    s: Shape,
    t: Shape,
    fields: Seq<Text>,
    names: Seq<Text>,
    said: Seq<Said>,
    rows: Table,
    groups: Seq<Group>,
    most: nat,
    out: Table,
    pick: Seq<int>,
    members: Seq<Seq<int>>,
    got: Seq<Seq<Value>>,
    of: Function,
    o: Seq<int>,
)
    requires
        can_group(fields),
        (fields + names).no_duplicates(),
        said.len() == names.len(),
        most >= 1,
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
        general_gave(g, s, fields, names, said, rows, groups, most, out, pick, members, got),
        answers(g, t, fields, names, said, of),
        is_order(o, out.len()),
    ensures
        aggregates::group_by(
            rows_asked(g),
            events(g, s, rows),
            fields,
            of,
            most,
            made_of_rows(g, t, out, o),
        ),
        forall|k: int| 0 <= k < out.len() ==> fit(g, t, (#[trigger] out[k]).row),
{
    hide(fit);
    hide(answers);
    hide(of_group);
    hide(text_keys);
    hide(in_input_order);
    hide(row_answers);
    hide(keys_held);
    lemma_keys_held(g, s, fields, rows, groups);
    let all = events(g, s, rows);
    let taken = places_of(groups, pick, members, o);
    let made = made_of_rows(g, t, out, o);
    let of_groups = Seq::new(o.len(), |k: int| pick[o[k]]);
    assert forall|k: int| 0 <= k < out.len() implies fit(g, t, (#[trigger] out[k]).row) by {
        assert(0 <= pick[k] < groups.len());
        lemma_one_row_meant(
            g,
            s,
            t,
            fields,
            names,
            said,
            rows,
            groups,
            of,
            pick[k],
            members[k],
            got[k],
            out[k].row,
        );
    }
    assert forall|k: int| 0 <= k < o.len() implies row_answers(
        g,
        s,
        fields,
        of,
        rows,
        #[trigger] taken[k],
        made[k],
    ) && 0 <= of_groups[k] < groups.len() && taken[k].len() > 0 && rises(taken[k]) && (forall|
        i: int,
    |
        0 <= i < taken[k].len() ==> groups[of_groups[k]].rows.contains(#[trigger] taken[k][i])) && (
    forall|x: int| #[trigger] taken[k].contains(x) <==> members[o[k]].contains(x)) by {
        let at = o[k];
        assert(0 <= o[k] < out.len());
        assert(0 <= pick[at] < groups.len());
        lemma_one_row_meant(
            g,
            s,
            t,
            fields,
            names,
            said,
            rows,
            groups,
            of,
            pick[at],
            members[at],
            got[at],
            out[at].row,
        );
    }
    assert(of_groups.no_duplicates()) by {
        assert forall|x: int, y: int|
            0 <= x < of_groups.len() && 0 <= y < of_groups.len() && x != y implies of_groups[x]
            != of_groups[y] by {
            assert(o[x] != o[y]);
            assert(0 <= o[x] < out.len() && 0 <= o[y] < out.len());
        }
    }
    lemma_meant_alike(g, s, fields, rows, groups, of_groups, taken);
    let labels = Seq::new(made.len(), |k: int| made_label(fields, made[k]));
    assert(labels.len() == taken.len());
    assert forall|k: int| 0 <= k < taken.len() implies aggregates::key_row(
        #[trigger] labels[k],
        all[taken[k][0]],
        fields,
    ) by {
        assert(row_answers(g, s, fields, of, rows, taken[k], made[k]));
        reveal(row_answers);
    }
    assert forall|k: int, x: int| 0 <= k < o.len() implies (#[trigger] places_of(
        groups,
        pick,
        members,
        o,
    )[k].contains(x) <==> members[o[k]].contains(x)) by {
        assert(taken[k].contains(x) <==> members[o[k]].contains(x));
    }
    assert(is_grouped(rows, text_keys(g, s, fields), groups));
    lemma_meant_fits(g, s, fields, rows, groups, pick, members, most, o);
    assert(aggregates::grouped(all, fields, most, taken, labels));
    let inputs = taken.map_values(|some: Seq<int>| aggregates::at_places(all, some));
    let gave = |k: int, r: Events|
        of(inputs[k], r) && aggregates::labelled(labels[k], r, seq![made[k]]);
    let given = Seq::new(o.len(), |k: int| choose|r: Events| #[trigger] gave(k, r));
    let parts = Seq::new(o.len(), |k: int| seq![made[k]]);
    assert(aggregates::group_rows(inputs, labels, of, given, parts)) by {
        assert forall|k: int| 0 <= k < inputs.len() implies aggregates::gives(
            of,
            inputs[k],
            #[trigger] given[k],
        ) && aggregates::labelled(labels[k], given[k], parts[k]) by {
            assert(row_answers(g, s, fields, of, rows, taken[k], made[k]));
            reveal(row_answers);
            let r = choose|r: Events| #[trigger]
                of(aggregates::at_places(events(g, s, rows), taken[k]), r) && aggregates::labelled(
                    made_label(fields, made[k]),
                    r,
                    seq![made[k]],
                );
            assert(inputs[k] == aggregates::at_places(events(g, s, rows), taken[k]));
            assert(labels[k] == made_label(fields, made[k]));
            assert(gave(k, r));
        }
    }
    assert(parts.flatten() == made) by {
        lemma_parts(made);
        assert(parts =~= Seq::new(made.len(), |k: int| seq![made[k]]));
    }
    assert(aggregates::per_group(inputs, labels, of, made));
}

// ---- How many rows
/// Where every event has each field of the key, whether these are as many as the keys, or
/// `most` of them: one for each of the first events of so many keys.
pub open spec fn as_many(events: Events, fields: Seq<Text>, most: nat, n: nat) -> bool {
    let first = |j: int|
        keyed(events[j], fields) && forall|k: int|
            0 <= k < j ==> !keys_meet(#[trigger] events[k], fields, events[j], fields);
    (forall|k: int| 0 <= k < events.len() ==> keyed(#[trigger] events[k], fields)) ==> exists|
        at: Seq<int>,
    |
        #![trigger at.len()]
        takes(at, events.len(), first, no_better(), most) && at.len() == n
}

/// The node writes a row for each group that the limit keeps, and no more.
#[verifier::spinoff_prover]
proof fn lemma_as_many(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    names: Seq<Text>,
    said: Seq<Said>,
    rows: Table,
    groups: Seq<Group>,
    most: nat,
    out: Table,
    pick: Seq<int>,
    members: Seq<Seq<int>>,
    got: Seq<Seq<Value>>,
)
    requires
        can_group(fields),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
        general_gave(g, s, fields, names, said, rows, groups, most, out, pick, members, got),
    ensures
        as_many(events(g, s, rows), fields, most, out.len()),
{
    hide(fit);
    hide(text_keys);
    hide(of_group);
    hide(keys_held);
    reveal(general_gave);
    lemma_keys_held(g, s, fields, rows, groups);
    let all = events(g, s, rows);
    let keys = text_keys(g, s, fields);
    let first = |j: int|
        keyed(all[j], fields) && forall|k: int|
            0 <= k < j ==> !keys_meet(#[trigger] all[k], fields, all[j], fields);
    if forall|k: int| 0 <= k < all.len() ==> keyed(#[trigger] all[k], fields) {
        let at = Seq::new(out.len(), |k: int| groups[pick[k]].rows[0]);
        lemma_firsts(g, s, fields, rows, groups);
        assert forall|k: int| 0 <= k < at.len() implies 0 <= #[trigger] at[k] < all.len() && first(
            at[k],
        ) by {
            assert(0 <= pick[k] < groups.len());
            assert(group_starts(all, fields, groups[pick[k]].rows[0]));
        }
        assert forall|i: int, j: int| 0 <= i < j < at.len() implies #[trigger] at[i]
            != #[trigger] at[j] by {
            assert(0 <= pick[i] < groups.len() && 0 <= pick[j] < groups.len());
            assert(pick[i] != pick[j]);
            lemma_starts_apart(g, s, fields, rows, groups, pick[i], pick[j]);
        }
        assert forall|j: int|
            0 <= j < all.len() && #[trigger] first(j) && !at.contains(j) implies at.len()
            == most by {
            let h = lemma_group_of_first(g, s, fields, rows, groups, j);
            if most >= groups.len() {
                assert(pick[h] == h);
                assert(at[h] == j);
                assert(at.contains(j));
            }
        }
        assert forall|i: int, j: int|
            0 <= i < at.len() && 0 <= j < all.len() && first(j) && !at.contains(
                j,
            ) implies !#[trigger] no_better()(j, at[i]) by {}
        assert(takes(at, all.len(), first, no_better(), most));
        assert(at.len() == out.len());
    }
}

/// The event at `j` is the first with its key.
pub open spec fn group_starts(all: Events, fields: Seq<Text>, j: int) -> bool {
    0 <= j < all.len() && forall|k: int|
        0 <= k < j ==> !keys_meet(#[trigger] all[k], fields, all[j], fields)
}

/// The first row of each group is the first event with its key.
#[verifier::spinoff_prover]
proof fn lemma_firsts(g: Ground, s: Shape, fields: Seq<Text>, rows: Table, groups: Seq<Group>)
    requires
        keys_held(g, s, fields, rows, groups),
        is_grouped(rows, text_keys(g, s, fields), groups),
    ensures
        forall|h: int|
            0 <= h < groups.len() ==> group_starts(
                events(g, s, rows),
                fields,
                #[trigger] groups[h].rows[0],
            ),
{
    let all = events(g, s, rows);
    let keys = text_keys(g, s, fields);
    assert forall|h: int| 0 <= h < groups.len() implies group_starts(
        all,
        fields,
        #[trigger] groups[h].rows[0],
    ) by {
        let r = groups[h].rows[0];
        assert(groups[h].rows.len() > 0 && rises(groups[h].rows) && 0 <= r < rows.len()
            && groups[h].values == key_values(g, s, fields, rows[r].row));
        assert forall|k: int| 0 <= k < r implies !keys_meet(
            #[trigger] all[k],
            fields,
            all[r],
            fields,
        ) by {
            if keys_meet(all[k], fields, all[r], fields) {
                assert(aggregates::same_keys(all[k], all[r], fields)) by {
                    assert forall|f: int| 0 <= f < fields.len() implies same(
                        all[k](#[trigger] fields[f]),
                        all[r](fields[f]),
                    ) by {
                        assert(both_have(all[k](fields[f]), all[r](fields[f])));
                    }
                }
                let mine = key_values(g, s, fields, rows[k].row);
                assert(as_keys(mine) == as_keys(groups[h].values));
                assert(keys(rows[k].row)[0] == mine);
                assert(has_key(keys(rows[k].row), groups[h].values));
                assert(groups[h].rows.contains(k));
                let m = choose|m: int| 0 <= m < groups[h].rows.len() && groups[h].rows[m] == k;
                if m > 0 {
                    assert(groups[h].rows[0] < groups[h].rows[m]);
                }
            }
        }
    }
}

/// Two groups start at two events.
proof fn lemma_starts_apart(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    a: int,
    b: int,
)
    requires
        keys_held(g, s, fields, rows, groups),
        0 <= a < groups.len(),
        0 <= b < groups.len(),
        a != b,
    ensures
        groups[a].rows[0] != groups[b].rows[0],
{
    assert(groups[a].rows.len() > 0 && groups[a].values == key_values(
        g,
        s,
        fields,
        rows[groups[a].rows[0]].row,
    ));
    assert(groups[b].rows.len() > 0 && groups[b].values == key_values(
        g,
        s,
        fields,
        rows[groups[b].rows[0]].row,
    ));
    assert(as_keys(groups[a].values) != as_keys(groups[b].values));
}

/// An event that is the first with its key is the first row of a group.
#[verifier::spinoff_prover]
proof fn lemma_group_of_first(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    j: int,
) -> (h: int)
    requires
        keys_held(g, s, fields, rows, groups),
        is_grouped(rows, text_keys(g, s, fields), groups),
        0 <= j < rows.len(),
        forall|k: int|
            0 <= k < events(g, s, rows).len() ==> keyed(#[trigger] events(g, s, rows)[k], fields),
        group_starts(events(g, s, rows), fields, j),
    ensures
        0 <= h < groups.len(),
        groups[h].rows[0] == j,
{
    let all = events(g, s, rows);
    let keys = text_keys(g, s, fields);
    let mine = key_values(g, s, fields, rows[j].row);
    assert(keys(rows[j].row)[0] == mine);
    assert(in_a_group(groups, keys(rows[j].row)[0]));
    let h = choose|h: int|
        0 <= h < groups.len() && as_keys((#[trigger] groups[h]).values) == as_keys(mine);
    assert(has_key(keys(rows[j].row), groups[h].values));
    assert(groups[h].rows.contains(j));
    let r = groups[h].rows[0];
    assert(groups[h].rows.len() > 0 && rises(groups[h].rows) && 0 <= r < rows.len()
        && groups[h].values == key_values(g, s, fields, rows[r].row));
    let m = choose|m: int| 0 <= m < groups[h].rows.len() && groups[h].rows[m] == j;
    if m > 0 {
        assert(groups[h].rows[0] < groups[h].rows[m]);
        assert(aggregates::same_keys(all[r], all[j], fields));
        assert(keyed(all[r], fields) && keyed(all[j], fields));
        assert(keys_meet(all[r], fields, all[j], fields)) by {
            assert forall|f: int| 0 <= f < fields.len() implies both_have(
                all[r](#[trigger] fields[f]),
                all[j](fields[f]),
            ) by {
                assert(there(all[r](fields[f])));
                assert(there(all[j](fields[f])));
            }
        }
    }
    h
}

// ---- The stage
/// A grouping by the texts of named fields with these aggregates is a flow of `groupBy()` with
/// the function that they are of.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_general_flows(
    j: formal::Json,
    input: formal::Json,
    names_p: Names,
    s: Shape,
    may: May,
    t: Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    names: Seq<Text>,
    said: Seq<Said>,
    limit: formal::Json,
    most: u32,
    inner: Reading,
    reading: Reading,
)
    requires
        general_node(j, input, each_pair(pairs), aggs, limit),
        flows(input, names_p, s, may),
        can_group(fields),
        (fields + names).no_duplicates(),
        most >= 1,
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && worth_there(names_p, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        aggs.len() == names.len(),
        said.len() == names.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> says_in(
                names_p,
                s,
                #[trigger] aggs[k],
                column_of(names[k]),
                said[k],
            ),
        limit == most.formal() || exists|who: crate::form::From| #[trigger]
            crate::made::nodes::by_whom(most.formal(), who) == limit,
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground| #[trigger]
            answers(g, t, fields, names, said, as_function(rows_asked(g), inner)),
        forall|q: crate::cql::stages::Asked, before: Events, after: Events|
            aggregates::group_by(q, before, fields, as_function(q, inner), most as nat, after)
                && as_many(before, fields, most as nat, after.len()) ==> #[trigger] (reading.gives)(
                q,
                before,
                after,
            ),
    ensures
        flows(j, names_p, t, behind(may, alone(reading))),
{
    hide(general_gave);
    hide(general_node);
    hide(answers);
    let stage = alone(reading);
    let after_may = behind(may, stage);
    let last = |g: Ground, out: Table| sits(g, t, after_may, out);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert forall|w: World, p: means::Plan, at: opentide_semantics::env::Scope|
        has_plans(w, names_p) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(out) && last(ground(w), out)) by {
        let g = ground(w);
        lemma_general_node(
            w,
            p,
            at,
            j,
            input,
            names_p,
            s,
            may,
            fields,
            pairs,
            aggs,
            names,
            said,
            limit,
            most,
        );
        let out = table(w, p, at)->Ok_0;
        let under = *p->Group_input;
        let rows = table(w, under, at.part(0))->Ok_0;
        let (groups, pick, members, got) = choose|
            groups: Seq<Group>,
            pick: Seq<int>,
            members: Seq<Seq<int>>,
            got: Seq<Seq<Value>>,
        | #[trigger]
            general_gave(
                g,
                s,
                fields,
                names,
                said,
                rows,
                groups,
                most as nat,
                out,
                pick,
                members,
                got,
            );
        lemma_general_sits(
            g,
            s,
            may,
            t,
            fields,
            names,
            said,
            rows,
            groups,
            most as nat,
            out,
            pick,
            members,
            got,
            inner,
            reading,
        );
    }
    assert(flows(j, names_p, t, after_may)) by {
        reveal(table_of);
    }
}

/// The rows of the output are rows of the flow behind the node.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_general_sits(
    g: Ground,
    s: Shape,
    may: May,
    t: Shape,
    fields: Seq<Text>,
    names: Seq<Text>,
    said: Seq<Said>,
    rows: Table,
    groups: Seq<Group>,
    most: nat,
    out: Table,
    pick: Seq<int>,
    members: Seq<Seq<int>>,
    got: Seq<Seq<Value>>,
    inner: Reading,
    reading: Reading,
)
    requires
        can_group(fields),
        (fields + names).no_duplicates(),
        said.len() == names.len(),
        most >= 1,
        sits(g, s, may, rows),
        general_gave(g, s, fields, names, said, rows, groups, most, out, pick, members, got),
        answers(g, t, fields, names, said, as_function(rows_asked(g), inner)),
        t.by == by_keys(Seq::empty(), false),
        forall|q: crate::cql::stages::Asked, before: Events, after: Events|
            aggregates::group_by(q, before, fields, as_function(q, inner), most, after) && as_many(
                before,
                fields,
                most,
                after.len(),
            ) ==> #[trigger] (reading.gives)(q, before, after),
    ensures
        sits(g, t, behind(may, alone(reading)), out),
{
    hide(general_gave);
    hide(answers);
    hide(fit);
    let stage = alone(reading);
    let after_may = behind(may, stage);
    assert forall|i: int| 0 <= i < rows.len() implies fit(g, s, (#[trigger] rows[i]).row) by {}
    // What the stages so far gave, in an order the rows may stand in.
    let order = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
    let before = arranged(events(g, s, rows), order);
    assert(may(g, before));
    let all = events(g, s, rows);
    assert(in_any_order(all, all)) by {
        let same_order = Seq::new(all.len(), |i: int| i);
        assert(is_order(same_order, all.len()));
        assert(all =~= same_order.map_values(|i: int| all[i]));
    }
    crate::cql::flow::folds::lemma_read_of_arranged(all, order, all);
    let same_order = Seq::new(out.len(), |i: int| i);
    assert(is_order(same_order, out.len()));
    lemma_general_meant(
        g,
        s,
        t,
        fields,
        names,
        said,
        rows,
        groups,
        most,
        out,
        pick,
        members,
        got,
        as_function(rows_asked(g), inner),
        same_order,
    );
    assert forall|o: Seq<int>| #[trigger] in_turn(g, t.by, out, o) implies after_may(
        g,
        arranged(events(g, t, out), o),
    ) by {
        assert(is_order(o, out.len()));
        lemma_general_meant(
            g,
            s,
            t,
            fields,
            names,
            said,
            rows,
            groups,
            most,
            out,
            pick,
            members,
            got,
            as_function(rows_asked(g), inner),
            o,
        );
        let gave = made_of_rows(g, t, out, o);
        lemma_as_many(g, s, fields, names, said, rows, groups, most, out, pick, members, got);
        assert(gave.len() == out.len()) by {
            reveal(general_gave);
        }
        assert((reading.gives)(rows_asked(g), all, gave));
        assert(in_any_order(before, all));
        assert(stage(g, before, gave));
        let after = arranged(events(g, t, out), o);
        assert(all_alike(gave, after)) by {
            assert forall|k: int| 0 <= k < gave.len() implies alike(
                #[trigger] gave[k],
                #[trigger] after[k],
            ) by {
                assert(0 <= o[k] < out.len());
                assert(after[k] == events(g, t, out)[o[k]]);
            }
        }
        assert(may(g, before) && stage(g, before, gave));
    }
    assert(sits(g, t, after_may, out)) by {
        assert(in_turn(g, t.by, out, same_order));
    }
}

} // verus!
