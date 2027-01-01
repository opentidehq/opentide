//! The nodes of `top()` over tables of rows: what `keep` and the filter give of the rows of
//! the groups.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, key, keys, two_to, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Group, with_ints};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{one, over, place};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{self, by_fields, complete, grouping};
#[cfg(verus_keep_ghost)]
use super::super::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::{Shape, events, fit};
#[cfg(verus_keep_ghost)]
use super::groups::{
    can_group, key_values, lemma_apart_at, lemma_keys_held, lemma_meant_grouping, taken_of,
    text_keys,
};
#[cfg(verus_keep_ghost)]
use super::top_present::{dropping_keys, has_texts, lemma_top_present};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{counted, is_given, is_grouped, is_row_given};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::stages::Events;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{weigh_count, weight_of};
#[cfg(verus_keep_ghost)]
use super::top::{greatest, lemma_top_greatest};
#[cfg(verus_keep_ghost)]
use super::top_present::lemma_kept_at;
#[cfg(verus_keep_ghost)]
use crate::told::first_in;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{is_sorted, stands};

verus! {

/// What the `keep` of `top()` reads of a row: its exact count.
pub open spec fn count_read(count: Text) -> spec_fn(Record) -> Seq<Value> {
    |r: Record| seq![value_at(r, count)]
}

/// The order of the `keep` of `top()`.
pub open spec fn most_first() -> Seq<(Dir, Place)> {
    seq![(Dir::Desc, Place::Last)]
}

/// Each row of a group has the number of its events under `count`.
pub open spec fn counts_under(groups: Seq<Seq<int>>, rows: Table, count: Text) -> bool {
    &&& rows.len() == groups.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> value_at((#[trigger] rows[i]).row, count) == Value::Int(
            groups[i].len() as int,
        )
}

/// An order by the counts, the greatest first, puts no smaller count before a greater one.
proof fn lemma_descending(
    rows: Table,
    count: Text,
    counts: Seq<int>,
    turn: Seq<int>,
    i: int,
    j: int,
)
    requires
        is_order(turn, rows.len()),
        is_sorted(rows, turn, most_first(), count_read(count)),
        counts.len() == rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> value_at((#[trigger] rows[k]).row, count) == Value::Int(
                counts[k],
            ),
        0 <= i < j < rows.len(),
    ensures
        counts[turn[i]] >= counts[turn[j]],
{
    assert(0 <= turn[i] < rows.len() && 0 <= turn[j] < rows.len());
    let (a, b) = (counts[turn[i]], counts[turn[j]]);
    let read = count_read(count);
    let x = as_keys(read(rows[turn[i]].row));
    let y = as_keys(read(rows[turn[j]].row));
    let t = two_to(1074) as int;
    lemma_two_to_positive(1074);
    assert(x[0] == key(Value::Int(a)) && y[0] == key(Value::Int(b)));
    assert(x[0] == Key::Number(a * t) && y[0] == Key::Number(b * t));
    assert(turn[i] == turn[i] && turn[j] == turn[j]);
    assert(!(stands(most_first(), x, y, 1) is After));
    assert(stands(most_first(), x, y, 0) is Tied);
    reveal_with_fuel(stands, 2);
    reveal_with_fuel(keys, 2);
    if a < b {
        assert(a * t < b * t) by (nonlinear_arith)
            requires
                a < b,
                t > 0,
        ;
        assert(keys(x[0], y[0]) is Before);
        assert(stands(most_first(), x, y, 1) is After);
    }
}

proof fn lemma_two_to_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

/// `keep` of the first rows by their counts, and a filter that passes every row where the
/// groups are no more than `exact`: the rows are those of some of the greatest groups, of
/// every one of them where the groups are that few.
pub proof fn lemma_kept_shown(
    present: Events,
    groups: Seq<Seq<int>>,
    rows: Table,
    count: Text,
    limit: nat,
    found: Seq<int>,
    holds: spec_fn(Record) -> bool,
    exact: nat,
) -> (r: (Seq<int>, Seq<int>))
    requires
        counts_under(groups, rows, count),
        is_order(found, rows.len()),
        is_sorted(rows, found, most_first(), count_read(count)),
        groups.len() <= exact ==> forall|i: int|
            0 <= i < rows.len() ==> holds(#[trigger] rows[i].row),
    ensures
        ({
            let (kept, shown) = r;
            let out = first_in(rows, found, limit).filter(|one: Tuple| holds(one.row));
            &&& greatest(present, groups, weigh_count(), limit, kept)
            &&& shown.no_duplicates()
            &&& forall|i: int| 0 <= i < shown.len() ==> kept.contains(#[trigger] shown[i])
            &&& groups.len() <= exact ==> shown.len() == kept.len()
            &&& out.len() == shown.len()
            &&& forall|i: int|
                0 <= i < shown.len() ==> 0 <= #[trigger] shown[i] < rows.len() && out[i]
                    == rows[shown[i]]
        }),
{
    let counts = Seq::new(groups.len(), |g: int| groups[g].len() as int);
    assert forall|i: int, j: int| 0 <= i < j < groups.len() implies counts[#[trigger] found[i]]
        >= counts[#[trigger] found[j]] by {
        lemma_descending(rows, count, counts, found, i, j);
    }
    lemma_top_greatest(present, groups, limit, counts, found);
    let n = if groups.len() < limit {
        groups.len() as int
    } else {
        limit as int
    };
    let kept = found.take(n);
    let taken = first_in(rows, found, limit);
    assert(taken.len() == n);
    let stays = |one: Tuple| holds(one.row);
    let same = |one: Tuple| one;
    let at = lemma_kept_at(taken, stays, same, stays);
    let shown = at.map_values(|k: int| found[k]);
    let out = taken.filter(stays);
    assert forall|i: int| 0 <= i < shown.len() implies 0 <= #[trigger] shown[i] < rows.len()
        && out[i] == rows[shown[i]] && kept.contains(shown[i]) by {
        assert(0 <= at[i] < n);
        assert(shown[i] == found[at[i]]);
        assert(out[i] == taken[at[i]]);
        assert(taken[at[i]] == rows[found[at[i]]]);
        assert(kept[at[i]] == shown[i]);
    }
    assert(shown.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < shown.len() && 0 <= j < shown.len() && i != j implies shown[i] != shown[j] by {
            if i < j {
                assert(at[i] < at[j]);
            } else {
                assert(at[j] < at[i]);
            }
            assert(0 <= at[i] < n && 0 <= at[j] < n);
            assert(shown[i] == found[at[i]] && shown[j] == found[at[j]]);
        }
    }
    if groups.len() <= exact {
        assert forall|k: int| 0 <= k < taken.len() implies stays(#[trigger] taken[k]) by {
            assert(taken[k] == rows[found[k]]);
            assert(holds(rows[found[k]].row));
        }
        lemma_all_stay(taken, stays);
    }
    (kept, shown)
}

/// A filter that every row passes keeps every row.
proof fn lemma_all_stay(rows: Table, stays: spec_fn(Tuple) -> bool)
    requires
        forall|i: int| 0 <= i < rows.len() ==> stays(#[trigger] rows[i]),
    ensures
        rows.filter(stays) == rows,
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let rest = rows.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies stays(#[trigger] rest[i]) by {
            assert(rest[i] == rows[i]);
        }
        lemma_all_stay(rest, stays);
        assert(stays(rows[rows.len() - 1]));
        assert(rows.filter(stays) =~= rows);
    }
}

/// A name that stands for a scratch column is none of the columns of the fields.
pub open spec fn aside(fields: Seq<Text>, name: Text) -> bool {
    forall|f: int| 0 <= f < fields.len() ==> name != column_of(#[trigger] fields[f])
}

/// The rows behind the window: one for each group of the events that have every field, with
/// the texts of its key, its exact count, the number of groups, and beside those only an
/// estimate.
#[verifier::opaque]
pub open spec fn grouped_rows(
    present: Events,
    fields: Seq<Text>,
    members: Seq<Seq<int>>,
    rows: Table,
    count: Text,
    estimate: Text,
    total: Text,
) -> bool {
    &&& grouping(present, by_fields(fields), members)
    &&& complete(present, members)
    &&& counts_under(members, rows, count)
    &&& forall|i: int|
        0 <= i < rows.len() ==> value_at((#[trigger] rows[i]).row, total) == Value::Int(
            rows.len() as int,
        )
    &&& forall|i: int, f: int|
        0 <= i < rows.len() && 0 <= f < fields.len() ==> value_at(
            (#[trigger] rows[i]).row,
            column_of(#[trigger] fields[f]),
        ) == with_ints(cast(present[members[i][0]](fields[f]), Kind::Str, None, Fraction::Cut))
    &&& forall|i: int, c: Text|
        0 <= i < rows.len() ==> #[trigger] value_at(rows[i].row, c) is Missing || c == count || c
            == estimate || c == total || !aside(fields, c)
}

/// What one row of the `group` of `top()` holds once the window has set the number of
/// groups in it.
proof fn lemma_grouped_row(
    fields: Seq<Text>,
    names: Seq<Text>,
    values: Seq<Value>,
    said: Seq<Value>,
    count: Text,
    estimate: Text,
    total: Text,
    many: Value,
    row: Record,
)
    requires
        can_group(fields),
        names.len() == fields.len(),
        forall|f: int| 0 <= f < fields.len() ==> #[trigger] names[f] == column_of(fields[f]),
        values.len() == fields.len(),
        said.len() == 2,
        count != estimate,
        count != total,
        estimate != total,
        aside(fields, count),
        aside(fields, estimate),
        aside(fields, total),
        row == over(
            over(
                over(
                    Seq::empty(),
                    Seq::new(names.len(), |c: int| (names[c], with_ints(values[c]))),
                ),
                seq![(count, said[0]), (estimate, said[1])],
            ),
            seq![(total, many)],
        ),
    ensures
        value_at(row, count) == said[0],
        value_at(row, total) == many,
        forall|f: int|
            0 <= f < fields.len() ==> value_at(row, column_of(#[trigger] fields[f])) == with_ints(
                values[f],
            ),
        forall|c: Text| #[trigger]
            value_at(row, c) is Missing || c == count || c == estimate || c == total || !aside(
                fields,
                c,
            ),
{
    let keyed = Seq::new(names.len(), |c: int| (names[c], with_ints(values[c])));
    let counts = seq![(count, said[0]), (estimate, said[1])];
    let more = seq![(total, many)];
    assert forall|i: int, j: int| 0 <= i < j < keyed.len() implies (#[trigger] keyed[i]).0 != (
    #[trigger] keyed[j]).0 by {
        lemma_columns_apart(fields[i], fields[j]);
        assert(names[i] == column_of(fields[i]) && names[j] == column_of(fields[j]));
    }
    assert forall|c: Text|
        #![trigger value_at(row, c)]
        value_at(row, c) == if c == total {
            many
        } else if c == count {
            said[0]
        } else if c == estimate {
            said[1]
        } else {
            value_at(keyed, c)
        } by {
        let under = over(Seq::empty(), keyed);
        lemma_over(over(under, counts), more, c);
        lemma_over(under, counts, c);
        lemma_over(Seq::empty(), keyed, c);
        assert(more.drop_last() =~= Seq::<(Text, Value)>::empty());
        assert(counts.drop_last() =~= seq![(count, said[0])]);
        assert(counts.drop_last().drop_last() =~= Seq::<(Text, Value)>::empty());
        reveal_with_fuel(place, 3);
    }
    assert(value_at(row, count) == said[0]);
    assert(value_at(row, total) == many);
    assert forall|f: int| 0 <= f < fields.len() implies value_at(
        row,
        column_of(#[trigger] fields[f]),
    ) == with_ints(values[f]) by {
        let c = column_of(fields[f]);
        assert(c != count && c != estimate && c != total);
        lemma_apart_at(keyed, c);
        assert(names[f] == column_of(fields[f]));
        assert(keyed[f].0 == c);
    }
    assert forall|c: Text| #[trigger]
        value_at(row, c) is Missing || c == count || c == estimate || c == total || !aside(
            fields,
            c,
        ) by {
        if !(value_at(row, c) is Missing) && c != count && c != estimate && c != total {
            lemma_apart_at(keyed, c);
            let f = place(keyed, c);
            assert(keyed[f].0 == names[f]);
            assert(names[f] == column_of(fields[f]));
        }
    }
}

/// What the key of each row is: the text of the one string that its event reads of each
/// field.
#[verifier::opaque]
pub open spec fn read_texts(g: Ground, s: Shape, fields: Seq<Text>, rows: Table) -> bool {
    forall|i: int, f: int|
        0 <= i < rows.len() && 0 <= f < fields.len() ==> {
            let read = #[trigger] events(g, s, rows)[i](fields[f]);
            &&& one_string(read)
            &&& key_values(g, s, fields, rows[i].row)[f] == cast(
                read,
                Kind::Str,
                None,
                Fraction::Cut,
            )
            &&& (key_values(g, s, fields, rows[i].row)[f] is Missing) == (read is Missing)
            &&& one(key_values(g, s, fields, rows[i].row)[f]) == key_values(
                g,
                s,
                fields,
                rows[i].row,
            )[f]
        }
}

/// The groups in an order of the window are a grouping of the events that have every field.
proof fn lemma_members_of(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    kept: Table,
    made: Seq<Group>,
    turn: Seq<int>,
) -> (members: Seq<Seq<int>>)
    requires
        can_group(fields),
        is_grouped(kept, text_keys(g, s, fields), made),
        forall|i: int| 0 <= i < kept.len() ==> fit(g, s, (#[trigger] kept[i]).row),
        is_order(turn, made.len()),
    ensures
        members.len() == made.len(),
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] turn[i] < made.len(),
        forall|i: int| 0 <= i < members.len() ==> #[trigger] members[i] == made[turn[i]].rows,
        grouping(events(g, s, kept), by_fields(fields), members),
        complete(events(g, s, kept), members),
{
    let present = events(g, s, kept);
    lemma_keys_held(g, s, fields, kept, made);
    let sizes = Seq::new(turn.len(), |i: int| made[turn[i]].rows.len() as int);
    assert(turn.no_duplicates());
    assert forall|i: int| 0 <= i < turn.len() implies 0 <= #[trigger] turn[i] < made.len() && 0
        < sizes[i] <= made[turn[i]].rows.len() by {
        assert(0 <= turn[i] < made.len());
        assert(made[turn[i]].rows.len() > 0);
    }
    lemma_meant_grouping(g, s, fields, kept, made, turn, sizes);
    let members = taken_of(made, turn, sizes);
    assert forall|i: int| 0 <= i < turn.len() implies #[trigger] members[i]
        == made[turn[i]].rows by {
        assert(0 <= turn[i] < made.len());
        assert(members[i] =~= made[turn[i]].rows);
    }
    // An order of the groups has every one of them.
    turn.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, made.len() as int);
    assert(turn.to_set().subset_of(vstd::set_lib::set_int_range(0, made.len() as int))) by {
        assert forall|n: int| turn.to_set().contains(n) implies 0 <= n < made.len() by {
            let i = choose|i: int| 0 <= i < turn.len() && turn[i] == n;
            assert(0 <= turn[i] < made.len());
        }
    }
    vstd::set_lib::lemma_subset_equality(
        turn.to_set(),
        vstd::set_lib::set_int_range(0, made.len() as int),
    );
    assert forall|k: int| 0 <= k < present.len() implies #[trigger] aggregates::in_a_group(
        members,
        k,
    ) by {
        let key = key_values(g, s, fields, kept[k].row);
        assert(text_keys(g, s, fields)(kept[k].row) =~= seq![key]);
        assert(crate::told::groups::in_a_group(made, text_keys(g, s, fields)(kept[k].row)[0]));
        let n = choose|n: int|
            0 <= n < made.len() && as_keys((#[trigger] made[n]).values) == as_keys(key);
        assert(text_keys(g, s, fields)(kept[k].row)[0] == key);
        assert(crate::told::groups::has_key(text_keys(g, s, fields)(kept[k].row), made[n].values));
        assert(made[n].rows.contains(k));
        assert(vstd::set_lib::set_int_range(0, made.len() as int).contains(n));
        assert(turn.to_set().contains(n));
        let i = choose|i: int| 0 <= i < turn.len() && turn[i] == n;
        assert(members[i].contains(k));
    }
    members
}

/// The row of the window for the group at `n`.
proof fn lemma_row_of_group(
    g: Ground,
    rows: Table,
    fields: Seq<Text>,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    group: Group,
    t: Tuple,
    out: Record,
    many: int,
    count: Text,
    estimate: Text,
    total: Text,
)
    requires
        can_group(fields),
        names.len() == fields.len(),
        forall|f: int| 0 <= f < fields.len() ==> #[trigger] names[f] == column_of(fields[f]),
        aggs.len() == 2,
        aggs[0].name == count,
        aggs[0].estimate is None,
        aggs[1].name == estimate,
        group.values.len() == fields.len(),
        is_row_given(g.env, rows, names, aggs, seq![None, None], seq![None, None], group, t),
        count != estimate,
        count != total,
        estimate != total,
        aside(fields, count),
        aside(fields, estimate),
        aside(fields, total),
        out == over(t.row, seq![(total, Value::Int(many))]),
    ensures
        value_at(out, count) == Value::Int(group.rows.len() as int),
        value_at(out, total) == Value::Int(many),
        forall|f: int|
            0 <= f < fields.len() ==> value_at(out, column_of(#[trigger] fields[f])) == with_ints(
                group.values[f],
            ),
        forall|c: Text| #[trigger]
            value_at(out, c) is Missing || c == count || c == estimate || c == total || !aside(
                fields,
                c,
            ),
{
    let read = seq![None::<spec_fn(Record) -> Value>, None];
    let only = seq![None::<spec_fn(Record) -> bool>, None];
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_given(
                g.env,
                aggs[k],
                rows,
                counted(rows, group.rows, only[k]),
                read[k],
                #[trigger] said[k],
            )) && t.row == over(
            over(
                Seq::empty(),
                Seq::new(names.len(), |c: int| (names[c], with_ints(group.values[c]))),
            ),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert(is_given(g.env, aggs[0], rows, counted(rows, group.rows, only[0]), read[0], said[0]));
    assert(said[0] == Value::Int(group.rows.len() as int));
    assert(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])) =~= seq![
        (count, said[0]),
        (estimate, said[1]),
    ]);
    lemma_grouped_row(
        fields,
        names,
        group.values,
        said,
        count,
        estimate,
        total,
        Value::Int(many),
        out,
    );
}

/// The `group` of `top()` and the window behind it: the rows of the groups.
pub proof fn lemma_grouped_rows(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    rows: Table,
    groups: Seq<Group>,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    made_rows: Table,
    turn: Seq<int>,
    out: Table,
    count: Text,
    estimate: Text,
    total: Text,
) -> (members: Seq<Seq<int>>)
    requires
        can_group(fields),
        is_grouped(rows, dropping_keys(g, s, fields), groups),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
        read_texts(g, s, fields, rows),
        names.len() == fields.len(),
        forall|f: int| 0 <= f < fields.len() ==> #[trigger] names[f] == column_of(fields[f]),
        aggs.len() == 2,
        aggs[0].name == count,
        aggs[0].estimate is None,
        aggs[1].name == estimate,
        made_rows.len() == groups.len(),
        forall|n: int|
            0 <= n < groups.len() ==> is_row_given(
                g.env,
                rows,
                names,
                aggs,
                seq![None, None],
                seq![None, None],
                groups[n],
                #[trigger] made_rows[n],
            ),
        count != estimate,
        count != total,
        estimate != total,
        aside(fields, count),
        aside(fields, estimate),
        aside(fields, total),
        is_order(turn, made_rows.len()),
        out.len() == made_rows.len(),
        forall|i: int|
            0 <= i < out.len() ==> (#[trigger] out[i]).row == over(
                made_rows[turn[i]].row,
                seq![(total, Value::Int(made_rows.len() as int))],
            ),
    ensures
        grouped_rows(
            aggregates::present_in(events(g, s, rows), fields),
            fields,
            members,
            out,
            count,
            estimate,
            total,
        ),
{
    reveal(read_texts);
    let made = lemma_top_present(g, s, fields, rows, groups);
    let kept = rows.filter(has_texts(g, s, fields));
    let present = aggregates::present_in(events(g, s, rows), fields);
    assert(present == events(g, s, kept));
    lemma_keys_held(g, s, fields, kept, made);
    let members = lemma_members_of(g, s, fields, kept, made, turn);
    assert forall|i: int, f: int| 0 <= i < out.len() && 0 <= f < fields.len() implies value_at(
        (#[trigger] out[i]).row,
        column_of(#[trigger] fields[f]),
    ) == with_ints(cast(present[members[i][0]](fields[f]), Kind::Str, None, Fraction::Cut)) by {
        let n = turn[i];
        assert(members[i] == made[n].rows);
        assert(made[n].values == groups[n].values);
        let first = made[n].rows[0];
        assert(made[n].rows.len() > 0);
        assert(0 <= first < kept.len());
        assert(made[n].values == key_values(g, s, fields, kept[first].row));
        lemma_row_of_group(
            g,
            rows,
            fields,
            names,
            aggs,
            groups[n],
            made_rows[n],
            out[i].row,
            made_rows.len() as int,
            count,
            estimate,
            total,
        );
        assert(groups[n].values[f] == key_values(g, s, fields, kept[first].row)[f]);
        assert(present[first] == events(g, s, kept)[first]);
    }
    assert forall|i: int| 0 <= i < out.len() implies {
        let row = (#[trigger] out[i]).row;
        &&& value_at(row, count) == Value::Int(members[i].len() as int)
        &&& value_at(row, total) == Value::Int(out.len() as int)
        &&& forall|c: Text| #[trigger]
            value_at(row, c) is Missing || c == count || c == estimate || c == total || !aside(
                fields,
                c,
            )
    } by {
        let n = turn[i];
        assert(members[i] == made[n].rows);
        assert(made[n].rows.len() == groups[n].rows.len());
        assert(made[n].values == key_values(g, s, fields, kept[made[n].rows[0]].row));
        lemma_row_of_group(
            g,
            rows,
            fields,
            names,
            aggs,
            groups[n],
            made_rows[n],
            out[i].row,
            made_rows.len() as int,
            count,
            estimate,
            total,
        );
    }
    reveal(grouped_rows);
    members
}

} // verus!
