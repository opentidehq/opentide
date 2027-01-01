//! The row that `groupBy()` writes for one group, as the flow behind it has it, and the rows
//! that a list of `count()`, `min()` and `max()` gives under the fields of the key
//! ([`lemma_answers`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, column_of, list_of};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{Reading, as_function, gathered, stats_of};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::columns::{lemma_columns_apart, lemma_own_columns, lemma_reads, settled};
#[cfg(verus_keep_ghost)]
use super::super::folds::row_event;
#[cfg(verus_keep_ghost)]
use super::super::folds_extreme::a_number;
#[cfg(verus_keep_ghost)]
use super::super::folds_list::{
    Worth, all_read_as, lemma_column_gives, lemma_list_gives, numeric, own_names, said_by, stands,
    typed,
};
#[cfg(verus_keep_ghost)]
use super::super::layouts::{lemma_sets_in, sets_in};
#[cfg(verus_keep_ghost)]
use super::super::{Shape, asked, fit, flat, own, sound};
#[cfg(verus_keep_ghost)]
use super::general::general_row;
#[cfg(verus_keep_ghost)]
use super::general_meant::{answered, answers, lemma_general_stands, made_label, written};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// The names of some columns, each with whether it holds a number.
pub open spec fn names_in(to: Seq<(Text, bool)>) -> Seq<Text> {
    to.map_values(|one: (Text, bool)| one.0)
}

/// The columns of a grouping: the fields of the key, then those of the functions, numbers
/// where they are declared so.
pub open spec fn grouped_to(fields: Seq<Text>, names: Seq<Text>, worths: Seq<Worth>) -> Seq<
    (Text, bool),
> {
    fields.map_values(|f: Text| (f, false)) + typed(names, worths)
}

/// The columns that layout has.
proof fn lemma_mixed_layout(to: Seq<(Text, bool)>)
    requires
        own_names(names_in(to)),
    ensures
        ({
            let after = sets_in(gathered(), to);
            &&& after == Layout { made: after.made, numbers: after.numbers, ..gathered() }
            &&& after.lists == Set::<Text>::empty()
            &&& forall|c: Text| #[trigger]
                after.numbers.contains(c) ==> after.made.contains(c) && exists|i: int|
                    0 <= i < to.len() && (#[trigger] to[i]).1 && c == column_of(to[i].0)
            &&& forall|i: int|
                0 <= i < to.len() ==> after.made.contains(column_of((#[trigger] to[i]).0))
        }),
{
    let cols = gathered();
    assert forall|i: int| 0 <= i < to.len() implies super::super::columns::can_set(
        cols,
        (#[trigger] to[i]).0,
    ) by {
        assert(names_in(to)[i] == to[i].0);
    }
    lemma_sets_in(cols, to);
    let after = sets_in(cols, to);
    let set = super::super::layouts::columns_of(to);
    assert forall|c: Text| #[trigger] after.numbers.contains(c) implies after.made.contains(c)
        && exists|i: int| 0 <= i < to.len() && (#[trigger] to[i]).1 && c == column_of(to[i].0) by {
        let k = super::super::maps::last_of(set, c);
        assert(k >= 0);
        super::super::layouts::lemma_last(set, c);
        assert(set[k] == column_of(to[k].0));
        assert(to[k].1);
    }
    assert forall|i: int| 0 <= i < to.len() implies after.made.contains(
        column_of((#[trigger] to[i]).0),
    ) by {
        assert(set[i] == column_of(to[i].0));
        super::super::layouts::lemma_last(set, column_of(to[i].0));
        assert(super::super::maps::last_of(set, column_of(to[i].0)) >= 0);
    }
}

/// A row of such columns is a sound one, and a field of its event is what stands in the
/// column of its name.
#[verifier::spinoff_prover]
proof fn lemma_mixed_row(
    g: Ground,
    t: Shape,
    to: Seq<(Text, bool)>,
    values: Seq<Value>,
    row: Record,
)
    requires
        stands(names_in(to), values, row),
        own_names(names_in(to)),
        values.len() == to.len(),
        t.cols == sets_in(gathered(), to),
        forall|i: int|
            0 <= i < values.len() ==> settled(#[trigger] values[i]) && one_string(values[i]) && (
            to[i].1 ==> a_number(values[i])),
    ensures
        sound(g, t.query, t.cols, row),
        forall|n: Text|
            n.len() > 0 ==> #[trigger] row_event(g, t, row)(n) == value_at(row, column_of(n)),
{
    lemma_own_columns();
    lemma_mixed_layout(to);
    let names = names_in(to);
    let q = asked(g, t.query, t.cols, row);
    assert forall|c: Text| #[trigger]
        value_at(row, c) is Missing || !own(c) && settled(value_at(row, c)) && one_string(
            value_at(row, c),
        ) by {
        if !(value_at(row, c) is Missing) {
            let i = choose|i: int| 0 <= i < names.len() && c == column_of(#[trigger] names[i]);
            lemma_columns_apart(names[i], names[i]);
            assert(value_at(row, column_of(names[i])) == values[i]);
        }
    }
    assert(own("$time"@) && own("$arrived"@));
    assert(value_at(row, "$time"@) is Missing && value_at(row, "$arrived"@) is Missing);
    assert forall|n: Text| !own(n) implies flat(#[trigger] value_at(row, n)) by {
        assert(value_at(row, n) is Missing || settled(value_at(row, n)));
    }
    assert forall|n: Text| !own(n) && !t.cols.lists.contains(n) implies one_string(
        #[trigger] value_at(row, n),
    ) by {
        if value_at(row, n) is Missing {
            reveal_with_fuel(one, 2);
        }
    }
    assert(q.cols.lists =~= Set::empty());
    assert(crate::cql::held::laid_out(q)) by {
        assert forall|c: Text| #[trigger] q.cols.numbers.contains(c) implies (
        crate::cql::held::numeral(crate::cql::meaning::read(q, c)) || crate::cql::meaning::read(
            q,
            c,
        ) is Missing) && q.cols.made.contains(c) && !q.cols.lists.contains(c) by {
            assert(t.cols.numbers.contains(c));
            let i = choose|i: int|
                0 <= i < to.len() && (#[trigger] to[i]).1 && c == column_of(to[i].0);
            assert(names[i] == to[i].0);
            lemma_columns_apart(names[i], names[i]);
            lemma_reads(g, t.query, t.cols, row, c);
            assert(value_at(row, column_of(names[i])) == values[i]);
            assert(a_number(values[i]));
            reveal_with_fuel(one, 2);
        }
    }
    assert forall|n: Text| n.len() > 0 implies #[trigger] row_event(g, t, row)(n) == value_at(
        row,
        column_of(n),
    ) by {
        let d = column_of(n);
        lemma_columns_apart(n, n);
        lemma_reads(g, t.query, t.cols, row, d);
        assert(list_of(q, n) is None);
        assert(value_at(row, d) is Missing || settled(value_at(row, d)));
        if value_at(row, d) is Missing {
            reveal_with_fuel(one, 2);
        }
        if !q.cols.made.contains(d) {
            assert(value_at(row, d) is Missing) by {
                if !(value_at(row, d) is Missing) {
                    let i = choose|i: int|
                        0 <= i < names.len() && d == column_of(#[trigger] names[i]);
                    assert(names[i] == to[i].0);
                    assert(t.cols.made.contains(column_of(to[i].0)));
                }
            }
        }
    }
}

/// Whether a reading gives the row that has what each function of a list gave of some events.
pub open spec fn gives_these(
    inner: Reading,
    g: Ground,
    names: Seq<Text>,
    worths: Seq<Worth>,
    read: Events,
    values: Seq<Value>,
    row: Event,
) -> bool {
    (read.len() > 0 && values.len() == names.len() && (forall|j: int|
        0 <= j < names.len() ==> said_by(#[trigger] worths[j])(g.env, read, values[j])) && (forall|
        j: int,
    |
        0 <= j < names.len() ==> row(#[trigger] names[j]) == values[j]) && (forall|n: Text|
        !names.contains(n) ==> (#[trigger] row(n)) is Missing)) ==> (inner.gives)(
        rows_asked(g),
        read,
        seq![row],
    )
}

/// [`gives_these`], of any events.
pub open spec fn gives_row(
    inner: Reading,
    g: Ground,
    names: Seq<Text>,
    worths: Seq<Worth>,
) -> bool {
    forall|read: Events, values: Seq<Value>, row: Event| #[trigger]
        gives_these(inner, g, names, worths, read, values, row)
}

/// A list of functions is read as one that gives that row.
pub proof fn lemma_list_row_given(of: Seq<Reading>, g: Ground, names: Seq<Text>, worths: Seq<Worth>)
    requires
        own_names(names),
        all_read_as(of, names, worths),
    ensures
        gives_row(stats_of(of), g, names, worths),
{
    hide(stats_of);
    assert forall|read: Events, values: Seq<Value>, row: Event| #[trigger]
        gives_these(stats_of(of), g, names, worths, read, values, row) by {
        if read.len() > 0 && values.len() == names.len() && (forall|j: int|
            0 <= j < names.len() ==> said_by(#[trigger] worths[j])(g.env, read, values[j])) && (
        forall|j: int| 0 <= j < names.len() ==> row(#[trigger] names[j]) == values[j]) && (forall|
            n: Text,
        |
            !names.contains(n) ==> (#[trigger] row(n)) is Missing) {
            assert(rows_asked(g).env == g.env);
            lemma_list_gives(of, names, worths, rows_asked(g), read, values, row);
        }
    }
}

/// One group, its row and the function's own row of the events that it read.
#[verifier::spinoff_prover]
proof fn lemma_answered(
    g: Ground,
    t: Shape,
    fields: Seq<Text>,
    names: Seq<Text>,
    worths: Seq<Worth>,
    said: Seq<super::super::folds::Said>,
    inner: Reading,
    values: Seq<Value>,
    got: Seq<Value>,
    read: Events,
)
    requires
        own_names(fields + names),
        worths.len() == names.len(),
        forall|j: int|
            0 <= j < names.len() ==> (#[trigger] worths[j] matches Worth::Latest(f) ==> names[j]
                == f),
        said == worths.map_values(|w: Worth| said_by(w)),
        t.cols == sets_in(gathered(), grouped_to(fields, names, worths)),
        gives_row(inner, g, names, worths),
        forall|row: Record|
            (forall|j: int|
                0 <= j < names.len() && (#[trigger] worths[j]) is Count ==> !(value_at(
                    row,
                    column_of(names[j]),
                ) is Missing)) ==> #[trigger] (t.also)(g, row),
    ensures
        answered(g, t, fields, names, said, as_function(rows_asked(g), inner), values, got, read),
{
    hide(sound);
    hide(general_row);
    let of = as_function(rows_asked(g), inner);
    let row = general_row(fields, values, names, got);
    let made = row_event(g, t, row);
    if values.len() == fields.len() && got.len() == names.len() && read.len() > 0 && (forall|f: int|

        0 <= f < values.len() ==> (#[trigger] values[f]) is Str || values[f] is Missing) && (forall|
        j: int,
    |
        0 <= j < names.len() ==> (#[trigger] said[j])(g.env, read, got[j])) {
        let all = fields + names;
        let both = written(values) + got;
        let to = grouped_to(fields, names, worths);
        assert(names_in(to) =~= all);
        lemma_general_stands(fields, values, names, got);
        assert forall|j: int| 0 <= j < names.len() implies said_by(#[trigger] worths[j])(
            g.env,
            read,
            got[j],
        ) && settled(got[j]) && one_string(got[j]) && (numeric(worths[j]) ==> a_number(got[j])) && (
        worths[j] is Count ==> got[j] is Int) by {
            assert(said[j](g.env, read, got[j]));
            assert(all[fields.len() + j] == names[j]);
            assert(rows_asked(g).env == g.env);
            lemma_column_gives(worths[j], names[j], rows_asked(g), read, got[j]);
        }
        assert forall|i: int| 0 <= i < both.len() implies settled(#[trigger] both[i]) && one_string(
            both[i],
        ) && (to[i].1 ==> a_number(both[i])) by {
            if i < fields.len() {
                assert(both[i] == opentide_semantics::keys::with_ints(values[i]));
                assert(values[i] is Str || values[i] is Missing);
                reveal_with_fuel(one, 2);
            } else {
                let j = i - fields.len();
                assert(both[i] == got[j]);
                assert(worths[j] == worths[j]);
                assert(said_by(worths[j])(g.env, read, got[j]));
            }
        }
        lemma_mixed_row(g, t, to, both, row);
        assert forall|j: int| 0 <= j < names.len() && (#[trigger] worths[j]) is Count implies !(
        value_at(row, column_of(names[j])) is Missing) by {
            assert(all[fields.len() + j] == names[j]);
            assert(value_at(row, column_of(all[fields.len() + j])) == both[fields.len() + j]);
            assert(said_by(worths[j])(g.env, read, got[j]));
        }
        assert((t.also)(g, row));
        assert(fit(g, t, row));
        let own_row: Event = |n: Text|
            if names.contains(n) {
                made(n)
            } else {
                Value::Missing
            };
        assert forall|j: int| 0 <= j < names.len() implies own_row(#[trigger] names[j])
            == got[j] by {
            assert(all[fields.len() + j] == names[j]);
            assert(names[j].len() > 0);
            assert(made(names[j]) == value_at(row, column_of(names[j])));
            assert(value_at(row, column_of(all[fields.len() + j])) == both[fields.len() + j]);
        }
        assert(gives_these(inner, g, names, worths, read, got, own_row));
        assert((inner.gives)(rows_asked(g), read, seq![own_row]));
        assert(of(read, seq![own_row]));
        let label = made_label(fields, made);
        let parts = seq![label, own_row];
        assert(aggregates::filled(seq![own_row]) == seq![own_row]);
        assert(aggregates::combined(parts, made)) by {
            assert forall|n: Text| #[trigger]
                super::super::super::stages::there(made(n)) implies exists|i: int|
                0 <= i < parts.len() && made(n) == (#[trigger] parts[i])(n) by {
                assert(n.len() > 0);
                assert(made(n) == value_at(row, column_of(n)));
                let i = choose|i: int|
                    0 <= i < all.len() && column_of(n) == column_of(#[trigger] all[i]);
                lemma_columns_apart(n, all[i]);
                if i < fields.len() {
                    assert(fields[i] == n);
                    assert(fields.contains(n));
                    assert(parts[0] == label);
                } else {
                    assert(names[i - fields.len()] == n);
                    assert(names.contains(n));
                    assert(parts[1] == own_row);
                }
            }
            assert forall|i: int, n: Text|
                0 <= i < parts.len() && super::super::super::stages::there(
                    #[trigger] parts[i](n),
                ) implies super::super::super::stages::same(made(n), parts[i](n)) by {
                assert(i == 0 || i == 1);
                assert(parts[i](n) == made(n));
            }
        }
        assert(aggregates::labelled(label, seq![own_row], seq![made]));
    }
    assert(answered(g, t, fields, names, said, of, values, got, read)) by {
        reveal(answered);
    }
}

/// The rows of a list of functions are those that the row of each group of a `groupBy()` is
/// made of.
pub proof fn lemma_answers(
    g: Ground,
    t: Shape,
    fields: Seq<Text>,
    names: Seq<Text>,
    worths: Seq<Worth>,
    inner: Reading,
)
    requires
        own_names(fields + names),
        worths.len() == names.len(),
        forall|j: int|
            0 <= j < names.len() ==> (#[trigger] worths[j] matches Worth::Latest(f) ==> names[j]
                == f),
        t.cols == sets_in(gathered(), grouped_to(fields, names, worths)),
        gives_row(inner, g, names, worths),
        forall|row: Record|
            (forall|j: int|
                0 <= j < names.len() && (#[trigger] worths[j]) is Count ==> !(value_at(
                    row,
                    column_of(names[j]),
                ) is Missing)) ==> #[trigger] (t.also)(g, row),
    ensures
        answers(
            g,
            t,
            fields,
            names,
            worths.map_values(|w: Worth| said_by(w)),
            as_function(rows_asked(g), inner),
        ),
{
    let said = worths.map_values(|w: Worth| said_by(w));
    assert forall|values: Seq<Value>, got: Seq<Value>, read: Events| #[trigger]
        answered(
            g,
            t,
            fields,
            names,
            said,
            as_function(rows_asked(g), inner),
            values,
            got,
            read,
        ) by {
        lemma_answered(g, t, fields, names, worths, said, inner, values, got, read);
    }
}

} // verus!
