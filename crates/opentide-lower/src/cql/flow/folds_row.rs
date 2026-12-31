//! A row of one column that a grouping gives, and the event it is.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, over, place, value_at, with};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, column_of, field, last_open, list_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::shows;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::{Reading, alone, gathered};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_columns_apart, lemma_own_columns, lemma_reads, set_in, settled};
#[cfg(verus_keep_ghost)]
use super::folds::{Said, folded, grouped_row, lemma_folds_flows, read_from, row_event, row_of};
#[cfg(verus_keep_ghost)]
use super::ways::by_keys;
#[cfg(verus_keep_ghost)]
use super::{May, Shape, asked, behind, fit, flat, flows, own, sound};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
#[cfg(verus_keep_ghost)]
use crate::told::there;

#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;

verus! {

/// The columns after a grouping that gives one.
pub open spec fn one_column(name: Text, number: bool) -> Layout {
    set_in(gathered(), name, number)
}

/// What stands in a row of one column.
proof fn lemma_in_row(column: Text, v: Value)
    ensures
        forall|c: Text| #[trigger]
            value_at(row_of(seq![column], seq![v]), c) == if c == column {
                v
            } else {
                Value::Missing
            },
{
    let row = row_of(seq![column], seq![v]);
    let single = Seq::new(seq![column].len(), |k: int| (seq![column][k], seq![v][k]));
    assert(single =~= seq![(column, v)]);
    assert(single.drop_last() =~= Seq::<(Text, Value)>::empty());
    assert(over(Seq::empty(), single.drop_last()) =~= Seq::<(Text, Value)>::empty()) by {
        reveal_with_fuel(over, 2);
    }
    assert(row =~= seq![(column, v)]) by {
        reveal_with_fuel(over, 2);
        reveal_with_fuel(with, 2);
    }
    assert forall|c: Text| #[trigger]
        value_at(row, c) == if c == column {
            v
        } else {
            Value::Missing
        } by {
        assert(row.drop_last() =~= Seq::<(Text, Value)>::empty());
        reveal_with_fuel(place, 3);
    }
}

/// The row of one column that holds what a field may hold, a number where it is said
/// to be one, is sound.
pub proof fn lemma_one_sound(g: Ground, t: Shape, name: Text, number: bool, v: Value)
    requires
        t.cols == one_column(name, number),
        flat(v),
        number ==> v is Int || v is Real || v is Missing,
        settled(v),
        one_string(v),
    ensures
        sound(g, t.query, t.cols, row_of(seq![column_of(name)], seq![v])),
        value_at(row_of(seq![column_of(name)], seq![v]), column_of(name)) == v,
{
    let c = column_of(name);
    let row = row_of(seq![c], seq![v]);
    lemma_in_row(c, v);
    lemma_columns_apart(name, name);
    lemma_own_columns();
    let q = asked(g, t.query, t.cols, row);
    assert(own("$time"@) && own("$arrived"@));
    assert(value_at(row, "$time"@) is Missing && value_at(row, "$arrived"@) is Missing);
    assert forall|n: Text| !own(n) implies flat(#[trigger] value_at(row, n)) by {}
    assert forall|n: Text| !own(n) && !t.cols.lists.contains(n) implies one_string(
        #[trigger] value_at(row, n),
    ) by {}
    lemma_reads(g, t.query, t.cols, row, c);
    assert(t.cols.numbers =~= if number {
        Set::empty().insert(c)
    } else {
        Set::empty()
    });
    assert(crate::cql::held::laid_out(q)) by {
        assert forall|n: Text| #[trigger] q.cols.numbers.contains(n) implies (
        crate::cql::held::numeral(crate::cql::meaning::read(q, n)) || crate::cql::meaning::read(
            q,
            n,
        ) is Missing) && q.cols.made.contains(n) && !q.cols.lists.contains(n) by {
            assert(n == c);
        }
    }
}

/// The event of that row shows the value under the field's name, and nothing else.
pub proof fn lemma_one_shows(g: Ground, t: Shape, name: Text, number: bool, v: Value)
    requires
        t.cols == one_column(name, number),
        name.len() > 0,
        settled(v),
    ensures
        shows(row_event(g, t, row_of(seq![column_of(name)], seq![v])), name, v),
        row_event(g, t, row_of(seq![column_of(name)], seq![v]))(name) == v,
{
    let c = column_of(name);
    let row = row_of(seq![c], seq![v]);
    let event = row_event(g, t, row);
    lemma_in_row(c, v);
    lemma_own_columns();
    let q = asked(g, t.query, t.cols, row);
    assert forall|n: Text| !own(n) implies flat(#[trigger] value_at(row, n)) by {}
    assert(q.cols.lists =~= Set::empty());
    assert(q.cols.made =~= Set::empty().insert(c));
    assert forall|n: Text| n.len() > 0 implies #[trigger] event(n) == if n == name {
        v
    } else {
        Value::Missing
    } by {
        let d = column_of(n);
        lemma_columns_apart(n, name);
        lemma_reads(g, t.query, t.cols, row, d);
        assert(list_of(q, n) is None);
        assert(value_at(row, d) == if d == c {
            v
        } else {
            Value::Missing
        });
    }
    assert(event(name) == v);
    assert forall|n: Text| n != name implies !there(#[trigger] event(n)) by {
        if n.len() > 0 {
            assert(event(n) is Missing);
        }
    }
}

/// A grouping that gives one column is a flow of the function's stage, where every
/// value that its aggregate may say is one that the function gives.
pub(in crate::cql) proof fn lemma_value_flows(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    of_none: spec_fn(Env) -> bool,
    said: Said,
    t: Shape,
    reading: Reading,
    name: Text,
    number: bool,
    always: bool,
)
    requires
        folded(j, names, s, may, of_none, grouped_row(seq![column_of(name)], seq![said])),
        name.len() > 0,
        t.cols == one_column(name, number),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger]
            (t.also)(g, row) == (always ==> !(value_at(row, column_of(name)) is Missing)),
        forall|g: Ground, read: Events, v: Value|
            #![trigger read_from(g, s, read), said(g.env, read, v)]
            (read.len() > 0 || of_none(g.env)) && read_from(g, s, read) && said(g.env, read, v)
                ==> {
                &&& settled(v)
                &&& one_string(v)
                &&& number ==> v is Int || v is Real || v is Missing
                &&& always ==> !(v is Missing)
                &&& forall|e: Event| #[trigger]
                    shows(e, name, v) && e(name) == v ==> (reading.gives)(
                        rows_asked(g),
                        read,
                        seq![e],
                    )
            },
        forall|g: Ground|
            !of_none(g.env) ==> #[trigger] (reading.gives)(
                rows_asked(g),
                Seq::empty(),
                Seq::empty(),
            ),
    ensures
        flows(j, names, t, behind(may, alone(reading))),
{
    let column = column_of(name);
    let holds = grouped_row(seq![column], seq![said]);
    assert forall|g: Ground, read: Events, row: Record|
        #![trigger read_from(g, s, read), holds(g, read, row)]
        (read.len() > 0 || of_none(g.env)) && read_from(g, s, read) && holds(
            g,
            read,
            row,
        ) implies fit(g, t, row) && (reading.gives)(
        rows_asked(g),
        read,
        seq![row_event(g, t, row)],
    ) by {
        let values = choose|values: Seq<Value>|
            #![trigger row_of(seq![column], values)]
            values.len() == seq![column].len() && row == row_of(seq![column], values) && forall|
                k: int,
            |
                0 <= k < seq![column].len() ==> (#[trigger] seq![said][k])(g.env, read, values[k]);
        let v = values[0];
        assert(values =~= seq![v]);
        assert(seq![said][0] == said);
        assert(said(g.env, read, v));
        assert(one_string(v));
        lemma_one_sound(g, t, name, number, v);
        lemma_one_shows(g, t, name, number, v);
        assert((t.also)(g, row));
        assert(shows(row_event(g, t, row), name, v));
    }
    lemma_folds_flows(j, names, s, may, of_none, holds, t, reading);
}

} // verus!
