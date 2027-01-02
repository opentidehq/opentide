//! What the aggregates give beside rows that a search cannot tell apart.
//!
//! What is proved: where the rows of two tables hold the same in every column that a search may
//! read ([`rows_alike`]), what an aggregate gives beside a row of one it gives beside that of the
//! other ([`lemma_given_alike`]), and one is such that it is proved where the other is
//! ([`lemma_ready_alike`]). A table whose order is kept under names of the module's own is such a
//! table.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::alike::{lemma_alike_made, lemma_alike_told};
use super::beside_flow::{beside_ready, is_given_beside, is_one_beside};
use super::beside_seen::{Seen, seen_at, up_to_row};
use super::counted_said::{texts_found, well};
use super::counted_sums::is_ready;
use super::counted_table::few_texts;
use super::counted_tests::{row_reached, rows_reached};
use super::meaning::Layout;
use super::meaning::stages::rows::{field_of, row_key};
use super::meaning::stages::statistics::last_rows;
use super::meaning::stages::statistics::{
    Asked, Of, at_end, at_time, end_row, gives as gives_of, has_value, held_in, of_key, read_of,
    row_time, some_has, timed_row, untimed, values_of,
};
use super::meaning::stages::{Searched, on_row};
use super::pins::row_alike;

verus! {

/// Whether the rows are alike, one by one.
pub open spec fn rows_alike(a: Seq<Record>, b: Seq<Record>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> row_alike(#[trigger] a[i], b[i])
}

/// A field is the same of both.
proof fn lemma_field_alike(s: Searched, cols: Layout, a: Record, b: Record, name: Text)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        row_alike(a, b),
    ensures
        field_of(s, cols, a, name) == field_of(s, cols, b, name),
{
    super::assigned::lemma_row_alike(s, cols, a, b);
    super::alike::lemma_alike_fields(on_row(s, cols, a), on_row(s, cols, b));
}

/// What an aggregate reads is the same of both.
#[verifier::spinoff_prover]
proof fn lemma_read_alike(s: Searched, cols: Layout, a: Record, b: Record, of: Of)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        row_alike(a, b),
    ensures
        read_of(s, cols, a, of) == read_of(s, cols, b, of),
{
    match of {
        Of::Rows => {},
        Of::Field(name) => lemma_field_alike(s, cols, a, b, name),
        Of::Says(e) => {
            super::assigned::lemma_row_alike(s, cols, a, b);
            lemma_alike_made(on_row(s, cols, a), on_row(s, cols, b), e);
        },
    }
}

/// And of all rows.
proof fn lemma_held_alike(s: Searched, cols: Layout, a: Seq<Record>, b: Seq<Record>, of: Of)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        rows_alike(a, b),
    ensures
        held_in(s, cols, a, of) == held_in(s, cols, b, of),
    decreases a.len(),
{
    hide(row_alike);
    hide(read_of);
    if a.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies row_alike(#[trigger] x[i], y[i]) by {
            assert(row_alike(a[i], b[i]));
        }
        lemma_held_alike(s, cols, x, y, of);
        assert(row_alike(a[a.len() - 1], b[a.len() - 1]));
        lemma_read_alike(s, cols, a.last(), b.last(), of);
    }
}

/// What each row has for an aggregate is the same.
proof fn lemma_each_alike(s: Searched, cols: Layout, a: Seq<Record>, b: Seq<Record>, of: Of)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        rows_alike(a, b),
    ensures
        forall|i: int|
            #![trigger a[i]]
            #![trigger b[i]]
            0 <= i < a.len() ==> read_of(s, cols, a[i], of) == read_of(s, cols, b[i], of)
                && field_of(s, cols, a[i], "_time"@) == field_of(s, cols, b[i], "_time"@),
{
    hide(row_alike);
    hide(read_of);
    hide(field_of);
    assert forall|i: int| #![trigger a[i]] #![trigger b[i]] 0 <= i < a.len() implies read_of(
        s,
        cols,
        a[i],
        of,
    ) == read_of(s, cols, b[i], of) && field_of(s, cols, a[i], "_time"@) == field_of(
        s,
        cols,
        b[i],
        "_time"@,
    ) by {
        assert(row_alike(a[i], b[i]));
        lemma_read_alike(s, cols, a[i], b[i], of);
        lemma_field_alike(s, cols, a[i], b[i], "_time"@);
    }
}

/// The row that a time picks is the same.
#[verifier::spinoff_prover]
proof fn lemma_time_alike(
    s: Searched,
    cols: Layout,
    a: Seq<Record>,
    b: Seq<Record>,
    of: Of,
    last: bool,
    time: bool,
    v: Value,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        rows_alike(a, b),
        at_time(s, cols, a, of, last, time, v),
    ensures
        at_time(s, cols, b, of, last, time, v),
{
    hide(read_of);
    hide(field_of);
    hide(values_of);
    hide(row_alike);
    lemma_each_alike(s, cols, a, b, of);
    if some_has(s, cols, b, of) {
        let i = choose|i: int| 0 <= i < b.len() && has_value(s, cols, #[trigger] b[i], of);
        assert(has_value(s, cols, a[i], of));
    }
    if some_has(s, cols, a, of) {
        let i = choose|i: int| 0 <= i < a.len() && has_value(s, cols, #[trigger] a[i], of);
        assert(has_value(s, cols, b[i], of));
        if untimed(s, cols, a, of) {
            let j = choose|j: int|
                0 <= j < a.len() && has_value(s, cols, #[trigger] a[j], of) && row_time(
                    s,
                    cols,
                    a[j],
                ) is None;
            assert(has_value(s, cols, b[j], of) && row_time(s, cols, b[j]) is None);
        } else {
            let k = choose|i: int|
                0 <= i < a.len() && #[trigger] timed_row(s, cols, a, of, last, i)
                    && super::meaning::stages::statistics::like(
                    v,
                    if time {
                        field_of(s, cols, a[i], "_time"@)
                    } else {
                        values_of(read_of(s, cols, a[i], of))[0]
                    },
                );
            assert(timed_row(s, cols, b, of, last, k)) by {
                assert(a[k] == a[k]);
                assert forall|j: int|
                    0 <= j < b.len() && has_value(s, cols, #[trigger] b[j], of) implies if last {
                    row_time(s, cols, b[j])->0 <= row_time(s, cols, b[k])->0
                } else {
                    row_time(s, cols, b[k])->0 <= row_time(s, cols, b[j])->0
                } by {
                    assert(has_value(s, cols, a[j], of));
                }
            }
        }
    }
}

/// An aggregate that goes by neither the order nor the time gives the same of as many rows with the
/// same values.
#[verifier::spinoff_prover]
proof fn lemma_same_held(
    s: Searched,
    cols: Layout,
    a: Seq<Record>,
    b: Seq<Record>,
    ask: Asked,
    v: Value,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        rows_alike(a, b),
        super::counted_gives::is_unordered(ask.function),
        !super::counted_ends::by_time(ask.function),
        gives_of(s, cols, a, false, ask, v),
    ensures
        gives_of(s, cols, b, false, ask, v),
{
    hide(at_time);
    hide(at_end);
    hide(held_in);
    hide(row_alike);
    hide(super::meaning::stages::statistics::numbers_in);
    hide(super::meaning::stages::statistics::texts_in);
    hide(super::meaning::stages::statistics::is_set);
    hide(super::meaning::stages::statistics::outer);
    hide(super::meaning::stages::statistics::is_number);
    hide(super::meaning::stages::statistics::same_number);
    lemma_held_alike(s, cols, a, b, ask.of);
    assert(a.len() == b.len());
}

/// What an aggregate gives of some rows, where it does not go by their order, it gives of rows
/// like them.
#[verifier::spinoff_prover]
proof fn lemma_gives_alike(
    s: Searched,
    cols: Layout,
    a: Seq<Record>,
    b: Seq<Record>,
    ask: Asked,
    v: Value,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        rows_alike(a, b),
        super::counted_gives::is_unordered(ask.function),
        gives_of(s, cols, a, false, ask, v),
    ensures
        gives_of(s, cols, b, false, ask, v),
{
    hide(at_time);
    hide(at_end);
    hide(held_in);
    hide(row_alike);
    if super::counted_ends::by_time(ask.function) {
        lemma_time_alike(s, cols, a, b, ask.of, ask.function is Latest, false, v);
    } else {
        lemma_same_held(s, cols, a, b, ask, v);
    }
}

/// The key of a row is the same.
proof fn lemma_key_alike(s: Searched, cols: Layout, by: Seq<Text>, a: Record, b: Record)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        row_alike(a, b),
    ensures
        row_key(s, cols, by, a) == row_key(s, cols, by, b),
{
    hide(row_alike);
    hide(field_of);
    assert forall|i: int| 0 <= i < by.len() implies field_of(s, cols, a, #[trigger] by[i])
        == field_of(s, cols, b, by[i]) by {
        lemma_field_alike(s, cols, a, b, by[i]);
    }
    let key = |row: Record|
        by.map_values(|n: Text| super::meaning::stages::rows::key_of(field_of(s, cols, row, n))->0);
    assert(key(a) =~= key(b));
}

/// The rows of a key are alike.
proof fn lemma_of_key_alike(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    a: Seq<Record>,
    b: Seq<Record>,
    x: Record,
    y: Record,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        rows_alike(a, b),
        row_alike(x, y),
    ensures
        rows_alike(of_key(s, cols, by, a, x), of_key(s, cols, by, b, y)),
    decreases a.len(),
{
    hide(row_alike);
    hide(row_key);
    reveal(Seq::filter);
    if a.len() > 0 {
        let (c, d) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < c.len() implies row_alike(#[trigger] c[i], d[i]) by {
            assert(row_alike(a[i], b[i]));
        }
        lemma_of_key_alike(s, cols, by, c, d, x, y);
        assert(row_alike(a[a.len() - 1], b[a.len() - 1]));
        lemma_key_alike(s, cols, by, a.last(), b.last());
        lemma_key_alike(s, cols, by, x, y);
    }
}

/// What the aggregates give beside a row they give beside one like it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_given_alike(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    a: Seq<Record>,
    b: Seq<Record>,
    x: Record,
    y: Record,
    said: Seq<Value>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        rows_alike(a, b),
        row_alike(x, y),
        forall|j: int|
            0 <= j < asks.len() ==> super::counted_gives::is_unordered(
                (#[trigger] asks[j]).function,
            ),
        is_given_beside(s, cols, by, asks, a, x, said),
    ensures
        is_given_beside(s, cols, by, asks, b, y, said),
{
    hide(row_alike);
    hide(row_key);
    hide(gives_of);
    hide(of_key);
    hide(held_in);
    hide(super::counted_gives::is_unordered);
    lemma_key_alike(s, cols, by, x, y);
    let (p, q) = (of_key(s, cols, by, a, x), of_key(s, cols, by, b, y));
    lemma_of_key_alike(s, cols, by, a, b, x, y);
    assert forall|k: int| 0 <= k < asks.len() implies is_one_beside(
        s,
        cols,
        by,
        asks[k],
        b,
        y,
        #[trigger] said[k],
    ) by {
        assert(is_one_beside(s, cols, by, asks[k], a, x, said[k]));
        if row_key(s, cols, by, x) is Some {
            assert(super::counted_gives::is_unordered(asks[k].function));
            lemma_gives_alike(s, cols, p, q, asks[k], opentide_semantics::value::one(said[k]));
            lemma_held_alike(s, cols, p, q, asks[k].of);
        }
    }
}

/// The rows that are read beside one of two tables that are alike are alike.
pub(in crate::spl) proof fn lemma_seen_alike(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    seen: Seen,
    a: Seq<Record>,
    b: Seq<Record>,
    i: int,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        rows_alike(a, b),
        0 <= i < a.len(),
    ensures
        rows_alike(seen_at(s, cols, by, seen, a, i), seen_at(s, cols, by, seen, b, i)),
{
    hide(row_alike);
    hide(of_key);
    if let Seen::UpTo(current, n) = seen {
        let (x, y) = (up_to_row(a, i, current), up_to_row(b, i, current));
        assert(rows_alike(x, y)) by {
            assert forall|k: int| 0 <= k < x.len() implies row_alike(#[trigger] x[k], y[k]) by {
                assert(x[k] == a[k] && y[k] == b[k]);
            }
        }
        if n > 0 {
            assert(row_alike(a[i], b[i]));
            lemma_of_key_alike(s, cols, by, x, y, a[i], b[i]);
            let (p, q) = (of_key(s, cols, by, x, a[i]), of_key(s, cols, by, y, b[i]));
            let off = if n >= p.len() {
                0
            } else {
                p.len() - n
            };
            let (c, d) = (last_rows(p, n), last_rows(q, n));
            assert forall|k: int| 0 <= k < c.len() implies row_alike(#[trigger] c[k], d[k]) by {
                assert(c[k] == p[off + k] && d[k] == q[off + k]);
            }
        }
    }
}

/// Where the rows of a table are such that the aggregates are proved, those like them are.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_ready_alike(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    seen: Seen,
    a: Seq<Record>,
    b: Seq<Record>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        rows_alike(a, b),
        beside_ready(s, cols, by, asks, seen, a),
    ensures
        beside_ready(s, cols, by, asks, seen, b),
{
    hide(row_alike);
    hide(of_key);
    hide(held_in);
    hide(is_ready);
    hide(seen_at);
    assert forall|j: int| 0 <= j < asks.len() implies texts_found(
        s,
        cols,
        b,
        (#[trigger] asks[j]).of,
    ).len() <= super::counted_said::most_values() by {
        lemma_held_alike(s, cols, a, b, asks[j].of);
        assert(texts_found(s, cols, a, asks[j].of).len() <= super::counted_said::most_values());
    }
    assert forall|i: int| 0 <= i < b.len() implies row_reached(s, cols, asks, #[trigger] b[i]) by {
        assert(row_alike(a[i], b[i]));
        assert(row_reached(s, cols, asks, a[i]));
        super::assigned::lemma_row_alike(s, cols, a[i], b[i]);
        assert forall|j: int| 0 <= j < asks.len() implies ((#[trigger] asks[j]).of matches Of::Says(
            e,
        ) ==> super::expression::reach::told_reach(on_row(s, cols, b[i]), e)) by {
            if let Of::Says(e) = asks[j].of {
                lemma_alike_told(on_row(s, cols, a[i]), on_row(s, cols, b[i]), e);
            }
        }
    }
    assert forall|i: int, j: int|
        0 <= i < b.len() && 0 <= j < asks.len() implies #[trigger] is_ready(
        asks[j],
        held_in(
            s,
            cols,
            of_key(s, cols, by, seen_at(s, cols, by, seen, b, i), #[trigger] b[i]),
            asks[j].of,
        ),
    ) by {
        assert(row_alike(a[i], b[i]));
        let (c, d) = (seen_at(s, cols, by, seen, a, i), seen_at(s, cols, by, seen, b, i));
        lemma_seen_alike(s, cols, by, seen, a, b, i);
        let (x, y) = (of_key(s, cols, by, c, a[i]), of_key(s, cols, by, d, b[i]));
        lemma_of_key_alike(s, cols, by, c, d, a[i], b[i]);
        lemma_held_alike(s, cols, x, y, asks[j].of);
        assert(is_ready(asks[j], held_in(s, cols, x, asks[j].of)));
    }
}

} // verus!
