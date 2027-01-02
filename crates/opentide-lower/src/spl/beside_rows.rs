//! `eventstats` of what is proved: its columns, and its rows as Splunk has them.
//!
//! What is proved: a row with what the aggregates give beside it written over what it had
//! ([`full_row`]), where they give anything, is one that an expression may be asked of, with the
//! columns that are known after ([`lemma_full_fits`]), and a table of such rows is what Splunk's
//! `eventstats` gives ([`lemma_beside_command`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::as_map;
use opentide_semantics::value::{Record, Text, Value, listed, one, own, with};
use vstd::prelude::*;

use super::beside_flow::{is_given_beside, is_one_beside};
use super::beside_seen::{Seen, is_beside_stage, is_short, of_each_key, seen_at, seen_of};
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_one_twice, lemma_reads_itself, lemma_same_row,
    lemma_time_names, lemma_written,
};
use super::columns::texts_of;
use super::counted::{is_plain_item, lemma_items_said, lemma_lasting};
use super::counted_ends::by_time;
use super::counted_said::{
    ask_column, counts_always, is_told, lemma_well_flat, most_values, texts_found, told_asks, well,
};
use super::expression::as_splunk_holds;
use super::filled::is_filled;
use super::flows::{asks_of, is_row};
use super::held::{Whole, is_flat};
use super::meaning::stages::rows::{
    alike_but, at as at_name, option, option_flag, option_says, options_in, row_key, shown,
};
use super::meaning::stages::statistics::{
    Asked, all_asked, beside, copies_first, copies_made_text, eventstats_command,
    gives as gives_of, honest, keys_said, last_rows, lasting, names_of, of_key, reads_back,
    row_with, said_again, streamstats_command, up_to, window_size, window_spoils, windowed,
    written_over,
};
use super::meaning::stages::{Flow, Searched, command};
use super::meaning::{
    Layout, can_hold, column_of, is_arrival, is_of, known_of, may_have, place_of,
};
use super::pins::{is_held, is_read, lemma_set_row, set_layout};
use super::plain::{Counts, Does, Stage};
use super::renamed::lemma_known_held;
use super::table::{Column, Kind};
use crate::told::plans::Ground;

verus! {

// ---- What is said
/// Whether an aggregate has a value beside each row: it counts, and every row has the one key.
pub(in crate::spl) open spec fn is_always(by: Seq<Text>, a: Asked) -> bool {
    by.len() == 0 && counts_always(a.function)
}

/// Whether a column may be proved to be written by an aggregate: none that holds a time, unless
/// nothing is there.
pub(in crate::spl) open spec fn is_written(cols: Layout, by: Seq<Text>, a: Asked) -> bool {
    &&& is_filled(cols, a.name)
    &&& may_have(cols, a.name) && !is_always(by, a) ==> !(ask_column(cols, a).kind is Time)
}

/// Whether the aggregates and the keys beside the rows are proved.
pub(in crate::spl) open spec fn told_beside(cols: Layout, by: Seq<Text>, asks: Seq<Asked>) -> bool {
    &&& keys_said(by)
    &&& told_asks(cols, by, asks)
    &&& forall|i: int| 0 <= i < by.len() ==> !(known_of(cols, #[trigger] by[i]).kind is Time)
    &&& forall|j: int| 0 <= j < asks.len() ==> is_written(cols, by, #[trigger] asks[j])
}

/// Whether no aggregate copies a value by its time: the one of several it copies of a window is
/// not said.
pub(in crate::spl) open spec fn copies_none(asks: Seq<Asked>) -> bool {
    forall|j: int| 0 <= j < asks.len() ==> !by_time((#[trigger] asks[j]).function)
}

/// Whether the rows before one are read without it.
pub(in crate::spl) open spec fn is_before(seen: Seen) -> bool {
    seen matches Seen::UpTo(current, _) && !current
}

/// Whether something is said of an `eventstats` or a `streamstats`.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_besides(cols: Layout, of: Stage, counts: Counts) -> bool {
    &&& is_beside_stage(of)
    &&& !counts.has_where && counts.over@.len() == 0
    &&& counts.items@.len() > 0
    &&& forall|i: int| 0 <= i < counts.items@.len() ==> is_plain_item(#[trigger] counts.items@[i])
    &&& forall|i: int|
        0 <= i < counts.items@.len() ==> !#[trigger] said_again(all_asked(counts.items@), i)
    &&& counts.by matches Some(by) && told_beside(cols, texts_of(by@), all_asked(counts.items@))
    &&& is_short(seen_of(of)) ==> (texts_of(counts.by->0@).len() == 0 || of_each_key(of))
        && copies_none(all_asked(counts.items@))
    &&& is_before(seen_of(of)) ==> !reads_back(all_asked(counts.items@))
}

// ---- The columns
/// What is known of a column that one of two wrote.
pub open spec fn either(was: Column, new: Column) -> Column {
    Column {
        kind: if was.kind == new.kind {
            new.kind
        } else {
            Kind::Text
        },
        list: was.list || new.list,
        evaluated: false,
    }
}

/// What is known of the column of an aggregate after.
#[verifier::opaque]
pub(in crate::spl) open spec fn beside_column(cols: Layout, by: Seq<Text>, a: Asked) -> Column {
    if may_have(cols, a.name) && !is_always(by, a) {
        either(known_of(cols, a.name), ask_column(cols, a))
    } else {
        ask_column(cols, a)
    }
}

/// What is known of the columns after the first `n` aggregates.
pub(in crate::spl) open spec fn beside_cols(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    n: nat,
) -> Layout
    decreases n,
{
    if n == 0 {
        cols
    } else {
        let a = asks[n - 1];
        set_layout(beside_cols(cols, by, asks, (n - 1) as nat), a.name, beside_column(cols, by, a))
    }
}

/// They are those before, with a column of each aggregate.
proof fn lemma_beside_cols(cols: Layout, by: Seq<Text>, asks: Seq<Asked>, n: nat)
    requires
        n <= asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> is_filled(cols, (#[trigger] asks[j]).name),
        names_of(asks).no_duplicates(),
    ensures
        ({
            let to = beside_cols(cols, by, asks, n);
            &&& to == (Layout { known: to.known, ..cols })
            &&& forall|name: Text| #[trigger]
                to.known.contains_key(name) <==> cols.known.contains_key(name) || exists|j: int|
                    0 <= j < n && (#[trigger] asks[j]).name == name
            &&& forall|j: int|
                0 <= j < n ==> to.known[(#[trigger] asks[j]).name] == beside_column(
                    cols,
                    by,
                    asks[j],
                )
            &&& forall|name: Text|
                (forall|j: int| 0 <= j < n ==> (#[trigger] asks[j]).name != name)
                    && cols.known.contains_key(name) ==> #[trigger] to.known[name]
                    == cols.known[name]
        }),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_beside_cols(cols, by, asks, m);
        let (was, to) = (beside_cols(cols, by, asks, m), beside_cols(cols, by, asks, n));
        assert(is_filled(cols, asks[n - 1].name));
        assert forall|j: int| 0 <= j < m implies (#[trigger] asks[j]).name != asks[n - 1].name by {
            assert(names_of(asks)[j] == asks[j].name);
            assert(names_of(asks)[n - 1] == asks[n - 1].name);
        }
        assert(to =~= Layout { known: to.known, ..cols });
    }
}

// ---- The row
/// What stands in the column of an aggregate after: what it gives, or what was there.
pub(in crate::spl) open spec fn merged(row: Record, a: Asked, v: Value) -> Value {
    if v is Missing {
        one(cell(row, column_of(a.name)))
    } else {
        one(v)
    }
}

/// Whether a column does not hold a list of nothing alone, which is a value to a search until
/// something reads it.
pub open spec fn is_kept(row: Record, name: Text) -> bool {
    one(cell(row, column_of(name))) is Missing ==> cell(row, column_of(name)) is Missing
}

/// Whether none of the columns that are written does.
pub(in crate::spl) open spec fn are_kept(row: Record, asks: Seq<Asked>) -> bool {
    forall|j: int| 0 <= j < asks.len() ==> is_kept(row, (#[trigger] asks[j]).name)
}

/// The row with what the first `n` aggregates give.
pub(in crate::spl) open spec fn full_row(
    row: Record,
    asks: Seq<Asked>,
    said: Seq<Value>,
    n: nat,
) -> Record
    decreases n,
{
    if n == 0 {
        row
    } else {
        let m = n - 1;
        with(
            full_row(row, asks, said, m as nat),
            column_of(asks[m].name),
            merged(row, asks[m], said[m]),
        )
    }
}

/// What an aggregate gives is as its column holds it.
#[verifier::spinoff_prover]
proof fn lemma_well_held(cols: Layout, a: Asked, v: Value, most: nat)
    requires
        is_told(cols, a),
        well(cols, a, v, most),
        most <= most_values(),
    ensures
        is_held(ask_column(cols, a), one(v)),
        one(v) is Missing <==> v is Missing,
{
    lemma_well_flat(cols, a, v, most);
    lemma_one_twice(v);
    if let Value::List(items) = v {
        if items.len() == 1 {
            reveal_with_fuel(one, 2);
            assert(items[0] is Str);
            assert(listed(one(v)) =~= seq![items[0]]);
        } else {
            assert(one(v) == v);
        }
    } else {
        assert(listed(one(v)) =~= seq![v]);
    }
}

/// A value that one of two columns holds is held by the column of both.
proof fn lemma_either_held(was: Column, new: Column, v: Value)
    requires
        is_held(was, v) || is_held(new, v),
        !(was.kind is Time) && !(new.kind is Time),
    ensures
        is_held(either(was, new), v),
{
    let of = either(was, new);
    if !(v is Missing) {
        assert forall|i: int| 0 <= i < listed(v).len() implies is_of(
            of.kind,
            #[trigger] listed(v)[i],
        ) by {}
    }
}

/// What stands in the column after is as it is known.
#[verifier::spinoff_prover]
proof fn lemma_merged_held(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    a: Asked,
    rows: Seq<Record>,
    row: Record,
    v: Value,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        is_told(cols, a),
        is_written(cols, by, a),
        is_one_beside(asks_of(g, of), cols, by, a, rows, row, v),
    ensures
        is_held(beside_column(cols, by, a), merged(row, a, v)),
        is_always(by, a) ==> !(v is Missing),
{
    hide(is_row);
    hide(gives_of);
    hide(texts_found);
    hide(is_told);
    hide(is_held);
    hide(well);
    hide(ask_column);
    reveal(beside_column);
    let s = asks_of(g, of);
    let name = a.name;
    assert(place_of(cols, name) == column_of(name));
    lemma_known_held(g, of, cols, row, name);
    let old = one(cell(row, column_of(name)));
    if row_key(s, cols, by, row) is Some {
        let of_it = of_key(s, cols, by, rows, row);
        lemma_well_held(cols, a, v, texts_found(s, cols, of_it, a.of).len());
        if is_always(by, a) {
            assert(v is Int) by {
                reveal(well);
            }
        }
    }
    if may_have(cols, name) && !is_always(by, a) {
        lemma_either_held(known_of(cols, name), ask_column(cols, a), merged(row, a, v));
    } else if v is Missing {
        assert(!may_have(cols, name));
        assert(old is Missing) by {
            reveal(is_row);
            lemma_reads_itself(row, column_of(name));
            let on = super::meaning::stages::on_row(s, cols, row);
            assert(super::meaning::read(on, column_of(name)) is Missing);
        }
        assert(is_held(ask_column(cols, a), Value::Missing)) by {
            reveal(is_held);
            assert(listed(Value::Missing) =~= listed(Value::Missing));
        }
    }
}

/// An aggregate that may be written at once gives what stands in its column after.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_plain_merged(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Seq<Record>,
    row: Record,
    said: Seq<Value>,
    j: int,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        told_beside(cols, by, asks),
        is_given_beside(asks_of(g, of), cols, by, asks, rows, row, said),
        0 <= j < asks.len(),
        !may_have(cols, asks[j].name) || is_always(by, asks[j]),
    ensures
        one(said[j]) == merged(row, asks[j], said[j]),
        said[j] is Missing <==> merged(row, asks[j], said[j]) is Missing,
{
    hide(is_row);
    hide(well);
    hide(gives_of);
    hide(texts_found);
    hide(row_key);
    let (s, a, v) = (asks_of(g, of), asks[j], said[j]);
    assert(is_told(cols, a) && is_written(cols, by, a));
    assert(is_one_beside(s, cols, by, a, rows, row, v));
    lemma_merged_held(g, of, cols, by, a, rows, row, v);
    if v is Missing {
        assert(one(cell(row, column_of(a.name))) is Missing) by {
            reveal(is_row);
            lemma_reads_itself(row, column_of(a.name));
            let on = super::meaning::stages::on_row(s, cols, row);
            assert(super::meaning::read(on, column_of(a.name)) is Missing);
        }
    } else {
        let some = of_key(s, cols, by, rows, row);
        lemma_well_held(cols, a, v, texts_found(s, cols, some, a.of).len());
    }
}

/// What is given is none where its one value is none.
pub(in crate::spl) proof fn lemma_there_both(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Seq<Record>,
    row: Record,
    said: Seq<Value>,
    j: int,
)
    requires
        told_beside(cols, by, asks),
        is_given_beside(asks_of(g, of), cols, by, asks, rows, row, said),
        0 <= j < asks.len(),
    ensures
        one(said[j]) is Missing <==> said[j] is Missing,
{
    hide(well);
    hide(gives_of);
    hide(texts_found);
    hide(row_key);
    let (s, a, v) = (asks_of(g, of), asks[j], said[j]);
    assert(is_told(cols, a));
    assert(is_one_beside(s, cols, by, a, rows, row, v));
    if row_key(s, cols, by, row) is Some {
        let some = of_key(s, cols, by, rows, row);
        lemma_well_held(cols, a, v, texts_found(s, cols, some, a.of).len());
    }
}

/// What stands in such a row: what each aggregate has written, and else what was there.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_full_fits(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Seq<Record>,
    row: Record,
    said: Seq<Value>,
    n: nat,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        told_beside(cols, by, asks),
        is_given_beside(asks_of(g, of), cols, by, asks, rows, row, said),
        n <= asks.len(),
    ensures
        is_row(g, of, beside_cols(cols, by, asks, n), full_row(row, asks, said, n)),
        beside_cols(cols, by, asks, n).elements == cols.elements,
        forall|j: int|
            0 <= j < n ==> cell(full_row(row, asks, said, n), column_of((#[trigger] asks[j]).name))
                == merged(row, asks[j], said[j]),
        forall|c: Text|
            (forall|j: int| 0 <= j < n ==> column_of((#[trigger] asks[j]).name) != c)
                ==> #[trigger] cell(full_row(row, asks, said, n), c) == cell(row, c),
    decreases n,
{
    hide(is_row);
    hide(is_told);
    hide(is_written);
    hide(is_one_beside);
    hide(is_held);
    hide(merged);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_full_fits(g, of, cols, by, asks, rows, row, said, m);
        let before = full_row(row, asks, said, m);
        let a = asks[m as int];
        let v = merged(row, a, said[m as int]);
        assert(is_told(cols, a) && is_written(cols, by, a));
        assert(is_one_beside(asks_of(g, of), cols, by, a, rows, row, said[m as int]));
        lemma_merged_held(g, of, cols, by, a, rows, row, said[m as int]);
        assert(is_held(beside_column(cols, by, a), one(v))) by {
            reveal(is_held);
        }
        lemma_set_row(
            g,
            of,
            beside_cols(cols, by, asks, m),
            before,
            a.name,
            beside_column(cols, by, a),
            v,
        );
        assert(is_plain_row(before) && is_flat(one(v))) by {
            reveal(is_row);
            reveal(is_held);
        }
        lemma_written(before, column_of(a.name), v);
        assert forall|j: int| 0 <= j < m implies column_of((#[trigger] asks[j]).name) != column_of(
            a.name,
        ) by {
            lemma_column_of(asks[j].name, a.name);
            assert(names_of(asks)[j] == asks[j].name);
            assert(names_of(asks)[m as int] == a.name);
        }
    }
}

// ---- The command
/// Two rows that hold the same but under some names are alike but for these.
proof fn lemma_alike_but(cols: Layout, a: Record, b: Record, names: Seq<Text>)
    requires
        is_plain_row(a),
        is_plain_row(b),
        forall|n: Text|
            !own(n) && !names.contains(n) ==> (#[trigger] cell(a, n) is Missing <==> cell(
                b,
                n,
            ) is Missing) && one(cell(a, n)) == one(cell(b, n)),
        one(cell(a, "$time"@)) == one(cell(b, "$time"@)),
        one(cell(a, "$arrived"@)) == one(cell(b, "$arrived"@)),
    ensures
        alike_but(cols, a, b, names),
{
    super::cells::lemma_shown(a);
    super::cells::lemma_shown(b);
    let seen = |c: (Text, Value)| !names.contains(c.0);
    let (x, y) = (shown(a).filter(seen), shown(b).filter(seen));
    crate::told::applied::lemma_filter_in_order(shown(a), seen);
    crate::told::applied::lemma_filter_in_order(shown(b), seen);
    assert forall|n: Text| #[trigger]
        as_map(x).contains_key(n) == as_map(y).contains_key(n) && (as_map(x).contains_key(n)
            ==> as_map(x)[n] == as_map(y)[n]) by {
        super::cells::lemma_seen(shown(a), seen, n);
        super::cells::lemma_seen(shown(b), seen, n);
        if !own(n) && !names.contains(n) {
            assert(cell(a, n) is Missing <==> cell(b, n) is Missing);
        }
    }
    assert(as_map(x) =~= as_map(y));
    crate::told::applied::lemma_same_columns(x, y);
    super::cells::lemma_filters_agree(shown(a));
    super::cells::lemma_filters_agree(shown(b));
    lemma_reads_itself(a, "$time"@);
    lemma_reads_itself(b, "$time"@);
    lemma_reads_itself(a, "$arrived"@);
    lemma_reads_itself(b, "$arrived"@);
}

/// Whether two rows hold the same in every column that a search may read, a list of one value being
/// that value.
pub open spec fn seems(a: Record, b: Record) -> bool {
    &&& is_plain_row(a)
    &&& is_plain_row(b)
    &&& forall|n: Text| #[trigger]
        is_read(n) ==> one(cell(a, n)) == one(cell(b, n)) && (cell(a, n) is Missing <==> cell(
            b,
            n,
        ) is Missing)
}

/// A row that seems one that an expression may be asked of is one.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_seeming_row(
    g: Ground,
    of: Whole,
    cols: Layout,
    a: Record,
    b: Record,
)
    requires
        is_row(g, of, cols, a),
        seems(b, a),
    ensures
        is_row(g, of, cols, b),
{
    let s = asks_of(g, of);
    let (x, y) = (
        super::meaning::stages::on_row(s, cols, a),
        super::meaning::stages::on_row(s, cols, b),
    );
    assert forall|name: Text| #[trigger]
        super::meaning::read(y, name) == one(cell(b, name)) && is_flat(
            super::meaning::read(y, name),
        ) by {
        lemma_reads_itself(b, name);
    }
    assert forall|name: Text| is_read(name) implies #[trigger] super::meaning::read(y, name)
        == super::meaning::read(x, name) by {
        lemma_reads_itself(a, name);
    }
    super::pins::lemma_places_read(cols);
    lemma_time_names();
    assert(is_read("_time"@) && is_read("_indextime"@));
    assert forall|name: Text| #[trigger]
        super::meaning::field(y, name) == super::meaning::field(x, name) by {
        assert(is_read(place_of(cols, name)));
    }
    assert(super::held::laid_out(y)) by {
        assert forall|name: Text| #[trigger] is_read(column_of(name)) by {
            lemma_column_of(name, name);
        }
    }
}

/// Whether a row after is the one before with what is given beside it, to a search.
pub(in crate::spl) open spec fn is_full(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Seq<Record>,
    row: Record,
    now: Record,
) -> bool {
    exists|said: Seq<Value>| #[trigger]
        is_given_beside(s, cols, by, asks, rows, row, said) && seems(
            now,
            full_row(row, asks, said, asks.len()),
        )
}

/// A row is what `eventstats` gives.
#[verifier::spinoff_prover]
proof fn lemma_one_row(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Seq<Record>,
    row: Record,
    now: Record,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        told_beside(cols, by, asks),
        is_full(asks_of(g, of), cols, by, asks, rows, row, now),
        are_kept(row, asks),
    ensures
        ({
            let s = asks_of(g, of);
            let after = beside_cols(cols, by, asks, asks.len());
            if row_key(s, cols, by, row) is None {
                super::meaning::stages::rows::same_row(after, now, row)
            } else {
                row_with(s, cols, of_key(s, cols, by, rows, row), false, asks, after, row, now)
            }
        }),
{
    hide(is_row);
    hide(told_beside);
    hide(is_told);
    hide(gives_of);
    hide(well);
    hide(texts_found);
    hide(row_key);
    hide(alike_but);
    let s = asks_of(g, of);
    let (n, after) = (asks.len(), beside_cols(cols, by, asks, asks.len()));
    let said = choose|said: Seq<Value>| #[trigger]
        is_given_beside(s, cols, by, asks, rows, row, said) && seems(
            now,
            full_row(row, asks, said, asks.len()),
        );
    lemma_full_fits(g, of, cols, by, asks, rows, row, said, n);
    assert(is_plain_row(row)) by {
        reveal(is_row);
    }
    lemma_time_names();
    assert(is_read("$time"@) && is_read("$arrived"@));
    let names = names_of(asks).map_values(|name: Text| column_of(name));
    assert forall|j: int| 0 <= j < n implies one(cell(now, column_of((#[trigger] asks[j]).name)))
        == one(merged(row, asks[j], said[j])) && (cell(now, column_of(asks[j].name)) is Missing
        <==> merged(row, asks[j], said[j]) is Missing) && names.contains(
        column_of(asks[j].name),
    ) by {
        lemma_column_of(asks[j].name, asks[j].name);
        assert(is_read(column_of(asks[j].name)));
        assert(names[j] == column_of(asks[j].name));
    }
    assert forall|c: Text| is_read(c) && !names.contains(c) implies one(#[trigger] cell(now, c))
        == one(cell(row, c)) && (cell(now, c) is Missing <==> cell(row, c) is Missing) by {
        assert forall|j: int| 0 <= j < n implies column_of((#[trigger] asks[j]).name) != c by {}
    }
    assert forall|j: int| 0 <= j < n implies column_of((#[trigger] asks[j]).name) != "$time"@
        && column_of(asks[j].name) != "$arrived"@ by {
        lemma_column_of(asks[j].name, asks[j].name);
    }
    assert(!names.contains("$time"@) && !names.contains("$arrived"@)) by {
        if names.contains("$time"@) {
            let j = choose|j: int| 0 <= j < names.len() && names[j] == "$time"@;
            assert(column_of(asks[j].name) == "$time"@);
        }
        if names.contains("$arrived"@) {
            let j = choose|j: int| 0 <= j < names.len() && names[j] == "$arrived"@;
            assert(column_of(asks[j].name) == "$arrived"@);
        }
    }
    if row_key(s, cols, by, row) is None {
        assert forall|c: Text| !own(c) implies (#[trigger] cell(now, c) is Missing <==> cell(
            row,
            c,
        ) is Missing) && one(cell(now, c)) == one(cell(row, c)) by {
            assert(is_read(c));
            if names.contains(c) {
                let j = choose|j: int| 0 <= j < names.len() && names[j] == c;
                assert(c == column_of(asks[j].name));
                assert(is_one_beside(s, cols, by, asks[j], rows, row, said[j]));
                lemma_one_twice(cell(row, c));
                assert(is_kept(row, asks[j].name));
            }
        }
        lemma_same_row(after, now, row);
    } else {
        assert forall|c: Text| !own(c) && !names.contains(c) implies (#[trigger] cell(
            row,
            c,
        ) is Missing <==> cell(now, c) is Missing) && one(cell(row, c)) == one(cell(now, c)) by {
            assert(is_read(c));
            assert(one(cell(now, c)) == one(cell(row, c)));
        }
        lemma_alike_but(after, row, now, names);
        let some = of_key(s, cols, by, rows, row);
        assert forall|j: int| 0 <= j < n implies {
            let a = #[trigger] asks[j];
            let (old, new) = (at_name(row, column_of(a.name)), at_name(now, column_of(a.name)));
            ||| !(new is Missing) && gives_of(s, cols, some, false, a, new)
            ||| new == old && gives_of(s, cols, some, false, a, Value::Missing)
        } by {
            let (a, v) = (asks[j], said[j]);
            let c = column_of(a.name);
            lemma_reads_itself(row, c);
            lemma_reads_itself(now, c);
            assert(is_one_beside(s, cols, by, a, rows, row, v));
            assert(one(cell(now, c)) == one(merged(row, a, v)));
            lemma_one_twice(v);
            lemma_one_twice(cell(row, c));
            if !(v is Missing) {
                assert(!(one(v) is Missing)) by {
                    reveal(told_beside);
                    lemma_well_held(cols, a, v, texts_found(s, cols, some, a.of).len());
                }
            }
        }
    }
}

/// What the meaning lets be known of a column after.
#[verifier::spinoff_prover]
proof fn lemma_column_honest(cols: Layout, by: Seq<Text>, asks: Seq<Asked>, j: int)
    requires
        told_beside(cols, by, asks),
        0 <= j < asks.len(),
    ensures
        ({
            let (a, c) = (asks[j], beside_column(cols, by, asks[j]));
            &&& c.kind is Str ==> (may_have(cols, a.name) ==> known_of(cols, a.name).kind is Str)
                && forall|i: int|
                0 <= i < asks.len() && (#[trigger] asks[i]).name == a.name ==> copies_made_text(
                    cols,
                    asks[i],
                )
            &&& !c.evaluated
        }),
{
    reveal(beside_column);
    let a = asks[j];
    assert(is_told(cols, a) && is_written(cols, by, a));
    assert forall|i: int| 0 <= i < asks.len() && (#[trigger] asks[i]).name == a.name implies i
        == j by {
        assert(names_of(asks)[i] == asks[i].name);
        assert(names_of(asks)[j] == a.name);
    }
}

/// What is known of the columns after is what the meaning allows.
#[verifier::spinoff_prover]
proof fn lemma_written_over(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Flow,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        told_beside(cols, by, asks),
        after.cols == beside_cols(cols, by, asks, asks.len()),
        forall|i: int|
            0 <= i < after.rows.len() ==> is_row(g, of, after.cols, #[trigger] after.rows[i]),
    ensures
        written_over(
            cols,
            after.cols,
            names_of(asks),
            |name: Text, c: Column|
                honest(
                    c,
                    (may_have(cols, name) ==> known_of(cols, name).kind is Str) && forall|j: int|
                        0 <= j < asks.len() && (#[trigger] asks[j]).name == name
                            ==> copies_made_text(cols, asks[j]),
                    may_have(cols, name) && known_of(cols, name).evaluated,
                    after.rows,
                    column_of(name),
                ),
        ),
{
    hide(is_row);
    hide(is_told);
    hide(can_hold);
    let (names, to, n) = (names_of(asks), after.cols, asks.len());
    assert forall|j: int| 0 <= j < n implies is_filled(cols, (#[trigger] asks[j]).name) by {
        assert(is_written(cols, by, asks[j]));
    }
    lemma_beside_cols(cols, by, asks, n);
    assert(!names.contains("_time"@)) by {
        if names.contains("_time"@) {
            let j = choose|j: int| 0 <= j < names.len() && names[j] == "_time"@;
            assert(asks[j].name == "_time"@);
        }
    }
    assert(cols.arrival ==> !names.contains("_indextime"@)) by {
        if names.contains("_indextime"@) {
            let j = choose|j: int| 0 <= j < names.len() && names[j] == "_indextime"@;
            assert(asks[j].name == "_indextime"@);
        }
    }
    assert forall|name: Text|
        names.contains(name) <==> exists|j: int|
            0 <= j < n && (#[trigger] asks[j]).name == name by {
        if names.contains(name) {
            let j = choose|j: int| 0 <= j < names.len() && names[j] == name;
            assert(asks[j].name == name);
        }
        if exists|j: int| 0 <= j < n && (#[trigger] asks[j]).name == name {
            let j = choose|j: int| 0 <= j < n && (#[trigger] asks[j]).name == name;
            assert(names[j] == name);
        }
    }
    assert(to.known.dom() =~= cols.known.dom().union(names.to_set()));
    assert forall|name: Text| #[trigger]
        to.known.contains_key(name) && names.contains(name) implies honest(
        to.known[name],
        (may_have(cols, name) ==> known_of(cols, name).kind is Str) && forall|j: int|
            0 <= j < asks.len() && (#[trigger] asks[j]).name == name ==> copies_made_text(
                cols,
                asks[j],
            ),
        may_have(cols, name) && known_of(cols, name).evaluated,
        after.rows,
        column_of(name),
    ) by {
        let j = choose|j: int| 0 <= j < n && (#[trigger] asks[j]).name == name;
        lemma_column_honest(cols, by, asks, j);
        assert(is_filled(cols, name));
        assert(place_of(to, name) == column_of(name));
        assert(known_of(to, name) == to.known[name]);
        assert forall|i: int| 0 <= i < after.rows.len() implies can_hold(
            to.known[name],
            at_name(#[trigger] after.rows[i], column_of(name)),
        ) by {
            lemma_known_held(g, of, to, after.rows[i], name);
            assert(is_plain_row(after.rows[i])) by {
                reveal(is_row);
            }
            lemma_reads_itself(after.rows[i], column_of(name));
        }
    }
}

/// A table of such rows is what the stage gives.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(in crate::spl) proof fn lemma_beside_command(
    g: Ground,
    of: Whole,
    stage: Stage,
    counts: Counts,
    first: bool,
    before: Flow,
    after: Flow,
)
    requires
        stage.does == Does::Counts(counts),
        told_besides(before.cols, stage, counts),
        before.cols.elements == Map::<Text, Text>::empty(),
        ({
            let (s, cols) = (asks_of(g, of), before.cols);
            let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
            &&& after.cols == beside_cols(cols, by, asks, asks.len())
            &&& after.rows.len() == before.rows.len()
            &&& forall|i: int|
                0 <= i < before.rows.len() ==> is_row(g, of, cols, #[trigger] before.rows[i])
                    && are_kept(before.rows[i], asks)
            &&& forall|i: int|
                0 <= i < after.rows.len() ==> is_row(g, of, after.cols, #[trigger] after.rows[i])
                    && is_full(
                    s,
                    cols,
                    by,
                    asks,
                    seen_at(s, cols, by, seen_of(stage), before.rows, i),
                    before.rows[i],
                    after.rows[i],
                )
        }),
    ensures
        command(asks_of(g, of), stage, first, before, after),
{
    hide(is_row);
    hide(told_beside);
    hide(is_full);
    hide(row_with);
    hide(row_key);
    hide(written_over);
    hide(super::meaning::values::typing::refused);
    hide(super::meaning::stages::statistics::asked);
    hide(is_plain_item);
    hide(super::meaning::stages::rows::same_row);
    reveal(told_besides);
    let (s, cols) = (asks_of(g, of), before.cols);
    let (items, by) = (counts.items@, texts_of(counts.by->0@));
    let asks = all_asked(items);
    lemma_lasting(asks);
    assert(told_asks(cols, by, asks) && keys_said(by)) by {
        reveal(told_beside);
    }
    lemma_items_said(cols, items, by);
    lemma_written_over(g, of, cols, by, asks, after);
    assert forall|i: int| 0 <= i < asks.len() implies super::meaning::stages::statistics::may_write(
        cols,
        (#[trigger] asks[i]).name,
    ) by {
        reveal(told_beside);
        assert(is_written(cols, by, asks[i]));
    }
    let seen = seen_of(stage);
    let each = |i: int|
        of_key(s, cols, by, seen_at(s, cols, by, seen, before.rows, i), before.rows[i]);
    assert(beside(s, before, after, by, asks, false, each)) by {
        assert forall|i: int| 0 <= i < before.rows.len() implies if row_key(
            s,
            cols,
            by,
            #[trigger] before.rows[i],
        ) is None {
            super::meaning::stages::rows::same_row(after.cols, after.rows[i], before.rows[i])
        } else {
            row_with(s, cols, each(i), false, asks, after.cols, before.rows[i], after.rows[i])
        } by {
            assert(is_row(g, of, after.cols, after.rows[i]));
            lemma_one_row(
                g,
                of,
                cols,
                by,
                asks,
                seen_at(s, cols, by, seen, before.rows, i),
                before.rows[i],
                after.rows[i],
            );
        }
    }
    assert(super::meaning::stages::rows::texts_of(counts.by->0@) =~= by);
    if stage.name@ == "eventstats"@ {
        assert(option(stage, "allnum"@) is None);
        assert(beside(
            s,
            before,
            after,
            by,
            lasting(asks),
            option_says(stage, "allnum"@),
            |i: int| of_key(s, cols, by, before.rows, before.rows[i]),
        )) by {
            lemma_beside_same(
                s,
                before,
                after,
                by,
                asks,
                each,
                |i: int| of_key(s, cols, by, before.rows, before.rows[i]),
            );
        }
        assert(eventstats_command(s, stage, counts, first, before, after));
    } else {
        lemma_stream_options(stage);
        let n = window_size(stage)->0;
        let current = option(stage, "current"@) is None || option_says(stage, "current"@);
        let global = option(stage, "global"@) is None || option_says(stage, "global"@);
        let to = |i: int| up_to(s, cols, by, before.rows, i, current, n, global);
        assert forall|i: int| 0 <= i < before.rows.len() implies #[trigger] each(i) == to(i) by {
            let so_far = before.rows.take(
                if current {
                    i + 1
                } else {
                    i
                },
            );
            if n > 0 {
                if global {
                    assert(by.len() == 0) by {
                        assert(is_short(seen));
                    }
                    lemma_no_key(s, cols, by, so_far, before.rows[i]);
                    lemma_no_key(s, cols, by, last_rows(so_far, n), before.rows[i]);
                } else {
                    lemma_key_once(s, cols, by, so_far, before.rows[i], n);
                }
            }
        }
        lemma_beside_same(s, before, after, by, asks, each, to);
        assert(lasting(asks).map_values(|a: Asked| windowed(a, n)) =~= asks) by {
            reveal(told_beside);
            assert forall|j: int| 0 <= j < asks.len() implies windowed(#[trigger] asks[j], n)
                == asks[j] by {
                assert(is_told(cols, asks[j]));
            }
        }
        assert(!window_spoils(s, before, all_asked(items), n)) by {
            reveal(told_beside);
            assert forall|j: int| 0 <= j < asks.len() && n > 0 implies !copies_first(
                (#[trigger] asks[j]).function,
            ) by {
                assert(is_told(cols, asks[j]));
                assert(is_short(seen));
            }
        }
        assert(streamstats_command(s, stage, counts, first, before, after));
    }
}

/// The rows that are read count only at the places of the table.
proof fn lemma_beside_same(
    s: Searched,
    before: Flow,
    after: Flow,
    by: Seq<Text>,
    asks: Seq<Asked>,
    a: spec_fn(int) -> Seq<Record>,
    b: spec_fn(int) -> Seq<Record>,
)
    requires
        beside(s, before, after, by, asks, false, a),
        forall|i: int| 0 <= i < before.rows.len() ==> #[trigger] a(i) == b(i),
    ensures
        beside(s, before, after, by, asks, false, b),
{
    hide(written_over);
    hide(row_with);
    hide(super::meaning::stages::rows::same_row);
    hide(row_key);
    assert forall|i: int| 0 <= i < before.rows.len() implies if row_key(
        s,
        before.cols,
        by,
        #[trigger] before.rows[i],
    ) is None {
        super::meaning::stages::rows::same_row(after.cols, after.rows[i], before.rows[i])
    } else {
        row_with(s, before.cols, b(i), false, asks, after.cols, before.rows[i], after.rows[i])
    } by {
        assert(a(i) == b(i));
    }
}

/// The last of the rows of a key are rows of that key.
#[verifier::spinoff_prover]
proof fn lemma_key_once(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    rows: Seq<Record>,
    row: Record,
    n: nat,
)
    ensures
        of_key(s, cols, by, last_rows(of_key(s, cols, by, rows, row), n), row) == last_rows(
            of_key(s, cols, by, rows, row),
            n,
        ),
{
    hide(row_key);
    let keep = |r: Record| row_key(s, cols, by, r) == row_key(s, cols, by, row);
    let all = rows.filter(keep);
    let some = last_rows(all, n);
    let off = all.len() - some.len();
    assert forall|i: int| 0 <= i < some.len() implies keep(#[trigger] some[i]) by {
        assert(some[i] == all[off + i]);
        rows.lemma_filter_pred(keep, off + i);
    }
    opentide_semantics::algebra::seqs::lemma_filter_all(some, keep);
}

/// Without a key each row has the one of every other.
#[verifier::spinoff_prover]
proof fn lemma_no_key(s: Searched, cols: Layout, by: Seq<Text>, rows: Seq<Record>, row: Record)
    requires
        by.len() == 0,
    ensures
        of_key(s, cols, by, rows, row) == rows,
{
    let keep = |r: Record| row_key(s, cols, by, r) == row_key(s, cols, by, row);
    assert forall|i: int| 0 <= i < rows.len() implies keep(#[trigger] rows[i]) by {
        let (a, b) = (row_key(s, cols, by, rows[i]), row_key(s, cols, by, row));
        assert(a is Some && b is Some);
        assert(a->0 =~= b->0);
    }
    opentide_semantics::algebra::seqs::lemma_filter_all(rows, keep);
}

/// What the options of a `streamstats` that is proved say.
#[verifier::spinoff_prover]
proof fn lemma_stream_options(stage: Stage)
    requires
        is_beside_stage(stage),
        stage.name@ != "eventstats"@,
    ensures
        stage.name@ == "streamstats"@,
        options_in(stage, seq!["allnum"@, "current"@, "global"@, "window"@]),
        option_flag(stage, "allnum"@) && !option_says(stage, "allnum"@),
        option_flag(stage, "current"@) && option_flag(stage, "global"@),
        window_size(stage) is Some,
{
}

} // verus!
