//! A list of aggregate functions, `[f(), g()]`: what the column of each is worth for the
//! events of a group, the row that the columns make, and that it is what `stats()` of the
//! functions may give.
//!
//! [`Worth`] says once what a function writes. [`said_by`] is what the module's aggregate
//! may say of the rows it reads, and [`lemma_column_gives`] that a column of that value is
//! what the function gives for those events. Each function gives one row, or none for no
//! event, so the product of their rows is the one row of all the columns.
//!
//! Only ghost code: a normal build has none of it.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::{lemma_listed, lemma_over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, holds, key, one, over, place, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, column_of, field, last_open, list_of};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::summed;
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{
    self, averaged, bare, collected, counted, estimated, gives_one, held, held_in, listing,
    numbers_of, shows, together,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::{
    OneField, Reading, alone, as_function, columns_of as reading_columns, functions_of, gathered,
    one_field_gives, plain_in, stats_of,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Asked as Stated, Event, Events, there};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_columns_apart, lemma_own_columns, lemma_reads, settled};
#[cfg(verus_keep_ghost)]
use super::folds::{Said, folded, lemma_folds_flows, read_from, row_event, row_of};
#[cfg(verus_keep_ghost)]
use super::folds_collect::says_collected;
#[cfg(verus_keep_ghost)]
use super::folds_count::count_said;
#[cfg(verus_keep_ghost)]
use super::folds_distinct::says_distinct;
#[cfg(verus_keep_ghost)]
use super::folds_extreme::{a_number, extreme_kind, says_extreme};
#[cfg(verus_keep_ghost)]
use super::folds_mean::{mean_or_none, says_mean};
#[cfg(verus_keep_ghost)]
use super::folds_sum::{nothing_sum, says_sum, sum_of};
#[cfg(verus_keep_ghost)]
use super::layouts::{lemma_sets_in, sets_in};
#[cfg(verus_keep_ghost)]
use super::ways::by_keys;
#[cfg(verus_keep_ghost)]
use super::{May, Shape, asked, behind, fit, flat, flows, own, sound};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
#[cfg(verus_keep_ghost)]
use crate::told::second;

verus! {

/// What the column of an aggregate function of a list is worth.
pub ghost enum Worth {
    /// `count()`, of all events or of those with a field; where the flag holds, of the
    /// different values of the field.
    Count(Option<Text>, bool),
    /// `min()` or `max()` of a field: the greatest where the flag holds.
    Furthest(Text, bool),
    /// `avg()` of a field.
    Mean(Text),
    /// `selectLast()` of one field, whose column has the name of the field.
    Latest(Text),
    /// `collect()` of one field, whose column has the name of the field: how many texts it
    /// keeps at most, and what stands between them.
    Collected(Text, nat, Text),
    /// `sum()` of a field.
    Sum(Text),
}

/// Whether a column of this name can be what is said of a function: that of `selectLast()`
/// has the name of its field, and only a field has different values.
pub open spec fn sayable(w: Worth, name: Text) -> bool {
    &&& w matches Worth::Latest(f) ==> name == f
    &&& w matches Worth::Collected(f, limit, _) ==> name == f && limit >= 1
    &&& w matches Worth::Count(of, distinct) ==> (distinct ==> of is Some)
}

/// Whether the column of a function is declared to hold a number. A value that is a field
/// of an event may be any value, so its column is not.
pub open spec fn numeric(w: Worth) -> bool {
    !(w is Latest) && !(w is Collected)
}

/// What the module's aggregate may say for the latest value of a field: the value that the
/// latest event with the field has, or none where no event has it.
pub open spec fn says_latest(f: Text) -> Said {
    |e: Env, read: Events, v: Value|
        settled(v) && one_string(v) && if forall|i: int|
            0 <= i < read.len() ==> !there((#[trigger] read[i])(f)) {
            v is Missing
        } else {
            exists|i: int| #[trigger] aggregates::latest_has(read, f, i) && v == read[i](f)
        }
}

/// What the module's aggregate may say of the rows it reads.
pub open spec fn said_by(w: Worth) -> Said {
    match w {
        Worth::Count(of, distinct) => if distinct && of is Some {
            says_distinct(of->0)
        } else {
            count_said(of)
        },
        Worth::Furthest(f, greatest) => says_extreme(f, greatest),
        Worth::Mean(f) => says_mean(f),
        Worth::Latest(f) => says_latest(f),
        Worth::Collected(f, limit, separator) => says_collected(f, limit, separator),
        Worth::Sum(f) => says_sum(f),
    }
}

/// What the function gives for the events of a group.
pub open spec fn gives_by(w: Worth, q: Stated, before: Events, name: Text, after: Events) -> bool {
    match w {
        Worth::Count(of, distinct) => aggregates::count(q, before, of, distinct, name, after),
        Worth::Furthest(f, greatest) => one_field_gives(
            extreme_kind(greatest),
            q,
            before,
            f,
            name,
            after,
        ),
        Worth::Mean(f) => one_field_gives(OneField::Avg, q, before, f, name, after),
        Worth::Sum(f) => one_field_gives(OneField::Sum, q, before, f, name, after),
        Worth::Latest(f) => aggregates::select_last(q, before, seq![f], after),
        Worth::Collected(f, limit, separator) => aggregates::collect(
            q,
            before,
            seq![f],
            limit,
            separator,
            true,
            after,
        ),
    }
}

/// Whether a reading is that function, writing that column.
pub open spec fn reads_as_column(reading: Reading, name: Text, w: Worth) -> bool {
    &&& reading.columns == seq![(name, numeric(w))]
    &&& sayable(w, name)
    &&& forall|q: Stated, before: Events, after: Events| #[trigger]
        (reading.gives)(q, before, after) == gives_by(w, q, before, name, after)
}

/// Whether a reading is `selectLast()` of the fields that have these names, which writes a
/// column for each.
pub open spec fn reads_as_latest(reading: Reading, names: Seq<Text>, worths: Seq<Worth>) -> bool {
    &&& reading.columns == typed(names, worths)
    &&& forall|k: int| 0 <= k < names.len() ==> #[trigger] worths[k] == Worth::Latest(names[k])
    &&& forall|q: Stated, before: Events, after: Events| #[trigger]
        (reading.gives)(q, before, after) == aggregates::select_last(q, before, names, after)
}

/// Whether a reading is `collect()` of the fields that have these names, with one limit and
/// one separator, which writes a column for each.
pub open spec fn reads_as_collected(
    reading: Reading,
    names: Seq<Text>,
    worths: Seq<Worth>,
    limit: nat,
    separator: Text,
) -> bool {
    &&& limit >= 1
    &&& reading.columns == typed(names, worths)
    &&& forall|k: int|
        0 <= k < names.len() ==> #[trigger] worths[k] == Worth::Collected(
            names[k],
            limit,
            separator,
        )
    &&& forall|q: Stated, before: Events, after: Events| #[trigger]
        (reading.gives)(q, before, after) == aggregates::collect(
            q,
            before,
            names,
            limit,
            separator,
            true,
            after,
        )
}

/// [`reads_as_collected`], with some limit and separator.
pub open spec fn reads_as_collects(reading: Reading, names: Seq<Text>, worths: Seq<Worth>) -> bool {
    exists|limit: nat, separator: Text| #[trigger]
        reads_as_collected(reading, names, worths, limit, separator)
}

/// Whether a reading is one function of a list that writes these columns: one column, or
/// several of `selectLast()` or of `collect()`.
pub open spec fn reads_as_columns(reading: Reading, names: Seq<Text>, worths: Seq<Worth>) -> bool {
    &&& names.len() > 0
    &&& worths.len() == names.len()
    &&& {
        ||| names.len() == 1 && reads_as_column(reading, names[0], worths[0])
        ||| reads_as_latest(reading, names, worths)
        ||| reads_as_collects(reading, names, worths)
    }
}

/// Whether these places cut `columns` columns into `parts` runs, none empty. Read through
/// [`lemma_run`].
#[verifier::opaque]
pub open spec fn is_cut(cuts: Seq<int>, parts: nat, columns: nat) -> bool
    decreases parts,
{
    &&& cuts.len() == parts + 1
    &&& if parts == 0 {
        cuts[0] == 0 && columns == 0
    } else {
        &&& cuts.last() == columns
        &&& 0 <= cuts[parts - 1] < columns
        &&& is_cut(cuts.drop_last(), (parts - 1) as nat, cuts[parts - 1] as nat)
    }
}

/// No column is cut into no run.
pub proof fn lemma_no_run()
    ensures
        is_cut(seq![0int], 0, 0),
{
    reveal(is_cut);
}

/// One run more behind the others.
pub proof fn lemma_more_run(cuts: Seq<int>, parts: nat, columns: nat, more: nat)
    requires
        is_cut(cuts, parts, columns),
        columns < more,
    ensures
        is_cut(cuts.push(more as int), parts + 1, more),
{
    reveal_with_fuel(is_cut, 2);
    assert(cuts.len() == parts + 1 && cuts[parts as int] == columns);
    let all = cuts.push(more as int);
    assert(all.drop_last() =~= cuts);
    assert(all[parts as int] == columns);
}

/// A run is some of the columns, one at least.
pub proof fn lemma_run(cuts: Seq<int>, parts: nat, columns: nat, i: int)
    requires
        is_cut(cuts, parts, columns),
        0 <= i < parts,
    ensures
        cuts.len() == parts + 1,
        0 <= cuts[i] < cuts[i + 1] <= columns,
    decreases parts,
{
    reveal_with_fuel(is_cut, 2);
    if i < parts - 1 {
        let less = cuts.drop_last();
        lemma_run(less, (parts - 1) as nat, cuts[parts - 1] as nat, i);
        assert(less[i] == cuts[i] && less[i + 1] == cuts[i + 1]);
    } else {
        assert(cuts.last() == cuts[i + 1]);
    }
}

/// A column of a cut is in one of its runs.
pub proof fn lemma_cut_of(cuts: Seq<int>, parts: nat, columns: nat, k: int) -> (i: int)
    requires
        is_cut(cuts, parts, columns),
        0 <= k < columns,
    ensures
        0 <= i < parts,
        cuts[i] <= k < cuts[i + 1],
    decreases parts,
{
    reveal_with_fuel(is_cut, 2);
    assert(parts > 0);
    if k >= cuts[parts - 1] {
        assert(cuts.last() == cuts[parts as int]);
        parts - 1
    } else {
        let less = cuts.drop_last();
        let i = lemma_cut_of(less, (parts - 1) as nat, cuts[parts - 1] as nat, k);
        assert(less[i] == cuts[i] && less[i + 1] == cuts[i + 1]);
        i
    }
}

/// Whether the functions of a list write the runs of columns that these places cut.
pub open spec fn read_in(
    of: Seq<Reading>,
    names: Seq<Text>,
    worths: Seq<Worth>,
    cuts: Seq<int>,
) -> bool {
    &&& is_cut(cuts, of.len(), names.len())
    &&& forall|i: int|
        #![trigger of[i]]
        0 <= i < of.len() ==> reads_as_columns(
            of[i],
            names.subrange(cuts[i], cuts[i + 1]),
            worths.subrange(cuts[i], cuts[i + 1]),
        )
}

/// A reading of every function of a list is its function, under its names.
pub open spec fn all_read_as(of: Seq<Reading>, names: Seq<Text>, worths: Seq<Worth>) -> bool {
    &&& worths.len() == names.len()
    &&& exists|cuts: Seq<int>| #[trigger] read_in(of, names, worths, cuts)
}

/// Every column of a list is sayable under its name.
pub proof fn lemma_read_names(of: Seq<Reading>, names: Seq<Text>, worths: Seq<Worth>)
    requires
        all_read_as(of, names, worths),
    ensures
        forall|k: int| 0 <= k < names.len() ==> sayable(#[trigger] worths[k], names[k]),
{
    let cuts = choose|cuts: Seq<int>| #[trigger] read_in(of, names, worths, cuts);
    assert forall|k: int| 0 <= k < names.len() implies sayable(#[trigger] worths[k], names[k]) by {
        let i = lemma_cut_of(cuts, of.len(), names.len(), k);
        lemma_run(cuts, of.len(), names.len(), i);
        let (some, what) = (
            names.subrange(cuts[i], cuts[i + 1]),
            worths.subrange(cuts[i], cuts[i + 1]),
        );
        assert(reads_as_columns(of[i], some, what));
        let at = k - cuts[i];
        assert(some[at] == names[k]);
        assert(what[at] == worths[k]);
        if reads_as_collects(of[i], some, what) {
            let (limit, separator) = choose|limit: nat, separator: Text| #[trigger]
                reads_as_collected(of[i], some, what, limit, separator);
            assert(what[at] == Worth::Collected(some[at], limit, separator));
        }
    }
}

/// The row that has these values under these names, and nothing else.
pub open spec fn row_with(names: Seq<Text>, values: Seq<Value>) -> Event {
    |n: Text|
        if names.contains(n) {
            values[names.index_of(n)]
        } else {
            Value::Missing
        }
}

/// The rows that a function of a list gives, which writes these columns.
pub open spec fn piece(e: Env, read: Events, names: Seq<Text>, values: Seq<Value>) -> Events {
    if none_rows(e, read) {
        Seq::empty()
    } else {
        seq![row_with(names, values)]
    }
}

/// Whether these are the names of the columns of a list: none empty, none twice.
pub open spec fn own_names(names: Seq<Text>) -> bool {
    &&& names.no_duplicates()
    &&& forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i]).len() > 0
}

/// Whether a function of no event may give no row, and these are no events.
pub open spec fn none_rows(e: Env, read: Events) -> bool {
    read.len() == 0 && second(e, "cql:empty_aggregate"@)
}

/// What the row has of a column, where the module's aggregate said this.
pub open spec fn shown(e: Env, read: Events, v: Value) -> Value {
    if none_rows(e, read) {
        Value::Missing
    } else {
        v
    }
}

/// The values of the columns in the row.
pub open spec fn shown_all(e: Env, read: Events, values: Seq<Value>) -> Seq<Value> {
    Seq::new(values.len(), |i: int| shown(e, read, values[i]))
}

/// An event that has one field.
pub open spec fn only_field(name: Text, v: Value) -> Event {
    |n: Text|
        if n == name {
            v
        } else {
            Value::Missing
        }
}

/// The rows that a function of a list gives.
pub open spec fn part(e: Env, read: Events, name: Text, v: Value) -> Events {
    if none_rows(e, read) {
        Seq::empty()
    } else {
        seq![only_field(name, v)]
    }
}

/// The column of a value that an aggregate may say is what its function gives.
pub proof fn lemma_column_gives(w: Worth, name: Text, q: Stated, read: Events, v: Value)
    requires
        name.len() > 0,
        sayable(w, name),
        said_by(w)(q.env, read, v),
    ensures
        gives_by(w, q, read, name, part(q.env, read, name, v)),
        settled(v),
        one_string(v),
        numeric(w) ==> a_number(v),
{
    let out = part(q.env, read, name, v);
    reveal_with_fuel(one, 2);
    if out.len() > 0 {
        assert(out[0] == only_field(name, v));
    }
    match w {
        Worth::Count(of, distinct) => {
            if distinct {
                assert(says_distinct(of->0)(q.env, read, v));
                let d = choose|d: Seq<Text>| #[trigger]
                    listing(d, held_in(read, of->0)) && (v == Value::Int(d.len() as int) || exists|
                        site: opentide_semantics::env::Site,
                    | #[trigger]
                        (q.env.estimates)(site, Value::Int(d.len() as int)) == v);
                assert(estimated(q, d.len(), v));
                assert(listing(d, held_in(read, of->0)) && estimated(q, d.len(), v));
            }
            assert(counted(q, read, of, distinct, v));
            if !none_rows(q.env, read) {
                assert(shows(out[0], name, v));
            }
            assert(gives_one(q, read, name, v, out));
            assert(aggregates::count(q, read, of, distinct, name, out));
        },
        Worth::Furthest(f, greatest) => {
            if plain_in(read, f) {
                let x = opentide_semantics::function::extreme(numbers_of(read, f), greatest);
                assert(key(v) == key(x));
                if !none_rows(q.env, read) {
                    if x is Missing {
                        assert(v is Missing) by {
                            assert(key(x) == Key::Missing);
                        }
                        assert(bare(out[0]));
                    } else {
                        assert(shows(out[0], name, x));
                    }
                }
                assert(gives_one(q, read, name, x, out));
                if greatest {
                    assert(aggregates::max(q, read, f, name, out));
                } else {
                    assert(aggregates::min(q, read, f, name, out));
                }
            }
        },
        Worth::Mean(f) => {
            if plain_in(read, f) {
                let xs = numbers_of(read, f);
                let x = mean_or_none(xs);
                assert(v == x);
                if !none_rows(q.env, read) {
                    if x is Missing {
                        assert(bare(out[0]));
                    } else {
                        assert(shows(out[0], name, x));
                    }
                }
                assert(gives_one(q, read, name, x, out));
                if xs.len() > 0 {
                    assert(averaged(xs, x));
                }
                assert(aggregates::avg(q, read, f, name, out));
            }
        },
        Worth::Sum(f) => {
            if plain_in(read, f) {
                let xs = numbers_of(read, f);
                if !none_rows(q.env, read) {
                    if v is Missing {
                        assert(bare(out[0]));
                    } else {
                        assert(shows(out[0], name, v));
                    }
                }
                if xs.len() > 0 {
                    assert(says_sum(f)(q.env, read, v));
                    let x = choose|x: Value| #[trigger]
                        summed(xs, x) && key(x) == key(v) && (x is Missing <==> v is Missing);
                    if !none_rows(q.env, read) {
                        if x is Missing {
                            assert(bare(out[0]));
                        } else {
                            assert(shows(out[0], name, x));
                        }
                    }
                    assert(gives_one(q, read, name, x, out));
                } else {
                    assert(v == nothing_sum(q.env));
                    assert(gives_one(q, read, name, v, out));
                }
                assert(aggregates::sum(q, read, f, name, out));
            }
        },
        Worth::Latest(f) => {
            lemma_latest_gives(f, q, read, v);
        },
        Worth::Collected(f, limit, separator) => {
            lemma_collected_gives(f, limit, separator, q, read, v);
        },
    }
}

/// The column of the latest value of a field is what `selectLast()` of it gives.
proof fn lemma_latest_gives(f: Text, q: Stated, read: Events, v: Value)
    requires
        f.len() > 0,
        says_latest(f)(q.env, read, v),
    ensures
        aggregates::select_last(q, read, seq![f], part(q.env, read, f, v)),
{
    let out = part(q.env, read, f, v);
    let fields = seq![f];
    assert(fields[0] == f);
    if out.len() > 0 {
        assert(out[0] == only_field(f, v));
    }
    let none = forall|i: int| 0 <= i < read.len() ==> !there((#[trigger] read[i])(f));
    assert(none == forall|j: int, k: int|
        0 <= j < fields.len() && 0 <= k < read.len() ==> !there(
            (#[trigger] read[k])(#[trigger] fields[j]),
        )) by {
        if none {
            assert forall|j: int, k: int|
                0 <= j < fields.len() && 0 <= k < read.len() implies !there(
                (#[trigger] read[k])(#[trigger] fields[j]),
            ) by {
                assert(fields[j] == f);
            }
        } else {
            let k = choose|k: int| 0 <= k < read.len() && there((#[trigger] read[k])(f));
            assert(there(read[k](fields[0])));
        }
    }
    if none {
        if !none_rows(q.env, read) {
            assert(bare(out[0]));
        }
        assert(gives_one(q, read, f, Value::Missing, out));
    } else {
        let k = choose|k: int| 0 <= k < read.len() && there((#[trigger] read[k])(f));
        assert(!none_rows(q.env, read));
        assert forall|n: Text| aggregates::last_value(read, fields, n, #[trigger] out[0](n)) by {
            assert(fields.contains(n) <==> n == f) by {
                if n == f {
                    assert(fields[0] == n);
                }
            }
            if n == f {
                let i = choose|i: int| #[trigger]
                    aggregates::latest_has(read, f, i) && v == read[i](f);
                assert(there(read[k](n)));
                assert(aggregates::latest_has(read, n, i) && out[0](n) == read[i](n));
            }
        }
    }
}

/// The column of the values that `collect()` put together is what it gives of its field.
proof fn lemma_collected_gives(
    f: Text,
    limit: nat,
    separator: Text,
    q: Stated,
    read: Events,
    v: Value,
)
    requires
        f.len() > 0,
        says_collected(f, limit, separator)(q.env, read, v),
    ensures
        aggregates::collect(q, read, seq![f], limit, separator, true, part(q.env, read, f, v)),
        v is Missing || v is Str,
{
    let out = part(q.env, read, f, v);
    let fields = seq![f];
    assert(fields[0] == f);
    let texts = choose|kept: Seq<Text>| #[trigger]
        collected(read, f, limit, kept) && v == together(kept, separator);
    let kept = seq![texts];
    assert(kept[0] == texts);
    assert(aggregates::collect_kept(read, fields, limit, kept));
    if out.len() > 0 {
        assert(out[0] == only_field(f, v));
    }
    if texts.len() == 0 {
        assert forall|i: int| 0 <= i < kept.len() implies (#[trigger] kept[i]).len() == 0 by {}
        if !none_rows(q.env, read) {
            assert(bare(out[0]));
        }
        assert(gives_one(q, read, f, Value::Missing, out));
    } else {
        assert(held(read, f, texts[0]));
        assert(read.len() > 0);
        assert(out.len() == 1);
        assert(kept[0].len() > 0);
        assert forall|i: int| 0 <= i < fields.len() implies out[0](#[trigger] fields[i])
            == together(kept[i], separator) by {
            assert(fields[i] == f);
        }
        assert forall|n: Text| !fields.contains(n) implies !there(#[trigger] out[0](n)) by {
            assert(n != f);
        }
    }
}

/// The columns of the names of a list.
pub open spec fn columns_named(names: Seq<Text>) -> Seq<Text> {
    names.map_values(|n: Text| column_of(n))
}

/// What stands in the row of a list, under the column of a name.
pub proof fn lemma_in_list_row(names: Seq<Text>, values: Seq<Value>)
    requires
        names.no_duplicates(),
        values.len() == names.len(),
    ensures
        forall|i: int|
            #![trigger names[i]]
            0 <= i < names.len() ==> value_at(
                row_of(columns_named(names), values),
                column_of(names[i]),
            ) == values[i],
        forall|c: Text| #[trigger]
            value_at(row_of(columns_named(names), values), c) is Missing || exists|i: int|
                0 <= i < names.len() && c == column_of(#[trigger] names[i]),
{
    let columns = columns_named(names);
    let pairs = Seq::new(columns.len(), |k: int| (columns[k], values[k]));
    let row = row_of(columns, values);
    assert forall|i: int| #![trigger names[i]] 0 <= i < names.len() implies value_at(
        row,
        column_of(names[i]),
    ) == values[i] by {
        let c = column_of(names[i]);
        lemma_over(Seq::empty(), pairs, c);
        lemma_listed(pairs, c);
        assert(pairs[i].0 == c);
        assert(holds(pairs, c));
        lemma_place(pairs, c);
        let k = place(pairs, c);
        lemma_columns_apart(names[k], names[i]);
        assert(pairs[k].0 == column_of(names[k]));
        assert(names[k] == names[i]);
        assert(k == i);
    }
    assert forall|c: Text| #[trigger]
        value_at(row, c) is Missing || exists|i: int|
            0 <= i < names.len() && c == column_of(#[trigger] names[i]) by {
        lemma_over(Seq::empty(), pairs, c);
        if !(value_at(row, c) is Missing) {
            assert(value_at(Seq::<(Text, Value)>::empty(), c) is Missing) by {
                reveal_with_fuel(place, 1);
            }
            assert(holds(pairs, c));
            lemma_place(pairs, c);
            let k = place(pairs, c);
            assert(pairs[k].0 == column_of(names[k]));
        }
    }
}

/// Where a record has a name, the place of it has that name.
proof fn lemma_place(r: Record, name: Text)
    requires
        holds(r, name),
    ensures
        0 <= place(r, name) < r.len(),
        r[place(r, name)].0 == name,
    decreases r.len(),
{
    reveal_with_fuel(place, 2);
    if r.len() > 0 && r.last().0 != name {
        assert(place(r, name) == place(r.drop_last(), name));
        lemma_place(r.drop_last(), name);
    }
}

/// What `collect()` of some fields gives: the row of the list said of each.
proof fn lemma_collected_row(
    q: Stated,
    read: Events,
    names: Seq<Text>,
    values: Seq<Value>,
    limit: nat,
    separator: Text,
)
    requires
        names.len() > 0,
        values.len() == names.len(),
        own_names(names),
        forall|k: int|
            0 <= k < names.len() ==> said_by(
                Worth::Collected(#[trigger] names[k], limit, separator),
            )(q.env, read, values[k]),
    ensures
        aggregates::collect(
            q,
            read,
            names,
            limit,
            separator,
            true,
            piece(q.env, read, names, values),
        ),
{
    let out = piece(q.env, read, names, values);
    let row = row_with(names, values);
    assert forall|k: int| 0 <= k < names.len() implies row(#[trigger] names[k]) == values[k] by {
        assert(names.contains(names[k]));
        let at = names.index_of(names[k]);
        assert(0 <= at < names.len() && names[at] == names[k]);
    }
    let kept = Seq::new(
        names.len(),
        |k: int|
            choose|one: Seq<Text>| #[trigger]
                aggregates::collected(read, names[k], limit, one) && values[k]
                    == aggregates::together(one, separator),
    );
    assert forall|k: int| 0 <= k < names.len() implies aggregates::collected(
        read,
        #[trigger] names[k],
        limit,
        kept[k],
    ) && values[k] == aggregates::together(kept[k], separator) by {
        assert(said_by(Worth::Collected(names[k], limit, separator))(q.env, read, values[k]));
    }
    assert(aggregates::collect_kept(read, names, limit, kept));
    if forall|f: int| 0 <= f < kept.len() ==> (#[trigger] kept[f]).len() == 0 {
        assert forall|j: int| 0 <= j < names.len() implies #[trigger] values[j] is Missing by {
            assert(kept[j].len() == 0);
            assert(aggregates::collected(read, names[j], limit, kept[j]));
        }
        if !none_rows(q.env, read) {
            assert(bare(row)) by {
                assert forall|n: Text| !there(#[trigger] row(n)) by {
                    if names.contains(n) {
                        let at = names.index_of(n);
                        assert(values[at] is Missing);
                    }
                }
            }
            assert(out[0] == row);
        }
        assert(gives_one(q, read, names[0], Value::Missing, out));
    } else {
        let f = choose|f: int| 0 <= f < kept.len() && (#[trigger] kept[f]).len() != 0;
        assert(aggregates::collected(read, names[f], limit, kept[f]));
        assert(aggregates::held(read, names[f], kept[f][0]));
        assert(read.len() > 0);
        assert(!none_rows(q.env, read));
        assert(out[0] == row);
        assert forall|k: int| 0 <= k < names.len() implies out[0](#[trigger] names[k])
            == aggregates::together(kept[k], separator) by {
            assert(row(names[k]) == values[k]);
        }
        assert forall|n: Text| !names.contains(n) implies !there(#[trigger] out[0](n)) by {}
    }
}

/// What `selectLast()` of some fields gives: the row of what was said for each.
proof fn lemma_latest_row(q: Stated, read: Events, names: Seq<Text>, values: Seq<Value>)
    requires
        names.len() > 0,
        values.len() == names.len(),
        own_names(names),
        forall|k: int|
            0 <= k < names.len() ==> says_latest(#[trigger] names[k])(q.env, read, values[k]),
    ensures
        aggregates::select_last(q, read, names, piece(q.env, read, names, values)),
{
    let out = piece(q.env, read, names, values);
    let row = row_with(names, values);
    assert forall|k: int| 0 <= k < names.len() implies row(#[trigger] names[k]) == values[k] by {
        assert(names.contains(names[k]));
        let at = names.index_of(names[k]);
        assert(0 <= at < names.len() && names[at] == names[k]);
    }
    if out.len() > 0 {
        assert(out[0] == row);
    }
    if forall|f: int, k: int|
        0 <= f < names.len() && 0 <= k < read.len() ==> !there(
            (#[trigger] read[k])(#[trigger] names[f]),
        ) {
        assert forall|j: int| 0 <= j < names.len() implies #[trigger] values[j] is Missing by {
            assert(says_latest(names[j])(q.env, read, values[j]));
            assert forall|i: int| 0 <= i < read.len() implies !there(
                (#[trigger] read[i])(names[j]),
            ) by {}
        }
        if !none_rows(q.env, read) {
            assert(bare(row)) by {
                assert forall|n: Text| !there(#[trigger] row(n)) by {
                    if names.contains(n) {
                        let at = names.index_of(n);
                        assert(values[at] is Missing);
                    }
                }
            }
        }
        assert(gives_one(q, read, names[0], Value::Missing, out));
    } else {
        let (f, k) = choose|f: int, k: int|
            0 <= f < names.len() && 0 <= k < read.len() && there(
                (#[trigger] read[k])(#[trigger] names[f]),
            );
        assert(!none_rows(q.env, read));
        assert forall|n: Text| aggregates::last_value(read, names, n, #[trigger] out[0](n)) by {
            if names.contains(n) {
                let j = names.index_of(n);
                assert(0 <= j < names.len() && names[j] == n);
                assert(out[0](n) == values[j]);
                assert(says_latest(names[j])(q.env, read, values[j]));
                if exists|k: int| 0 <= k < read.len() && there((#[trigger] read[k])(n)) {
                    let i = choose|i: int| #[trigger]
                        aggregates::latest_has(read, n, i) && values[j] == read[i](n);
                    assert(aggregates::latest_has(read, n, i) && out[0](n) == read[i](n));
                } else {
                    assert forall|i: int| 0 <= i < read.len() implies !there(
                        (#[trigger] read[i])(n),
                    ) by {}
                }
            }
        }
    }
}

/// What one function of a list gives, where the module's aggregates said these values of
/// its columns.
pub proof fn lemma_columns_give(
    reading: Reading,
    names: Seq<Text>,
    worths: Seq<Worth>,
    q: Stated,
    read: Events,
    values: Seq<Value>,
)
    requires
        reads_as_columns(reading, names, worths),
        own_names(names),
        values.len() == names.len(),
        forall|k: int|
            0 <= k < names.len() ==> said_by(#[trigger] worths[k])(q.env, read, values[k]),
    ensures
        (reading.gives)(q, read, piece(q.env, read, names, values)),
{
    let out = piece(q.env, read, names, values);
    if names.len() == 1 && reads_as_column(reading, names[0], worths[0]) {
        let (name, v) = (names[0], values[0]);
        assert(said_by(worths[0])(q.env, read, v));
        lemma_column_gives(worths[0], name, q, read, v);
        assert(row_with(names, values) =~= only_field(name, v)) by {
            assert forall|n: Text| #[trigger]
                row_with(names, values)(n) == only_field(name, v)(n) by {
                if n == name {
                    assert(names.contains(name));
                    assert(names.index_of(name) == 0);
                } else {
                    assert(!names.contains(n));
                }
            }
        }
        assert(out =~= part(q.env, read, name, v));
    } else if reads_as_collects(reading, names, worths) {
        let (limit, separator) = choose|limit: nat, separator: Text| #[trigger]
            reads_as_collected(reading, names, worths, limit, separator);
        assert forall|k: int| 0 <= k < names.len() implies said_by(
            Worth::Collected(#[trigger] names[k], limit, separator),
        )(q.env, read, values[k]) by {
            assert(worths[k] == Worth::Collected(names[k], limit, separator));
            assert(said_by(worths[k])(q.env, read, values[k]));
        }
        lemma_collected_row(q, read, names, values, limit, separator);
    } else {
        assert forall|k: int| 0 <= k < names.len() implies says_latest(#[trigger] names[k])(
            q.env,
            read,
            values[k],
        ) by {
            assert(worths[k] == Worth::Latest(names[k]));
            assert(said_by(worths[k])(q.env, read, values[k]));
        }
        lemma_latest_row(q, read, names, values);
    }
}

/// The columns of a list as a layout has them: each a number where its function's is.
pub open spec fn typed(names: Seq<Text>, worths: Seq<Worth>) -> Seq<(Text, bool)> {
    Seq::new(names.len(), |i: int| (names[i], numeric(worths[i])))
}

/// Whether these columns have these names, in this order.
pub open spec fn headed(to: Seq<(Text, bool)>, names: Seq<Text>) -> bool {
    &&& to.len() == names.len()
    &&& forall|i: int| 0 <= i < names.len() ==> (#[trigger] to[i]).0 == names[i]
}

/// The layout after a list: its columns, numbers where they are declared so, and nothing
/// else.
pub proof fn lemma_list_layout(names: Seq<Text>, to: Seq<(Text, bool)>)
    requires
        own_names(names),
        headed(to, names),
    ensures
        ({
            let after = sets_in(gathered(), to);
            &&& after == Layout { made: after.made, numbers: after.numbers, ..gathered() }
            &&& after.lists == Set::<Text>::empty()
            &&& forall|c: Text| #[trigger]
                after.numbers.contains(c) ==> after.made.contains(c) && exists|i: int|
                    0 <= i < names.len() && (#[trigger] to[i]).1 && c == column_of(names[i])
            &&& forall|i: int|
                0 <= i < names.len() ==> after.made.contains(column_of(#[trigger] names[i]))
        }),
{
    let cols = gathered();
    assert forall|i: int| 0 <= i < to.len() implies super::columns::can_set(
        cols,
        (#[trigger] to[i]).0,
    ) by {}
    lemma_sets_in(cols, to);
    let after = sets_in(cols, to);
    let set = super::layouts::columns_of(to);
    assert forall|c: Text| #[trigger] after.numbers.contains(c) implies after.made.contains(c)
        && exists|i: int|
        0 <= i < names.len() && (#[trigger] to[i]).1 && c == column_of(names[i]) by {
        let k = super::maps::last_of(set, c);
        assert(k >= 0);
        super::layouts::lemma_last(set, c);
        assert(set[k] == column_of(to[k].0));
        assert(to[k].0 == names[k]);
    }
    assert forall|i: int| 0 <= i < names.len() implies after.made.contains(
        column_of(#[trigger] names[i]),
    ) by {
        assert(set[i] == column_of(to[i].0));
        assert(to[i].0 == names[i]);
        super::layouts::lemma_last(set, column_of(names[i]));
        assert(super::maps::last_of(set, column_of(names[i])) >= 0);
    }
}

/// Whether a row has these values under the columns of these names, and nothing else.
pub open spec fn stands(names: Seq<Text>, values: Seq<Value>, row: Record) -> bool {
    &&& forall|i: int|
        0 <= i < names.len() ==> value_at(row, column_of(#[trigger] names[i])) == values[i]
    &&& forall|c: Text| #[trigger]
        value_at(row, c) is Missing || exists|i: int|
            0 <= i < names.len() && c == column_of(#[trigger] names[i])
}

/// The row of a list is a sound one.
proof fn lemma_list_sound(
    g: Ground,
    t: Shape,
    names: Seq<Text>,
    to: Seq<(Text, bool)>,
    values: Seq<Value>,
    row: Record,
)
    requires
        stands(names, values, row),
        own_names(names),
        values.len() == names.len(),
        headed(to, names),
        t.cols == sets_in(gathered(), to),
        forall|i: int|
            0 <= i < values.len() ==> settled(#[trigger] values[i]) && one_string(values[i]) && (
            to[i].1 ==> a_number(values[i])),
    ensures
        sound(g, t.query, t.cols, row),
{
    lemma_own_columns();
    lemma_list_layout(names, to);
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
                0 <= i < names.len() && (#[trigger] to[i]).1 && c == column_of(names[i]);
            lemma_columns_apart(names[i], names[i]);
            lemma_reads(g, t.query, t.cols, row, c);
            assert(value_at(row, column_of(names[i])) == values[i]);
            assert(a_number(values[i]));
            reveal_with_fuel(one, 2);
        }
    }
}

/// What a field of the row of a list holds: what stands in the column of its name.
proof fn lemma_list_field(
    g: Ground,
    t: Shape,
    names: Seq<Text>,
    to: Seq<(Text, bool)>,
    values: Seq<Value>,
    row: Record,
    n: Text,
)
    requires
        stands(names, values, row),
        own_names(names),
        values.len() == names.len(),
        headed(to, names),
        t.cols == sets_in(gathered(), to),
        forall|i: int| 0 <= i < values.len() ==> settled(#[trigger] values[i]),
        n.len() > 0,
    ensures
        row_event(g, t, row)(n) == one(value_at(row, column_of(n))),
{
    lemma_own_columns();
    lemma_list_layout(names, to);
    lemma_columns_apart(n, n);
    let q = asked(g, t.query, t.cols, row);
    assert forall|c: Text| !own(c) implies flat(#[trigger] value_at(row, c)) by {
        if !(value_at(row, c) is Missing) {
            let i = choose|i: int| 0 <= i < names.len() && c == column_of(#[trigger] names[i]);
            assert(value_at(row, column_of(names[i])) == values[i]);
            assert(settled(values[i]));
        }
    }
    lemma_reads(g, t.query, t.cols, row, column_of(n));
    assert(q.cols.lists =~= Set::empty());
    assert(list_of(q, n) is None);
    if !q.cols.made.contains(column_of(n)) {
        assert(value_at(row, column_of(n)) is Missing) by {
            if !(value_at(row, column_of(n)) is Missing) {
                let i = choose|i: int|
                    0 <= i < names.len() && column_of(n) == column_of(#[trigger] names[i]);
                assert(t.cols.made.contains(column_of(names[i])));
            }
        }
        reveal_with_fuel(one, 2);
    }
}

/// The row of a list is a sound one, and its event has the values under the names and
/// nothing else.
pub proof fn lemma_list_row(
    g: Ground,
    t: Shape,
    names: Seq<Text>,
    to: Seq<(Text, bool)>,
    values: Seq<Value>,
    row: Record,
)
    requires
        stands(names, values, row),
        own_names(names),
        values.len() == names.len(),
        headed(to, names),
        t.cols == sets_in(gathered(), to),
        forall|i: int|
            0 <= i < values.len() ==> settled(#[trigger] values[i]) && one_string(values[i]) && (
            to[i].1 ==> a_number(values[i])),
    ensures
        ({
            let event = row_event(g, t, row);
            &&& sound(g, t.query, t.cols, row)
            &&& forall|i: int| 0 <= i < names.len() ==> event(#[trigger] names[i]) == values[i]
            &&& forall|n: Text| !names.contains(n) ==> (#[trigger] event(n)) is Missing
        }),
{
    let event = row_event(g, t, row);
    lemma_list_sound(g, t, names, to, values, row);
    assert forall|i: int| 0 <= i < names.len() implies event(#[trigger] names[i]) == values[i] by {
        assert(names[i].len() > 0);
        lemma_list_field(g, t, names, to, values, row, names[i]);
        assert(value_at(row, column_of(names[i])) == values[i]);
        assert(settled(values[i]));
    }
    assert forall|n: Text| !names.contains(n) implies (#[trigger] event(n)) is Missing by {
        if n.len() > 0 {
            lemma_list_field(g, t, names, to, values, row, n);
            if !(value_at(row, column_of(n)) is Missing) {
                let i = choose|i: int|
                    0 <= i < names.len() && column_of(n) == column_of(#[trigger] names[i]);
                lemma_columns_apart(n, names[i]);
                assert(names.contains(names[i]));
            }
            reveal_with_fuel(one, 2);
        }
    }
}

/// The row that has what each function gave is one that `stats()` of them gives.
pub proof fn lemma_list_gives(
    of: Seq<Reading>,
    names: Seq<Text>,
    worths: Seq<Worth>,
    q: Stated,
    read: Events,
    values: Seq<Value>,
    row: Event,
)
    requires
        own_names(names),
        all_read_as(of, names, worths),
        values.len() == names.len(),
        forall|i: int|
            0 <= i < names.len() ==> said_by(#[trigger] worths[i])(q.env, read, values[i]),
        forall|i: int|
            0 <= i < names.len() ==> row(#[trigger] names[i]) == shown(q.env, read, values[i]),
        forall|n: Text| !names.contains(n) ==> (#[trigger] row(n)) is Missing,
    ensures
        (stats_of(of).gives)(q, read, seq![row]),
{
    let n = of.len();
    let cuts = choose|cuts: Seq<int>| #[trigger] read_in(of, names, worths, cuts);
    let results = Seq::new(
        n,
        |i: int|
            piece(
                q.env,
                read,
                names.subrange(cuts[i], cuts[i + 1]),
                values.subrange(cuts[i], cuts[i + 1]),
            ),
    );
    let functions = functions_of(q, of);
    assert(aggregates::answered(read, functions, results)) by {
        assert forall|i: int| 0 <= i < functions.len() implies aggregates::gives(
            functions[i],
            read,
            #[trigger] results[i],
        ) by {
            lemma_run(cuts, n, names.len(), i);
            let (a, b) = (cuts[i], cuts[i + 1]);
            let (some, what) = (names.subrange(a, b), worths.subrange(a, b));
            let these = values.subrange(a, b);
            assert(reads_as_columns(of[i], some, what));
            assert(own_names(some)) by {
                assert forall|x: int, y: int|
                    0 <= x < some.len() && 0 <= y < some.len() && x != y implies some[x]
                    != some[y] by {
                    assert(some[x] == names[a + x] && some[y] == names[a + y]);
                }
                assert forall|x: int| 0 <= x < some.len() implies (#[trigger] some[x]).len()
                    > 0 by {
                    assert(some[x] == names[a + x]);
                }
            }
            assert forall|k: int| 0 <= k < some.len() implies said_by(#[trigger] what[k])(
                q.env,
                read,
                these[k],
            ) by {
                assert(what[k] == worths[a + k] && these[k] == values[a + k]);
            }
            lemma_columns_give(of[i], some, what, q, read, these);
            assert(functions[i] == as_function(q, of[i]));
        }
    }
    let first = Seq::new(n, |i: int| 0int);
    let choices = seq![first];
    let after = seq![row];
    assert(aggregates::choice(results, first)) by {
        assert forall|i: int| 0 <= i < first.len() implies 0 <= #[trigger] first[i]
            < aggregates::filled(results[i]).len() by {}
    }
    let chosen = aggregates::chosen(results, first);
    assert(aggregates::combined(chosen, row)) by {
        assert forall|m: Text| #[trigger] there(row(m)) implies exists|i: int|
            0 <= i < chosen.len() && row(m) == (#[trigger] chosen[i])(m) by {
            assert(names.contains(m));
            let k = choose|k: int| 0 <= k < names.len() && names[k] == m;
            assert(row(names[k]) == shown(q.env, read, values[k]));
            assert(!none_rows(q.env, read));
            let i = lemma_cut_of(cuts, n, names.len(), k);
            lemma_run(cuts, n, names.len(), i);
            let (a, b) = (cuts[i], cuts[i + 1]);
            let (some, these) = (names.subrange(a, b), values.subrange(a, b));
            assert(chosen[i] == row_with(some, these));
            assert(some[k - a] == m);
            assert(some.contains(m));
            let at = some.index_of(m);
            assert(some[at] == names[a + at]);
            assert(a + at == k);
            assert(these[at] == values[k]);
            assert(row(m) == chosen[i](m));
        }
        assert forall|i: int, m: Text|
            0 <= i < chosen.len() && there(
                #[trigger] chosen[i](m),
            ) implies crate::cql::stages::same(row(m), chosen[i](m)) by {
            if none_rows(q.env, read) {
                assert(chosen[i] == aggregates::nothing());
            } else {
                lemma_run(cuts, n, names.len(), i);
                let (a, b) = (cuts[i], cuts[i + 1]);
                let (some, these) = (names.subrange(a, b), values.subrange(a, b));
                assert(chosen[i] == row_with(some, these));
                assert(some.contains(m));
                let at = some.index_of(m);
                assert(some[at] == names[a + at]);
                assert(these[at] == values[a + at]);
                assert(row(names[a + at]) == shown(q.env, read, values[a + at]));
            }
        }
    }
    assert(aggregates::product(results, choices, after)) by {
        assert forall|r: int| 0 <= r < after.len() implies aggregates::choice(
            results,
            #[trigger] choices[r],
        ) && aggregates::combined(aggregates::chosen(results, choices[r]), after[r]) by {
            assert(choices[r] == first);
        }
        assert forall|p: Seq<int>| #[trigger]
            aggregates::choice(results, p) implies choices.contains(p) by {
            assert(p =~= first) by {
                assert forall|i: int| 0 <= i < p.len() implies p[i] == first[i] by {
                    assert(0 <= p[i] < aggregates::filled(results[i]).len());
                }
            }
            assert(choices[0] == first);
        }
    }
    assert(aggregates::stats(q, read, functions, after));
}

/// The columns of a list are those of its functions, one run each.
pub proof fn lemma_list_columns(of: Seq<Reading>, names: Seq<Text>, worths: Seq<Worth>)
    requires
        all_read_as(of, names, worths),
    ensures
        reading_columns(of) == typed(names, worths),
{
    let cuts = choose|cuts: Seq<int>| #[trigger] read_in(of, names, worths, cuts);
    let each = Seq::new(of.len(), |i: int| of[i].columns);
    let to = typed(names, worths);
    assert forall|i: int| 0 <= i < each.len() implies #[trigger] each[i] == to.subrange(
        cuts[i],
        cuts[i + 1],
    ) by {
        lemma_run(cuts, of.len(), names.len(), i);
        let (a, b) = (cuts[i], cuts[i + 1]);
        let (some, what) = (names.subrange(a, b), worths.subrange(a, b));
        assert(reads_as_columns(of[i], some, what));
        assert(of[i].columns =~= to.subrange(a, b));
    }
    lemma_flatten_runs(each, to, cuts);
}

/// The runs of a cut, put together, are what was cut.
proof fn lemma_flatten_runs<A>(each: Seq<Seq<A>>, items: Seq<A>, cuts: Seq<int>)
    requires
        is_cut(cuts, each.len(), items.len()),
        forall|i: int|
            #![trigger each[i]]
            0 <= i < each.len() ==> each[i] == items.subrange(cuts[i], cuts[i + 1]),
    ensures
        each.flatten() == items,
    decreases each.len(),
{
    reveal_with_fuel(is_cut, 2);
    if each.len() == 0 {
        assert(each.flatten() =~= items) by {
            reveal_with_fuel(Seq::flatten, 1);
        }
    } else {
        let n = each.len() as int;
        let from = cuts[n - 1];
        lemma_run(cuts, each.len(), items.len(), n - 1);
        let (less_each, less) = (each.drop_last(), items.subrange(0, from));
        let less_cuts = cuts.drop_last();
        assert(is_cut(less_cuts, less_each.len(), less.len()));
        assert forall|i: int| #![trigger less_each[i]] 0 <= i < less_each.len() implies less_each[i]
            == less.subrange(less_cuts[i], less_cuts[i + 1]) by {
            lemma_run(less_cuts, less_each.len(), less.len(), i);
            assert(less_cuts[i] == cuts[i] && less_cuts[i + 1] == cuts[i + 1]);
            assert(less_each[i] == each[i]);
            assert(less_each[i] =~= less.subrange(less_cuts[i], less_cuts[i + 1]));
        }
        lemma_flatten_runs(less_each, less, less_cuts);
        assert(each =~= less_each.push(each[n - 1]));
        less_each.lemma_flatten_push(each[n - 1]);
        assert(cuts.last() == cuts[n]);
        assert(each.flatten() =~= items);
    }
}

/// Where the rows that a plan makes of its group are the row of what its functions said,
/// and it gives that row of no event too, it is a flow of `stats()` of the functions.
pub(in crate::cql) proof fn lemma_list_flows(
    j: formal::Json,
    plans: Names,
    s: Shape,
    may: May,
    of_none: spec_fn(Env) -> bool,
    holds: super::folds::Holds,
    t: Shape,
    of: Seq<Reading>,
    names: Seq<Text>,
    worths: Seq<Worth>,
)
    requires
        folded(j, plans, s, may, of_none, holds),
        own_names(names),
        all_read_as(of, names, worths),
        t.cols == sets_in(gathered(), typed(names, worths)),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
        forall|e: Env| #[trigger] of_none(e),
        forall|g: Ground, read: Events, row: Record|
            #![trigger holds(g, read, row)]
            holds(g, read, row) ==> exists|values: Seq<Value>|
                #![trigger shown_all(g.env, read, values)]
                values.len() == names.len() && stands(names, shown_all(g.env, read, values), row)
                    && forall|i: int|
                    0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i]),
    ensures
        flows(j, plans, t, behind(may, alone(stats_of(of)))),
{
    let reading = stats_of(of);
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
            #![trigger shown_all(g.env, read, values)]
            values.len() == names.len() && stands(names, shown_all(g.env, read, values), row)
                && forall|i: int|
                0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i]);
        let q = rows_asked(g);
        let made = shown_all(g.env, read, values);
        let to = typed(names, worths);
        lemma_read_names(of, names, worths);
        assert forall|i: int| 0 <= i < made.len() implies settled(#[trigger] made[i]) && one_string(
            made[i],
        ) && (to[i].1 ==> a_number(made[i])) by {
            assert(said_by(worths[i])(q.env, read, values[i]));
            assert(names[i].len() > 0);
            assert(sayable(worths[i], names[i]));
            lemma_column_gives(worths[i], names[i], q, read, values[i]);
            reveal_with_fuel(one, 2);
        }
        lemma_list_row(g, t, names, to, made, row);
        let event = row_event(g, t, row);
        assert forall|i: int| 0 <= i < names.len() implies event(#[trigger] names[i]) == shown(
            q.env,
            read,
            values[i],
        ) by {
            assert(made[i] == shown(g.env, read, values[i]));
        }
        lemma_list_gives(of, names, worths, q, read, values, event);
        assert((t.also)(g, row));
    }
    assert forall|g: Ground| !of_none(g.env) implies #[trigger] (reading.gives)(
        rows_asked(g),
        Seq::empty(),
        Seq::empty(),
    ) by {
        assert(of_none(g.env));
    }
    lemma_folds_flows(j, plans, s, may, of_none, holds, t, reading);
}

} // verus!
