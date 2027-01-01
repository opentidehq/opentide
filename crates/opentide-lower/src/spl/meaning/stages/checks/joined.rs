//! The commands of [`stages::joined`](super::super::joined) at measured cases, each named
//! by its search, saying what is allowed there and that a wrong answer is not.
//!
//! The answers are Splunk Enterprise 10.6.1's (#5244, T5c of the SPL plan, rounds 1 and 2
//! on the GitHub runner), or the measured cases of `tests/cases/spl.json`. A lemma takes
//! of the rows only what its command reads.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::super::super::table::Clock;
#[cfg(verus_keep_ghost)]
use super::super::super::terms::text_of;
#[cfg(verus_keep_ghost)]
use super::super::super::{Layout, column_of, place_of};
#[cfg(verus_keep_ghost)]
use super::super::joined::*;
#[cfg(verus_keep_ghost)]
use super::super::rows::{at, field_of, internal, shown};
#[cfg(verus_keep_ghost)]
use super::super::statistics::{like, values_of};
#[cfg(verus_keep_ghost)]
use super::super::{Flow, Searched, of_events};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::joined as joined_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one};
use vstd::prelude::*;

verus! {

// ---- append
proof fn lemma_same_fields_refl(cols: Layout, row: Record)
    ensures
        same_fields(cols, row, cols, row),
{
    hide(shown);
    hide(at);
}

/// `search id=1 | append [search id=2]`: the subsearch's row behind the other ("its row
/// after the others"), `_time` still the events' own; the other way round is not allowed.
pub(in crate::spl) proof fn check_append_behind(
    s: Searched,
    of: plain::Stage,
    p: plain::Pipeline,
    a: Record,
    b: Record,
)
    requires
        of.options@.len() == 0,
        !same_fields(of_events(), a, of_events(), b),
    ensures
        ({
            let cols = of_events();
            let (before, sub) = (Flow { rows: seq![a], cols }, Flow { rows: seq![b], cols });
            &&& append_command(s, of, Some(p), sub, false, before, Flow { rows: seq![a, b], cols })
            &&& !append_command(s, of, Some(p), sub, false, before, Flow { rows: seq![b, a], cols })
            &&& !append_command(s, of, Some(p), sub, false, before, Flow { rows: seq![a], cols })
        }),
{
    hide(same_fields);
    hide(super::super::statistics::honest);
    let cols = of_events();
    let (before, sub) = (Flow { rows: seq![a], cols }, Flow { rows: seq![b], cols });
    lemma_same_fields_refl(cols, a);
    lemma_same_fields_refl(cols, b);
    let parts = seq![cols, cols];
    assert(parts[0] == cols && parts[1] == cols);
    let after = Flow { rows: seq![a, b], cols };
    assert(taken_rows(sub) == seq![b]);
    assert(super::super::super::is_arrival(cols, "_indextime"@));
    assert(mixed_cols(parts, after));
    let wrong = Flow { rows: seq![b, a], cols };
    assert(wrong.rows[0] == b && before.rows[0] == a);
}

/// `append` of 60000 rows takes 50000 of them (Splunk: 50001 with the one before).
pub proof fn check_append_most(sub: Flow)
    ensures
        sub.rows.len() == 60000 ==> taken_rows(sub).len() == 50000,
        sub.rows.len() == 3 ==> taken_rows(sub) == sub.rows,
{
}

// ---- join
/// A row whose key is missing and one whose key is `""` are partners; 10 and 010 are not
/// ("a missing key is equal to a missing one and to `""`").
pub proof fn check_join_keys(ten: Text, other: Text)
    requires
        ten != other,
    ensures
        join_key(Value::Missing) == join_key(Value::Str(Seq::empty())),
        join_key(Value::Str(ten)) != join_key(Value::Str(other)),
{
    lemma_text(ten);
    lemma_text(other);
    lemma_text(Seq::empty());
}

/// A text is its own text, alone and as a field.
pub proof fn lemma_text(t: Text)
    ensures
        text_of(Value::Str(t)) == Some(t),
        flat(Value::Str(t)) == Some(t),
{
}

/// `join max=0 k` of a list: `a`, a line feed and `b` (Splunk: the row comes out so).
pub proof fn check_join_list(a: Text, b: Text)
    ensures
        flat(Value::List(seq![Value::Str(a), Value::Str(b)])) == Some(a + "\n"@ + b),
{
    hide(text_of);
    lemma_text(a);
    lemma_text(b);
    let items = seq![Value::Str(a), Value::Str(b)];
    let ts = listed(Value::List(items)).map_values(|x: Value| text_of(x)->0);
    assert(ts =~= seq![a, b]);
    reveal_with_fuel(joined_text, 3);
    assert(ts.drop_last() =~= seq![a]);
}

/// `join k` of two rows, of which the first has two partners and the second none: one row,
/// that of the first partner; with `type=left` two, and with `max=0` two of the first.
pub proof fn check_join_how_many(s: Searched, before: Flow, sub: Flow, fields: Seq<Text>)
    requires
        before.rows.len() == 2,
        taken_rows(sub).filter(
            |b: Record| partners(s, before.cols, sub.cols, fields, before.rows[0], b),
        ).len() == 2,
        taken_rows(sub).filter(
            |b: Record| partners(s, before.cols, sub.cols, fields, before.rows[1], b),
        ).len() == 0,
    ensures
        join_start(s, before, sub, fields, Joining { left: false, most: 1, over: true }, 2) == 1,
        join_start(s, before, sub, fields, Joining { left: true, most: 1, over: true }, 2) == 2,
        join_start(s, before, sub, fields, Joining { left: false, most: 0, over: true }, 2) == 2,
        join_start(s, before, sub, fields, Joining { left: true, most: 0, over: true }, 2) == 3,
{
    hide(partners);
    hide(taken_rows);
    reveal_with_fuel(join_start, 3);
}

/// A field that both have is the subsearch's, "The subsearch's columns replace those of the
/// same name"; the row's own with `overwrite=f`; and the row's own where the subsearch's row
/// lacks it, or where its name begins with `_`.
pub proof fn check_join_fields(
    s: Searched,
    left: Layout,
    right: Layout,
    fields: Seq<Text>,
    a: Record,
    b: Record,
    name: Text,
    mine: Text,
    other: Text,
)
    requires
        !fields.contains(name),
        field_of(s, left, a, name) == Value::Str(mine),
        field_of(s, right, b, name) == Value::Str(other) || field_of(s, right, b, name) is Missing,
        mine != other,
    ensures
        ({
            let replaced = field_of(s, right, b, name) == Value::Str(other) && !internal(name);
            &&& replaced ==> joined_field(
                s,
                left,
                right,
                fields,
                true,
                a,
                b,
                name,
                Value::Str(other),
            ) && !joined_field(s, left, right, fields, true, a, b, name, Value::Str(mine))
            &&& !replaced ==> joined_field(
                s,
                left,
                right,
                fields,
                true,
                a,
                b,
                name,
                Value::Str(mine),
            ) && !joined_field(s, left, right, fields, true, a, b, name, Value::Str(other))
            &&& joined_field(s, left, right, fields, false, a, b, name, Value::Str(mine))
            &&& !joined_field(s, left, right, fields, false, a, b, name, Value::Str(other))
        }),
{
    hide(field_of);
    hide(flat);
    hide(text_of);
    lemma_text(mine);
    lemma_text(other);
}

/// `join overwrite=f k` where k is a list: the list stays, and one text of it is not
/// allowed.
pub proof fn check_join_own_list(
    s: Searched,
    left: Layout,
    right: Layout,
    fields: Seq<Text>,
    a: Record,
    b: Record,
    name: Text,
    v: Value,
)
    requires
        field_of(s, left, a, name) is List,
        v != field_of(s, left, a, name),
    ensures
        joined_field(s, left, right, fields, false, a, b, name, field_of(s, left, a, name)),
        !joined_field(s, left, right, fields, false, a, b, name, v),
{
    hide(field_of);
    hide(flat);
}

/// `| join k […]` at the start, and `join` without fields, are boxes; `type=right` too
/// ("Invalid join type").
pub(in crate::spl) proof fn check_join_boxes(
    s: Searched,
    of: plain::Stage,
    p: plain::Pipeline,
    fields: Vec<String>,
    sub: Flow,
    before: Flow,
    after: Flow,
)
    ensures
        join_command(s, of, Some(p), fields, sub, true, before, after),
        fields@.len() == 0 ==> join_command(s, of, Some(p), fields, sub, false, before, after),
        joining(of) is None ==> join_command(s, of, Some(p), fields, sub, false, before, after),
{
    hide(joining);
    hide(joined_cols);
    hide(partners_of);
    hide(join_start);
}

// ---- multisearch
/// `multisearch [search … | table id] […]` is refused ("subsearches can contain only
/// streaming commands"), and one with `where` is not.
pub(in crate::spl) proof fn check_multisearch_streams(of: plain::Stage)
    ensures
        of.does is Where ==> streams(of),
        of.does is Columns && of.name@ == "table"@ ==> !streams(of),
        of.does is Counts || of.does is Head || of.does is Sort || of.does is Dedup ==> !streams(
            of,
        ),
{
    reveal_strlit("table");
    reveal_strlit("fields");
    assert("table"@.len() != "fields"@.len());
}

/// The rows of one of its searches keep their order: b before a, where the search gives a
/// and then b, is not allowed; rows of two searches may come either way.
pub proof fn check_multisearch_order(
    subs: Seq<Flow>,
    cols: Layout,
    rows: Seq<Record>,
    whence: Seq<(int, int)>,
)
    requires
        woven(subs, cols, rows, whence),
        whence.len() == 2,
    ensures
        whence != seq![(0int, 1int), (0int, 0int)],
{
    hide(same_fields);
    if whence == seq![(0int, 1int), (0int, 0int)] {
        assert(whence[0].0 == whence[1].0 && whence[0].1 > whence[1].1);
    }
}

// ---- lookup
/// `lookup lab.csv k as u OUTPUT v`: "bob matches bob and not Bob", and an empty cell
/// matches nothing.
pub proof fn check_lookup_matches(row: Record, k: Text, bob: Text, other: Text)
    requires
        at(row, column_of(k)) == Value::Str(bob),
        bob != other,
        bob.len() > 0,
    ensures
        matches_pick(row, seq![k], seq![Value::Str(bob)], seq![0int]),
        !matches_pick(row, seq![k], seq![Value::Str(other)], seq![0int]),
{
    hide(at);
    hide(column_of);
    hide(text_of);
    lemma_text(bob);
    lemma_text(other);
    assert(seq![k][0] == k);
    assert(values_of(Value::Str(bob)) =~= seq![Value::Str(bob)]);
    assert(values_of(Value::Str(other)) =~= seq![Value::Str(other)]);
}

/// A key of an empty text finds no row: its cell would have to be empty, which is no value.
pub proof fn check_lookup_empty_cell(row: Record, k: Text)
    requires
        at(row, column_of(k)) == Value::Str(Seq::empty()),
    ensures
        !matches_pick(row, seq![k], seq![Value::Str(Seq::empty())], seq![0int]),
{
    hide(at);
    hide(column_of);
    assert(seq![k][0] == k);
}

/// `OUTPUT v` with two rows found gives a list of both in the file's order ("both rows give
/// a list"); with none nothing ("without a match v is taken away").
pub proof fn check_lookup_values(a: Record, b: Record, name: Text, x: Text, y: Text)
    requires
        at(a, column_of(name)) == Value::Str(x),
        at(b, column_of(name)) == Value::Str(y),
        x.len() > 0,
        y.len() > 0,
    ensures
        found_values(seq![a, b], name) == Value::List(seq![Value::Str(x), Value::Str(y)]),
        found_values(Seq::empty(), name) is Missing,
{
    hide(at);
    hide(column_of);
    let keep = |v: Value| !(v is Missing);
    let all = seq![Value::Str(x), Value::Str(y)];
    assert(seq![a, b].map_values(|row: Record| cell(row, name)) =~= all);
    reveal_with_fuel(Seq::filter, 3);
    assert(all.drop_last() =~= seq![Value::Str(x)]);
    assert(seq![Value::Str(x)].drop_last() =~= Seq::<Value>::empty());
    assert(all.filter(keep) =~= all);
    assert(Seq::<Record>::empty().map_values(|row: Record| cell(row, name)) =~= Seq::<
        Value,
    >::empty());
}

/// A row without the key stays as it was (Splunk: v stays old): another is not allowed.
pub(in crate::spl) proof fn check_lookup_without_key(
    s: Searched,
    cols: Layout,
    of: plain::Lookup,
    was: Record,
    row: Record,
)
    requires
        of.keys@.len() == 1,
        field_of(s, cols, was, of.keys@[0].1@) is Missing,
    ensures
        looked_up(s, cols, of, was, cols, was),
        shown(row) != shown(was) ==> !looked_up(s, cols, of, was, cols, row),
{
    hide(field_of);
    hide(shown);
    hide(found_rows);
    let held = of.keys@.map_values(|p: (String, String)| field_of(s, cols, was, pair(p).1));
    assert(values_of(held[0]).len() == 0);
}

/// `OUTPUTNEW v` where the row has a v, be it `""`: the v stays, and another is not
/// allowed.
pub(in crate::spl) proof fn check_outputnew(
    s: Searched,
    cols: Layout,
    of: plain::Lookup,
    was: Record,
    row: Record,
)
    requires
        of.only_new,
        of.outputs@.len() == 1,
        forall|i: int|
            0 <= i < of.keys@.len() ==> values_of(
                field_of(s, cols, was, (#[trigger] of.keys@[i]).1@),
            ).len() > 0,
        !(at(was, column_of(of.outputs@[0].1@)) is Missing),
        at(row, column_of(of.outputs@[0].1@)) != at(was, column_of(of.outputs@[0].1@)),
    ensures
        !looked_up(s, cols, of, was, cols, row),
{
    hide(field_of);
    hide(shown);
    hide(found_rows);
    hide(found_values);
    hide(at);
    hide(column_of);
    hide(values_of);
    hide(super::super::rows::alike_but);
    let held = of.keys@.map_values(|p: (String, String)| field_of(s, cols, was, pair(p).1));
    assert forall|i: int| 0 <= i < held.len() implies values_of(#[trigger] held[i]).len() != 0 by {
        assert(held[i] == field_of(s, cols, was, of.keys@[i].1@));
    }
    assert(pair(of.outputs@[0]).1 == of.outputs@[0].1@);
}

/// `OUTPUTNEW` with a key of x, x looks x up once (Splunk: 6, where `OUTPUT` gives 6, 6).
pub proof fn check_each_once(x: Text, y: Text)
    requires
        x != y,
    ensures
        each_once(Value::List(seq![Value::Str(x), Value::Str(x)])) == Value::List(
            seq![Value::Str(x)],
        ),
        each_once(Value::List(seq![Value::Str(x), Value::Str(y)])) == Value::List(
            seq![Value::Str(x), Value::Str(y)],
        ),
        keys_asked(true, seq![Value::List(seq![Value::Str(x), Value::Str(x)])])[0] == Value::List(
            seq![Value::Str(x)],
        ),
        keys_asked(false, seq![Value::List(seq![Value::Str(x), Value::Str(x)])])[0] == Value::List(
            seq![Value::Str(x), Value::Str(x)],
        ),
{
    lemma_text(x);
    lemma_text(y);
    lemma_once_two(x, x);
    lemma_once_two(x, y);
}

proof fn lemma_once_two(x: Text, y: Text)
    ensures
        each_once(Value::List(seq![Value::Str(x), Value::Str(y)])) == Value::List(
            if x == y {
                seq![Value::Str(x)]
            } else {
                seq![Value::Str(x), Value::Str(y)]
            },
        ),
{
    hide(text_of);
    lemma_text(x);
    lemma_text(y);
    let v = Value::List(seq![Value::Str(x), Value::Str(y)]);
    let items = values_of(v);
    assert(items =~= seq![Value::Str(x), Value::Str(y)]);
    let new = |p: (int, Value)|
        forall|j: int| 0 <= j < p.0 ==> text_of(#[trigger] items[j]) != text_of(p.1);
    let (p, q) = ((0int, Value::Str(x)), (1int, Value::Str(y)));
    let all = Seq::new(items.len(), |i: int| (i, items[i]));
    assert(all =~= seq![p, q]);
    assert(new(p));
    assert(items[0] == Value::Str(x));
    assert(new(q) <==> x != y);
    reveal_with_fuel(Seq::filter, 3);
    assert(seq![p, q].drop_last() =~= seq![p]);
    assert(seq![p].drop_last() =~= Seq::<(int, Value)>::empty());
    assert(seq![p].filter(new) =~= seq![p]);
    let kept = all.filter(new);
    assert(kept =~= if x == y {
        seq![p]
    } else {
        seq![p, q]
    });
    assert(kept.map_values(|p: (int, Value)| p.1) =~= if x == y {
        seq![Value::Str(x)]
    } else {
        seq![Value::Str(x), Value::Str(y)]
    });
}

// ---- inputlookup
/// `inputlookup lab.csv` gives as many rows as the file has, in its order: a table of
/// another number is not allowed.
pub(in crate::spl) proof fn check_inputlookup_rows(
    s: Searched,
    of: plain::Stage,
    asks: plain::Inputlookup,
    before: Flow,
    after: Flow,
)
    requires
        of.options@.len() == 0,
        is_file(asks.name@),
        asks.terms is None,
        after.rows.len() != (s.env.references)(asks.name@).len(),
    ensures
        !inputlookup_command(s, of, Some(asks), true, before, after),
        inputlookup_command(s, of, Some(asks), false, before, after),
{
    hide(super::super::statistics::honest);
    hide(from_file);
    let rows = (s.env.references)(asks.name@);
    lemma_all_kept(rows, |row: Record| file_keeps(s, asks, file_row(row)));
}

proof fn lemma_all_kept(rows: Seq<Record>, keep: spec_fn(Record) -> bool)
    requires
        forall|row: Record| #[trigger] keep(row),
    ensures
        rows.filter(keep) == rows,
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_all_kept(rows.drop_last(), keep);
        assert(rows.drop_last().push(rows.last()) =~= rows);
    }
}

/// `inputlookup lab.csv where web1` is a box: Splunk keeps every row there. So is
/// `where TERM(web1)`.
pub(in crate::spl) proof fn check_inputlookup_words(of: plain::Asked)
    ensures
        of.asks is Word || of.asks is Directive || of.asks is Rows ==> !terms_said(of),
{
}

// ---- makeresults
/// `makeresults count=3` gives three rows, and not one; they have `_time` alone (Splunk:
/// `_time-now()` is 0).
pub(in crate::spl) proof fn check_makeresults(
    s: Searched,
    of: plain::Stage,
    before: Flow,
    after: Flow,
)
    requires
        made_count(of) == Some(3nat),
        super::super::rows::options_in(of, seq!["count"@]),
        makeresults_command(s, of, false, true, before, after),
    ensures
        after.rows.len() == 3,
        after.cols.closed,
        shown(after.rows[0]).len() > 0 ==> shown(after.rows[0])[0].0 == column_of("_time"@),
        !(at(after.rows[0], place_of(after.cols, "_time"@)) is Missing),
{
    hide(made_count);
    hide(shown);
    hide(at);
    let row = after.rows[0];
    let time = Value::Time(super::super::super::terms::to_second(s.now));
    assert(like(at(row, place_of(after.cols, "_time"@)), time));
    assert(text_of(Value::Missing) is None);
}

/// `makeresults | makeresults` and `makeresults format=csv data=…` are boxes.
pub(in crate::spl) proof fn check_makeresults_boxes(
    s: Searched,
    of: plain::Stage,
    before: Flow,
    after: Flow,
)
    ensures
        makeresults_command(s, of, false, false, before, after),
        makeresults_command(s, of, true, true, before, after),
{
}

// ---- The commands that write the rows
/// `collect index=summary`: "each after three rows → the three rows"; one row fewer, or
/// another row, is not allowed.
pub(in crate::spl) proof fn check_writes(
    s: Searched,
    of: plain::Stage,
    writes: plain::Writes,
    before: Flow,
    after: Flow,
)
    requires
        writes_said(of, writes),
    ensures
        writes_command(s, of, writes, false, before, before),
        after.rows.len() != before.rows.len() ==> !writes_command(
            s,
            of,
            writes,
            false,
            before,
            after,
        ),
        after.rows.len() > 0 && before.rows.len() > 0 && shown(after.rows[0]) != shown(
            before.rows[0],
        ) ==> !writes_command(s, of, writes, false, before, after),
{
    hide(writes_said);
    hide(shown);
}

/// `collect summary` is refused ("Invalid argument: 'summary'"): a box.
pub(in crate::spl) proof fn check_collect_argument(of: plain::Stage, writes: plain::Writes)
    requires
        of.name@ == "collect"@,
        writes.argument is Some,
    ensures
        !writes_said(of, writes),
{
    reveal_strlit("collect");
    reveal_strlit("outputlookup");
    reveal_strlit("outputcsv");
    reveal_strlit("sendemail");
    assert("collect"@.len() == 7 && "outputlookup"@.len() == 12);
    assert("outputcsv"@.len() == 9 && "sendemail"@.len() == 9);
}

// ---- A subsearch
/// A subsearch of 12000 rows gives a condition 10000 of them, and never more.
pub(in crate::spl) proof fn check_subsearch_most(s: Searched, of: plain::Pipeline)
    ensures
        subsearch_rows(s, of).len() <= 10000,
{
    hide(may_give);
}

/// Where Splunk may fail the subsearch of an `append`, it may fail the search (Splunk:
/// "append: fails inside").
pub(in crate::spl) proof fn check_append_stops(
    s: Searched,
    of: plain::Stage,
    p: plain::Pipeline,
    before: Flow,
)
    requires
        of.does == plain::Does::Append(Some(p)),
        super::super::pipeline_stops(s, p),
    ensures
        stops(s, of, false, before),
{
}

/// A `lookup` or a `join` may fail the search too: with a file that has no row (Splunk:
/// "Could not find the lookup table"), or with its subsearch. So may `sendemail`.
pub(in crate::spl) proof fn check_joined_stops(s: Searched, of: plain::Stage, before: Flow)
    ensures
        (of.does matches plain::Does::Lookup(Some(asks)) && (asks.name matches Some(file)
            && asks.keys@.len() > 0 && (s.env.references)(file@).len() == 0)) ==> stops(
            s,
            of,
            false,
            before,
        ),
        (of.does matches plain::Does::Join(Some(p), ..) && super::super::pipeline_stops(s, p))
            ==> stops(s, of, false, before),
        of.does is Writes && of.name@ == "sendemail"@ ==> stops(s, of, false, before),
{
    if let plain::Does::Lookup(Some(asks)) = of.does {
        if asks.name is Some && asks.keys@.len() > 0 && (s.env.references)(asks.name->0@).len()
            == 0 {
            assert(lacks(s, asks.name->0@, pair(asks.keys@[0]).0));
        }
    }
}

/// `bin _time span=1h` cuts the times, so the order of the rows is not by them (Splunk:
/// `multisearch` of an event of 00:20 and of events that `bin` puts at 00:00 gives those of
/// 00:50 and 01:00 first).
pub(in crate::spl) proof fn check_whole_times(
    of: plain::Stage,
    words: Vec<plain::Word>,
    span: super::super::statistics::Span,
)
    requires
        of.does == plain::Does::Bin(words),
        super::super::statistics::binned(of, words@) == Some(("_time"@, "_time"@, span)),
    ensures
        !whole_times(seq![of], 1),
        whole_times(seq![of], 0),
{
    hide(super::super::statistics::binned);
    assert(seq![of][0] == of);
}

/// Of 150 rows that match, a `lookup` finds 100 (Splunk: of 1500 too).
pub proof fn check_lookup_most(table: Seq<Record>, columns: Seq<Text>, held: Seq<Value>)
    ensures
        picks_of(held).map_values(
            |p: Seq<int>| table.filter(|row: Record| matches_pick(row, columns, held, p)),
        ).flatten().len() == 150 ==> found_rows(table, columns, held).len() == 100,
{
    hide(picks_of);
    hide(matches_pick);
}

} // verus!
