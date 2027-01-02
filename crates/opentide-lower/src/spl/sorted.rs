//! `sort`: the rows in the order of some fields, and the first of them.
//!
//! What is proved: the rows that `sort_command` allows, of a sort by fields that the search made
//! numbers or that are times ([`told_sort`]). Each field is one key, with its sign, and a row
//! without the field comes last.
//!
//! Left out, by name ([`told_sort`], [`counted`]):
//! - a field of which nothing is known but that it may be a text: `sort` goes by the number that a
//!   text starts with, or by the four of an address. [`mixed`](super::mixed) lowers it, and
//!   [`mixed_told`](super::mixed_told) says what is promised;
//! - a function around a field but `auto`, and a number that a `keep` cannot hold;
//! - rows where such a field has several values, which are one text to `sort`; where its number,
//!   written as a text and read again, is another or a whole number from 2^53, which Splunk compares
//!   as a double; and where its time is no whole second, which Splunk has as the nearest double.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table as Tuples, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{leading, read_number, split, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value, key, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::MissingKey;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{cell, lemma_one_twice, lemma_reads_itself};
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
#[cfg(verus_keep_ghost)]
use super::firsts::{keeps, lemma_first_told, lemma_reordered, upto};
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flows, is_row, keys_known, lemma_goes_on_itself, may_run,
    names, order_known, ways,
};
use super::headed::{count_of, limit_of, limited};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    blanks, field_of, first_rows, goes_down, in_order, is_hex, key_order, number_length,
    number_start, octets, option, options_in, picks, rearranged, rows_order, same_rows,
    sign_before, sort_count, sort_keys as sort_keys_said, sort_number, sort_text, sorts,
    text_order, whole,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command};
#[cfg(verus_keep_ghost)]
use super::meaning::{known_of, place_of, plain as as_splunk_has};
#[cfg(verus_keep_ghost)]
use super::mixed_order::key_in_reach;
#[cfg(verus_keep_ghost)]
use super::mixed_told::{lemma_told_keys_any, sort_in_reach, told_any_sort};
#[cfg(verus_keep_ghost)]
use super::pins::{field_json, lemma_held_keys};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Sort, SortKey, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{given, in_reach, reached, stage_said};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
#[cfg(verus_keep_ghost)]
use super::table::reads;
use super::table::{Kind, Running, Table};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Keys, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::stands as how_they_stand;

/// What `sort` keeps when it is given no number.
#[verus_verify]
pub(super) const MOST_SORTED: u32 = 10_000;

verus! {

// ---- What is said
/// Whether something is said of a key of a `sort`: it is read, and its field is known to hold
/// numbers or times.
pub(in crate::spl) open spec fn told_key(cols: Layout, of: Option<SortKey>) -> bool {
    of matches Some(k) && (k.how is None || (k.how matches Some(how) && how@ == "auto"@)) && {
        let kind = known_of(cols, k.name@).kind;
        kind is Num || kind is Time
    }
}

/// Whether something is said of each key.
pub(in crate::spl) open spec fn told_keys(cols: Layout, keys_of: Seq<Option<SortKey>>) -> bool {
    keys_of.len() > 0 && forall|i: int|
        0 <= i < keys_of.len() ==> told_key(cols, #[trigger] keys_of[i])
}

/// Whether something is said of a `sort`.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_sort(cols: Layout, of: Stage, sort: Sort) -> bool {
    &&& options_in(of, seq!["limit"@])
    &&& sort_count(of, sort) matches Some(n) && n <= u32::MAX
    &&& told_keys(cols, sort.keys@)
}

/// Whether a value is nothing, or one number or time that `sort` reads in its text as it is.
pub(in crate::spl) open spec fn counted(v: Value) -> bool {
    v is Missing || {
        &&& !(v is List)
        &&& v matches Value::Time(n) ==> n % 1_000_000_000 == 0
        &&& v matches Value::Int(n) ==> -0x20_0000_0000_0000 < n < 0x20_0000_0000_0000
        &&& as_text(as_splunk_has(v)) matches Some(t) && read_number(t) matches Some(x) && key(x)
            == key(as_splunk_has(v))
    }
}

/// Whether a row has such values in the fields that some keys name.
#[verifier::opaque]
pub(in crate::spl) open spec fn keys_in_reach(
    s: Searched,
    cols: Layout,
    keys_of: Seq<Option<SortKey>>,
    row: Record,
) -> bool {
    forall|i: int|
        0 <= i < keys_of.len() ==> (#[trigger] keys_of[i] matches Some(k) ==> counted(
            field_of(s, cols, row, k.name@),
        ))
}

// ---- A number as `sort` reads its text
/// A text that is a number starts with that number, has nothing after it, and is no address.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_number_text(t: Text)
    requires
        read_number(t) is Some,
    ensures
        number_start(t) == Some(t),
        sort_number(t) == Some((read_number(t)->0, true)),
        octets(t) is None,
{
    assert(blanks(t) == 0);
    assert(t.skip(0) =~= t);
    let body = unsigned(t);
    if is_hex(body) {
        assert(body.skip(1)[0] == body[1]);
        assert(leading(body.skip(1)) == 0);
        assert(leading(body) == 1);
        assert(body.skip(1)[0] != '.' && body.skip(1)[0] != 'e' && body.skip(1)[0] != 'E');
        assert(false);
    }
    assert(t.take(t.len() as int) =~= t);
    assert(number_length(t, t.len()) == t.len());
    let parts = split(t, "."@);
    if octets(t) is Some {
        reveal_strlit(".");
        assert("."@ =~= seq!['.']);
        assert(whole(parts[0]) is Some && whole(parts[1]) is Some);
        crate::called::lemma_find(t, '.', 0);
        let one = opentide_semantics::text::find(t, "."@, 0)->0 as int;
        let rest = t.skip(one + 1);
        assert(parts == seq![t.take(one)] + split(rest, "."@));
        assert(parts[0] == t.take(one));
        assert(parts[1] == split(rest, "."@)[0]);
        assert(split(rest, "."@).len() == 3);
        crate::called::lemma_find(rest, '.', 0);
        let two = opentide_semantics::text::find(rest, "."@, 0)->0 as int;
        assert(split(rest, "."@) == seq![rest.take(two)] + split(rest.skip(two + 1), "."@));
        assert(parts[1] == rest.take(two));
        super::expression::addresses::lemma_leading_cut(t, one);
        super::expression::addresses::lemma_leading_cut(rest, two);
        assert(leading(t) == one && leading(rest) == two);
        assert(t[0] == t.take(one)[0]);
        assert('0' <= t[0] && t[0] <= '9');
        assert(t.skip(one)[0] == '.');
        assert(t.skip(one).skip(1) =~= rest);
        assert(rest.skip(two)[0] == '.');
        assert(false);
    }
}

/// How two such values stand by one key.
pub(in crate::spl) proof fn lemma_one_key_order(a: Value, b: Value, down: bool, kind: Kind)
    requires
        counted(a),
        counted(b),
        one(a) == a,
        one(b) == b,
        kind is Num || kind is Time,
        a is Missing || super::meaning::is_of(kind, a),
        b is Missing || super::meaning::is_of(kind, b),
    ensures
        key(a) is Missing <==> a is Missing,
        key(b) is Missing <==> b is Missing,
        key_order(sort_text(a), sort_text(b), down) == one_stands(key(a), key(b), down),
{
    if !(a is Missing) {
        lemma_counted_text(a, kind);
    }
    if !(b is Missing) {
        lemma_counted_text(b, kind);
    }
    if !(a is Missing) && !(b is Missing) {
        let (s, t) = (sort_text(a)->0, sort_text(b)->0);
        lemma_number_text(s);
        lemma_number_text(t);
        assert(text_order(s, t) == opentide_semantics::value::keys(
            key(as_splunk_has(a)),
            key(as_splunk_has(b)),
        ));
        if kind is Time {
            let (n, m) = (a->Time_0, b->Time_0);
            crate::told::doubles::lemma_whole_seconds(n);
            crate::told::doubles::lemma_whole_seconds(m);
            let unit = opentide_semantics::value::two_to(1074);
            crate::told::doubles::lemma_two_to_above(1074);
            let (x, y) = (n / 1_000_000_000, m / 1_000_000_000);
            assert(x < y ==> x * unit < y * unit) by (nonlinear_arith)
                requires
                    unit > 0,
            ;
            assert(x > y ==> x * unit > y * unit) by (nonlinear_arith)
                requires
                    unit > 0,
            ;
        }
    }
}

/// The text that `sort` has of such a value.
proof fn lemma_counted_text(v: Value, kind: Kind)
    requires
        counted(v),
        !(v is Missing),
        one(v) == v,
        kind is Num || kind is Time,
        super::meaning::is_of(kind, v),
    ensures
        sort_text(v) is Some,
        sort_text(v) == as_text(as_splunk_has(v)),
        v matches Value::Time(n) ==> key(as_splunk_has(v)) == key(
            opentide_semantics::number::real_value(n, 1_000_000_000),
        ),
{
}

// ---- The keys
/// The columns that the fields of some keys are in.
pub(in crate::spl) open spec fn places(cols: Layout, by: Seq<(Text, bool)>) -> Seq<Text> {
    by.map_values(|k: (Text, bool)| place_of(cols, k.0))
}

/// Whether the terms of an order read the fields of these keys, one for one.
pub(in crate::spl) open spec fn keys_read(
    cols: Layout,
    keys: Seq<(Term, bool)>,
    by: Seq<(Text, bool)>,
) -> bool {
    &&& keys.len() == by.len()
    &&& forall|k: int| 0 <= k < by.len() ==> (#[trigger] keys[k]).1 == by[k].1
    &&& forall|k: int|
        0 <= k < by.len() ==> reads((#[trigger] keys[k]).0, place_of(cols, by[k].0))
            && keys[k].0.formal() == field_json(place_of(cols, by[k].0))
}

/// The values of these keys on each row.
pub(in crate::spl) open spec fn read_at(cols: Layout, by: Seq<(Text, bool)>) -> spec_fn(
    Ground,
    Record,
) -> Seq<Value> {
    |g: Ground, row: Record| Seq::new(by.len(), |k: int| one(cell(row, places(cols, by)[k])))
}

/// They are known of each row.
pub(in crate::spl) proof fn lemma_keys_read(
    me: Lowering,
    cols: Layout,
    keys: Seq<(Term, bool)>,
    by: Seq<(Text, bool)>,
)
    requires
        keys_read(cols, keys, by),
    ensures
        keys_known(names(me), keys, read_at(cols, by)),
{
    let at = places(cols, by);
    let values = read_at(cols, by);
    assert forall|k: int| 0 <= k < keys.len() implies reads((#[trigger] keys[k]).0, at[k])
        && keys[k].0.formal() == field_json(at[k]) by {
        assert(at[k] == place_of(cols, by[k].0));
    }
    assert forall|g: Ground, row: Record| #[trigger]
        values(g, row) == Seq::new(keys.len(), |k: int| one(cell(row, at[k]))) by {
        assert(values(g, row) =~= Seq::new(keys.len(), |k: int| one(cell(row, at[k]))));
    }
    lemma_held_keys(names(me), keys, at, values);
}

/// How two keys stand where a missing one comes last.
pub(in crate::spl) open spec fn one_stands(
    a: opentide_semantics::value::Key,
    b: opentide_semantics::value::Key,
    down: bool,
) -> Order {
    match (a is Missing, b is Missing) {
        (true, true) => Order::Tied,
        (true, false) => Order::After,
        (false, true) => Order::Before,
        (false, false) => if down {
            opentide_semantics::value::turned(opentide_semantics::value::keys(a, b))
        } else {
            opentide_semantics::value::keys(a, b)
        },
    }
}

/// Two rows stand by the key at a place as `sort` says.
#[verifier::spinoff_prover]
proof fn lemma_at_one_key(
    g: Ground,
    me: Lowering,
    cols: Layout,
    items: Seq<Option<SortKey>>,
    turned_round: bool,
    i: int,
    a: Record,
    b: Record,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        told_keys(cols, items),
        0 <= i < items.len(),
        is_row(g, me.whole(), cols, a),
        is_row(g, me.whole(), cols, b),
        keys_in_reach(asks_of(g, me.whole()), cols, items, a),
        keys_in_reach(asks_of(g, me.whole()), cols, items, b),
    ensures
        ({
            let by = sort_keys_said(items, turned_round)->0;
            let s = asks_of(g, me.whole());
            let (x, y) = (read_at(cols, by)(g, a), read_at(cols, by)(g, b));
            &&& by.len() == items.len()
            &&& x.len() == by.len() && y.len() == by.len()
            &&& one_stands(key(x[i]), key(y[i]), by[i].1) == key_order(
                sort_text(field_of(s, cols, a, by[i].0)),
                sort_text(field_of(s, cols, b, by[i].0)),
                by[i].1,
            )
        }),
{
    hide(is_row);
    hide(key_order);
    hide(sort_text);
    hide(counted);
    let by = sort_keys_said(items, turned_round)->0;
    let s = asks_of(g, me.whole());
    assert(told_key(cols, items[i]));
    let name = items[i]->0.name@;
    assert(by[i].0 == name);
    let kind = known_of(cols, name).kind;
    let (v, u) = (field_of(s, cols, a, name), field_of(s, cols, b, name));
    assert(counted(v) && counted(u)) by {
        reveal(keys_in_reach);
    }
    lemma_field_known(g, me.whole(), cols, a, name);
    lemma_field_known(g, me.whole(), cols, b, name);
    assert(!(v is List) && !(u is List)) by {
        reveal(counted);
    }
    lemma_one_key_order(v, u, by[i].1, kind);
    assert(places(cols, by)[i] == place_of(cols, name));
}

/// Two rows stand by the first `n` keys as `sort` says.
#[verifier::spinoff_prover]
proof fn lemma_as_sort_says(
    g: Ground,
    me: Lowering,
    cols: Layout,
    items: Seq<Option<SortKey>>,
    turned_round: bool,
    keys: Seq<(Term, bool)>,
    n: nat,
    a: Record,
    b: Record,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        told_keys(cols, items),
        n <= items.len(),
        keys_read(cols, keys, sort_keys_said(items, turned_round)->0),
        is_row(g, me.whole(), cols, a),
        is_row(g, me.whole(), cols, b),
        keys_in_reach(asks_of(g, me.whole()), cols, items, a),
        keys_in_reach(asks_of(g, me.whole()), cols, items, b),
    ensures
        how_they_stand(
            ways(keys),
            as_keys(read_at(cols, sort_keys_said(items, turned_round)->0)(g, a)),
            as_keys(read_at(cols, sort_keys_said(items, turned_round)->0)(g, b)),
            n,
        ) == rows_order(
            asks_of(g, me.whole()),
            cols,
            sort_keys_said(items, turned_round)->0,
            n,
            a,
            b,
        ),
    decreases n,
{
    hide(is_row);
    hide(key_order);
    hide(sort_text);
    hide(field_of);
    hide(told_keys);
    hide(sort_keys_said);
    hide(read_at);
    let by = sort_keys_said(items, turned_round)->0;
    if n > 0 {
        let i = n - 1;
        lemma_at_one_key(g, me, cols, items, turned_round, i, a, b);
        lemma_as_sort_says(g, me, cols, items, turned_round, keys, i as nat, a, b);
        assert(keys[i].1 == by[i].1);
        let (x, y) = (read_at(cols, by)(g, a), read_at(cols, by)(g, b));
        assert(as_keys(x)[i] == key(x[i]) && as_keys(y)[i] == key(y[i]));
    }
}

/// What a field holds is what its column does, of the kind that is known.
pub(in crate::spl) proof fn lemma_field_known(
    g: Ground,
    of: Whole,
    cols: Layout,
    row: Record,
    name: Text,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        field_of(asks_of(g, of), cols, row, name) == one(cell(row, place_of(cols, name))),
        one(field_of(asks_of(g, of), cols, row, name)) == field_of(asks_of(g, of), cols, row, name),
        ({
            let v = field_of(asks_of(g, of), cols, row, name);
            v is Missing || v is List || super::meaning::is_of(known_of(cols, name).kind, v)
        }),
{
    lemma_field_cell(asks_of(g, of), cols, row, name);
    super::renamed::lemma_known_held(g, of, cols, row, name);
    let v = one(cell(row, place_of(cols, name)));
    if !(v is Missing) && !(v is List) {
        assert(opentide_semantics::value::listed(v)[0] == v);
    }
}

// ---- The rows
/// The rows of a table in one order are those of another, put in the order of these keys.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_sorts(
    g: Ground,
    me: Lowering,
    cols: Layout,
    items: Seq<Option<SortKey>>,
    turned_round: bool,
    keys: Seq<(Term, bool)>,
    rows: Tuples,
    was: Seq<int>,
    found: Seq<int>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        told_keys(cols, items),
        keys_read(cols, keys, sort_keys_said(items, turned_round)->0),
        forall|i: int|
            0 <= i < rows.len() ==> is_row(g, me.whole(), cols, (#[trigger] rows[i]).row)
                && keys_in_reach(asks_of(g, me.whole()), cols, items, rows[i].row),
        is_order(was, rows.len()),
        is_order(found, rows.len()),
        crate::told::rows::is_sorted(
            rows,
            found,
            ways(keys),
            |row: Record| read_at(cols, sort_keys_said(items, turned_round)->0)(g, row),
        ),
    ensures
        sorts(
            asks_of(g, me.whole()),
            cols,
            sort_keys_said(items, turned_round)->0,
            flow_in(cols, rows, was).rows,
            flow_in(cols, rows, found).rows,
        ),
{
    hide(is_row);
    hide(how_they_stand);
    hide(rows_order);
    let by = sort_keys_said(items, turned_round)->0;
    let (from, to) = (flow_in(cols, rows, was).rows, flow_in(cols, rows, found).rows);
    let s = asks_of(g, me.whole());
    assert(by.len() == items.len());
    assert(rearranged(cols, from, to)) by {
        let at = found.map_values(|i: int| was.index_of(i));
        assert forall|i: int| 0 <= i < at.len() implies 0 <= #[trigger] at[i] < was.len()
            && was[at[i]] == found[i] by {
            crate::told::arranged::lemma_order_has(was, rows.len(), found[i]);
        }
        assert forall|i: int, j: int| 0 <= i < at.len() && 0 <= j < at.len() && i != j implies at[i]
            != at[j] by {
            assert(was[at[i]] == found[i] && was[at[j]] == found[j]);
        }
        assert(picks(cols, from, to, at));
    }
    assert(in_order(s, cols, by, to)) by {
        assert forall|i: int, j: int| 0 <= i < j < to.len() implies !(rows_order(
            s,
            cols,
            by,
            by.len(),
            #[trigger] to[i],
            #[trigger] to[j],
        ) is After) by {
            let (a, b) = (rows[found[i]].row, rows[found[j]].row);
            assert(to[i] == a && to[j] == b);
            lemma_as_sort_says(g, me, cols, items, turned_round, keys, by.len(), a, b);
        }
    }
}

} // verus!

// ---- The code
/// The keys of a sort. None where a field may be a text, which [`mixed`](super::mixed) puts in order.
#[verus_spec(r =>
    ensures
        told_keys(cols_of(*table), items@) ==> (r matches Some(keys) && keys_read(
            cols_of(*table),
            keys@,
            sort_keys_said(items@, turned)->0,
        )),
        r is Some ==> told_keys(cols_of(*table), items@),
)]
pub(super) fn sort_keys(
    items: &[Option<SortKey>],
    turned: bool,
    table: &Table,
) -> Option<Vec<(Term, bool)>> {
    let mut keys: Vec<(Term, bool)> = Vec::new();
    // `- a b` is descending by both, and `-a b` by the first alone.
    let mut held = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            held == sign_before(items@, i - 1),
            keys@.len() == i,
            forall|k: int| 0 <= k < i ==> told_key(cols_of(*table), #[trigger] items@[k]),
            told_keys(cols_of(*table), items@) ==> {
                let by = sort_keys_said(items@, turned)->0;
                &&& keys@.len() == i
                &&& forall|k: int| 0 <= k < i ==> (#[trigger] keys@[k]).1 == by[k].1
                &&& forall|k: int|
                    0 <= k < i ==> reads(
                        (#[trigger] keys@[k]).0,
                        place_of(cols_of(*table), by[k].0),
                    ) && keys@[k].0.formal() == field_json(place_of(cols_of(*table), by[k].0))
            },
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        proof! {
            if told_keys(cols_of(*table), items@) {
                assert(told_key(cols_of(*table), items@[i as int]));
            }
        }
        let Some(item) = &items[i] else {
            return None;
        };
        let down = match item.sign {
            Some(down) => down,
            None => held,
        };
        if item.apart && item.sign.is_some() {
            held = down;
        }
        let down = down != turned;
        let auto = match &item.how {
            Some(how) => how.as_str() == "auto",
            None => true,
        };
        let name = item.name.as_str();
        let known = table.column(name);
        if auto && matches!(known.kind, Kind::Num | Kind::Time) {
            keys.push((table.read(name), down));
        } else {
            return None;
        }
        i += 1;
    }
    if keys.is_empty() {
        return None;
    }
    Some(keys)
}

/// `sort`: the running order, and the first 10000 rows, or as many as it says; 0 is all. The flag
/// says whether the module has no stage of it: an order is written in the stage that reads it.
#[verus_spec(r =>
    ensures
        match r {
            Ok((to, _)) => (forall|me: Lowering| #[trigger] carries(me, table, me, to)) && forall|me: Lowering, first: bool| #![trigger stage_said(me, table, me, to, *of, first)]
                of.does == Does::Sort(*sort) ==> stage_said(me, table, me, to, *of, first),
            Err(from) => from == table && !told_sort(cols_of(table), *of, *sort),
        },
)]
pub(super) fn sorted(
    profile: &Profile,
    of: &Stage,
    sort: &Sort,
    table: Table,
) -> Result<(Table, bool), Table> {
    proof! { reveal(told_sort); }
    // `limit` wins over a number that stands by itself, wherever they are.
    let Some(limit) = limit_of(of) else {
        return Err(table);
    };
    let number = match (limit, &sort.number) {
        (Some(limit), _) => Some(limit),
        (None, Some(number)) => Some(number.as_str()),
        (None, None) => None,
    };
    let (n, stated) = match number {
        None => (MOST_SORTED, false),
        Some(number) => match count_of(number) {
            Some(n) => (n, true),
            None => return Err(table),
        },
    };
    let Some(keys) = sort_keys(sort.keys.as_slice(), sort.turned, &table) else {
        return Err(table);
    };
    proof_decl! { let ghost (from, by) = (table, keys@); }
    let table = Table {
        order: Running::By(keys),
        ..table
    };
    if n == 0 {
        proof! {
            assert forall|me: Lowering| #[trigger] carries(me, from, me, table) by {
                super::stopped::lemma_carries_placed(me, from, table);
            }
            assert forall|me: Lowering, first: bool| #![trigger stage_said(me, from, me, table, *of, first)]
                of.does == Does::Sort(*sort) implies stage_said(me, from, me, table, *of, first) by {
                if told_any_sort(cols_of(from), *of, *sort) {
                    lemma_told_keys_any(cols_of(from), *of, *sort);
                    lemma_sorted_all(me, from, table, *of, first, *sort, by);
                } else {
                    lemma_goes_on_itself(me);
                }
            }
        }
        return Ok((table, true));
    }
    proof_decl! { let ghost mid = table; }
    let order = table.running(profile);
    let limit = limited(n, stated);
    proof_decl! { let ghost (said, most) = (order.formal(), limit.formal()); }
    let to = Table {
        plan: table.plan.keep(limit, Keys::None, order),
        ..table
    };
    proof! {
        let none = Seq::<formal::Json>::empty();
        let start = seq![("input"@, from.plan.formal()), ("n"@, most), ("per"@, formal::Json::List(none))];
        assert(start + Seq::<(Text, formal::Json)>::empty() =~= start);
        assert(crate::made::each(Seq::<Term>::empty()) == formal::Json::List(none)) by {
            assert(crate::made::each(Seq::<Term>::empty())->List_0 =~= none);
        }
        assert(keeps(to.plan.formal(), from.plan.formal(), n as nat, none, MissingKey::Drop, by)) by {
            assert(super::firsts::counts(most, n as nat) && super::table::runs_by(said, by));
        }
        let fields = start + seq![("order"@, said)];
        reveal_strlit("node");
        reveal_strlit("input");
        reveal_strlit("n");
        reveal_strlit("per");
        reveal_strlit("order");
        assert("node"@.len() == 4 && "input"@.len() == 5 && "n"@.len() == 1 && "per"@.len() == 3 && "order"@[0] == 'o' && "order"@.len() == 5 && "input"@[0] == 'i');
        assert forall|me: Lowering| #[trigger] carries(me, from, me, to) by {
            lemma_goes_on_itself(me);
            super::stopped::lemma_carries_first(me, from, me, to, fields);
        }
        assert forall|me: Lowering, first: bool| #![trigger stage_said(me, from, me, to, *of, first)]
            of.does == Does::Sort(*sort) implies stage_said(me, from, me, to, *of, first) by {
            if told_any_sort(cols_of(from), *of, *sort) {
                lemma_told_keys_any(cols_of(from), *of, *sort);
                lemma_sorted_first(me, from, mid, to, *of, first, *sort, by, n as nat);
            } else {
                lemma_goes_on_itself(me);
            }
        }
    }
    Ok((to, false))
}

verus! {

/// Whether each of these rows is one of those.
pub(in crate::spl) open spec fn all_from(from: Seq<Record>, rows: Seq<Record>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> from.contains(#[trigger] rows[i])
}

/// The tables that the rows of an allowed one make when they are sorted.
pub(in crate::spl) open spec fn in_that_order(
    me: Lowering,
    cols: Layout,
    by: Seq<(Text, bool)>,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        f.cols == cols && exists|before: Flow| #[trigger]
            may(g, before) && before.cols == cols && sorts(
                asks_of(g, me.whole()),
                cols,
                by,
                before.rows,
                f.rows,
            ) && all_from(before.rows, f.rows)
}

/// The rows of a table read in the order of some keys.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_sorted_flow(
    me: Lowering,
    from: Table,
    items: Seq<Option<SortKey>>,
    turned_round: bool,
    keys: Seq<(Term, bool)>,
    order: Running,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        order matches Running::By(all) && all@ == keys,
        told_keys(cols_of(from), items),
        keys_read(cols_of(from), keys, sort_keys_said(items, turned_round)->0),
        forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && f.cols == cols_of(from) && 0 <= i < f.rows.len() ==> keys_in_reach(
                asks_of(g, me.whole()),
                cols_of(from),
                items,
                f.rows[i],
            ),
    ensures
        me.elements() == Map::<Text, Text>::empty(),
        order_known(
            names(me),
            order,
            read_at(cols_of(from), sort_keys_said(items, turned_round)->0),
        ),
        table_of(
            from.plan.formal(),
            names(me),
            as_told(
                me.whole(),
                cols_of(from),
                order,
                read_at(cols_of(from), sort_keys_said(items, turned_round)->0),
                in_that_order(me, cols_of(from), sort_keys_said(items, turned_round)->0, may),
            ),
        ),
{
    reveal(flows);
    let (of, cols, all) = (me.whole(), cols_of(from), names(me));
    let by = sort_keys_said(items, turned_round)->0;
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(of, cols, from.order, values, may),
        );
    let next = read_at(cols, by);
    let more = in_that_order(me, cols, by, may);
    lemma_keys_read(me, cols, keys, by);
    assert forall|g: Ground, rows: Tuples, was: Seq<int>, found: Seq<int>|
        #![trigger may(g, flow_in(cols, rows, was)), may_run(g, order, next, rows, found)]
        (forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row))
            && is_order(was, rows.len()) && may(g, flow_in(cols, rows, was)) && may_run(
            g,
            order,
            next,
            rows,
            found,
        ) implies more(g, flow_in(cols, rows, found)) by {
        let f = flow_in(cols, rows, was);
        assert forall|i: int| 0 <= i < rows.len() implies is_row(
            g,
            me.whole(),
            cols,
            (#[trigger] rows[i]).row,
        ) && keys_in_reach(asks_of(g, me.whole()), cols, items, rows[i].row) by {
            crate::told::arranged::lemma_order_has(was, rows.len(), i);
            let k = choose|k: int| 0 <= k < was.len() && was[k] == i;
            assert(f.rows[k] == rows[i].row);
        }
        lemma_sorts(g, me, cols, items, turned_round, keys, rows, was, found);
        let r = flow_in(cols, rows, found);
        assert forall|i: int| 0 <= i < r.rows.len() implies f.rows.contains(
            #[trigger] r.rows[i],
        ) by {
            crate::told::arranged::lemma_order_has(was, rows.len(), found[i]);
            let k = choose|k: int| 0 <= k < was.len() && was[k] == found[i];
            assert(f.rows[k] == r.rows[i]);
        }
    }
    lemma_reordered(all, of, cols, from.plan.formal(), from.order, values, may, order, next, more);
}

/// `sort 0`: all the rows, in the order that a later stage reads.
#[verifier::spinoff_prover]
proof fn lemma_sorted_all(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    sort: Sort,
    keys: Seq<(Term, bool)>,
)
    requires
        of.does == Does::Sort(sort),
        told_sort(cols_of(from), of, sort),
        sort_count(of, sort) == Some(0nat),
        keys_read(cols_of(from), keys, sort_keys_said(sort.keys@, sort.turned)->0),
        to == (Table { order: to.order, ..from }),
        to.order matches Running::By(all) && all@ == keys,
    ensures
        stage_said(me, from, me, to, of, first),
{
    reveal(told_sort);
    lemma_goes_on_itself(me);
    let (whole, cols) = (me.whole(), cols_of(from));
    let by = sort_keys_said(sort.keys@, sort.turned)->0;
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, from, may) && reached(whole, cols, of, may) implies flows(
        me,
        to,
        given(whole, of, first, may),
    ) by {
        let more = given(whole, of, first, may);
        lemma_keys_reached(me, cols, of, sort, may);
        lemma_sorted_flow(me, from, sort.keys@, sort.turned, keys, to.order, may);
        let mid = in_that_order(me, cols, by, may);
        let values = read_at(cols, by);
        assert forall|g: Ground, f: Flow| #[trigger] mid(g, f) implies more(g, f) by {
            let before = choose|before: Flow| #[trigger]
                may(g, before) && before.cols == cols && sorts(
                    asks_of(g, whole),
                    cols,
                    by,
                    before.rows,
                    f.rows,
                );
            lemma_sort_command(asks_of(g, whole), of, first, sort, before, f, f.rows, 0);
        }
        reveal(flows);
        crate::told::plans::lemma_table_less(
            from.plan.formal(),
            names(me),
            as_told(whole, cols, to.order, values, mid),
            as_told(whole, cols, to.order, values, more),
        );
    }
}

/// `sort`: the first rows in that order.
#[verifier::spinoff_prover]
proof fn lemma_sorted_first(
    me: Lowering,
    from: Table,
    mid: Table,
    to: Table,
    of: Stage,
    first: bool,
    sort: Sort,
    keys: Seq<(Term, bool)>,
    n: nat,
)
    requires
        of.does == Does::Sort(sort),
        told_sort(cols_of(from), of, sort),
        sort_count(of, sort) == Some(n),
        n > 0,
        keys_read(cols_of(from), keys, sort_keys_said(sort.keys@, sort.turned)->0),
        mid == (Table { order: mid.order, ..from }),
        mid.order matches Running::By(all) && all@ == keys,
        to == (Table { plan: to.plan, ..mid }),
        keeps(to.plan.formal(), from.plan.formal(), n, Seq::empty(), MissingKey::Drop, keys),
    ensures
        stage_said(me, from, me, to, of, first),
{
    reveal(told_sort);
    lemma_goes_on_itself(me);
    let (whole, cols) = (me.whole(), cols_of(from));
    let by = sort_keys_said(sort.keys@, sort.turned)->0;
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, from, may) && reached(whole, cols, of, may) implies flows(
        me,
        to,
        given(whole, of, first, may),
    ) by {
        let more = given(whole, of, first, may);
        lemma_keys_reached(me, cols, of, sort, may);
        lemma_sorted_flow(me, from, sort.keys@, sort.turned, keys, mid.order, may);
        let sorted = in_that_order(me, cols, by, may);
        let values = read_at(cols, by);
        assert forall|g: Ground, f: Flow| #[trigger] sorted(g, f) && f.cols == cols implies more(
            g,
            Flow { rows: upto(f.rows, n), cols },
        ) by {
            let before = choose|before: Flow| #[trigger]
                may(g, before) && before.cols == cols && sorts(
                    asks_of(g, whole),
                    cols,
                    by,
                    before.rows,
                    f.rows,
                );
            let after = Flow { rows: upto(f.rows, n), cols };
            assert(upto(f.rows, n) =~= first_rows(f.rows, n));
            lemma_sort_command(asks_of(g, whole), of, first, sort, before, after, f.rows, n);
        }
        lemma_first_told(
            names(me),
            whole,
            cols,
            from.plan.formal(),
            to.plan.formal(),
            n,
            MissingKey::Drop,
            mid.order,
            values,
            sorted,
            more,
        );
        reveal(flows);
    }
}

/// What a `sort` gives.
proof fn lemma_sort_command(
    s: Searched,
    of: Stage,
    first: bool,
    sort: Sort,
    before: Flow,
    after: Flow,
    all: Seq<Record>,
    n: nat,
)
    requires
        of.does == Does::Sort(sort),
        told_sort(before.cols, of, sort),
        sort_count(of, sort) == Some(n),
        after.cols == before.cols,
        after.rows == first_rows(all, n),
        sorts(s, before.cols, sort_keys_said(sort.keys@, sort.turned)->0, before.rows, all),
    ensures
        command(s, of, first, before, after),
{
    reveal(told_sort);
    assert(told_keys(before.cols, sort.keys@));
    assert forall|i: int| 0 <= i < sort.keys@.len() implies told_key(
        before.cols,
        #[trigger] sort.keys@[i],
    ) by {}
    assert(sort_keys_said(sort.keys@, sort.turned) is Some);
    assert(same_rows(after.cols, after.rows, first_rows(all, n)));
}

/// What a `sort` asks of each row.
proof fn lemma_keys_reached(
    me: Lowering,
    cols: Layout,
    of: Stage,
    sort: Sort,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Sort(sort),
        told_keys(cols, sort.keys@),
        reached(me.whole(), cols, of, may),
    ensures
        forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && f.cols == cols && 0 <= i < f.rows.len() ==> keys_in_reach(
                asks_of(g, me.whole()),
                cols,
                sort.keys@,
                f.rows[i],
            ),
{
    assert forall|g: Ground, f: Flow, i: int|
        #![trigger may(g, f), f.rows[i]]
        may(g, f) && f.cols == cols && 0 <= i < f.rows.len() implies keys_in_reach(
        asks_of(g, me.whole()),
        cols,
        sort.keys@,
        f.rows[i],
    ) by {
        let s = asks_of(g, me.whole());
        assert(in_reach(s, cols, of, f.rows[i]));
        reveal(sort_in_reach);
        reveal(keys_in_reach);
        let by = sort_keys_said(sort.keys@, sort.turned)->0;
        assert forall|k: int| 0 <= k < sort.keys@.len() implies (
        #[trigger] sort.keys@[k] matches Some(key) ==> counted(
            field_of(s, cols, f.rows[i], key.name@),
        )) by {
            assert(told_key(cols, sort.keys@[k]));
            assert(by[k].0 == sort.keys@[k]->0.name@);
            assert(key_in_reach(s, cols, f.rows[i], by[k].0));
        }
    }
}

} // verus!
