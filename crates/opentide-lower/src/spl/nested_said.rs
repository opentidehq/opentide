//! What [`super::nested`] asks of the rows of a subsearch is what the meaning says of them: one
//! of the first 10,000 rows has a term, and every term that it has holds of the row
//! ([`lemma_some_row`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, as_map};
use opentide_semantics::json::as_text;
use opentide_semantics::meaning::{World, visible};
use opentide_semantics::test::in_network;
use opentide_semantics::text::fold;
use opentide_semantics::value::{Record, Text, Value, in_order, listed, one, own};
use opentide_semantics::words::Case;
use vstd::prelude::*;

use super::Lowering;
use super::cells::{cell, is_plain_row, lemma_column_of, lemma_reads_itself};
use super::compared::{
    glob_same, lemma_any_text, lemma_no_address, lemma_no_wild, lemma_pattern_no_network,
    lemma_placed, lemma_seen, lemma_settled, scalar, seen, settled,
};
use super::flows::{asks_of, cols_of, flows, is_row, lemma_declared, names, rows_in};
use super::held::{asked_of, laid_out, lemma_a_row_fits};
use super::meaning::stages::rows::internal;
use super::meaning::stages::{Flow, Searched, on_row};
use super::meaning::{
    Layout, On, column_of, field as field_of, known_of, may_have, plain as as_splunk_has, terms,
};
use super::nested::{
    answers, asked_rows, asks_rows_of, first_found, like, meets, one_row, row_meets, settles,
    single, within,
};
use super::plain;
use super::table::Table;
use crate::form::Predicate;
use crate::glob;
use crate::told::plans::{Ground, ground, has_plans};
use crate::told::{there, true_when};

verus! {

// ---- One value
/// Whether the text of a value has a `/` only if the value is a text.
pub(in crate::spl) open spec fn slash_in_text(x: Value) -> bool {
    x is Str || !as_text(x)->0.contains('/')
}

/// A text with the length of a prefix has a `/`.
proof fn lemma_network_slash(t: Text)
    requires
        terms::is_network(t),
    ensures
        t.contains('/'),
{
    lemma_placed(t, '/');
}

/// One value of a field is asked as the meaning asks it.
proof fn lemma_one_value(y: Value, v: Value, x: Value, t: Text)
    requires
        y == as_splunk_has(v),
        as_text(x) == Some(t),
        slash_in_text(x),
    ensures
        terms::one_is(v, t, true) == (glob_same(y, t) || t.contains('/') && in_network(
            y,
            x,
        ) is True),
{
    assert(terms::text_of(v) == as_text(y));
    if x is Str {
        assert(x == Value::Str(t));
    }
    if let Some(s) = as_text(y) {
        let text = Value::Str(s);
        assert(one(text) == text);
        assert(listed(text) =~= seq![text]);
        assert(listed(text)[0] == text);
        assert(glob::is_like(text, terms::starred(t), Case::Ascii) == glob_same(y, t));
    }
    if terms::is_network(t) {
        lemma_network_slash(t);
        if t.contains('*') {
            lemma_pattern_no_network(t);
        }
        if let Some(s) = as_text(y) {
            lemma_no_wild(fold(Case::Ascii, s), t);
        }
    } else if t.contains('/') {
        lemma_no_address(y, t);
    }
}

/// A field meets a value as `field="value"` says.
pub(in crate::spl) proof fn lemma_meets(on: On, name: Text, x: Value, t: Text)
    requires
        settled(on, name),
        scalar(x),
        as_text(x) == Some(t),
        slash_in_text(x),
    ensures
        meets(seen(on, name), x) == terms::equals(on, name, t, true),
{
    lemma_seen(on, name);
    let v = field_of(on, name);
    let u = seen(on, name);
    let (all, has) = (listed(one(v)), listed(one(u)));
    if t == seq!['*'] {
        assert(!t.contains('/'));
        if there(u) {
            lemma_any_text(u);
        }
        if like(u, t) {
            let i = choose|i: int| 0 <= i < has.len() && glob_same(#[trigger] has[i], t);
            if u is Missing {
                assert(has =~= seq![u]);
            }
            if u == Value::List(Seq::empty()) {
                assert(has =~= Seq::empty());
            }
        }
    } else {
        let so = |x: Value| terms::one_is(x, t, true);
        assert forall|i: int| 0 <= i < all.len() implies so(all[i]) == (glob_same(
            #[trigger] has[i],
            t,
        ) || t.contains('/') && in_network(has[i], x) is True) by {
            lemma_one_value(has[i], all[i], x, t);
        }
        if terms::some_value(v, so) {
            let i = choose|i: int| 0 <= i < all.len() && so(#[trigger] all[i]);
            assert(has[i] == as_splunk_has(all[i]));
        }
        if like(u, t) {
            let i = choose|i: int| 0 <= i < has.len() && glob_same(#[trigger] has[i], t);
            assert(so(all[i]));
        }
        if t.contains('/') && within(u, x) {
            let i = choose|i: int| 0 <= i < has.len() && in_network(#[trigger] has[i], x) is True;
            assert(so(all[i]));
        }
    }
}

// ---- One row
/// A column of a row in order stands under its name.
proof fn lemma_stands(row: Record, i: int)
    requires
        in_order(row),
        0 <= i < row.len(),
    ensures
        as_map(row).contains_key(row[i].0),
        as_map(row)[row[i].0] == row[i].1,
    decreases row.len(),
{
    if i < row.len() - 1 {
        let rest = row.drop_last();
        assert(in_order(rest));
        lemma_stands(rest, i);
        assert(rest[i] == row[i]);
        opentide_semantics::records::lemma_texts(row[i].0, row.last().0);
        assert(row[row.len() - 1] == row.last());
    }
}

/// What stands under a name is a column of the row.
proof fn lemma_column_there(row: Record, n: Text) -> (i: int)
    requires
        as_map(row).contains_key(n),
    ensures
        0 <= i < row.len() && row[i] == (n, as_map(row)[n]),
    decreases row.len(),
{
    if row.last().0 == n {
        row.len() - 1
    } else {
        let i = lemma_column_there(row.drop_last(), n);
        assert(row.drop_last()[i] == row[i]);
        i
    }
}

/// What a filter keeps.
proof fn lemma_kept(of: Record, f: spec_fn((Text, Value)) -> bool, c: (Text, Value))
    ensures
        of.filter(f).contains(c) <==> of.contains(c) && f(c),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let (rest, last) = (of.drop_last(), of.last());
        lemma_kept(rest, f, c);
        assert(of =~= rest.push(last));
        let had = rest.filter(f);
        if had.contains(c) {
            let i = choose|i: int| 0 <= i < had.len() && had[i] == c;
            assert(had.push(last)[i] == c);
        }
        if rest.contains(c) {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == c;
            assert(of[i] == c);
        }
        assert(of[of.len() - 1] == last);
        assert(had.push(last)[had.len() as int] == last);
    }
}

/// The terms of a row.
spec fn terms_of(row: Record) -> Record {
    visible(row).filter(|c: (Text, Value)| terms::makes_term(c))
}

/// Which columns make a term.
spec fn is_term(row: Record, c: (Text, Value)) -> bool {
    !own(c.0) && !(c.1 is Missing) && terms::makes_term(c) && row.contains(c)
}

proof fn lemma_terms(row: Record)
    ensures
        forall|c: (Text, Value)| #[trigger] terms_of(row).contains(c) <==> is_term(row, c),
{
    let seen = |c: (Text, Value)| !own(c.0) && !(c.1 is Missing);
    let makes = |c: (Text, Value)| terms::makes_term(c);
    assert(visible(row) == row.filter(seen));
    assert forall|c: (Text, Value)| #[trigger] terms_of(row).contains(c) <==> is_term(row, c) by {
        lemma_kept(row, seen, c);
        lemma_kept(visible(row), makes, c);
    }
}

/// Whether the names are those of the columns that a search knows, without its own.
pub(in crate::spl) open spec fn asks_all(cols: Layout, all: Seq<Text>) -> bool {
    &&& cols.closed
    &&& cols.elements == Map::<Text, Text>::empty()
    &&& forall|name: Text| #[trigger]
        all.contains(name) <==> cols.known.contains_key(name) && !internal(name)
}

/// What a field of a row of the subsearch is.
proof fn lemma_field_cell(sub: On, name: Text)
    requires
        is_plain_row(sub.row),
        sub.cols.elements == Map::<Text, Text>::empty(),
        !internal(name),
    ensures
        field_of(sub, name) == one(cell(sub.row, column_of(name))),
{
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert("_time"@[0] == '_' && "_indextime"@[0] == '_');
    lemma_reads_itself(sub.row, column_of(name));
}

/// A column makes a term that holds exactly when the field meets it.
proof fn lemma_column_holds(on: On, sub: On, name: Text, c: (Text, Value))
    requires
        settled(on, name),
        settled(sub, name),
        field_of(sub, name) == one(c.1),
        terms::name_of(c.0) == name,
        scalar(seen(sub, name)),
        slash_in_text(seen(sub, name)),
    ensures
        terms::column_holds(on, c) == meets(seen(on, name), seen(sub, name)),
{
    lemma_seen(sub, name);
    let (v, x) = (field_of(sub, name), seen(sub, name));
    let all = listed(one(v));
    super::compared::lemma_one_text(x);
    opentide_semantics::value::lemma_one_is_settled(c.1);
    assert(one(v) == v);
    assert(listed(one(x)) =~= seq![x]);
    assert(all.len() == 1);
    assert(listed(one(x))[0] == as_splunk_has(all[0]));
    let t = as_text(x)->0;
    lemma_meets(on, name, x, t);
    let so = |x: Value| terms::text_of(x) matches Some(t) && terms::equals(on, name, t, true);
    assert(so(all[0]) == terms::equals(on, name, t, true));
    let says = |x: Value|
        terms::text_of(x) matches Some(t) && terms::equals(on, terms::name_of(c.0), t, true);
    assert(says(all[0]) == terms::equals(on, name, t, true));
    if terms::some_value(c.1, says) {
        let i = choose|i: int| 0 <= i < all.len() && says(#[trigger] all[i]);
        assert(i == 0);
    }
}

/// What the theorem asks of a row of a subsearch beyond its layout: each of its columns holds
/// one value or none, which is a text if its text has a `/`.
pub(in crate::spl) open spec fn simple_row(sub: On, all: Seq<Text>) -> bool {
    &&& forall|k: int|
        0 <= k < all.len() ==> single(seen(sub, #[trigger] all[k])) && (there(seen(sub, all[k]))
            ==> slash_in_text(
            seen(sub, all[k]),
        ))
        // No column has a list of nothing alone, which is a value and has none.
    &&& forall|n: Text| there(#[trigger] cell(sub.row, n)) ==> there(one(cell(sub.row, n)))
}

/// Whether a row of a subsearch is one of which something is said.
pub(in crate::spl) open spec fn said_row(sub: On, all: Seq<Text>) -> bool {
    &&& is_plain_row(sub.row)
    &&& laid_out(sub)
    &&& forall|k: int| 0 <= k < all.len() ==> settled(sub, #[trigger] all[k])
    &&& simple_row(sub, all)
}

/// The name that a term asks, and where it is among the names.
proof fn lemma_term_name(sub: On, all: Seq<Text>, c: (Text, Value)) -> (k: int)
    requires
        said_row(sub, all),
        asks_all(sub.cols, all),
        is_term(sub.row, c),
    ensures
        0 <= k < all.len() && terms::name_of(c.0) == all[k] && c.0 == column_of(all[k]),
        c.1 == cell(sub.row, c.0),
        field_of(sub, all[k]) == one(c.1),
        there(seen(sub, all[k])),
{
    let (row, name) = (sub.row, terms::name_of(c.0));
    let i = choose|i: int| 0 <= i < row.len() && row[i] == c;
    lemma_stands(row, i);
    assert(column_of(name) =~= c.0);
    assert(!internal(name));
    lemma_reads_itself(row, c.0);
    assert(there(one(c.1)));
    reveal_strlit("_time");
    assert("_time"@[0] == '_');
    assert(may_have(sub.cols, name));
    assert(all.contains(name));
    let k = choose|k: int| 0 <= k < all.len() && all[k] == name;
    lemma_field_cell(sub, name);
    lemma_seen(sub, name);
    k
}

/// A name whose column has a value makes a term.
proof fn lemma_name_term(sub: On, all: Seq<Text>, k: int) -> (c: (Text, Value))
    requires
        said_row(sub, all),
        asks_all(sub.cols, all),
        0 <= k < all.len(),
        there(seen(sub, all[k])),
    ensures
        is_term(sub.row, c) && terms::name_of(c.0) == all[k] && field_of(sub, all[k]) == one(c.1),
{
    let (row, name) = (sub.row, all[k]);
    assert(all.contains(name));
    let n = column_of(name);
    lemma_field_cell(sub, name);
    lemma_seen(sub, name);
    lemma_column_of(name, name);
    assert(!(cell(row, n) is Missing));
    let i = lemma_column_there(row, n);
    let c = row[i];
    assert(row.contains(c));
    assert(terms::name_of(n) =~= name);
    assert(there(c.1)) by {
        if c.1 == Value::List(Seq::empty()) {
            assert(one(c.1) == c.1);
        }
    }
    c
}

/// A row of the subsearch holds of a row as the meaning says.
pub(in crate::spl) proof fn lemma_row_holds(on: On, sub: On, all: Seq<Text>)
    requires
        said_row(sub, all),
        asks_all(sub.cols, all),
        forall|k: int| 0 <= k < all.len() ==> settled(on, #[trigger] all[k]),
    ensures
        row_meets(on, sub, all) == terms::row_holds(on, sub.row),
{
    hide(meets);
    hide(terms::column_holds);
    hide(is_term);
    hide(said_row);
    hide(asks_all);
    let row = sub.row;
    let of = terms_of(row);
    lemma_terms(row);
    assert(terms::row_holds(on, row) == (of.len() > 0 && forall|i: int|
        0 <= i < of.len() ==> terms::column_holds(on, #[trigger] of[i])));
    assert(forall|k: int|
        0 <= k < all.len() ==> settled(sub, #[trigger] all[k]) && single(seen(sub, all[k])) && (
        there(seen(sub, all[k])) ==> slash_in_text(seen(sub, all[k])))) by {
        reveal(said_row);
    }
    if terms::row_holds(on, row) {
        let c = of[0];
        assert(of.contains(c));
        let k = lemma_term_name(sub, all, c);
        assert(there(seen(sub, all[k])));
        assert forall|k: int| 0 <= k < all.len() implies meets(
            seen(on, #[trigger] all[k]),
            seen(sub, all[k]),
        ) by {
            if there(seen(sub, all[k])) {
                let c = lemma_name_term(sub, all, k);
                assert(of.contains(c));
                let i = choose|i: int| 0 <= i < of.len() && of[i] == c;
                assert(terms::column_holds(on, of[i]));
                lemma_column_holds(on, sub, all[k], c);
            } else {
                reveal(meets);
            }
        }
    }
    if row_meets(on, sub, all) {
        let k = choose|k: int| 0 <= k < all.len() && there(seen(sub, #[trigger] all[k]));
        let c = lemma_name_term(sub, all, k);
        assert(of.contains(c));
        assert forall|i: int| 0 <= i < of.len() implies terms::column_holds(
            on,
            #[trigger] of[i],
        ) by {
            assert(of.contains(of[i]));
            let k = lemma_term_name(sub, all, of[i]);
            assert(meets(seen(on, all[k]), seen(sub, all[k])));
            lemma_column_holds(on, sub, all[k], of[i]);
        }
    }
}

// ---- The rows
/// One of the first rows holds of a row as the meaning's `some_row` says.
pub(in crate::spl) proof fn lemma_some_row(on: On, s: Searched, f: Flow, all: Seq<Text>)
    requires
        asks_all(f.cols, all),
        forall|k: int| 0 <= k < all.len() ==> settled(on, #[trigger] all[k]),
        forall|i: int|
            0 <= i < f.rows.len() && i < 10_000 ==> said_row(
                on_row(s, f.cols, #[trigger] f.rows[i]),
                all,
            ),
    ensures
        asked_rows(s, first_found(f), all),
        one_row(on, s, first_found(f), all) == terms::some_row(on, f.rows),
{
    hide(row_meets);
    hide(terms::row_holds);
    let few = first_found(f);
    assert forall|i: int| 0 <= i < few.rows.len() implies #[trigger] few.rows[i] == f.rows[i]
        && said_row(on_row(s, f.cols, f.rows[i]), all) && row_meets(
        on,
        on_row(s, f.cols, f.rows[i]),
        all,
    ) == terms::row_holds(on, f.rows[i]) by {
        lemma_row_holds(on, on_row(s, f.cols, f.rows[i]), all);
    }
    if one_row(on, s, few, all) {
        let i = choose|i: int|
            0 <= i < few.rows.len() && row_meets(
                on,
                on_row(s, f.cols, #[trigger] few.rows[i]),
                all,
            );
        assert(terms::row_holds(on, f.rows[i]));
    }
    if terms::some_row(on, f.rows) {
        let i = choose|i: int|
            0 <= i < f.rows.len() && i < 10000 && terms::row_holds(on, #[trigger] f.rows[i]);
        assert(few.rows[i] == f.rows[i]);
    }
}

/// Whether the rows of a subsearch are ones of which something is said, beyond what the layout
/// says of every row.
pub(in crate::spl) open spec fn simple_rows(s: Searched, f: Flow, all: Seq<Text>) -> bool {
    forall|i: int|
        0 <= i < f.rows.len() ==> simple_row(on_row(s, f.cols, #[trigger] f.rows[i]), all)
}

/// The predicate of [`Lowering::nested`](super::Lowering) is what the meaning says of a
/// subsearch, where its plan gives the rows that the meaning says it gives.
pub(in crate::spl) proof fn lemma_subsearch(
    was: Lowering,
    me: Lowering,
    from: Table,
    table: Table,
    all: Seq<Text>,
    r: Predicate,
    may: spec_fn(Ground, Flow) -> bool,
    p: plain::Pipeline,
    written: Text,
    on: On,
    w: World,
    at: Scope,
)
    requires
        asks_rows_of(was, me, from, table, all, r),
        flows(was, from, may),
        from.order is By,
        has_plans(w, names(me)),
        was.elements() == Map::<Text, Text>::empty(),
        was.fits(table, on, w, at),
        asks_all(cols_of(from), all),
        terms::columns_read(p),
        forall|f: Flow| #[trigger]
            may(ground(w), f) && f.cols == cols_of(from) ==> f.rows == terms::results(on, p)
                && simple_rows(asks_of(ground(w), was.whole()), first_found(f), all),
    ensures
        true_when(w, r, at, terms::subsearch(on, Some(p), written)),
{
    let (g, cols) = (ground(w), cols_of(from));
    let s = asks_of(g, was.whole());
    let holds = terms::some_row(on, terms::results(on, p));
    lemma_declared(me, w);
    assert forall|k: int| 0 <= k < all.len() implies settled(on, #[trigger] all[k]) by {
        lemma_settled(on, w, at, all[k]);
    }
    assert(settles(g, was.whole(), cols, all, on, may, holds)) by {
        assert forall|f: Flow| #[trigger]
            may(g, f) && f.cols == cols && rows_in(
                g,
                was.whole(),
                first_found(f),
            ) implies asked_rows(s, first_found(f), all) && one_row(on, s, first_found(f), all)
            == holds by {
            let few = first_found(f);
            assert forall|i: int| 0 <= i < f.rows.len() && i < 10_000 implies said_row(
                on_row(s, f.cols, #[trigger] f.rows[i]),
                all,
            ) by {
                assert(few.rows[i] == f.rows[i]);
                assert(is_row(g, was.whole(), cols, few.rows[i]));
                let sub = on_row(s, cols, f.rows[i]);
                let here = Scope { row: f.rows[i], ..at };
                assert(simple_row(sub, all));
                lemma_a_row_fits(w, was.whole(), cols, here);
                assert(sub == asked_of(w, was.whole(), cols, f.rows[i]));
                assert forall|k: int| 0 <= k < all.len() implies settled(
                    sub,
                    #[trigger] all[k],
                ) by {
                    lemma_settled(sub, w, here, all[k]);
                }
            }
            lemma_some_row(on, s, f, all);
        }
    }
    assert(answers(was, me, from, table, all, r, may));
}

} // verus!
