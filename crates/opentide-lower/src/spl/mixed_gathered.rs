//! What the `window` of a `sort` by fields that may be texts sets beside every row: the kinds of the
//! texts that the whole column has ([`lemma_gathered_flow`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row, lemma_one_twice};
#[cfg(verus_keep_ghost)]
use super::filled_all::window_fields;
#[cfg(verus_keep_ghost)]
use super::firsts::lemma_reads_order;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, lemma_a_flow, may_run, names,
    order_known,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
#[cfg(verus_keep_ghost)]
use super::mapped::{lemma_all_stay, lemma_made_row, made_row, no_names, stays};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Flow;
#[cfg(verus_keep_ghost)]
use super::mixed_flows::{
    Beside, beside, each_beside, is_beside, kinds_at, lemma_look_names, text_at,
};
#[cfg(verus_keep_ghost)]
use super::mixed_kinds::{are_kinds, has_word, kind_of_field, kind_value, lemma_kinds_gathered};
#[cfg(verus_keep_ghost)]
use super::mixed_order::{as_said, kinds_in, text_in};
#[cfg(verus_keep_ghost)]
use super::mixed_said::sortable;
#[cfg(verus_keep_ghost)]
use super::pins::{is_read, lemma_alike_row, row_alike};
#[cfg(verus_keep_ghost)]
use super::spread_read::{is_bare, lemma_order_has};
#[cfg(verus_keep_ghost)]
use super::table::{Running, Table, runs_by};
#[cfg(verus_keep_ghost)]
use super::text_kinds::kind_of;
#[cfg(verus_keep_ghost)]
use super::text_shapes::in_double;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Aggregate, Frame, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, is_node, lemma_agg, lemma_aggregate_says, lemma_frame, lemma_window_says,
    says_aggregate,
};
#[cfg(verus_keep_ghost)]
use crate::made::{each, lemma_absent, lemma_there, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::groups::is_said;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{directions, is_sorted, within};
#[cfg(verus_keep_ghost)]
use crate::told::windows::{
    frame_rows, frames_by, is_over, is_said_at, lemma_window_whole, reads_over,
};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, tells, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::aggregated;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table as Tuples, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as gives_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::staying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::ListKey;
use vstd::prelude::*;

verus! {

// ---- How the node is read
/// What the node is read as: beside every row, of each of these terms the different values that all
/// rows have.
pub(in crate::spl) open spec fn is_gathering(
    p: means::Plan,
    input: formal::Json,
    terms: Seq<Term>,
) -> bool {
    p matches means::Plan::Window { input: q, partition, order, frame, before, after, aggs } && {
        &&& says_plan(input, *q)
        &&& partition.terms.len() == 0
        &&& partition.missing is None
        &&& partition.list == means::Choice::Set(ListKey::Whole)
        &&& frame is All
        &&& before is None && after is None
        &&& order matches means::Choice::Set(keys) && keys.len() == 0
        &&& aggs.len() == terms.len()
        &&& forall|k: int| 0 <= k < aggs.len() ==> gathers(#[trigger] aggs[k], k, terms[k])
    }
}

/// Whether an aggregate gathers the values of a term under the name of this place.
pub(in crate::spl) open spec fn gathers(a: means::Aggregate, k: int, term: Term) -> bool {
    &&& is_bare(a)
    &&& a.agg is Distincts
    &&& a.name == kinds_at(k)
    &&& a.max is None
    &&& a.empty is None
    &&& a.of matches Some(x) && says_term(term.formal(), x)
}

proof fn lemma_reads_gathers(j: formal::Json, k: int, term: Term, a: means::Aggregate)
    requires
        j == aggregate_json(kinds_at(k), Agg::Set(term)),
        says_aggregate(j, a),
    ensures
        gathers(a, k, term),
{
    letters!["name" "agg" "of" "where" "elements" "skip_missing" "empty" "order" "max" "estimate"];
    lemma_aggregate_says(j, a);
    lemma_agg(kinds_at(k), Agg::Set(term), j, a.agg);
    let own = j->Object_0;
    lemma_there(own, 0);
    lemma_there(own, 2);
    lemma_absent(own);
    assert(own[0] == ("name"@, formal::Json::Str(kinds_at(k))));
    assert(own[2] == ("of"@, term.formal()));
}

#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_gathering(
    j: formal::Json,
    input: formal::Json,
    terms: Seq<Term>,
    aggs: Seq<Aggregate>,
    p: means::Plan,
)
    requires
        runs_by(formal::Json::List(Seq::empty()), Seq::empty()),
        is_node(j, "window"@, window_fields(input, formal::Json::List(Seq::empty()), aggs)),
        aggs.len() == terms.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> (#[trigger] aggs[k]).formal() == aggregate_json(
                kinds_at(k),
                Agg::Set(terms[k]),
            ),
        says_plan(j, p),
    ensures
        is_gathering(p, input, terms),
{
    letters!["node" "input" "partition" "order" "frame" "aggs" "reset" "window" "name" "agg"];
    letters!["before" "after" "missing_key" "list_key"];
    let order = formal::Json::List(Seq::empty());
    let all = seq![("node"@, formal::Json::Str("window"@))] + window_fields(input, order, aggs);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "partition"@) == member(all, "partition"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "frame"@) == member(all, "frame"@));
    assert(get(j, "aggs"@) == member(all, "aggs"@));
    assert(get(j, "reset"@) == member(all, "reset"@));
    assert(get(j, "before"@) == member(all, "before"@));
    assert(get(j, "after"@) == member(all, "after"@));
    assert(get(j, "missing_key"@) == member(all, "missing_key"@));
    assert(get(j, "list_key"@) == member(all, "list_key"@));
    lemma_window_says(j, p);
    lemma_frame(Frame::All, p->Window_frame);
    let none = Seq::<(Term, bool)>::empty();
    assert(runs_by(order, none));
    lemma_reads_order(order, none, p->Window_order);
    let made = p->Window_aggs;
    assert forall|k: int| 0 <= k < made.len() implies gathers(#[trigger] made[k], k, terms[k]) by {
        assert(each(aggs)->List_0[k] == aggs[k].formal());
        lemma_reads_gathers(aggs[k].formal(), k, terms[k], made[k]);
    }
}

// ---- What is beside a row
/// The text that a row has in the column of its texts.
pub(in crate::spl) open spec fn text_held(row: Record, k: int) -> Value {
    one(cell(row, text_at(k)))
}

/// The kind of the text, missing where it has none.
pub(in crate::spl) open spec fn kind_held(row: Record, k: int) -> Value {
    match text_held(row, k) {
        Value::Str(t) => kind_value(t),
        _ => Value::Missing,
    }
}

/// The text itself.
spec fn own_text(row: Record, k: int) -> Option<Text> {
    match text_held(row, k) {
        Value::Str(t) => Some(t),
        _ => None,
    }
}

/// Whether the texts of these fields stand beside a row.
pub(in crate::spl) open spec fn has_texts(
    of: Whole,
    cols: Layout,
    fields: Seq<Text>,
    n: nat,
) -> Beside {
    |g: Ground, all: Seq<Record>, was: Record, row: Record|
        forall|k: int|
            0 <= k < n ==> #[trigger] text_held(row, k) == as_said(
                text_in(asks_of(g, of), cols, was, fields[k]),
            )
}

/// Whether a value is the kinds of the texts that a field has in these rows.
pub(in crate::spl) open spec fn has_kinds(v: Value, kinds: spec_fn(Text) -> bool) -> bool {
    &&& are_kinds(v)
    &&& !(v is Missing)
    &&& forall|kind: Text| #[trigger] has_word(v, kind) == kinds(kind)
}

/// What a row has in the column of the kinds.
pub(in crate::spl) open spec fn kinds_held(row: Record, k: int) -> Value {
    one(cell(row, kinds_at(k)))
}

/// Whether the texts and the kinds of these fields stand beside a row.
pub(in crate::spl) open spec fn has_both(
    of: Whole,
    cols: Layout,
    fields: Seq<Text>,
    n: nat,
) -> Beside {
    |g: Ground, all: Seq<Record>, was: Record, row: Record|
        {
            &&& has_texts(of, cols, fields, n)(g, all, was, row)
            &&& forall|k: int|
                0 <= k < n ==> has_kinds(
                    #[trigger] kinds_held(row, k),
                    kinds_in(asks_of(g, of), cols, all, fields[k]),
                )
        }
}

// ---- What is gathered
/// What the aggregate says of a column of texts.
#[verifier::spinoff_prover]
proof fn lemma_gathered_one(
    e: Env,
    a: means::Aggregate,
    rows: Tuples,
    turn: Seq<int>,
    k: int,
    v: Value,
)
    requires
        a.agg is Distincts,
        a.max is None,
        a.empty is None,
        is_order(turn, rows.len()),
        is_said(e, a, rows, turn, Some(|row: Record| kind_held(row, k)), v),
    ensures
        is_flat(one(v)),
        are_kinds(one(v)),
        !(one(v) is Missing),
        forall|kind: Text| #[trigger]
            has_word(one(v), kind) <==> exists|i: int|
                0 <= i < rows.len() && kind_held((#[trigger] rows[i]).row, k) == Value::Str(kind),
{
    let value = |row: Record| kind_held(row, k);
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, turn.len()) && {
            let every = order.map_values(|i: int| one(value(rows[turn[i]].row)));
            v == aggregated(e, a, every, present(every))
        };
    let every = order.map_values(|i: int| one(value(rows[turn[i]].row)));
    let texts = order.map_values(|i: int| own_text(rows[turn[i]].row, k));
    assert(every =~= texts.map_values(|t: Option<Text>| kind_of_field(t)));
    let read = present(every);
    let none = Value::List(Seq::empty());
    assert(v == if read.len() == 0 {
        none
    } else {
        Value::List(different(read))
    }) by {
        if read.len() > 0 {
            assert forall|i: int| 0 <= i < read.len() implies #[trigger] read[i] is Str by {
                every.lemma_filter_pred(|x: Value| !(x is Missing), i);
                every.lemma_filter_contains_rev(|x: Value| !(x is Missing), read[i]);
            }
            super::mixed_kinds::lemma_different_texts(read);
            assert(read.contains(read[0]));
            assert(different(read).contains(read[0]));
        } else {
            assert(different(read) =~= Seq::<Value>::empty());
        }
    }
    lemma_kinds_gathered(texts, none, v);
    assert(are_kinds(v));
    lemma_kinds_one(v);
    assert forall|kind: Text| #[trigger]
        has_word(one(v), kind) <==> exists|i: int|
            0 <= i < rows.len() && kind_held((#[trigger] rows[i]).row, k) == Value::Str(kind) by {
        assert(has_word(one(v), kind) == has_word(v, kind));
        assert(has_word(v, kind) <==> exists|j: int|
            0 <= j < texts.len() && (#[trigger] texts[j] matches Some(t) && kind_of(t) == Some(
                kind,
            )));
        if has_word(v, kind) {
            let j = choose|j: int|
                0 <= j < texts.len() && (#[trigger] texts[j] matches Some(t) && kind_of(t) == Some(
                    kind,
                ));
            assert(texts.len() == order.len() && order.len() == turn.len());
            assert(0 <= order[j] < turn.len());
            assert(0 <= turn[order[j]] < rows.len());
            assert(kind_held(rows[turn[order[j]]].row, k) == Value::Str(kind));
        }
        if exists|i: int|
            0 <= i < rows.len() && kind_held((#[trigger] rows[i]).row, k) == Value::Str(kind) {
            let i = choose|i: int|
                0 <= i < rows.len() && kind_held((#[trigger] rows[i]).row, k) == Value::Str(kind);
            lemma_order_has(turn, rows.len(), i);
            let j = choose|j: int| 0 <= j < turn.len() && turn[j] == i;
            lemma_order_has(order, turn.len(), j);
            let q = choose|q: int| 0 <= q < order.len() && order[q] == j;
            assert(texts[q] == own_text(rows[i].row, k));
            assert(texts[q] matches Some(t) && kind_of(t) == Some(kind));
        }
    }
}

/// One text in a list is that text, and it is as well one of the kinds.
proof fn lemma_kinds_one(v: Value)
    requires
        are_kinds(v),
        v is List,
    ensures
        is_flat(one(v)),
        are_kinds(one(v)),
        !(one(v) is Missing),
        forall|kind: Text| #[trigger] has_word(one(v), kind) == has_word(v, kind),
{
    let items = v->List_0;
    assert(listed(v) == items);
    if items.len() == 1 {
        assert(items[0] == listed(v)[0]);
        assert(items[0] is Str);
        reveal_with_fuel(one, 3);
        assert(v == Value::List(items));
        assert(one(v) == items[0]);
        assert(listed(one(v)) =~= items);
    } else {
        assert(one(v) == v);
    }
    assert forall|i: int| 0 <= i < listed(one(v)).len() implies (#[trigger] listed(
        one(v),
    )[i]) is Str by {
        assert(listed(one(v))[i] == listed(v)[i]);
    }
}

// ---- The rows of the node
/// A row whose texts a double holds.
spec fn is_read_well(row: Record, n: nat) -> bool {
    is_plain_row(row) && forall|k: int| 0 <= k < n ==> sortable(#[trigger] text_held(row, k))
}

/// Whether the terms of the node give the kinds of the texts.
pub(in crate::spl) open spec fn gives_kinds(terms: Seq<Term>) -> bool {
    forall|w: World, here: Scope, k: int|
        0 <= k < terms.len() && is_plain_row(here.row) && sortable(text_held(here.row, k))
            ==> #[trigger] worth(w, terms[k], here, kind_held(here.row, k))
}

/// A row with the kinds of each column beside it.
spec fn is_gathered(rows: Tuples, n: nat, was: Record, row: Record) -> bool {
    &&& row_alike(row, was)
    &&& forall|k: int| 0 <= k < n ==> #[trigger] text_held(row, k) == text_held(was, k)
    &&& forall|k: int|
        0 <= k < n ==> has_kinds(
            #[trigger] kinds_held(row, k),
            |kind: Text|
                exists|i: int|
                    0 <= i < rows.len() && kind_held((#[trigger] rows[i]).row, k) == Value::Str(
                        kind,
                    ),
        )
}

/// One row that the node makes.
#[verifier::spinoff_prover]
proof fn lemma_gathered_row(
    e: Env,
    rows: Tuples,
    aggs: Seq<means::Aggregate>,
    terms: Seq<Term>,
    frame: means::Frame,
    span: spec_fn(Record) -> Value,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    meets: Seq<Option<spec_fn(Record) -> bool>>,
    turn: Seq<int>,
    i: int,
    t: Tuple,
)
    requires
        frame is All,
        aggs.len() == terms.len(),
        forall|k: int| 0 <= k < aggs.len() ==> gathers(#[trigger] aggs[k], k, terms[k]),
        read.len() == aggs.len() && meets.len() == aggs.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> #[trigger] read[k] == Some(|row: Record| kind_held(row, k))
                && meets[k] is None,
        is_order(turn, rows.len()),
        0 <= i < rows.len(),
        is_plain_row(rows[turn[i]].row),
        is_over(e, rows, aggs, frame, span, read, meets, turn, i, t),
    ensures
        is_gathered(rows, terms.len(), rows[turn[i]].row, t.row),
{
    hide(has_word);
    hide(are_kinds);
    hide(kind_held);
    let n = terms.len();
    let was = rows[turn[i]].row;
    let framed = frame_rows(e, frame, rows, span, turn, i);
    assert(framed == turn);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_said_at(
                e,
                aggs[k],
                rows,
                turn,
                i,
                frame_rows(e, frame, rows, span, turn, i),
                read[k],
                meets[k],
                #[trigger] said[k],
            )) && t.row == over(was, Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])));
    assert forall|k: int| 0 <= k < aggs.len() implies is_flat(one(#[trigger] said[k])) && has_kinds(
        one(said[k]),
        |kind: Text|
            exists|i: int|
                0 <= i < rows.len() && kind_held((#[trigger] rows[i]).row, k) == Value::Str(kind),
    ) by {
        assert(is_said_at(e, aggs[k], rows, turn, i, framed, read[k], meets[k], said[k]));
        assert(gathers(aggs[k], k, terms[k]));
        assert(read[k] == Some(|row: Record| kind_held(row, k)));
        lemma_gathered_one(e, aggs[k], rows, turn, k, said[k]);
    }
    let set = Seq::new(n, |k: int| (kinds_at(k), formal::Json::Null));
    assert forall|a: int, b: int| 0 <= a < b < set.len() implies (#[trigger] set[a]).0 != (
    #[trigger] set[b]).0 by {
        lemma_look_names(a, b);
    }
    lemma_made_row(was, set, None, no_names(), said);
    lemma_nothing_taken(was);
    lemma_all_stay();
    assert(Seq::new(set.len(), |k: int| (set[k].0, said[k])) =~= Seq::new(
        aggs.len(),
        |k: int| (aggs[k].name, said[k]),
    )) by {
        assert forall|k: int| 0 <= k < n implies (#[trigger] aggs[k]).name == set[k].0 by {
            assert(gathers(aggs[k], k, terms[k]));
        }
    }
    assert(t.row == made_row(was, set, None, no_names(), said));
    assert forall|name: Text| #[trigger] is_read(name) implies cell(t.row, name) == cell(
        was,
        name,
    ) by {
        assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]).0 != name by {
            lemma_look_names(k, k);
        }
        assert(stays(None, no_names(), name));
    }
    assert forall|q: int| 0 <= q < n implies #[trigger] text_held(t.row, q) == text_held(
        was,
        q,
    ) by {
        assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]).0 != text_at(q) by {
            lemma_look_names(q, k);
        }
        assert(stays(None, no_names(), text_at(q)));
        assert(cell(t.row, text_at(q)) == cell(was, text_at(q)));
    }
    assert forall|k: int| 0 <= k < n implies has_kinds(
        #[trigger] kinds_held(t.row, k),
        |kind: Text|
            exists|i: int|
                0 <= i < rows.len() && kind_held((#[trigger] rows[i]).row, k) == Value::Str(kind),
    ) by {
        assert(cell(t.row, set[k].0) == said[k]);
    }
}

/// A row that has nothing taken from it stays as it is.
proof fn lemma_nothing_taken(row: Record)
    ensures
        staying(row, None, no_names()) == row,
    decreases row.len(),
{
    lemma_all_stay();
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_nothing_taken(row.drop_last());
        assert(row.drop_last().push(row.last()) =~= row);
    } else {
        assert(staying(row, None, no_names()) =~= row);
    }
}

/// What the node gives of some rows.
#[verifier::spinoff_prover]
proof fn lemma_node_gathers(
    w: World,
    p: means::Plan,
    at: Scope,
    input: formal::Json,
    terms: Seq<Term>,
    rows: Tuples,
) -> (r: (Seq<int>, Tuples))
    requires
        is_gathering(p, input, terms),
        gives_kinds(terms),
        gives_table(w, *p->Window_input, at.part(0)) == Ok::<Tuples, opentide_semantics::env::Stop>(
            rows,
        ),
        forall|i: int| 0 <= i < rows.len() ==> is_read_well((#[trigger] rows[i]).row, terms.len()),
    ensures
        gives_table(w, p, at) == Ok::<Tuples, opentide_semantics::env::Stop>(r.1),
        is_order(r.0, rows.len()),
        r.1.len() == rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> is_gathered(
                rows,
                terms.len(),
                rows[r.0[i]].row,
                (#[trigger] r.1[i]).row,
            ),
{
    hide(is_gathered);
    hide(kind_held);
    let n = terms.len();
    let (aggs, frame) = (p->Window_aggs, p->Window_frame);
    let good = |row: Record| is_read_well(row, n);
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {}
    let values = |row: Record| Seq::<Value>::empty();
    let read: Seq<Option<spec_fn(Record) -> Value>> = Seq::new(
        n,
        |k: int| Some(|row: Record| kind_held(row, k)),
    );
    let meets: Seq<Option<spec_fn(Record) -> bool>> = Seq::new(n, |k: int| None);
    let span = |row: Record| Value::Missing;
    assert(reads_over(w, aggs, at, read, meets, good)) by {
        assert forall|here: Scope, k: int|
            #![trigger within(here, at), aggs[k]]
            within(here, at) && good(here.row) && 0 <= k < aggs.len() implies {
            &&& aggs[k].of matches Some(t) ==> gives(w, t, here, (read[k]->Some_0)(here.row))
            &&& aggs[k].condition matches Some(q) ==> tells(
                w,
                q,
                here,
                (meets[k]->Some_0)(here.row),
            )
        } by {
            assert(gathers(aggs[k], k, terms[k]));
            assert(sortable(text_held(here.row, k)));
            assert(worth(w, terms[k], here, kind_held(here.row, k)));
        }
        assert forall|k: int| 0 <= k < aggs.len() implies {
            let a = #[trigger] aggs[k];
            &&& !a.each && a.order is None && a.estimate is None && !(a.agg is Rank)
            &&& a.of is None <==> read[k] is None
            &&& a.condition is None <==> meets[k] is None
            &&& a.of is None ==> a.agg is Count || a.agg is RowNumber
        } by {
            assert(gathers(aggs[k], k, terms[k]));
        }
    }
    assert(frames_by(w, frame, at, span, good));
    lemma_window_whole(w, p, at, values, read, meets, span, good);
    let out = gives_table(w, p, at)->Ok_0;
    let of_row = p->Window_order->Set_0;
    let turn = choose|turn: Seq<int>|
        #![trigger is_order(turn, rows.len())]
        {
            &&& is_order(turn, rows.len())
            &&& is_sorted(rows, turn, directions(w.env, of_row), values)
            &&& forall|i: int|
                0 <= i < rows.len() ==> is_over(
                    w.env,
                    rows,
                    aggs,
                    frame,
                    span,
                    read,
                    meets,
                    turn,
                    i,
                    #[trigger] out[i],
                )
        };
    assert forall|i: int| 0 <= i < rows.len() implies is_gathered(
        rows,
        n,
        rows[turn[i]].row,
        (#[trigger] out[i]).row,
    ) by {
        assert(0 <= turn[i] < rows.len());
        assert(good(rows[turn[i]].row));
        assert(is_over(w.env, rows, aggs, frame, span, read, meets, turn, i, out[i]));
        lemma_gathered_row(w.env, rows, aggs, terms, frame, span, read, meets, turn, i, out[i]);
    }
    (turn, out)
}

/// The texts of a table that is allowed are ones that a double holds.
pub(in crate::spl) open spec fn texts_fit(
    of: Whole,
    cols: Layout,
    may: spec_fn(Ground, Flow) -> bool,
    fields: Seq<Text>,
) -> bool {
    forall|g: Ground, f: Flow, i: int, k: int|
        #![trigger may(g, f), f.rows[i], fields[k]]
        may(g, f) && f.cols == cols && 0 <= i < f.rows.len() && 0 <= k < fields.len() ==> (text_in(
            asks_of(g, of),
            cols,
            f.rows[i],
            fields[k],
        ) matches Some(t) ==> in_double(t))
}

/// The rows of the node, in the order of those before it.
#[verifier::spinoff_prover]
proof fn lemma_gathered_rows(
    g: Ground,
    of: Whole,
    cols: Layout,
    fields: Seq<Text>,
    was: Seq<Record>,
    rows: Tuples,
    back: Seq<int>,
    turn: Seq<int>,
    out: Tuples,
) -> (found: Seq<int>)
    requires
        is_order(back, rows.len()),
        is_order(turn, rows.len()),
        out.len() == rows.len(),
        each_beside(
            g,
            has_texts(of, cols, fields, fields.len()),
            was,
            flow_in(cols, rows, back).rows,
        ),
        forall|i: int|
            0 <= i < rows.len() ==> is_gathered(
                rows,
                fields.len(),
                rows[turn[i]].row,
                (#[trigger] out[i]).row,
            ),
    ensures
        is_order(found, rows.len()),
        each_beside(
            g,
            has_both(of, cols, fields, fields.len()),
            was,
            flow_in(cols, out, found).rows,
        ),
{
    hide(has_word);
    hide(are_kinds);
    hide(text_in);
    let n = rows.len();
    let found = Seq::new(n, |i: int| choose|j: int| 0 <= j < turn.len() && turn[j] == back[i]);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] found[i] < n && turn[found[i]]
        == back[i] by {
        lemma_order_has(turn, n, back[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] found[i]
        != #[trigger] found[j] by {
        assert(turn[found[i]] == back[i] && turn[found[j]] == back[j]);
        assert(back[i] != back[j]);
    }
    let so = has_texts(of, cols, fields, fields.len());
    let s = asks_of(g, of);
    let before = flow_in(cols, rows, back).rows;
    let after = flow_in(cols, out, found).rows;
    assert forall|i: int| 0 <= i < n implies is_beside(
        g,
        has_both(of, cols, fields, fields.len()),
        was,
        was[i],
        #[trigger] after[i],
    ) by {
        assert(after[i] == out[found[i]].row);
        assert(before[i] == rows[back[i]].row);
        assert(is_beside(g, so, was, was[i], before[i]));
        assert(is_gathered(rows, fields.len(), rows[turn[found[i]]].row, out[found[i]].row));
        assert(row_alike(after[i], was[i]));
        assert forall|k: int| 0 <= k < fields.len() implies #[trigger] text_held(after[i], k)
            == as_said(text_in(s, cols, was[i], fields[k])) by {
            assert(text_held(before[i], k) == as_said(text_in(s, cols, was[i], fields[k])));
        }
        assert forall|k: int| 0 <= k < fields.len() implies has_kinds(
            #[trigger] kinds_held(after[i], k),
            kinds_in(s, cols, was, fields[k]),
        ) by {
            let v = kinds_held(after[i], k);
            let has = kinds_in(s, cols, was, fields[k]);
            assert forall|kind: Text| #[trigger] has_word(v, kind) == has(kind) by {
                if has_word(v, kind) {
                    let r = choose|r: int|
                        0 <= r < n && kind_held((#[trigger] rows[r]).row, k) == Value::Str(kind);
                    lemma_order_has(back, n, r);
                    let q = choose|q: int| 0 <= q < back.len() && back[q] == r;
                    assert(before[q] == rows[r].row);
                    assert(is_beside(g, so, was, was[q], before[q]));
                    assert(text_held(before[q], k) == as_said(text_in(s, cols, was[q], fields[k])));
                    assert(text_in(s, cols, was[q], fields[k]) matches Some(t) && kind_of(t)
                        == Some(kind));
                }
                if has(kind) {
                    let q = choose|q: int|
                        0 <= q < was.len() && (text_in(
                            s,
                            cols,
                            #[trigger] was[q],
                            fields[k],
                        ) matches Some(t) && kind_of(t) == Some(kind));
                    assert(is_beside(g, so, was, was[q], before[q]));
                    assert(text_held(before[q], k) == as_said(text_in(s, cols, was[q], fields[k])));
                    assert(before[q] == rows[back[q]].row);
                    assert(0 <= back[q] < n);
                    assert(kind_held(rows[back[q]].row, k) == Value::Str(kind));
                }
            }
        }
    }
    found
}

/// The node says of each table that the one before it gives which kinds of texts its columns have.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_gathered_flow(
    me: Lowering,
    from: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
    fields: Seq<Text>,
    terms: Seq<Term>,
)
    requires
        flows(
            me,
            from,
            beside(cols_of(from), may, has_texts(me.whole(), cols_of(from), fields, fields.len())),
        ),
        from.order is Unknown,
        to.order == from.order,
        cols_of(to) == cols_of(from),
        terms.len() == fields.len(),
        gives_kinds(terms),
        texts_fit(me.whole(), cols_of(from), may, fields),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> is_gathering(p, from.plan.formal(), terms),
    ensures
        flows(
            me,
            to,
            beside(cols_of(from), may, has_both(me.whole(), cols_of(from), fields, fields.len())),
        ),
{
    hide(is_row);
    hide(cols_of);
    hide(is_gathering);
    hide(is_gathered);
    hide(text_in);
    hide(in_double);
    reveal(flows);
    let (of, cols, all) = (me.whole(), cols_of(from), names(me));
    let so = has_texts(of, cols, fields, fields.len());
    let next_so = has_both(of, cols, fields, fields.len());
    let (with, more) = (beside(cols, may, so), beside(cols, may, next_so));
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(of, cols, from.order, values, with),
        );
    let told = as_told(of, cols, from.order, values, with);
    let next = as_told(of, cols, to.order, values, more);
    assert(table_of(to.plan.formal(), all, next)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && next(ground(w), rows)) by {
            let g = ground(w);
            assert(is_gathering(p, from.plan.formal(), terms));
            assert(p is Window && says_plan(from.plan.formal(), *p->Window_input)) by {
                reveal(is_gathering);
            }
            let input = *p->Window_input;
            lemma_table_of(w, from.plan.formal(), input, at.part(0), all, told);
            let rows = gives_table(w, input, at.part(0))->Ok_0;
            assert(flowing(g, of, cols, from.order, values, with, rows));
            let back = lemma_a_flow(g, of, cols, from.order, values, with, rows);
            let f = flow_in(cols, rows, back);
            let was = choose|was: Flow| #[trigger]
                may(g, was) && was.cols == cols && f.cols == cols && each_beside(
                    g,
                    so,
                    was.rows,
                    f.rows,
                );
            assert forall|i: int| 0 <= i < rows.len() implies is_read_well(
                (#[trigger] rows[i]).row,
                terms.len(),
            ) by {
                assert(is_row(g, of, cols, rows[i].row));
                assert(is_plain_row(rows[i].row)) by {
                    reveal(is_row);
                }
                lemma_order_has(back, rows.len(), i);
                let q = choose|q: int| 0 <= q < back.len() && back[q] == i;
                assert(f.rows[q] == rows[i].row);
                assert(is_beside(g, so, was.rows, was.rows[q], f.rows[q]));
                assert forall|k: int| 0 <= k < terms.len() implies sortable(
                    #[trigger] text_held(rows[i].row, k),
                ) by {
                    assert(text_held(f.rows[q], k) == as_said(
                        text_in(asks_of(g, of), cols, was.rows[q], fields[k]),
                    ));
                }
            }
            let (turn, out) = lemma_node_gathers(w, p, at, from.plan.formal(), terms, rows);
            let found = lemma_gathered_rows(g, of, cols, fields, was.rows, rows, back, turn, out);
            assert(more(g, flow_in(cols, out, found)));
            assert(may_run(g, to.order, values, out, found));
            assert forall|i: int| 0 <= i < out.len() implies is_row(
                g,
                of,
                cols,
                (#[trigger] out[i]).row,
            ) by {
                assert(0 <= turn[i] < rows.len());
                assert(is_gathered(rows, terms.len(), rows[turn[i]].row, out[i].row));
                assert(row_alike(out[i].row, rows[turn[i]].row)) by {
                    reveal(is_gathered);
                }
                lemma_alike_row(g, of, cols, rows[turn[i]].row, out[i].row);
            }
        }
    }
    assert(order_known(all, to.order, values));
}

} // verus!
