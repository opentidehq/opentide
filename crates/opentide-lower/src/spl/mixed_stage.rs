//! `sort` by a field that may be a text, as one step: the texts of the looked at fields beside each
//! row, the kinds of each column, the keys, and the rows in their order
//! ([`lemma_through`]). Each part is proved by itself: [`mixed_flows`](super::mixed_flows),
//! [`mixed_gathered`](super::mixed_gathered) and [`mixed_run`](super::mixed_run).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row};
#[cfg(verus_keep_ghost)]
use super::expression::as_splunk_holds;
#[cfg(verus_keep_ghost)]
use super::expression::lines::lines;
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
#[cfg(verus_keep_ghost)]
use super::flows::{asks_of, cols_of, flows, is_row, names};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
#[cfg(verus_keep_ghost)]
use super::mapped::{maps, no_names};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Flow;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::flat;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{field_of, sort_text};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::text_of;
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, can_hold, is_of, known_of, place_of};
#[cfg(verus_keep_ghost)]
use super::mixed_flows::{
    Beside, beside, lemma_beside_mapped, lemma_look_names, lemma_unordered, set_to, stands_beside,
    text_at,
};
#[cfg(verus_keep_ghost)]
use super::mixed_gathered::{
    gives_kinds, has_texts, is_gathering, lemma_gathered_flow, text_held, texts_fit,
};
#[cfg(verus_keep_ghost)]
use super::mixed_order::{all_in_reach, as_said, key_in_reach, looked, start, text_in};
#[cfg(verus_keep_ghost)]
use super::mixed_run::{
    all_said, keys_fit, lemma_kept_keys, lemma_keys_sort, lemma_look_of, look_fields, reads_kept,
    sorted_ones,
};
#[cfg(verus_keep_ghost)]
use super::pins::{is_held, is_read, lemma_places_read, order_name, row_alike};
#[cfg(verus_keep_ghost)]
use super::renamed::lemma_known_held;
#[cfg(verus_keep_ghost)]
use super::table::{Column, Running, Table};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::all_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Kind;
use vstd::prelude::*;

verus! {

// ---- The text of a field
/// What the term of a looked at field is worth: what it holds as a text, several values as one text,
/// a line feed between them.
pub(in crate::spl) open spec fn text_kept(list: bool, v: Value) -> Value {
    as_kind(
        if list {
            lines(v)
        } else {
            v
        },
        Kind::Str,
        None,
    )
}

/// That is the text that `sort` has of it.
#[verifier::spinoff_prover]
proof fn lemma_text_kept(column: Column, v: Value)
    requires
        is_held(column, v),
        !(column.kind is Time),
    ensures
        text_kept(column.list, v) == as_said(sort_text(v)),
{
    if v is Missing {
        return;
    }
    let items = listed(v);
    assert(one(v) == v);
    assert forall|i: int| 0 <= i < items.len() implies text_of(#[trigger] items[i])
        == opentide_semantics::json::as_text(items[i]) by {
        assert(is_of(column.kind, items[i]));
    }
    if column.list {
        crate::called::lemma_all_texts(items);
        if let Some(texts) = all_texts(items) {
            if v is List {
                assert(texts =~= items.map_values(|x: Value| text_of(x)->0));
            } else {
                assert(items[0] == v);
                assert(texts =~= seq![texts[0]]);
                reveal_with_fuel(opentide_semantics::text::joined, 3);
                assert(opentide_semantics::text::joined(texts, "\n"@) =~= texts[0]);
            }
        } else {
            let i = choose|i: int|
                0 <= i < items.len() && opentide_semantics::json::as_text(
                    #[trigger] items[i],
                ) is None;
            assert(text_of(items[i]) is None);
        }
    } else {
        assert(items[0] == v);
    }
}

/// Whether a term is worth what a field of the row holds as a text.
pub(in crate::spl) open spec fn says_text(cols: Layout, name: Text, of: Term) -> bool {
    forall|w: World, here: Scope|
        is_plain_row(here.row) ==> #[trigger] worth(
            w,
            of,
            here,
            text_kept(known_of(cols, name).list, one(cell(here.row, place_of(cols, name)))),
        )
}

/// The columns that the texts are set in.
pub(in crate::spl) open spec fn text_set(wrote: Seq<Term>) -> Seq<(Text, formal::Json)> {
    Seq::new(wrote.len(), |l: int| (text_at(l), wrote[l].formal()))
}

/// What they hold of a row.
pub(in crate::spl) open spec fn texts_kept(cols: Layout, fields: Seq<Text>) -> spec_fn(
    Ground,
    Record,
) -> Seq<Value> {
    |g: Ground, row: Record|
        Seq::new(
            fields.len(),
            |l: int|
                text_kept(
                    known_of(cols, fields[l]).list,
                    one(cell(row, place_of(cols, fields[l]))),
                ),
        )
}

/// A row with its texts set has those of the row that it stands for.
#[verifier::spinoff_prover]
proof fn lemma_one_text_set(
    g: Ground,
    of: Whole,
    cols: Layout,
    name: Text,
    was: Record,
    row: Record,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        is_row(g, of, cols, row),
        row_alike(row, was),
        looked(cols, name),
    ensures
        text_kept(known_of(cols, name).list, one(cell(row, place_of(cols, name)))) == as_said(
            text_in(asks_of(g, of), cols, was, name),
        ),
{
    hide(text_kept);
    hide(is_row);
    hide(sort_text);
    hide(is_held);
    let v = one(cell(row, place_of(cols, name)));
    lemma_known_held(g, of, cols, row, name);
    lemma_text_kept(known_of(cols, name), v);
    lemma_places_read(cols);
    assert(is_read(place_of(cols, name)));
    lemma_field_cell(asks_of(g, of), cols, was, name);
}

/// The table with the texts beside each row.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_texts_beside(
    me: Lowering,
    from: Table,
    texts: Table,
    may: spec_fn(Ground, Flow) -> bool,
    fields: Seq<Text>,
    wrote: Seq<Term>,
)
    requires
        flows(me, from, may),
        cols_of(from).elements == Map::<Text, Text>::empty(),
        texts.order is Unknown,
        cols_of(texts) == cols_of(from),
        wrote.len() == fields.len(),
        forall|l: int|
            0 <= l < fields.len() ==> looked(cols_of(from), #[trigger] fields[l]) && says_text(
                cols_of(from),
                fields[l],
                wrote[l],
            ),
        maps(texts.plan.formal(), from.plan.formal(), text_set(wrote), None, no_names()),
    ensures
        flows(
            me,
            texts,
            beside(cols_of(from), may, has_texts(me.whole(), cols_of(from), fields, fields.len())),
        ),
{
    hide(is_row);
    hide(text_kept);
    hide(text_in);
    hide(known_of);
    hide(place_of);
    hide(looked);
    let (of, cols) = (me.whole(), cols_of(from));
    let bare = Table { order: Running::Unknown, ..from };
    lemma_unordered(me, from, bare, may);
    let so = |g: Ground, all: Seq<Record>, was: Record, row: Record| true;
    let next = has_texts(of, cols, fields, fields.len());
    let (set, values) = (text_set(wrote), texts_kept(cols, fields));
    assert forall|i: int, j: int| 0 <= i < j < set.len() implies (#[trigger] set[i]).0 != (
    #[trigger] set[j]).0 by {
        lemma_look_names(i, j);
    }
    assert forall|i: int| 0 <= i < set.len() implies !is_read((#[trigger] set[i]).0) by {
        lemma_look_names(i, i);
    }
    assert forall|w: World, here: Scope, all: Seq<Record>, was: Record, i: int|
        #![trigger stands_beside(me, ground(w), cols, may, so, all, was, here.row), wrote[i]]
        has_plans(w, names(me)) && stands_beside(me, ground(w), cols, may, so, all, was, here.row)
            && 0 <= i < wrote.len() implies worth(
        w,
        wrote[i],
        here,
        values(ground(w), here.row)[i],
    ) by {
        assert(says_text(cols, fields[i], wrote[i]));
        assert(is_plain_row(here.row));
    }
    assert forall|g: Ground, all: Seq<Record>, was: Record, row: Record, i: int|
        #![trigger stands_beside(me, g, cols, may, so, all, was, row), values(g, row)[i]]
        stands_beside(me, g, cols, may, so, all, was, row) && 0 <= i < wrote.len() implies is_flat(
        one(values(g, row)[i]),
    ) by {
        reveal(text_kept);
        let v = values(g, row)[i];
        assert(v is Str || v is Missing);
        assert(one(v) == v);
    }
    assert forall|g: Ground, all: Seq<Record>, was: Record, row: Record, r: Record|
        #![trigger stands_beside(me, g, cols, may, so, all, was, row), set_to(set, values(g, row), row, r)]
        stands_beside(me, g, cols, may, so, all, was, row) && set_to(
            set,
            values(g, row),
            row,
            r,
        ) implies next(g, all, was, r) by {
        assert forall|k: int| 0 <= k < fields.len() implies #[trigger] text_held(r, k) == as_said(
            text_in(asks_of(g, of), cols, was, fields[k]),
        ) by {
            assert(cell(r, set[k].0) == values(g, row)[k]);
            assert(looked(cols, fields[k]));
            lemma_one_text_set(g, of, cols, fields[k], was, row);
        }
    }
    lemma_beside_mapped(me, bare, texts, may, so, next, wrote, set, values);
}

// ---- All of it
/// The texts that the keys go by are ones that a double holds.
proof fn lemma_texts_fit(
    of: Whole,
    cols: Layout,
    by: Seq<(Text, bool)>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        keys_fit(of, cols, by, may),
    ensures
        texts_fit(of, cols, may, look_fields(cols, by, by.len())),
{
    hide(text_in);
    hide(looked);
    let fields = look_fields(cols, by, by.len());
    assert forall|g: Ground, f: Flow, i: int, l: int|
        #![trigger may(g, f), f.rows[i], fields[l]]
        may(g, f) && f.cols == cols && 0 <= i < f.rows.len() && 0 <= l < fields.len() implies (
    text_in(asks_of(g, of), cols, f.rows[i], fields[l]) matches Some(t)
        ==> super::text_shapes::in_double(t)) by {
        let k = lemma_look_of(cols, by, by.len(), l);
        assert(all_in_reach(asks_of(g, of), cols, by, f.rows));
        assert(key_in_reach(asks_of(g, of), cols, f.rows[i], by[k].0));
    }
}

/// The rows of a table in the order of keys that go by what the columns of some fields hold as a
/// whole. The tables between: with the texts, with the kinds, and with the keys.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_through(
    me: Lowering,
    from: Table,
    texts: Table,
    gathered: Table,
    kept: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
    by: Seq<(Text, bool)>,
    wrote: Seq<Term>,
    kinds: Seq<Term>,
    keys: Seq<(Term, bool)>,
    held: Seq<(Term, bool)>,
)
    requires
        flows(me, from, may),
        cols_of(from).elements == Map::<Text, Text>::empty(),
        keys_fit(me.whole(), cols_of(from), by, may),
        are_looks(cols_of(from), by, wrote, kinds),
        all_said(cols_of(from), by, keys, by.len()),
        keys.len() == start(cols_of(from), by, by.len()),
        reads_kept(keys, held),
        goes_through(from, texts, gathered, kept, wrote, kinds, keys),
        to.plan == kept.plan,
        cols_of(to) == cols_of(from),
        to.order matches Running::By(all) && all@ == held,
    ensures
        flows(me, to, sorted_ones(me.whole(), cols_of(from), by, may)),
{
    hide(cols_of);
    hide(all_said);
    hide(reads_kept);
    hide(keys_fit);
    hide(is_gathering);
    hide(looked);
    hide(says_text);
    hide(gives_kinds);
    let (of, cols) = (me.whole(), cols_of(from));
    let fields = look_fields(cols, by, by.len());
    assert forall|l: int| 0 <= l < fields.len() implies looked(cols, #[trigger] fields[l])
        && says_text(cols, fields[l], wrote[l]) by {
        let k = lemma_look_of(cols, by, by.len(), l);
    }
    lemma_texts_beside(me, from, texts, may, fields, wrote);
    lemma_texts_fit(of, cols, by, may);
    lemma_gathered_flow(me, texts, gathered, may, fields, kinds);
    lemma_kept_keys(me, gathered, kept, may, by, keys);
    lemma_keys_sort(me, kept, to, may, by, keys, held);
}

/// Whether these are the terms of the texts of the looked at fields, and of their kinds.
pub(in crate::spl) open spec fn are_looks(
    cols: Layout,
    by: Seq<(Text, bool)>,
    wrote: Seq<Term>,
    kinds: Seq<Term>,
) -> bool {
    let fields = look_fields(cols, by, by.len());
    &&& wrote.len() == fields.len()
    &&& kinds.len() == fields.len()
    &&& gives_kinds(kinds)
    &&& forall|l: int| 0 <= l < fields.len() ==> says_text(cols, #[trigger] fields[l], wrote[l])
}

/// Whether the tables follow one from another: with the texts, with the kinds of each column, and
/// with the keys.
pub(in crate::spl) open spec fn goes_through(
    from: Table,
    texts: Table,
    gathered: Table,
    kept: Table,
    wrote: Seq<Term>,
    kinds: Seq<Term>,
    keys: Seq<(Term, bool)>,
) -> bool {
    &&& texts.order is Unknown && gathered.order is Unknown && kept.order is Unknown
    &&& cols_of(texts) == cols_of(from) && cols_of(gathered) == cols_of(from) && cols_of(kept)
        == cols_of(from)
    &&& maps(texts.plan.formal(), from.plan.formal(), text_set(wrote), None, no_names())
    &&& forall|p: means::Plan| #[trigger]
        says_plan(gathered.plan.formal(), p) ==> is_gathering(p, texts.plan.formal(), kinds)
    &&& maps(
        kept.plan.formal(),
        gathered.plan.formal(),
        Seq::new(keys.len(), |k: int| (order_name(k), keys[k].0.formal())),
        None,
        no_names(),
    )
}

} // verus!
