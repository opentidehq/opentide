//! The commands that make a column of what a field holds: `makemv` and `nomv`.
//!
//! What is proved: the rows and columns that `makemv_command` and `nomv_command` allow. Their
//! shared part is [`lemma_revalued`]: a table with one column written of the values of one field.
//!
//! Left out, by name ([`told_makemv`], [`split_in_reach`], [`told_nomv`]):
//! - a name that is empty or has a `*`, and `_time` and `_indextime`, wherever they come from
//!   ([`is_filled`]);
//! - a row in which `makemv` leaves no value. Splunk has the field there with none; for the rest
//!   of a search a field without values is one that is not there (`expression::as_splunk_holds`),
//!   in the written meaning too, so `isnull(a)` and `a!="q"` differ from Splunk's (#5632, and the
//!   cases of `spl.json` with a `known_difference`);
//! - a row whose field gets more values than can be counted, and one that holds a list of one null;
//! - `nomv` of a list that `eval` did not make, which is a box in the meaning too, and a row where
//!   such a column holds one value that is no text: Splunk keeps it as it is, the module has its
//!   text.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{joined, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one, own as is_own};
use vstd::prelude::*;

use super::Lowering;
use super::assigned::has_char;
#[cfg(verus_keep_ghost)]
use super::assigned::lemma_put_alike;
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_one_twice, lemma_put, lemma_reads_itself,
    lemma_same_row, lemma_time_names,
};
#[cfg(verus_keep_ghost)]
use super::expression::as_splunk_holds;
#[cfg(verus_keep_ghost)]
use super::expression::asked;
use super::expression::lines::as_one_text;
#[cfg(verus_keep_ghost)]
use super::expression::said::lemma_field_told;
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
#[cfg(verus_keep_ghost)]
use super::filled::is_filled;
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, is_among, is_given, is_row, lemma_asked, lemma_emptied_goes_on,
    lemma_flows_on, lemma_goes_on_itself, lemma_wider_flow, names,
};
#[cfg(verus_keep_ghost)]
use super::held::is_flat;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    at, field_of, nomv_row, option, options_in, put as put_in_row, same_row, same_rows,
    split_values, starred, tested_text, texts_held,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::values::Ty;
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, column_of, known_of, place_of};
use super::pins::put;
#[cfg(verus_keep_ghost)]
use super::pins::{
    flow_alike, is_held, is_read, lemma_put_flow, loosely, put_from, row_alike, set_layout, written,
};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Makemv, Stage};
#[cfg(verus_keep_ghost)]
use super::renamed::lemma_known_held;
#[cfg(verus_keep_ghost)]
use super::staged::{given, in_reach, reached, stage_said};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
use super::table::{Column, Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::called::texts;
use crate::called::{cut_by, without_empty};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

// ---- One column of what a field holds
/// Whether a term is worth, wherever a row of the table is asked whose field holds what is `good`,
/// `f` of it.
pub(in crate::spl) open spec fn worth_of(
    me: Lowering,
    table: Table,
    source: Text,
    term: Term,
    f: spec_fn(Ground, Value) -> Value,
    good: spec_fn(Ground, Value) -> bool,
) -> bool {
    forall|on: super::meaning::On, w: World, here: Scope| #[trigger]
        asked(me, table, on, w, here) && me.elements() == Map::<Text, Text>::empty() && good(
            ground(w),
            super::meaning::field(on, source),
        ) ==> worth(w, term, here, f(ground(w), super::meaning::field(on, source)))
}

/// What each row of a table has in the field, put through `f`.
pub(in crate::spl) open spec fn value_at(
    me: Lowering,
    cols: Layout,
    source: Text,
    f: spec_fn(Ground, Value) -> Value,
) -> spec_fn(Ground, Record) -> Value {
    |g: Ground, row: Record| f(g, field_of(asks_of(g, me.whole()), cols, row, source))
}

/// The same whatever a run is told.
pub(in crate::spl) open spec fn everywhere(f: spec_fn(Value) -> Value) -> spec_fn(
    Ground,
    Value,
) -> Value {
    |g: Ground, v: Value| f(v)
}

/// Whatever a field holds.
pub(in crate::spl) open spec fn whatever() -> spec_fn(Ground, Value) -> bool {
    |g: Ground, v: Value| true
}

/// Whether the rows of a table are those of another, each with one column written: `f` of what
/// a field holds.
pub(in crate::spl) open spec fn revalued(
    g: Ground,
    whole: super::held::Whole,
    before: Flow,
    after: Flow,
    source: Text,
    name: Text,
    column: Column,
    f: spec_fn(Ground, Value) -> Value,
) -> bool {
    &&& after.cols == set_layout(before.cols, name, column)
    &&& after.rows.len() == before.rows.len()
    &&& forall|i: int|
        0 <= i < after.rows.len() ==> row_alike(
            #[trigger] after.rows[i],
            put_in_row(
                before.rows[i],
                column_of(name),
                f(g, field_of(asks_of(g, whole), before.cols, before.rows[i], source)),
            ),
        )
}

/// A field holds the same in two rows that no search tells apart.
pub(in crate::spl) proof fn lemma_field_alike(
    s: Searched,
    cols: Layout,
    a: Record,
    b: Record,
    name: Text,
)
    requires
        row_alike(a, b),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        field_of(s, cols, a, name) == field_of(s, cols, b, name),
{
    lemma_field_cell(s, cols, a, name);
    lemma_field_cell(s, cols, b, name);
    super::pins::lemma_places_read(cols);
    assert(is_read(place_of(cols, name)));
}

/// A stage that writes one column of what a field holds has done what it promises, where the
/// tables that it may leave are ones that the meaning allows.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_revalued(
    me: Lowering,
    from: Table,
    to: Table,
    source: Text,
    name: Text,
    term: Term,
    column: Column,
    f: spec_fn(Ground, Value) -> Value,
    good: spec_fn(Ground, Value) -> bool,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        exists|pin: Table| #[trigger] put_from(from, pin, name, term, column, to),
        worth_of(me, from, source, term, f, good),
        forall|g: Ground, b: Flow, i: int|
            #![trigger may(g, b), b.rows[i]]
            may(g, b) && b.cols == cols_of(from) && 0 <= i < b.rows.len() ==> good(
                g,
                field_of(asks_of(g, me.whole()), cols_of(from), b.rows[i], source),
            ),
        forall|g: Ground, v: Value|
            #![trigger f(g, v)]
            good(g, v) && is_held(known_of(cols_of(from), source), v) ==> is_held(
                column,
                one(f(g, v)),
            ),
        forall|g: Ground, before: Flow, after: Flow| #[trigger]
            may(g, before) && before.cols == cols_of(from) && #[trigger] revalued(
                g,
                me.whole(),
                before,
                after,
                source,
                name,
                column,
                f,
            ) ==> more(g, after),
    ensures
        flows(me, to, more),
{
    let (whole, cols) = (me.whole(), cols_of(from));
    let value = value_at(me, cols, source, f);
    let less = |g: Ground, f: Flow| may(g, f) && f.cols == cols;
    let some = loosely(less);
    lemma_wider_flow(me, from, may, less);
    assert(me.elements() == Map::<Text, Text>::empty()) by {
        reveal(flows);
    }
    assert forall|g: Ground, a: Record, b: Record| row_alike(a, b) implies #[trigger] value(g, a)
        == #[trigger] value(g, b) by {
        lemma_field_alike(asks_of(g, whole), cols, a, b, source);
    }
    assert forall|w: World, here: Scope|
        has_plans(w, names(me)) && is_row(ground(w), whole, cols, here.row) && is_among(
            some,
            ground(w),
            cols,
            here.row,
        ) implies #[trigger] worth(w, term, here, value(ground(w), here.row)) by {
        lemma_asked(me, from, w, here);
        let g = ground(w);
        let near = choose|near: Flow| #[trigger]
            some(g, near) && near.cols == cols && near.rows.contains(here.row);
        let i = choose|i: int| 0 <= i < near.rows.len() && near.rows[i] == here.row;
        let was = choose|was: Flow| #[trigger] less(g, was) && flow_alike(near, was);
        assert(row_alike(near.rows[i], was.rows[i]));
        lemma_field_alike(asks_of(g, whole), cols, here.row, was.rows[i], source);
        assert(good(g, field_of(asks_of(g, whole), cols, here.row, source)));
        assert(asked(me, from, on_row(asks_of(ground(w), whole), cols, here.row), w, here));
    }
    assert forall|g: Ground, row: Record| is_given(me, from, some, g, row) implies is_held(
        column,
        one(#[trigger] value(g, row)),
    ) by {
        let near = choose|near: Flow| #[trigger]
            some(g, near) && near.cols == cols && near.rows.contains(row);
        let i = choose|i: int| 0 <= i < near.rows.len() && near.rows[i] == row;
        let was = choose|was: Flow| #[trigger] less(g, was) && flow_alike(near, was);
        assert(row_alike(near.rows[i], was.rows[i]));
        lemma_field_alike(asks_of(g, whole), cols, row, was.rows[i], source);
        let v = field_of(asks_of(g, whole), cols, row, source);
        assert(good(g, v));
        lemma_field_cell(asks_of(g, whole), cols, row, source);
        lemma_known_held(g, whole, cols, row, source);
    }
    lemma_put_flow(me, from, to, name, term, column, value, less);
    let next = written(some, name, column, value);
    assert forall|g: Ground, r: Flow| #[trigger] next(g, r) && r.cols == cols_of(to) implies more(
        g,
        r,
    ) by {
        let near = choose|near: Flow| #[trigger]
            some(g, near) && r.cols == set_layout(near.cols, name, column) && r.rows.len()
                == near.rows.len() && forall|i: int|
                0 <= i < r.rows.len() ==> row_alike(
                    #[trigger] r.rows[i],
                    put_in_row(near.rows[i], column_of(name), value(g, near.rows[i])),
                );
        let was = choose|was: Flow| #[trigger] less(g, was) && flow_alike(near, was);
        let s = asks_of(g, whole);
        assert forall|i: int| 0 <= i < r.rows.len() implies row_alike(
            #[trigger] r.rows[i],
            put_in_row(was.rows[i], column_of(name), f(g, field_of(s, cols, was.rows[i], source))),
        ) by {
            let (x, y) = (near.rows[i], was.rows[i]);
            assert(row_alike(x, y));
            lemma_field_alike(s, cols, x, y, source);
            lemma_put_alike(r.rows[i], x, y, column_of(name), value(g, x));
        }
        assert(revalued(g, whole, was, r, source, name, column, f));
    }
    lemma_wider_flow(me, to, next, more);
}

/// A row that is one with a column written is that of the meaning, which writes the same of the
/// column, or leaves the row where there is nothing to write.
pub(in crate::spl) proof fn lemma_row_as_said(
    cols: Layout,
    after: Layout,
    r: Record,
    was: Record,
    name: Text,
    v: Value,
    said: Record,
    u: Value,
)
    requires
        is_plain_row(was),
        is_flat(one(v)),
        is_flat(one(u)),
        row_alike(r, put_in_row(was, column_of(name), v)),
        one(u) == one(v),
        u is Missing <==> v is Missing,
        said == put_in_row(was, column_of(name), u) || said == was && one(
            cell(was, column_of(name)),
        ) == one(v) && (cell(was, column_of(name)) is Missing <==> v is Missing),
    ensures
        same_row(after, r, said),
{
    let place = column_of(name);
    lemma_put(was, place, v);
    lemma_put(was, place, u);
    let near = put_in_row(was, place, v);
    lemma_time_names();
    assert(is_read("$time"@) && is_read("$arrived"@));
    assert forall|n: Text| is_read(n) implies (#[trigger] cell(r, n) is Missing <==> cell(
        said,
        n,
    ) is Missing) && one(cell(r, n)) == one(cell(said, n)) by {
        assert(cell(r, n) == cell(near, n));
    }
    lemma_same_row(after, r, said);
}

// ---- makemv
/// What `makemv` splits a field by: a blank where it does not say.
pub(in crate::spl) open spec fn split_by(makemv: Makemv) -> Text {
    match makemv.by {
        Some(t) => t@,
        None => " "@,
    }
}

/// Whether something is said of a `makemv`: not of a list that an earlier command joined with
/// something else than a line feed.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_makemv(cols: Layout, of: Stage, makemv: Makemv) -> bool {
    &&& options_in(of, seq!["delim"@])
    &&& !makemv.joined
    &&& split_by(makemv).len() > 0
    &&& makemv.field matches Some(name) && is_filled(cols, name@)
}

/// The parts of a text that have a character.
pub(in crate::spl) open spec fn full_parts(t: Text, by: Text) -> Seq<Text> {
    split(t, by).filter(|s: Text| s.len() > 0)
}

/// The parts that have a character, of the texts of a value with a line feed between them.
pub(in crate::spl) open spec fn parted(by: Text) -> spec_fn(Value) -> Value {
    |v: Value|
        match tested_text(v) {
            Some(t) => texts(full_parts(t, by)),
            None => Value::Missing,
        }
}

/// Whether a field holds nothing, or what leaves a value that can be counted.
pub(in crate::spl) open spec fn splits(by: Text, v: Value) -> bool {
    v is Missing || (tested_text(v) matches Some(t) && 0 < full_parts(t, by).len()
        <= 0x7fff_ffff_ffff_ffff)
}

/// Whether a column holds no list of one null, which a search sees but does not read.
pub(in crate::spl) open spec fn is_there_or_not(row: Record, place: Text) -> bool {
    one(cell(row, place)) is Missing ==> cell(row, place) is Missing
}

/// Whether a row's field is one that a `makemv` leaves a value of.
#[verifier::opaque]
pub(in crate::spl) open spec fn split_in_reach(
    s: Searched,
    cols: Layout,
    makemv: Makemv,
    row: Record,
) -> bool {
    makemv.field matches Some(name) ==> splits(split_by(makemv), field_of(s, cols, row, name@))
        && is_there_or_not(row, column_of(name@))
}

} // verus!

/// Whether a field is one that a stage may write a column of.
#[verus_spec(r => ensures r == is_filled(cols_of(*table), name@))]
pub(super) fn is_written(name: &str, table: &Table) -> bool {
    let own = name == "_time" || table.arrival && name == "_indextime";
    let timed = matches!(table.column(name).kind, Kind::Time);
    !(super::time::characters(name).is_empty() || has_char(name, '*') || own || timed)
}

/// `makemv`: the parts of a field that have a character.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => carries(*old(lower), table, *final(lower), to) && forall|first: bool| #![trigger stage_said(*old(lower), table, *final(lower), to, *of, first)]
                of.does == Does::Makemv(*makemv) ==> stage_said(*old(lower), table, *final(lower), to, *of, first),
            Err(from) => from == table && *final(lower) == *old(lower) && !told_makemv(cols_of(table), *of, *makemv),
        },
)]
pub(super) fn split_field(
    lower: &mut Lowering<'_>,
    of: &Stage,
    makemv: &Makemv,
    table: Table,
) -> Result<Table, Table> {
    proof! { reveal(told_makemv); }
    let Some(name) = &makemv.field else {
        return Err(table);
    };
    let name = name.as_str();
    let by = match &makemv.by {
        Some(by) => by.as_str(),
        None => " ",
    };
    if makemv.joined
        || super::time::characters(by).is_empty()
        || super::headed::only_option(of, "delim").is_none()
        || !is_written(name, &table)
    {
        return Err(table);
    }
    let read = lower.field(name, &table);
    let text = as_one_text(&read);
    proof_decl! { let ghost (from, one_text) = (table, text); }
    let cut = cut_by(text, by);
    proof_decl! { let ghost all = cut; }
    let kept = without_empty(cut);
    proof_decl! { let ghost term = kept; }
    let to = put(table, name, kept, Column::TEXT);
    proof_decl! { let ghost was = *lower; }
    // Where none is left the field stays, with no value: `mvexpand` drops such a row, and
    // keeps one without the field (measured).
    lower.emptied = true;
    proof! {
        assert(worth_of(was, from, name@, term, everywhere(parted(by@)), whatever())) by {
            assert forall|on: super::meaning::On, w: World, here: Scope| #[trigger]
                asked(was, from, on, w, here) && was.elements() == Map::<Text, Text>::empty()
                implies worth(w, term, here, everywhere(parted(by@))(ground(w), super::meaning::field(on, name@))) by {
                lemma_field_told(was, from, on, w, here, name@, read);
                let v = super::meaning::field(on, name@);
                assert(as_splunk_holds(v));
                assert(super::expression::told_val(read, w, here, super::meaning::values::Made { v, ty: Ty::Field }));
                match tested_text(v) {
                    Some(t) => {
                        assert(worth(w, all, here, texts(split(t, by@))));
                    },
                    None => {
                        assert(worth(w, all, here, Value::Missing));
                    },
                }
            }
        }
        lemma_emptied_goes_on(*lower, was);
        super::stopped::lemma_carries_put(was, from, *lower, to, name@, term, super::table::any_text());
        assert forall|first: bool| #![trigger stage_said(was, from, *lower, to, *of, first)]
            of.does == Does::Makemv(*makemv) implies stage_said(was, from, *lower, to, *of, first) by {
            lemma_split_field(was, from, *lower, to, *of, first, *makemv, name@, term);
        }
    }
    Ok(to)
}

verus! {

/// Some texts, as a list, are what a column may hold.
pub(in crate::spl) proof fn lemma_texts_are_held(all: Seq<Text>)
    requires
        0 < all.len() <= 0x7fff_ffff_ffff_ffff,
    ensures
        is_held(super::table::any_text(), one(texts(all))),
        is_flat(one(texts(all))),
        !(one(texts(all)) is Missing),
{
    let u = texts(all);
    lemma_one_twice(u);
    let items = u->List_0;
    assert(items.len() == all.len());
    assert forall|i: int| 0 <= i < items.len() implies #[trigger] items[i] == Value::Str(
        all[i],
    ) by {}
    if items.len() == 1 {
        reveal_with_fuel(one, 2);
        assert(one(u) == items[0]);
        assert(listed(one(u)) =~= seq![one(u)]);
    } else {
        assert(one(u) == u);
    }
}

/// Nothing is what a column may hold.
proof fn lemma_nothing_held()
    ensures
        is_held(super::table::any_text(), one(Value::Missing)),
        is_flat(one(Value::Missing)),
        tested_text(Value::Missing) is None,
{
    assert(listed(Value::Missing) =~= seq![Value::Missing]);
}

/// What a field gives is a list of texts.
proof fn lemma_parts_held(by: Text, v: Value)
    requires
        splits(by, v),
    ensures
        is_held(super::table::any_text(), one(parted(by)(v))),
        is_flat(one(parted(by)(v))),
        v is Missing ==> parted(by)(v) is Missing,
{
    if v is Missing {
        lemma_nothing_held();
    } else {
        lemma_texts_are_held(full_parts(tested_text(v)->0, by));
    }
}

/// The parts are those of the meaning.
proof fn lemma_as_split(v: Value, by: Text)
    requires
        !(v is Missing),
        one(v) == v,
        tested_text(v) is Some,
    ensures
        split_values(v, by) == parted(by)(v),
{
    let held = texts_held(v);
    let there = |t: Option<Text>| t is Some;
    assert(held.filter(there) =~= held) by {
        assert forall|i: int| 0 <= i < held.len() implies there(#[trigger] held[i]) by {}
        super::revalued::lemma_all_kept(held, there);
    }
    let some = split(tested_text(v)->0, by).filter(|t: Text| t.len() > 0);
    assert(split_values(v, by)->List_0 =~= parted(by)(v)->List_0);
}

/// A filter that all pass leaves them.
pub(in crate::spl) proof fn lemma_all_kept<T>(of: Seq<T>, keep: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> keep(#[trigger] of[i]),
    ensures
        of.filter(keep) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        lemma_all_kept(of.drop_last(), keep);
        assert(keep(of[of.len() - 1]));
        assert(of.drop_last().push(of.last()) =~= of);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_split_field(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    of: Stage,
    first: bool,
    makemv: Makemv,
    name: Text,
    term: Term,
)
    requires
        me == (Lowering { emptied: me.emptied, ..was }),
        of.does == Does::Makemv(makemv),
        makemv.field matches Some(n) && n@ == name,
        exists|pin: Table| #[trigger] put_from(from, pin, name, term, super::table::any_text(), to),
        worth_of(was, from, name, term, everywhere(parted(split_by(makemv))), whatever()),
    ensures
        stage_said(was, from, me, to, of, first),
{
    lemma_emptied_goes_on(me, was);
    if told_makemv(cols_of(from), of, makemv) {
        lemma_makemv_name(cols_of(from), of, makemv);
        let (whole, cols) = (was.whole(), cols_of(from));
        let by = split_by(makemv);
        let (f, column) = (everywhere(parted(by)), super::table::any_text());
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) && reached(whole, cols, of, may) implies flows(
            me,
            to,
            given(whole, of, first, may),
        ) by {
            let more = given(whole, of, first, may);
            assert(cols.elements == Map::<Text, Text>::empty());
            let reach = |g: Ground, b: Flow| may(g, b) && b.cols == cols && rows_plain(b);
            lemma_wider_flow(was, from, may, reach);
            let good = |g: Ground, v: Value| splits(by, v);
            assert forall|g: Ground, b: Flow, i: int|
                #![trigger reach(g, b), b.rows[i]]
                reach(g, b) && b.cols == cols && 0 <= i < b.rows.len() implies good(
                g,
                field_of(asks_of(g, whole), cols, b.rows[i], name),
            ) && is_there_or_not(b.rows[i], column_of(name)) by {
                assert(may(g, b));
                assert(in_reach(asks_of(g, whole), cols, of, b.rows[i]));
                reveal(split_in_reach);
            }
            assert forall|g: Ground, v: Value|
                #![trigger f(g, v)]
                good(g, v) && is_held(known_of(cols, name), v) implies is_held(
                column,
                one(f(g, v)),
            ) by {
                lemma_parts_held(by, v);
            }
            assert forall|g: Ground, before: Flow, after: Flow| #[trigger]
                reach(g, before) && before.cols == cols && #[trigger] revalued(
                    g,
                    whole,
                    before,
                    after,
                    name,
                    name,
                    column,
                    f,
                ) implies more(g, after) by {
                let s = asks_of(g, whole);
                assert forall|i: int| 0 <= i < before.rows.len() implies is_plain_row(
                    #[trigger] before.rows[i],
                ) && splits(by, field_of(s, cols, before.rows[i], name)) && is_there_or_not(
                    before.rows[i],
                    column_of(name),
                ) by {
                    assert(good(g, field_of(s, cols, before.rows[i], name)));
                }
                lemma_split_rows(s, of, makemv, first, name, before, after);
                assert(may(g, before));
            }
            assert(worth_of(was, from, name, term, f, good));
            lemma_revalued(was, from, to, name, name, term, column, f, good, reach, more);
            lemma_flows_on(me, was, to, more);
        }
    }
}

/// Whether each row of a table is one whose columns have one value each.
pub(in crate::spl) open spec fn rows_plain(f: Flow) -> bool {
    forall|i: int| 0 <= i < f.rows.len() ==> is_plain_row(#[trigger] f.rows[i])
}

/// A row after `makemv`, as the meaning has it.
pub(in crate::spl) open spec fn split_row(row: Record, place: Text, by: Text) -> Record {
    if at(row, place) is Missing {
        row
    } else {
        put_in_row(row, place, split_values(at(row, place), by))
    }
}

/// The module's row is that one.
proof fn lemma_split_row(
    s: Searched,
    cols: Layout,
    after: Layout,
    r: Record,
    was: Record,
    name: Text,
    by: Text,
)
    requires
        is_filled(cols, name),
        cols.elements == Map::<Text, Text>::empty(),
        is_plain_row(was),
        is_there_or_not(was, column_of(name)),
        splits(by, field_of(s, cols, was, name)),
        row_alike(r, put_in_row(was, column_of(name), parted(by)(field_of(s, cols, was, name)))),
    ensures
        same_row(after, r, split_row(was, place_of(cols, name), by)),
{
    let v = field_of(s, cols, was, name);
    let place = place_of(cols, name);
    assert(place == column_of(name));
    lemma_field_cell(s, cols, was, name);
    lemma_reads_itself(was, place);
    assert(at(was, place) == v);
    lemma_one_twice(cell(was, place));
    lemma_parts_held(by, v);
    let u = parted(by)(v);
    if v is Missing {
        lemma_row_as_said(cols, after, r, was, name, u, was, u);
    } else {
        lemma_as_split(v, by);
        lemma_row_as_said(cols, after, r, was, name, u, put_in_row(was, place, u), u);
    }
}

/// The field of a `makemv` is one that is written.
proof fn lemma_makemv_name(cols: Layout, of: Stage, makemv: Makemv)
    requires
        told_makemv(cols, of, makemv),
    ensures
        makemv.field matches Some(name) && is_filled(cols, name@),
{
    reveal(told_makemv);
}

/// The module's rows are those of the meaning.
proof fn lemma_split_rows(
    s: Searched,
    of: Stage,
    makemv: Makemv,
    first: bool,
    name: Text,
    before: Flow,
    after: Flow,
)
    requires
        of.does == Does::Makemv(makemv),
        told_makemv(before.cols, of, makemv),
        makemv.field matches Some(n) && n@ == name,
        before.cols.elements == Map::<Text, Text>::empty(),
        forall|i: int|
            0 <= i < before.rows.len() ==> is_plain_row(#[trigger] before.rows[i]) && splits(
                split_by(makemv),
                field_of(s, before.cols, before.rows[i], name),
            ) && is_there_or_not(before.rows[i], column_of(name)),
        after.cols == set_layout(before.cols, name, super::table::any_text()),
        after.rows.len() == before.rows.len(),
        forall|i: int|
            0 <= i < after.rows.len() ==> row_alike(
                #[trigger] after.rows[i],
                put_in_row(
                    before.rows[i],
                    column_of(name),
                    parted(split_by(makemv))(field_of(s, before.cols, before.rows[i], name)),
                ),
            ),
    ensures
        command(s, of, first, before, after),
{
    let (cols, by) = (before.cols, split_by(makemv));
    lemma_makemv_name(cols, of, makemv);
    assert forall|i: int| 0 <= i < after.rows.len() implies same_row(
        after.cols,
        #[trigger] after.rows[i],
        split_row(before.rows[i], place_of(cols, name), by),
    ) by {
        assert(is_plain_row(before.rows[i]));
        lemma_split_row(s, cols, after.cols, after.rows[i], before.rows[i], name, by);
    }
    assert(after.cols == set_layout(cols, name, super::table::any_text()));
    lemma_makemv_command(s, of, makemv, first, name, before, after);
}

/// What a `makemv` gives.
proof fn lemma_makemv_command(
    s: Searched,
    of: Stage,
    makemv: Makemv,
    first: bool,
    name: Text,
    before: Flow,
    after: Flow,
)
    requires
        of.does == Does::Makemv(makemv),
        told_makemv(before.cols, of, makemv),
        makemv.field matches Some(n) && n@ == name,
        after.cols == set_layout(before.cols, name, super::table::any_text()),
        after.rows.len() == before.rows.len(),
        forall|i: int|
            0 <= i < after.rows.len() ==> same_row(
                after.cols,
                #[trigger] after.rows[i],
                split_row(before.rows[i], place_of(before.cols, name), split_by(makemv)),
            ),
    ensures
        command(s, of, first, before, after),
{
    reveal(told_makemv);
    let (place, by) = (place_of(before.cols, name), split_by(makemv));
    let each = |row: Record|
        if at(row, place) is Missing {
            row
        } else {
            put_in_row(row, place, split_values(at(row, place), by))
        };
    assert(same_rows(after.cols, after.rows, before.rows.map_values(each)));
    assert(after.cols.arrival == before.cols.arrival);
}

} // verus!

verus! {

// ---- nomv
/// Whether something is said of a `nomv`.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_nomv(cols: Layout, of: Stage, field: Option<String>) -> bool {
    &&& of.options@.len() == 0
    &&& field matches Some(name) && is_filled(cols, name@) && (known_of(cols, name@).evaluated
        || !known_of(cols, name@).list)
}

/// The text of a list's values with a line feed between them; a column of one value as it is.
pub(in crate::spl) open spec fn as_lines(list: bool) -> spec_fn(Value) -> Value {
    |v: Value|
        if !list {
            v
        } else {
            match tested_text(v) {
                Some(t) => Value::Str(t),
                None => Value::Missing,
            }
        }
}

/// Whether a column that may have a list has one, or a text, or nothing.
pub(in crate::spl) open spec fn is_lined(list: bool, v: Value) -> bool {
    list ==> v is List || v is Str || v is Missing
}

/// Whether a row's field is one that a `nomv` is told of.
#[verifier::opaque]
pub(in crate::spl) open spec fn nomv_in_reach(
    s: Searched,
    cols: Layout,
    field: Option<String>,
    row: Record,
) -> bool {
    field matches Some(name) ==> is_lined(known_of(cols, name@).list, field_of(s, cols, row, name@))
        && is_there_or_not(row, column_of(name@))
}

} // verus!

/// `nomv`: the values of a list that `eval` made, with a line feed between them.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => carries(*old(lower), table, *final(lower), to) && forall|first: bool| #![trigger stage_said(*old(lower), table, *final(lower), to, *of, first)]
                of.does == Does::Nomv(*field) ==> stage_said(*old(lower), table, *final(lower), to, *of, first),
            Err(from) => from == table && *final(lower) == *old(lower) && !told_nomv(cols_of(table), *of, *field),
        },
)]
#[expect(clippy::ref_option, reason = "the contract names the field as it is")]
pub(super) fn one_line_field(
    lower: &mut Lowering<'_>,
    of: &Stage,
    field: &Option<String>,
    table: Table,
) -> Result<Table, Table> {
    proof! { reveal(told_nomv); }
    let Some(name) = field else {
        return Err(table);
    };
    let name = name.as_str();
    let was = table.column(name);
    if !of.options.as_slice().is_empty() || !is_written(name, &table) || was.list && !was.evaluated
    {
        return Err(table);
    }
    let read = lower.field(name, &table);
    proof_decl! { let ghost held = read; }
    let term = if was.list {
        as_one_text(&read)
    } else {
        read.term
    };
    let column = Column {
        kind: if was.list { Kind::Text } else { was.kind },
        list: false,
        evaluated: was.evaluated,
    };
    proof_decl! { let ghost (from, made, me) = (table, term, *lower); }
    let to = put(table, name, term, column);
    proof! {
        assert(worth_of(me, from, name@, made, everywhere(as_lines(was.list)), whatever())) by {
            assert forall|on: super::meaning::On, w: World, here: Scope| #[trigger]
                asked(me, from, on, w, here) && me.elements() == Map::<Text, Text>::empty()
                implies worth(w, made, here, everywhere(as_lines(was.list))(ground(w), super::meaning::field(on, name@))) by {
                lemma_field_told(me, from, on, w, here, name@, held);
                let v = super::meaning::field(on, name@);
                let a = super::meaning::values::Made { v, ty: Ty::Field };
                assert(as_splunk_holds(v));
                assert(super::expression::told_val(held, w, here, a));
                if was.list {
                    lemma_line_value(held, w, here, a);
                }
            }
        }
        lemma_goes_on_itself(me);
        super::stopped::lemma_carries_put(me, from, me, to, name@, made, column);
        assert forall|first: bool| #![trigger stage_said(me, from, *lower, to, *of, first)]
            of.does == Does::Nomv(*field) implies stage_said(me, from, *lower, to, *of, first) by {
            lemma_nomv_field(me, from, to, *of, first, *field, name@, made);
        }
    }
    Ok(to)
}

verus! {

/// A list's lines are a text, and nothing where it has none.
proof fn lemma_line_value(
    of: super::expression::Val,
    w: World,
    at: Scope,
    a: super::meaning::values::Made,
)
    requires
        of.list,
        super::expression::told_val(of, w, at, a),
        as_splunk_holds(a.v),
        as_text(super::expression::lines::one_line(of, a.v)) == tested_text(a.v),
    ensures
        super::expression::lines::one_line(of, a.v) == as_lines(true)(a.v),
{
}

/// What a `nomv` writes is what its column may hold.
proof fn lemma_lines_held(was: Column, column: Column, v: Value)
    requires
        is_held(was, v),
        is_lined(was.list, v),
        column == (Column {
            kind: if was.list {
                Kind::Text
            } else {
                was.kind
            },
            list: false,
            ..was
        }),
    ensures
        is_held(column, one(as_lines(was.list)(v))),
        v is Missing <==> as_lines(was.list)(v) is Missing,
        is_flat(one(as_lines(was.list)(v))),
{
    if was.list && !(v is Missing) {
        lemma_has_text(was, v);
    }
    if !was.list || v is Missing {
        lemma_nothing_held();
    }
}

/// One value that Splunk has has a text.
proof fn lemma_one_has_text(x: Value)
    requires
        !(x is Bool) && !(x is Duration) && !(x is List) && !(x is Map) && !(x is Missing) && !(
        x is Time),
    ensures
        super::meaning::terms::text_of(x) is Some,
{
}

/// A value that Splunk has and that is a text or some has a text.
pub(in crate::spl) proof fn lemma_has_text(known: Column, v: Value)
    requires
        super::meaning::can_hold(known, v),
        v is List || v is Str,
        one(v) == v,
        is_flat(v),
        as_splunk_holds(v),
    ensures
        tested_text(v) is Some,
        v is Str ==> tested_text(v) == Some(v->Str_0),
{
    let held = texts_held(v);
    let items = listed(v);
    assert(items.len() > 0);
    assert forall|i: int| 0 <= i < held.len() implies (#[trigger] held[i]) is Some by {
        let x = items[i];
        assert(!(x is List) && !(x is Map) && !(x is Missing));
        assert(super::meaning::is_of(known.kind, x));
        assert(!(x is Bool) && !(x is Duration)) by {
            if v is List {
                assert(v->List_0[i] == x);
            }
        }
        lemma_one_has_text(x);
    }
    if v is Str {
        let t = v->Str_0;
        let texts = held.map_values(|t: Option<Text>| t->0);
        assert(texts =~= seq![t]) by {
            assert(items =~= seq![v]);
            assert(held[0] == Some(t));
        }
        lemma_joined_one(t);
    }
}

/// One text is joined to itself.
proof fn lemma_joined_one(t: Text)
    ensures
        joined(seq![t], seq!['\n']) == t,
{
    reveal_with_fuel(joined, 2);
    assert(joined(seq![t], seq!['\n']) =~= t);
}

#[verifier::spinoff_prover]
proof fn lemma_nomv_field(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    field: Option<String>,
    name: Text,
    term: Term,
)
    requires
        of.does == Does::Nomv(field),
        field matches Some(n) && n@ == name,
        exists|pin: Table| #[trigger]
            put_from(
                from,
                pin,
                name,
                term,
                lined_column(known_of(from.layout(Map::empty()), name)),
                to,
            ),
        worth_of(
            me,
            from,
            name,
            term,
            everywhere(as_lines(known_of(cols_of(from), name).list)),
            whatever(),
        ),
    ensures
        stage_said(me, from, me, to, of, first),
{
    lemma_goes_on_itself(me);
    if told_nomv(cols_of(from), of, field) {
        let (whole, cols) = (me.whole(), cols_of(from));
        let was = known_of(cols, name);
        let (f, column) = (everywhere(as_lines(was.list)), lined_column(was));
        assert(is_filled(cols, name)) by {
            reveal(told_nomv);
        }
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(me, from, may) && reached(whole, cols, of, may) implies flows(
            me,
            to,
            given(whole, of, first, may),
        ) by {
            let more = given(whole, of, first, may);
            assert(cols.elements == Map::<Text, Text>::empty());
            let reach = |g: Ground, b: Flow|
                may(g, b) && b.cols == cols && super::flows::rows_in(g, whole, b);
            lemma_wider_flow(me, from, may, reach);
            let good = |g: Ground, v: Value| is_lined(was.list, v);
            assert forall|g: Ground, b: Flow, i: int|
                #![trigger reach(g, b), b.rows[i]]
                reach(g, b) && b.cols == cols && 0 <= i < b.rows.len() implies good(
                g,
                field_of(asks_of(g, whole), cols, b.rows[i], name),
            ) && is_there_or_not(b.rows[i], column_of(name)) by {
                assert(may(g, b));
                assert(in_reach(asks_of(g, whole), cols, of, b.rows[i]));
                reveal(nomv_in_reach);
            }
            assert forall|g: Ground, v: Value|
                #![trigger f(g, v)]
                good(g, v) && is_held(was, v) implies is_held(column, one(f(g, v))) by {
                lemma_lines_held(was, column, v);
            }
            assert forall|g: Ground, before: Flow, after: Flow| #[trigger]
                reach(g, before) && before.cols == cols && #[trigger] revalued(
                    g,
                    whole,
                    before,
                    after,
                    name,
                    name,
                    column,
                    f,
                ) implies more(g, after) by {
                let s = asks_of(g, whole);
                let place = place_of(cols, name);
                assert forall|i: int| 0 <= i < after.rows.len() implies same_row(
                    after.cols,
                    #[trigger] after.rows[i],
                    nomv_row(place, before.rows[i]),
                ) by {
                    assert(super::flows::is_row(g, whole, cols, before.rows[i]));
                    assert(good(g, field_of(s, cols, before.rows[i], name)));
                    lemma_nomv_row(g, whole, cols, after.cols, after.rows[i], before.rows[i], name);
                }
                lemma_nomv_command(s, of, field, first, name, before, after);
                assert(may(g, before));
            }
            assert(worth_of(me, from, name, term, f, good));
            lemma_revalued(me, from, to, name, name, term, column, f, good, reach, more);
        }
    }
}

/// What is known of a column after a `nomv`.
pub(in crate::spl) open spec fn lined_column(was: Column) -> Column {
    Column {
        kind: if was.list {
            Kind::Text
        } else {
            was.kind
        },
        list: false,
        ..was
    }
}

/// The module's row is that of the meaning.
proof fn lemma_nomv_row(
    g: Ground,
    whole: super::held::Whole,
    cols: Layout,
    after: Layout,
    r: Record,
    was: Record,
    name: Text,
)
    requires
        is_filled(cols, name),
        cols.elements == Map::<Text, Text>::empty(),
        is_row(g, whole, cols, was),
        is_there_or_not(was, column_of(name)),
        is_lined(known_of(cols, name).list, field_of(asks_of(g, whole), cols, was, name)),
        row_alike(
            r,
            put_in_row(
                was,
                column_of(name),
                as_lines(known_of(cols, name).list)(field_of(asks_of(g, whole), cols, was, name)),
            ),
        ),
    ensures
        same_row(after, r, nomv_row(place_of(cols, name), was)),
{
    let s = asks_of(g, whole);
    let v = field_of(s, cols, was, name);
    let known = known_of(cols, name);
    let place = place_of(cols, name);
    assert(place == column_of(name));
    lemma_field_cell(s, cols, was, name);
    lemma_reads_itself(was, place);
    lemma_one_twice(cell(was, place));
    lemma_known_held(g, whole, cols, was, name);
    assert(at(was, place) == v);
    lemma_lines_held(known, lined_column(known), v);
    let u = as_lines(known.list)(v);
    if v is List {
        lemma_has_text(known, v);
        let held = texts_held(v);
        assert(held.map_values(|t: Option<Text>| t->0) =~= held.map_values(
            |t: Option<Text>|
                match t {
                    Some(t) => t,
                    None => Seq::empty(),
                },
        ));
    } else if v is Str {
        lemma_has_text(known, v);
    }
    lemma_row_as_said(cols, after, r, was, name, u, nomv_row(place, was), u);
}

/// What a `nomv` gives.
proof fn lemma_nomv_command(
    s: Searched,
    of: Stage,
    field: Option<String>,
    first: bool,
    name: Text,
    before: Flow,
    after: Flow,
)
    requires
        of.does == Does::Nomv(field),
        told_nomv(before.cols, of, field),
        field matches Some(n) && n@ == name,
        after.cols == set_layout(before.cols, name, lined_column(known_of(before.cols, name))),
        after.rows.len() == before.rows.len(),
        forall|i: int|
            0 <= i < after.rows.len() ==> same_row(
                after.cols,
                #[trigger] after.rows[i],
                nomv_row(place_of(before.cols, name), before.rows[i]),
            ),
    ensures
        command(s, of, first, before, after),
{
    reveal(told_nomv);
    let place = place_of(before.cols, name);
    let each = |row: Record| nomv_row(place, row);
    assert(same_rows(after.cols, after.rows, before.rows.map_values(each)));
    assert(after.cols.arrival == before.cols.arrival);
}

} // verus!
