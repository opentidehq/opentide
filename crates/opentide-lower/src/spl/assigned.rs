//! `eval`: each assignment writes one column, and is asked of the row as those before left it.
//!
//! What is proved: after `n` assignments the table has the rows that `eval_row` gives after `n`,
//! but for a column that was set to nothing, which the module's row keeps ([`so_far`]). An
//! expression reads the same of both ([`alike`](super::alike)).
//!
//! Left out: a name with a `{` in it, which stands for the value of a field (the meaning takes it
//! for a name like any other, the lowering makes a box).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::as_map;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one};

#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::alike::{alike, lemma_alike_told};
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, lemma_put, lemma_put_cells, lemma_reads_itself, lemma_same_row, lemma_same_visible,
};
#[cfg(verus_keep_ghost)]
use super::expression::reach::told_reach;
#[cfg(verus_keep_ghost)]
use super::expression::{asked, cut_free, told_covered, told_known, told_made, value_said};
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, goes_on, is_among, is_given, is_row, lemma_aside_goes_on, lemma_asked,
    lemma_eased, lemma_flows_on, lemma_goes_on_after, lemma_goes_on_itself, lemma_goes_on_same,
    lemma_wider_flow, names, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::held::is_flat;
#[cfg(verus_keep_ghost)]
use super::laid::runs_like;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    assigned_layout, eval_layout, eval_row, eval_said, is_assignment, put as put_in_row, same_rows,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command, on_row, rows};
#[cfg(verus_keep_ghost)]
use super::meaning::values::operators::{chained, folded, terms_joined, tight};
#[cfg(verus_keep_ghost)]
use super::meaning::values::typing::{
    Checked, checked, either_column, join_column, join_type, known, one_column, picked,
};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{named, one_field};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, column_of, known_of};
#[cfg(verus_keep_ghost)]
use super::pins::{
    flow_alike, is_held, is_read, lemma_places_read, lemma_put_flow, loosely, put_from, row_alike,
    set_layout, written,
};
use super::plain::Assigned;
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Expr, Join, Says, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{given, lemma_at, reached, stage_said, told_stage};
#[cfg(verus_keep_ghost)]
use super::stopped::{carries, lemma_carries_eased, lemma_carries_placed, lemma_carries_put};
#[cfg(verus_keep_ghost)]
use super::table::{Column, Table};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::dressed;
#[cfg(verus_keep_ghost)]
use crate::told::applied::lemma_with_map;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

/// Whether something is said of an `eval`: each part is an assignment that Splunk takes, of a
/// name that is written whole and an expression of the kinds that are proved.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_eval(cols: Layout, parts: Seq<Assigned>) -> bool {
    &&& eval_said(cols, parts)
    &&& forall|i: int|
        0 <= i < parts.len() ==> {
            &&& told_covered(eval_layout(cols, parts, i as nat), (#[trigger] parts[i]).value->0)
            &&& !parts[i].name@.contains('{')
        }
}

/// Each part of an `eval` of which something is said is an assignment of a name written whole.
#[verifier::spinoff_prover]
proof fn lemma_whole_part(cols: Layout, parts: Seq<Assigned>, i: int)
    requires
        told_eval(cols, parts),
        0 <= i < parts.len(),
    ensures
        is_assignment(parts[i]),
        !parts[i].name@.contains('{'),
        told_covered(eval_layout(cols, parts, i as nat), parts[i].value->0),
{
    hide(eval_layout);
    hide(rows::eval_refused);
    reveal(told_eval);
}

/// Whether each expression of an `eval` is within what is proved, on the row that it is asked of.
#[verifier::opaque]
pub(in crate::spl) open spec fn eval_in_reach(
    s: Searched,
    cols: Layout,
    parts: Seq<Assigned>,
    row: Record,
) -> bool {
    forall|i: int|
        0 <= i < parts.len() ==> told_reach(
            on_row(s, eval_layout(cols, parts, i as nat), eval_row(s, cols, parts, i as nat, row)),
            (#[trigger] parts[i]).value->0,
        )
}

/// The tables after the first `n` assignments.
pub(in crate::spl) open spec fn so_far(
    whole: Whole,
    parts: Seq<Assigned>,
    n: nat,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|before: Flow| #[trigger]
            may(g, before) && after_some(asks_of(g, whole), parts, n, before, f)
}

/// Whether a table has the rows of another after the first `n` assignments.
pub(in crate::spl) open spec fn after_some(
    s: Searched,
    parts: Seq<Assigned>,
    n: nat,
    before: Flow,
    f: Flow,
) -> bool {
    &&& f.cols == eval_layout(before.cols, parts, n)
    &&& f.rows.len() == before.rows.len()
    &&& forall|i: int|
        0 <= i < f.rows.len() ==> row_alike(
            #[trigger] f.rows[i],
            eval_row(s, before.cols, parts, n, before.rows[i]),
        )
}

} // verus!

/// Whether each part of an `eval` is an assignment whose name is written whole: `eval "a{f}"=1`
/// sets the field that `a` and the value of `f` name.
#[verus_spec(r =>
    ensures
        r ==> all@.len() > 0,
        r ==> forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]).value is Some,
        !r ==> forall|cols: Layout| !#[trigger] told_eval(cols, all@),
)]
pub(super) fn all_whole(all: &[Assigned]) -> bool {
    if all.is_empty() {
        proof! {
            assert forall|cols: Layout| !#[trigger] told_eval(cols, all@) by {
                reveal(told_eval);
            }
        }
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).value is Some,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let one = &all[i];
        proof! {
            assert(all@[i as int] == *one);
            assert forall|cols: Layout| #[trigger] told_eval(cols, all@) implies is_assignment(*one)
                && !one.name@.contains('{') by {
                lemma_whole_part(cols, all@, i as int);
            }
        }
        if one.minus || one.value.is_none() || has_char(&one.name, '{') {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a text has a character.
#[verus_spec(r =>
    ensures
        r == text@.contains(of),
)]
pub(super) fn has_char(text: &str, of: char) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            forall|i: int| 0 <= i < iter.index() ==> (#[trigger] text@[i]) != of,
    ))]
    for c in text.chars() {
        if c == of {
            proof! { assert(text@[iter.index() as int] == of); }
            return true;
        }
    }
    false
}

verus! {

// ---- The rows as an expression reads them
/// Two rows that a search cannot tell apart are one to an expression.
pub(in crate::spl) proof fn lemma_row_alike(s: Searched, cols: Layout, a: Record, b: Record)
    requires
        row_alike(a, b),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        alike(on_row(s, cols, a), on_row(s, cols, b)),
{
    let (x, y) = (on_row(s, cols, a), on_row(s, cols, b));
    assert forall|n: Text| !opentide_semantics::value::own(n) implies #[trigger] cell(a, n) == cell(
        b,
        n,
    ) by {
        assert(is_read(n));
    }
    lemma_same_visible(a, b);
    assert forall|n: Text| is_read(n) implies #[trigger] super::meaning::read(x, n)
        == super::meaning::read(y, n) by {
        lemma_reads_itself(a, n);
        lemma_reads_itself(b, n);
    }
    super::alike::lemma_alike(x, y);
}

/// What an expression gives of each row of a table.
pub(in crate::spl) open spec fn value_of(whole: Whole, cols: Layout, of: Expr) -> spec_fn(
    Ground,
    Record,
) -> Value {
    |g: Ground, row: Record| told_made(on_row(asks_of(g, whole), cols, row), of).v
}

// ---- What is known of a value
/// What is known of an expression's value is that something made it.
#[verifier::spinoff_prover]
proof fn lemma_made_by(cols: Layout, of: Expr)
    ensures
        known(cols, of).evaluated,
    decreases of,
{
    hide(join_column);
    hide(join_type);
    hide(one_field);
    hide(named);
    hide(checked);
    hide(known_of);
    hide(chained);
    hide(picked);
    hide(either_column);
    assert forall|first: Known, rest: Seq<(Join, Known)>, by: spec_fn(Join, Known, Known) -> Known|
        first.0.evaluated && (forall|j: Join, a: (Column, Checked), b: (Column, Checked)|
            (#[trigger] by(j, a, b)).0.evaluated) implies (#[trigger] chained(
        first,
        rest,
        by,
    )).0.evaluated by {
        lemma_chained_keeps(first, rest, by);
    }
    assert forall|join: Join, a: Column, b: Column, x: Checked, y: Checked|
        (#[trigger] join_column(join, a, b, x, y)).evaluated by {
        reveal(join_column);
    }
    assert forall|a: Column, b: Column| (#[trigger] either_column(a, b)).evaluated by {
        reveal(either_column);
    }
    match of.says {
        Says::Plus(a) => lemma_made_by(cols, *a),
        Says::Chain(first, _) => lemma_made_by(cols, *first),
        Says::Call(_, parts) => {
            assert forall|columns: Seq<Column>, types: Seq<Checked>, from: int, step: int|
                (forall|i: int|
                    0 <= i < columns.len() ==> (#[trigger] columns[i]).evaluated) implies (
            #[trigger] picked(columns, types, from, step)).evaluated by {
                reveal(picked);
                lemma_picked(columns, types, from, step);
            }
            assert forall|i: int| 0 <= i < parts@.len() implies known(
                cols,
                #[trigger] parts@[i],
            ).evaluated by {
                lemma_made_by(cols, parts@[i]);
            }
        },
        _ => {},
    }
}

proof fn lemma_picked(columns: Seq<Column>, types: Seq<Checked>, from: int, step: int)
    requires
        forall|i: int| 0 <= i < columns.len() ==> (#[trigger] columns[i]).evaluated,
    ensures
        one_column(columns, types, from, step) matches Some(of) ==> of.evaluated,
    decreases
            if from < columns.len() {
                columns.len() - from
            } else {
                0
            },
{
    if 0 <= from < columns.len() && from < types.len() && step > 0 {
        lemma_picked(columns, types, from + step, step);
    }
}

#[cfg(verus_keep_ghost)]
type Known = (Column, Checked);

proof fn lemma_folded_keeps(
    first: Known,
    rest: Seq<(Join, Known)>,
    by: spec_fn(Join, Known, Known) -> Known,
)
    requires
        first.0.evaluated,
        forall|j: Join, a: Known, b: Known| (#[trigger] by(j, a, b)).0.evaluated,
    ensures
        folded(first, rest, by).0.evaluated,
    decreases rest.len(),
{
    if rest.len() > 0 {
        lemma_folded_keeps(by(rest[0].0, first, rest[0].1), rest.skip(1), by);
    }
}

proof fn lemma_terms_keep(
    first: Known,
    rest: Seq<(Join, Known)>,
    by: spec_fn(Join, Known, Known) -> Known,
)
    requires
        first.0.evaluated,
        forall|j: Join, a: Known, b: Known| (#[trigger] by(j, a, b)).0.evaluated,
    ensures
        terms_joined(first, rest, by).0.evaluated,
    decreases rest.len(),
{
    if rest.len() > 0 {
        let after = rest.skip(1);
        let n = tight(after);
        lemma_terms_keep(
            by(rest[0].0, first, folded(rest[0].1, after.take(n), by)),
            after.skip(n),
            by,
        );
    }
}

proof fn lemma_chained_keeps(
    first: Known,
    rest: Seq<(Join, Known)>,
    by: spec_fn(Join, Known, Known) -> Known,
)
    requires
        first.0.evaluated,
        forall|j: Join, a: Known, b: Known| (#[trigger] by(j, a, b)).0.evaluated,
    ensures
        chained(first, rest, by).0.evaluated,
{
    let n = tight(rest);
    lemma_folded_keeps(first, rest.take(n), by);
    lemma_terms_keep(folded(first, rest.take(n), by), rest.skip(n), by);
}

// ---- One assignment
/// Before the first assignment the table is as it was.
pub(in crate::spl) proof fn lemma_none_yet(
    me: Lowering,
    table: Table,
    parts: Seq<Assigned>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, table, may),
    ensures
        flows(me, table, so_far(me.whole(), parts, 0, may)),
{
    let more = so_far(me.whole(), parts, 0, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == cols_of(table) && rows_in(g, me.whole(), f) implies more(g, f) by {
        assert(after_some(asks_of(g, me.whole()), parts, 0, f, f));
    }
    lemma_wider_flow(me, table, may, more);
}

proof fn lemma_alike_on(a: Record, b: Record, c: Record)
    requires
        row_alike(a, b),
        row_alike(b, c),
    ensures
        row_alike(a, c),
{
    assert forall|name: Text| #[trigger] is_read(name) implies cell(a, name) == cell(c, name) by {
        assert(cell(a, name) == cell(b, name));
    }
}

/// Where the rows are those after the first `n` assignments, the next one may be asked of them.
#[verifier::spinoff_prover]
proof fn lemma_next_asked(
    whole: Whole,
    cols: Layout,
    parts: Seq<Assigned>,
    n: nat,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    now: Layout,
    row: Record,
)
    requires
        n < parts.len(),
        cols.elements == Map::<Text, Text>::empty(),
        now == eval_layout(cols, parts, n),
        now.elements == Map::<Text, Text>::empty(),
        is_among(loosely(so_far(whole, parts, n, may)), g, now, row),
        forall|before: Flow, i: int|
            #![trigger may(g, before), before.rows[i]]
            may(g, before) && 0 <= i < before.rows.len() ==> before.cols == cols && eval_in_reach(
                asks_of(g, whole),
                cols,
                parts,
                before.rows[i],
            ),
    ensures
        told_reach(on_row(asks_of(g, whole), now, row), parts[n as int].value->0),
{
    hide(eval_row);
    hide(eval_layout);
    hide(row_alike);
    let s = asks_of(g, whole);
    let some = so_far(whole, parts, n, may);
    let f = choose|f: Flow| #[trigger] loosely(some)(g, f) && f.cols == now && f.rows.contains(row);
    let was = choose|was: Flow| #[trigger] some(g, was) && flow_alike(f, was);
    let before = choose|before: Flow| #[trigger]
        may(g, before) && after_some(s, parts, n, before, was);
    let i = choose|i: int| 0 <= i < f.rows.len() && f.rows[i] == row;
    assert(row_alike(f.rows[i], was.rows[i]));
    assert(row_alike(was.rows[i], eval_row(s, before.cols, parts, n, before.rows[i])));
    let meant = eval_row(s, cols, parts, n, before.rows[i]);
    assert(eval_in_reach(s, cols, parts, before.rows[i]));
    reveal(eval_in_reach);
    lemma_alike_on(row, was.rows[i], meant);
    lemma_row_alike(s, now, row, meant);
    lemma_alike_told(on_row(s, now, row), on_row(s, now, meant), parts[n as int].value->0);
}

/// One assignment more.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_assigned(
    me: Lowering,
    from: Table,
    to: Table,
    cols: Layout,
    parts: Seq<Assigned>,
    n: nat,
    val: super::expression::Val,
    column: Column,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, so_far(me.whole(), parts, n, may)),
        n < parts.len(),
        told_eval(cols, parts),
        cols.elements == Map::<Text, Text>::empty(),
        cols_of(from) == eval_layout(cols, parts, n),
        value_said(me, from, parts[n as int].value->0, val),
        column == (Column { kind: val.kind, list: val.list, evaluated: true }),
        exists|pin: Table| #[trigger]
            put_from(from, pin, parts[n as int].name@, val.term, column, to),
        forall|g: Ground, before: Flow, i: int|
            #![trigger may(g, before), before.rows[i]]
            may(g, before) && 0 <= i < before.rows.len() ==> before.cols == cols && eval_in_reach(
                asks_of(g, me.whole()),
                cols,
                parts,
                before.rows[i],
            ),
        forall|g: Ground, before: Flow| #[trigger] may(g, before) ==> before.cols == cols,
    ensures
        flows(me, to, so_far(me.whole(), parts, n + 1, may)),
        cols_of(to) == eval_layout(cols, parts, n + 1),
{
    let whole = me.whole();
    let a = parts[n as int];
    let (name, of) = (a.name@, a.value->0);
    let now = cols_of(from);
    let some = so_far(whole, parts, n, may);
    let value = value_of(whole, now, of);
    assert(told_covered(now, of)) by {
        lemma_whole_part(cols, parts, n as int);
    }
    assert(me.elements() == Map::<Text, Text>::empty()) by {
        reveal(flows);
    }
    assert(now.elements == Map::<Text, Text>::empty());
    assert(column == known(now, of)) by {
        reveal(told_known);
        lemma_made_by(now, of);
    }
    assert(eval_layout(cols, parts, n + 1) == assigned_layout(now, name, of));
    assert(set_layout(now, name, column) == assigned_layout(now, name, of));
    assert forall|g: Ground, x: Record, y: Record| row_alike(x, y) implies #[trigger] value(g, x)
        == #[trigger] value(g, y) by {
        lemma_row_alike(asks_of(g, whole), now, x, y);
        lemma_alike_told(on_row(asks_of(g, whole), now, x), on_row(asks_of(g, whole), now, y), of);
    }
    assert forall|w: World, here: Scope|
        has_plans(w, names(me)) && is_row(ground(w), whole, now, here.row) && is_among(
            loosely(some),
            ground(w),
            now,
            here.row,
        ) implies #[trigger] worth(w, val.term, here, value(ground(w), here.row)) && is_held(
        column,
        value(ground(w), here.row),
    ) by {
        let g = ground(w);
        lemma_next_asked(whole, cols, parts, n, may, g, now, here.row);
        lemma_asked(me, from, w, here);
        let on = on_row(asks_of(g, whole), now, here.row);
        assert(asked(me, from, on, w, here));
        lemma_value_held(told_made(on, of), column);
    }
    assert forall|g: Ground, row: Record| is_given(me, from, loosely(some), g, row) implies is_held(
        column,
        #[trigger] value(g, row),
    ) by {
        let w = choose|w: World| #[trigger] has_plans(w, names(me)) && ground(w) == g;
        let here = Scope { row, ..arbitrary() };
        assert(worth(w, val.term, here, value(ground(w), here.row)));
    }
    lemma_put_flow(me, from, to, name, val.term, column, value, some);
    let got = written(loosely(some), name, column, value);
    let more = so_far(whole, parts, n + 1, may);
    assert forall|g: Ground, f: Flow| #[trigger] got(g, f) implies more(g, f) by {
        lemma_written_more(whole, cols, parts, n, may, column, g, f);
    }
    lemma_wider_flow(me, to, got, more);
}

/// What an expression gives is what its column holds.
proof fn lemma_value_held(a: super::meaning::values::Made, column: Column)
    requires
        super::expression::sides::typed(a),
        super::expression::held_by(column.kind, column.list, a.v),
    ensures
        is_held(column, a.v),
{
    if let Value::List(items) = a.v {
        assert forall|i: int| 0 <= i < items.len() implies super::expression::sides::of_a_list(
            #[trigger] items[i],
        ) by {}
        assert(opentide_semantics::value::listed(a.v) == items);
    }
}

/// The rows after one assignment more are those that the meaning gives, as far as a search sees.
proof fn lemma_written_more(
    whole: Whole,
    cols: Layout,
    parts: Seq<Assigned>,
    n: nat,
    may: spec_fn(Ground, Flow) -> bool,
    column: Column,
    g: Ground,
    f: Flow,
)
    requires
        n < parts.len(),
        cols.elements == Map::<Text, Text>::empty(),
        eval_layout(cols, parts, n).elements == Map::<Text, Text>::empty(),
        column == known(eval_layout(cols, parts, n), parts[n as int].value->0),
        forall|before: Flow| #[trigger] may(g, before) ==> before.cols == cols,
        written(
            loosely(so_far(whole, parts, n, may)),
            parts[n as int].name@,
            column,
            value_of(whole, eval_layout(cols, parts, n), parts[n as int].value->0),
        )(g, f),
    ensures
        so_far(whole, parts, n + 1, may)(g, f),
{
    let s = asks_of(g, whole);
    let a = parts[n as int];
    let (name, of) = (a.name@, a.value->0);
    let now = eval_layout(cols, parts, n);
    let value = value_of(whole, now, of);
    let some = so_far(whole, parts, n, may);
    let near = choose|near: Flow| #[trigger]
        loosely(some)(g, near) && f.cols == set_layout(near.cols, name, column) && f.rows.len()
            == near.rows.len() && forall|i: int|
            0 <= i < f.rows.len() ==> row_alike(
                #[trigger] f.rows[i],
                put_in_row(near.rows[i], column_of(name), value(g, near.rows[i])),
            );
    let was = choose|was: Flow| #[trigger] some(g, was) && flow_alike(near, was);
    let before = choose|before: Flow| #[trigger]
        may(g, before) && after_some(s, parts, n, before, was);
    assert forall|i: int| 0 <= i < f.rows.len() implies row_alike(
        #[trigger] f.rows[i],
        eval_row(s, before.cols, parts, n + 1, before.rows[i]),
    ) by {
        assert(row_alike(near.rows[i], was.rows[i]));
        assert(row_alike(was.rows[i], eval_row(s, cols, parts, n, before.rows[i])));
        let (x, y) = (near.rows[i], eval_row(s, cols, parts, n, before.rows[i]));
        assert(row_alike(x, y));
        lemma_row_alike(s, now, x, y);
        lemma_alike_told(on_row(s, now, x), on_row(s, now, y), of);
        reveal(told_made);
        lemma_put_alike(f.rows[i], x, y, column_of(name), value(g, x));
    }
    assert(after_some(s, parts, n + 1, before, f));
}

/// Two rows alike are alike with one column written, or taken away.
pub(in crate::spl) proof fn lemma_put_alike(r: Record, x: Record, y: Record, name: Text, v: Value)
    requires
        row_alike(x, y),
        row_alike(r, put_in_row(x, name, v)),
    ensures
        row_alike(r, put_in_row(y, name, v)),
{
    let (p, q) = (put_in_row(x, name, v), put_in_row(y, name, v));
    lemma_put_cells(x, name, v);
    lemma_put_cells(y, name, v);
    assert(is_flat(one(v))) by {
        if !(v is Missing) {
            assert(as_map(p).contains_key(name) && as_map(p)[name] == v) by {
                lemma_with_map(x, name, v);
            }
        }
    }
    lemma_put(y, name, v);
    assert forall|n: Text| #[trigger] is_read(n) implies cell(r, n) == cell(q, n) by {
        assert(cell(r, n) == cell(p, n));
        assert(cell(x, n) == cell(y, n));
    }
}

// ---- All of them
/// After the last assignment the table is one that `eval` may give.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_all_assigned(
    me: Lowering,
    table: Table,
    of: Stage,
    parts: Seq<Assigned>,
    cols: Layout,
    first: bool,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, table, so_far(me.whole(), parts, parts.len(), may)),
        of.does matches Does::Eval(Some(all)) && all@ == parts,
        told_eval(cols, parts),
        forall|g: Ground, before: Flow| #[trigger] may(g, before) ==> before.cols == cols,
    ensures
        flows(me, table, given(me.whole(), of, first, may)),
{
    hide(eval_row);
    hide(eval_layout);
    hide(eval_said);
    reveal(told_eval);
    let whole = me.whole();
    let n = parts.len();
    let (some, more) = (so_far(whole, parts, n, may), given(whole, of, first, may));
    assert forall|g: Ground, f: Flow| #[trigger] some(g, f) implies more(g, f) by {
        let s = asks_of(g, whole);
        let before = choose|before: Flow| #[trigger]
            may(g, before) && after_some(s, parts, n, before, f);
        let each = |row: Record| eval_row(s, before.cols, parts, n, row);
        let meant = before.rows.map_values(each);
        assert(same_rows(f.cols, f.rows, meant)) by {
            assert forall|i: int|
                0 <= i < f.rows.len() implies super::meaning::stages::rows::same_row(
                f.cols,
                #[trigger] f.rows[i],
                meant[i],
            ) by {
                assert(meant[i] == eval_row(s, before.cols, parts, n, before.rows[i]));
                assert(row_alike(f.rows[i], meant[i]));
                lemma_places_read(f.cols);
                assert forall|n: Text| !opentide_semantics::value::own(n) implies #[trigger] cell(
                    f.rows[i],
                    n,
                ) == cell(meant[i], n) by {
                    assert(is_read(n));
                }
                lemma_same_row(f.cols, f.rows[i], meant[i]);
            }
        }
        lemma_eval_command(s, of, parts, first, before, f, each);
    }
    lemma_wider_flow(me, table, some, more);
}

#[verifier::spinoff_prover]
proof fn lemma_eval_command(
    s: Searched,
    of: Stage,
    parts: Seq<Assigned>,
    first: bool,
    before: Flow,
    f: Flow,
    each: spec_fn(Record) -> Record,
)
    requires
        of.does matches Does::Eval(Some(all)) && all@ == parts,
        eval_said(before.cols, parts),
        f.cols == eval_layout(before.cols, parts, parts.len()),
        forall|row: Record| #[trigger]
            each(row) == eval_row(s, before.cols, parts, parts.len(), row),
        same_rows(f.cols, f.rows, before.rows.map_values(each)),
    ensures
        command(s, of, first, before, f),
{
    hide(eval_row);
    hide(eval_layout);
    hide(eval_said);
    hide(same_rows);
    hide(rows::eval_command);
    if let Does::Eval(all) = of.does {
        lemma_eval_rows(s, of, all, parts, first, before, f, each);
        assert(command(s, of, first, before, f) == rows::eval_command(
            s,
            of,
            all,
            first,
            before,
            f,
        ));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_eval_rows(
    s: Searched,
    of: Stage,
    all: Option<Vec<Assigned>>,
    parts: Seq<Assigned>,
    first: bool,
    before: Flow,
    f: Flow,
    each: spec_fn(Record) -> Record,
)
    requires
        all matches Some(all) && all@ == parts,
        eval_said(before.cols, parts),
        f.cols == eval_layout(before.cols, parts, parts.len()),
        forall|row: Record| #[trigger]
            each(row) == eval_row(s, before.cols, parts, parts.len(), row),
        same_rows(f.cols, f.rows, before.rows.map_values(each)),
    ensures
        rows::eval_command(s, of, all, first, before, f),
{
    hide(eval_row);
    hide(eval_layout);
    hide(eval_said);
    hide(rows::same_row);
    let written = |row: Record| eval_row(s, before.cols, parts, parts.len(), row);
    assert(before.rows.map_values(each) =~= before.rows.map_values(written));
}

// ---- The walk over the assignments
/// The tables that are allowed, with the columns that the stage is asked of.
pub(in crate::spl) open spec fn with_cols(
    cols: Layout,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow| may(g, f) && f.cols == cols
}

/// Whether each row of each table that is allowed is one that an `eval` is proved for.
pub(in crate::spl) open spec fn eval_reached(
    whole: Whole,
    cols: Layout,
    parts: Seq<Assigned>,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    forall|g: Ground, f: Flow, i: int|
        #![trigger may(g, f), f.rows[i]]
        may(g, f) && f.cols == cols && 0 <= i < f.rows.len() ==> eval_in_reach(
            asks_of(g, whole),
            cols,
            parts,
            f.rows[i],
        )
}

/// What holds after the first `n` assignments of an `eval` that was asked of `from`.
#[verifier::opaque]
pub(in crate::spl) open spec fn evaluated(
    was: Lowering,
    from: Table,
    me: Lowering,
    table: Table,
    parts: Seq<Assigned>,
    n: nat,
) -> bool {
    let cols = cols_of(from);
    &&& goes_on(me, was)
    &&& carries(was, from, me, table)
    &&& runs_like(from.order, table.order)
    &&& told_eval(cols, parts) && cut_free(me, was) && was.elements() == Map::<Text, Text>::empty()
        ==> cols_of(table) == eval_layout(cols, parts, n)
    &&& told_eval(cols, parts) && cut_free(me, was) ==> forall|may: spec_fn(Ground, Flow) -> bool|
     #[trigger]
        flows(was, from, may) && eval_reached(was.whole(), cols, parts, may) ==> {
            &&& cols_of(table) == eval_layout(cols, parts, n)
            &&& flows(me, table, so_far(was.whole(), parts, n, with_cols(cols, may)))
        }
}

/// It holds before the first.
pub(in crate::spl) proof fn lemma_evaluated_none(me: Lowering, table: Table, parts: Seq<Assigned>)
    ensures
        evaluated(me, table, me, table, parts, 0),
{
    reveal(evaluated);
    lemma_goes_on_itself(me);
    let cols = cols_of(table);
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, table, may) implies flows(
        me,
        table,
        so_far(me.whole(), parts, 0, with_cols(cols, may)),
    ) by {
        lemma_wider_flow(me, table, may, with_cols(cols, may));
        lemma_none_yet(me, table, parts, with_cols(cols, may));
    }
}

/// The column that an assignment writes is the one that its expression says.
#[verifier::spinoff_prover]
proof fn lemma_assigned_layout(
    me: Lowering,
    from: Table,
    cols: Layout,
    parts: Seq<Assigned>,
    n: nat,
    val: super::expression::Val,
    column: Column,
)
    requires
        n < parts.len(),
        told_eval(cols, parts),
        me.elements() == Map::<Text, Text>::empty(),
        cols_of(from) == eval_layout(cols, parts, n),
        value_said(me, from, parts[n as int].value->0, val),
        column == (Column { kind: val.kind, list: val.list, evaluated: true }),
    ensures
        set_layout(cols_of(from), parts[n as int].name@, column) == eval_layout(cols, parts, n + 1),
{
    let a = parts[n as int];
    let (name, of) = (a.name@, a.value->0);
    let now = cols_of(from);
    assert(told_covered(now, of)) by {
        lemma_whole_part(cols, parts, n as int);
    }
    assert(column == known(now, of)) by {
        reveal(told_known);
        lemma_made_by(now, of);
    }
    assert(eval_layout(cols, parts, n + 1) == assigned_layout(now, name, of));
}

/// And after one more, where `val` is what the lowering made of its expression.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_evaluated_more(
    was: Lowering,
    from: Table,
    me: Lowering,
    table: Table,
    after: Lowering,
    to: Table,
    parts: Seq<Assigned>,
    n: nat,
    val: super::expression::Val,
    column: Column,
)
    requires
        evaluated(was, from, me, table, parts, n),
        n < parts.len(),
        after.stays_but_aside(me),
        cut_free(after, me) ==> value_said(me, table, parts[n as int].value->0, val),
        column == (Column { kind: val.kind, list: val.list, evaluated: true }),
        exists|pin: Table| #[trigger]
            put_from(table, pin, parts[n as int].name@, val.term, column, to),
    ensures
        evaluated(was, from, after, to, parts, n + 1),
{
    hide(value_said);
    hide(put_from);
    hide(eval_layout);
    reveal(evaluated);
    let cols = cols_of(from);
    lemma_aside_goes_on(after, me);
    lemma_goes_on_after(after, me, was);
    lemma_carries_put(me, table, after, to, parts[n as int].name@, val.term, column);
    assert(runs_like(table.order, to.order) && cols_of(to) == set_layout(
        cols_of(table),
        parts[n as int].name@,
        column,
    )) by {
        reveal(put_from);
    }
    if told_eval(cols, parts) && cut_free(after, was) && was.elements() == Map::<
        Text,
        Text,
    >::empty() {
        lemma_goes_on_same(me, was);
        lemma_assigned_layout(me, table, cols, parts, n, val, column);
    }
    if told_eval(cols, parts) && cut_free(after, was) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) && eval_reached(was.whole(), cols, parts, may) implies flows(
            after,
            to,
            so_far(was.whole(), parts, n + 1, with_cols(cols, may)),
        ) && cols_of(to) == eval_layout(cols, parts, n + 1) by {
            let some = with_cols(cols, may);
            lemma_goes_on_same(me, was);
            assert(cols.elements == Map::<Text, Text>::empty()) by {
                reveal(flows);
            }
            lemma_assigned(me, table, to, cols, parts, n, val, column, some);
            lemma_flows_on(after, me, to, so_far(was.whole(), parts, n + 1, some));
        }
    }
}

/// A plan that gets its place in the search, or a name, says what it said.
pub(in crate::spl) proof fn lemma_evaluated_eased(
    was: Lowering,
    from: Table,
    me: Lowering,
    table: Table,
    placed: Table,
    after: Lowering,
    to: Table,
    parts: Seq<Assigned>,
    n: nat,
)
    requires
        evaluated(was, from, me, table, parts, n),
        dressed(placed.plan.formal(), table.plan.formal()),
        placed == (Table { plan: placed.plan, ..table }),
        after == (Lowering { session: after.session, ..me }),
        to == (Table { plan: to.plan, ..placed }),
        to.plan == placed.plan && after.session.named() == me.session.named() || exists|name: Text|
            !crate::session::is_named(me.session.named(), name) && name != "main"@
                && after.session.named() == me.session.named().push((name, placed.plan.formal()))
                && #[trigger] crate::session::refers(to.plan.formal(), name),
        after.session.speaks() == me.session.speaks(),
        after.session.alone() == me.session.alone(),
        after.session.large() == me.session.large(),
        after.session.cuts() == me.session.cuts(),
    ensures
        evaluated(was, from, after, to, parts, n),
{
    reveal(evaluated);
    lemma_eased(me, placed, after, to);
    lemma_carries_placed(me, table, placed);
    lemma_carries_eased(me, placed, after, to);
    lemma_goes_on_after(after, me, was);
    let cols = cols_of(from);
    if told_eval(cols, parts) && cut_free(after, was) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) && eval_reached(was.whole(), cols, parts, may) implies flows(
            after,
            to,
            so_far(was.whole(), parts, n, with_cols(cols, may)),
        ) && cols_of(to) == eval_layout(cols, parts, n) by {
            lemma_at(me, table, placed, so_far(was.whole(), parts, n, with_cols(cols, may)));
        }
    }
}

/// After the last one the stage has done what it promises.
pub(in crate::spl) proof fn lemma_eval(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    of: Stage,
    first: bool,
    parts: Seq<Assigned>,
)
    requires
        evaluated(was, from, me, to, parts, parts.len()),
        of.does matches Does::Eval(Some(all)) && all@ == parts,
    ensures
        stage_said(was, from, me, to, of, first),
{
    reveal(evaluated);
    let (whole, cols) = (was.whole(), cols_of(from));
    if told_stage(cols, of) && cut_free(me, was) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) && reached(whole, cols, of, may) implies flows(
            me,
            to,
            given(whole, of, first, may),
        ) by {
            lemma_goes_on_same(me, was);
            assert(eval_reached(whole, cols, parts, may));
            let some = with_cols(cols, may);
            lemma_all_assigned(me, to, of, parts, cols, first, some);
            let (less, more) = (given(whole, of, first, some), given(whole, of, first, may));
            assert forall|g: Ground, f: Flow| #[trigger] less(g, f) implies more(g, f) by {
                let before = choose|before: Flow| #[trigger]
                    some(g, before) && command(asks_of(g, whole), of, first, before, f);
                assert(may(g, before));
            }
            lemma_wider_flow(me, to, less, more);
        }
    }
}

} // verus!
