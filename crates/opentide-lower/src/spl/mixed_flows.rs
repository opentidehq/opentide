//! The tables between a field that may be a text and the order of `sort` by it: its text beside each
//! row, the kinds of the texts of the whole column, the keys by those two, and the rows in the order
//! of the keys.
//!
//! What is said of each is [`beside`]: its rows are those of a table that is allowed, in its order,
//! with something more in columns of the module's own.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row, lemma_one_twice, lemma_reads_itself};
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_among, is_given, is_row, is_run,
    lemma_a_flow, lemma_mapped_flow, made_flow, may_run, names, order_known, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::is_flat;
#[cfg(verus_keep_ghost)]
use super::mapped::{
    lemma_all_stay, lemma_made_row, lemma_maps_made, made_row, maps, no_names, stays,
};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Flow;
#[cfg(verus_keep_ghost)]
use super::pins::{is_read, lemma_alike_row, lemma_decimal_once, row_alike};
#[cfg(verus_keep_ghost)]
use super::table::{Running, Table};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_table_less, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_core::duration::decimal_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table as Tuples};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, own as is_own};
use vstd::prelude::*;

verus! {

// ---- Names of the module's own
/// The column that has the text of a field.
pub(in crate::spl) open spec fn text_at(i: int) -> Text {
    "$text"@ + decimal_text(i as nat)
}

/// The column that has the kinds of the texts of that one.
pub(in crate::spl) open spec fn kinds_at(i: int) -> Text {
    "$kinds"@ + decimal_text(i as nat)
}

/// No search reads such a column, and each place has its own.
pub(in crate::spl) proof fn lemma_look_names(a: int, b: int)
    requires
        0 <= a,
        0 <= b,
    ensures
        is_own(text_at(a)) && !is_read(text_at(a)),
        is_own(kinds_at(a)) && !is_read(kinds_at(a)),
        text_at(a) != kinds_at(b),
        text_at(a) == text_at(b) ==> a == b,
        kinds_at(a) == kinds_at(b) ==> a == b,
{
    reveal_strlit("$text");
    reveal_strlit("$kinds");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    assert(text_at(a)[0] == '$' && text_at(a)[1] == 't' && text_at(a)[2] == 'e');
    assert(kinds_at(a)[0] == '$' && kinds_at(a)[1] == 'k');
    assert(kinds_at(b)[1] == 'k');
    assert("$time"@[2] == 'i' && "$arrived"@[1] == 'a' && "$time"@[1] == 't');
    if text_at(a) == text_at(b) {
        assert(decimal_text(a as nat) =~= text_at(a).skip(5));
        assert(decimal_text(b as nat) =~= text_at(b).skip(5));
        lemma_decimal_once(a as nat, b as nat);
    }
    if kinds_at(a) == kinds_at(b) {
        assert(decimal_text(a as nat) =~= kinds_at(a).skip(6));
        assert(decimal_text(b as nat) =~= kinds_at(b).skip(6));
        lemma_decimal_once(a as nat, b as nat);
    }
}

// ---- Rows with something beside them
/// What is said of a row beside one of the rows of a table: of the run, the table's rows, the one
/// among them, and the row.
pub(in crate::spl) type Beside = spec_fn(Ground, Seq<Record>, Record, Record) -> bool;

/// Whether a row is like one of a table to a search, with what is said of it.
pub(in crate::spl) open spec fn is_beside(
    g: Ground,
    so: Beside,
    all: Seq<Record>,
    was: Record,
    row: Record,
) -> bool {
    row_alike(row, was) && so(g, all, was, row)
}

/// The same of each row.
pub(in crate::spl) open spec fn each_beside(
    g: Ground,
    so: Beside,
    all: Seq<Record>,
    rows: Seq<Record>,
) -> bool {
    rows.len() == all.len() && forall|i: int|
        0 <= i < rows.len() ==> is_beside(g, so, all, all[i], #[trigger] rows[i])
}

/// The tables whose rows are those of one that is allowed, with what is said of each.
pub(in crate::spl) open spec fn beside(
    cols: Layout,
    may: spec_fn(Ground, Flow) -> bool,
    so: Beside,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && f.cols == cols && each_beside(
                g,
                so,
                was.rows,
                f.rows,
            )
}

/// Whether a row stands beside one of a table that is allowed.
pub(in crate::spl) open spec fn stands_beside(
    me: Lowering,
    g: Ground,
    cols: Layout,
    may: spec_fn(Ground, Flow) -> bool,
    so: Beside,
    all: Seq<Record>,
    was: Record,
    row: Record,
) -> bool {
    &&& is_run(me, g)
    &&& is_row(g, me.whole(), cols, row)
    &&& may(g, Flow { rows: all, cols })
    &&& all.contains(was)
    &&& is_beside(g, so, all, was, row)
}

/// Each row of such a table does.
pub(in crate::spl) proof fn lemma_among_beside(
    me: Lowering,
    g: Ground,
    cols: Layout,
    may: spec_fn(Ground, Flow) -> bool,
    so: Beside,
    row: Record,
) -> (r: (Seq<Record>, Record))
    requires
        is_run(me, g),
        is_row(g, me.whole(), cols, row),
        is_among(beside(cols, may, so), g, cols, row),
    ensures
        stands_beside(me, g, cols, may, so, r.0, r.1, row),
{
    let with = beside(cols, may, so);
    let f = choose|f: Flow| #[trigger] with(g, f) && f.cols == cols && f.rows.contains(row);
    let i = choose|i: int| 0 <= i < f.rows.len() && f.rows[i] == row;
    let was = choose|was: Flow| #[trigger]
        may(g, was) && was.cols == cols && f.cols == cols && each_beside(g, so, was.rows, f.rows);
    assert(is_beside(g, so, was.rows, was.rows[i], f.rows[i]));
    assert(was == Flow { rows: was.rows, cols });
    (was.rows, was.rows[i])
}

/// A table in no known order, with nothing more beside its rows.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_unordered(
    me: Lowering,
    from: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        to.plan == from.plan,
        cols_of(to) == cols_of(from),
        to.order is Unknown,
    ensures
        flows(
            me,
            to,
            beside(
                cols_of(from),
                may,
                |g: Ground, all: Seq<Record>, was: Record, row: Record| true,
            ),
        ),
{
    reveal(flows);
    let (of, cols, all) = (me.whole(), cols_of(from), names(me));
    let so = |g: Ground, all: Seq<Record>, was: Record, row: Record| true;
    let more = beside(cols, may, so);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(of, cols, from.order, values, may),
        );
    let (a, b) = (
        as_told(of, cols, from.order, values, may),
        as_told(of, cols, to.order, values, more),
    );
    assert forall|g: Ground, rows: Tuples| #[trigger] a(g, rows) implies b(g, rows) by {
        assert(flowing(g, of, cols, from.order, values, may, rows));
        let found = lemma_a_flow(g, of, cols, from.order, values, may, rows);
        let f = flow_in(cols, rows, found);
        assert(each_beside(g, so, f.rows, f.rows)) by {
            assert forall|i: int| 0 <= i < f.rows.len() implies is_beside(
                g,
                so,
                f.rows,
                f.rows[i],
                #[trigger] f.rows[i],
            ) by {
                assert(0 <= found[i] < rows.len());
                assert(is_row(g, of, cols, rows[found[i]].row));
            }
        }
        assert(more(g, f));
        assert(may_run(g, to.order, values, rows, found));
    }
    lemma_table_less(from.plan.formal(), all, a, b);
    assert(order_known(all, to.order, values));
}

// ---- A map that sets columns of the module's own
/// Whether a row is another with these columns set.
pub(in crate::spl) open spec fn set_to(
    set: Seq<(Text, formal::Json)>,
    values: Seq<Value>,
    was: Record,
    row: Record,
) -> bool {
    &&& is_plain_row(row)
    &&& forall|i: int| 0 <= i < set.len() ==> cell(row, (#[trigger] set[i]).0) == values[i]
    &&& forall|n: Text|
        (forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).0 != n) ==> #[trigger] cell(
            row,
            n,
        ) == cell(was, n)
}

/// It keeps the rows as a search has them, and what is said of them may change.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_beside_mapped(
    me: Lowering,
    from: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
    so: Beside,
    next: Beside,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    values: spec_fn(Ground, Record) -> Seq<Value>,
)
    requires
        flows(me, from, beside(cols_of(from), may, so)),
        from.order is Unknown,
        to.order == from.order,
        cols_of(to) == cols_of(from),
        maps(to.plan.formal(), from.plan.formal(), set, None, no_names()),
        terms.len() == set.len(),
        forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).1 == terms[i].formal(),
        forall|i: int, j: int|
            0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0,
        forall|i: int| 0 <= i < set.len() ==> !is_read((#[trigger] set[i]).0),
        forall|w: World, here: Scope, all: Seq<Record>, was: Record, i: int|
            #![trigger stands_beside(me, ground(w), cols_of(from), may, so, all, was, here.row), terms[i]]
            has_plans(w, names(me)) && stands_beside(
                me,
                ground(w),
                cols_of(from),
                may,
                so,
                all,
                was,
                here.row,
            ) && 0 <= i < terms.len() ==> worth(w, terms[i], here, values(ground(w), here.row)[i]),
        forall|g: Ground, all: Seq<Record>, was: Record, row: Record, i: int|
            #![trigger stands_beside(me, g, cols_of(from), may, so, all, was, row), values(g, row)[i]]
            stands_beside(me, g, cols_of(from), may, so, all, was, row) && 0 <= i < terms.len()
                ==> is_flat(one(values(g, row)[i])),
        forall|g: Ground, all: Seq<Record>, was: Record, row: Record, r: Record|
            #![trigger stands_beside(me, g, cols_of(from), may, so, all, was, row), set_to(set, values(g, row), row, r)]
            stands_beside(me, g, cols_of(from), may, so, all, was, row) && set_to(
                set,
                values(g, row),
                row,
                r,
            ) ==> next(g, all, was, r),
    ensures
        flows(me, to, beside(cols_of(from), may, next)),
{
    hide(is_row);
    let (of, cols) = (me.whole(), cols_of(from));
    let (with, more) = (beside(cols, may, so), beside(cols, may, next));
    let made = |g: Ground, row: Record| made_row(row, set, None, no_names(), values(g, row));
    assert forall|w: World, here: Scope, i: int|
        has_plans(w, names(me)) && is_row(ground(w), of, cols, here.row) && is_among(
            with,
            ground(w),
            cols,
            here.row,
        ) && 0 <= i < terms.len() implies #[trigger] worth(
        w,
        terms[i],
        here,
        values(ground(w), here.row)[i],
    ) by {
        assert(is_run(me, ground(w)));
        let (all, was) = lemma_among_beside(me, ground(w), cols, may, so, here.row);
        assert(stands_beside(me, ground(w), cols, may, so, all, was, here.row));
        let t = terms[i];
    }
    lemma_maps_made(me, from, to, with, terms, set, None, no_names(), values, made);
    assert forall|g: Ground, all: Seq<Record>, was: Record, row: Record| #[trigger]
        stands_beside(me, g, cols, may, so, all, was, row) implies set_to(
        set,
        values(g, row),
        row,
        made(g, row),
    ) && row_alike(made(g, row), row) by {
        assert(is_plain_row(row)) by {
            reveal(is_row);
        }
        assert forall|i: int| 0 <= i < set.len() implies is_flat(
            one(#[trigger] values(g, row)[i]),
        ) by {}
        lemma_made_row(row, set, None, no_names(), values(g, row));
        lemma_all_stay();
        let r = made(g, row);
        assert forall|n: Text|
            (forall|i: int|
                0 <= i < set.len() ==> (#[trigger] set[i]).0 != n) implies #[trigger] cell(r, n)
            == cell(row, n) by {
            assert(stays(None, no_names(), n));
        }
        assert forall|n: Text| #[trigger] is_read(n) implies cell(r, n) == cell(row, n) by {
            assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0 != n by {}
        }
    }
    assert forall|g: Ground, row: Record| is_given(me, from, with, g, row) implies is_row(
        g,
        of,
        cols,
        #[trigger] made(g, row),
    ) by {
        let (all, was) = lemma_among_beside(me, g, cols, may, so, row);
        assert(stands_beside(me, g, cols, may, so, all, was, row));
        lemma_alike_row(g, of, cols, row, made(g, row));
    }
    assert forall|g: Ground, f: Flow| #[trigger]
        with(g, f) && f.cols == cols && is_run(me, g) && rows_in(g, of, f) implies more(
        g,
        made_flow(g, made, cols, f),
    ) by {
        let was = choose|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && f.cols == cols && each_beside(
                g,
                so,
                was.rows,
                f.rows,
            );
        let r = made_flow(g, made, cols, f);
        assert(was == Flow { rows: was.rows, cols });
        assert forall|i: int| 0 <= i < r.rows.len() implies is_beside(
            g,
            next,
            was.rows,
            was.rows[i],
            #[trigger] r.rows[i],
        ) by {
            assert(is_beside(g, so, was.rows, was.rows[i], f.rows[i]));
            assert(stands_beside(me, g, cols, may, so, was.rows, was.rows[i], f.rows[i]));
            assert(r.rows[i] == made(g, f.rows[i]));
        }
        assert(each_beside(g, next, was.rows, r.rows));
    }
    lemma_mapped_flow(me, from, to, made, with, more);
}

} // verus!
