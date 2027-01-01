//! What an `EVAL` asks of its rows, whichever of its columns the lowering knows to hold no
//! list.
//!
//! The lowering says of a column that an `EVAL` sets whether it may hold a list (`flags`).
//! It is said to exist and not which it is, as no function of the query alone says what the
//! lowering knows. A premise that is asked of such a witness could be made empty by a bad
//! one. So what is asked here is asked whichever the flags are, among those that
//! [fit](flags_fit) ([`any_static`], [`covers_any`], [`any_flat`]), and names none. That the
//! flags of the lowering fit is proved ([`inv_fit`]). What is asked of the columns after a
//! field reads the flags (`MV_SORT` takes no column of one value, and a `STATS` with a first
//! or a last value compares the marks), so they have to be bounded: flags that say of a list
//! that it is one value would make a premise false of a real query. That the flags of the lowering are right,
//! that a column said to hold no list holds none, is then proved and not asked
//! ([`says_flags`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Expr, Field};
use opentide_semantics::env::{Scope, Table};
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, value_at};
use vstd::prelude::*;

use super::chained_proof::{fields_flat, lemma_cols_apart, lemma_field_apart, lemma_with_at};
use super::columns_proof::{
    apart, flat, known_to, lemma_doubled_one, lemma_flat_reads, lemma_unmarked_names,
    lemma_with_flat, lemma_with_unmarked, tidy, tidy_row,
};
use super::evaluated_proof::{
    all_values_proved, cols_at, covers_eval, eval_given, eval_ok, eval_static, field_cols,
    field_row, field_row_ok, field_static, field_tuple, inv_cols, lemma_take_push, named_by, plain,
    rows_at, step_rows_ok,
};
use super::expr::Lower;
use super::fits::{
    cols_of, covered, fits, gives_expr, proved, said_single, singles_hold, steady, typed,
};
use super::meaning::{Columns, read, single, stored, value};
use super::staged::{How, gives, gives_so, is_read, singles};
use super::stages::{Flow, Told, asked};
use super::value::{Val, doubled};
use crate::made::says_plan;

verus! {

// What is asked -------------------------------------------------------------------------
/// What the proof of a value asks of a row, and that the value is one that a column holds.
pub(super) open spec fn row_asks(t: Told, cols: Columns, e: Expr, row: Record) -> bool {
    let q = asked(t, cols, row);
    covered(q, false, e) && steady(q, plain(), e) && flat(value(q, e))
}

/// What each field asks of the rows that the fields before it make.
pub(super) open spec fn steps_ask(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    rows: Table,
) -> bool {
    forall|k: nat, j: int|
        #![trigger rows_at(t, cols, fields, flags, k, rows)[j]]
        k < fields.len() && 0 <= j < rows_at(t, cols, fields, flags, k, rows).len() ==> row_asks(
            t,
            cols_at(t, cols, fields, flags, k),
            fields[k as int].value,
            rows_at(t, cols, fields, flags, k, rows)[j].row,
        )
}

/// Whether flags are such as the lowering may have: one for each field, and a column is said
/// to hold no list only where the query itself says that its value is none
/// ([`single`](super::meaning::single)). What is asked of the columns after a field reads that,
/// as `MV_SORT` does, which takes no column of one value.
pub(super) open spec fn flags_fit(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
) -> bool {
    &&& flags.len() == fields.len()
    &&& forall|k: int|
        0 <= k < fields.len() && #[trigger] flags[k] ==> single(
            cols_at(t, cols, fields, flags, k as nat),
            fields[k].value,
        )
}

/// The same, whichever of the flags that [fit](flags_fit) the columns are said to hold no list
/// by.
pub(super) open spec fn any_asks(t: Told, cols: Columns, fields: Seq<Field>, rows: Table) -> bool {
    forall|f: Seq<bool>|
        flags_fit(t, cols, fields, f) ==> #[trigger] steps_ask(t, cols, fields, f, rows)
}

/// What is asked before a row is read, whichever columns are said to hold no list.
pub(super) open spec fn any_static(t: Told, cols: Columns, fields: Seq<Field>) -> bool {
    forall|f: Seq<bool>|
        flags_fit(t, cols, fields, f) ==> #[trigger] eval_static(t, cols, fields, f)
}

/// That each value is one of a column, whichever columns are said to hold no list.
pub(super) open spec fn any_flat(t: Told, cols: Columns, fields: Seq<Field>) -> bool {
    forall|f: Seq<bool>|
        flags_fit(t, cols, fields, f) ==> #[trigger] fields_flat(t, cols, fields, f)
}

/// What an `EVAL` asks of the rows that a plan, written as `j`, gives wherever it is read.
#[verifier::opaque]
pub(super) open spec fn covers_any(j: Json, h: How, cols: Columns, fields: Seq<Field>) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> any_asks(
            h.t,
            cols,
            fields,
            rows,
        ))
}

// What is then so -------------------------------------------------------------------------
/// Whether the rows are some that the plans before can give, and what is asked of them holds.
pub(super) open spec fn eval_asks(h: How, cols: Columns, fields: Seq<Field>, rows: Table) -> bool {
    &&& exists|w: World| #[trigger] is_read(h, w)
    &&& apart(cols)
    &&& any_static(h.t, cols, fields)
    &&& any_asks(h.t, cols, fields, rows)
    &&& holds_well(h.t, cols, rows)
}

/// Whether rows are as the columns say: tidy, and with no list where none is said to be.
pub(super) open spec fn holds_well(t: Told, cols: Columns, rows: Table) -> bool {
    &&& singles(t, cols, rows)
    &&& forall|j: int| 0 <= j < rows.len() ==> tidy_row(cols, (#[trigger] rows[j]).row)
}

/// Whether the flags are right: of rows of which the premises hold, no column that is said to
/// hold no list holds one.
pub(super) open spec fn says_flags(start: Lower<'_>, fields: Seq<Field>, flags: Seq<bool>) -> bool {
    forall|h: How, rows: Table|
        eval_given(h, start, fields) && #[trigger] eval_asks(h, cols_of(start.env), fields, rows)
            ==> eval_ok(h.t, cols_of(start.env), fields, flags, rows)
}

/// The same of the first `i` fields, in the loop that goes over them.
pub(super) open spec fn inv_flags(
    start: Lower<'_>,
    fields: Seq<Field>,
    flags: Seq<bool>,
    i: nat,
) -> bool {
    forall|f: Seq<bool>, h: How, rows: Table, k: nat|
        #![trigger eval_asks(h, cols_of(start.env), fields, rows), rows_at(h.t, cols_of(start.env), fields, f, k, rows)]
        f.len() == fields.len() && f.take(i as int) == flags && eval_given(h, start, fields)
            && eval_asks(h, cols_of(start.env), fields, rows) && flags_fit(
            h.t,
            cols_of(start.env),
            fields,
            f,
        ) && k <= i ==> holds_well(
            h.t,
            cols_at(h.t, cols_of(start.env), fields, f, k),
            rows_at(h.t, cols_of(start.env), fields, f, k, rows),
        )
}

/// The columns after `k` fields are those of the first `k` flags.
pub(super) proof fn lemma_cols_taken(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    a: Seq<bool>,
    b: Seq<bool>,
    k: nat,
)
    requires
        k <= a.len(),
        k <= b.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] a[j] == b[j],
    ensures
        cols_at(t, cols, fields, a, k) == cols_at(t, cols, fields, b, k),
    decreases k,
{
    if k > 0 {
        lemma_cols_taken(t, cols, fields, a, b, (k - 1) as nat);
        assert(a[k - 1] == b[k - 1]);
    }
}

/// The flags of the first `i` fields fit, wherever what is asked before a row is read holds.
/// That it holds of no flags is not a way out: it is asked of those that fit, of which flags
/// that say of nothing that it holds no list are always ones.
pub(super) open spec fn inv_fit(
    start: Lower<'_>,
    fields: Seq<Field>,
    flags: Seq<bool>,
    i: nat,
) -> bool {
    forall|t: Told|
        t.text == start.text@ && start.aggs is None && all_values_proved(fields)
            && #[trigger] any_static(t, cols_of(start.env), fields) ==> forall|k: int|
            0 <= k < i && #[trigger] flags[k] ==> single(
                cols_at(t, cols_of(start.env), fields, flags, k as nat),
                fields[k].value,
            )
}

/// One more field: what the lowering says of its value is what the query says of it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_fit_step(
    start: Lower<'_>,
    before: Lower<'_>,
    r: Val,
    fields: Seq<Field>,
    flags: Seq<bool>,
    i: nat,
)
    requires
        i < fields.len(),
        flags.len() == i,
        inv_cols(start, before, fields, flags, i),
        inv_fit(start, fields, flags, i),
        before.text@ == start.text@,
        (before.aggs is None) == (start.aggs is None),
        proved(fields[i as int].value) ==> gives_expr(before, r, fields[i as int].value, plain()),
    ensures
        inv_fit(start, fields, flags.push(r.one), i + 1),
{
    hide(typed);
    hide(proved);
    let cols0 = cols_of(start.env);
    let more = flags.push(r.one);
    assert forall|t: Told|
        t.text == start.text@ && start.aggs is None && all_values_proved(fields)
            && #[trigger] any_static(t, cols0, fields) implies forall|k: int|
        0 <= k < i + 1 && #[trigger] more[k] ==> single(
            cols_at(t, cols0, fields, more, k as nat),
            fields[k].value,
        ) by {
        // The flags so far, and none after them: these fit.
        let f = Seq::new(fields.len(), |j: int| j < i && flags[j]);
        assert(f.take(i as int) =~= flags);
        assert forall|k: nat| k <= i implies cols_at(t, cols0, fields, f, k) == #[trigger] cols_at(
            t,
            cols0,
            fields,
            more,
            k,
        ) by {
            assert(f.take(k as int) =~= more.take(k as int));
            lemma_cols_taken(t, cols0, fields, f, more, k);
        }
        assert forall|k: nat| k <= i implies cols_at(t, cols0, fields, f, k) == #[trigger] cols_at(
            t,
            cols0,
            fields,
            flags,
            k,
        ) by {
            assert(f.take(k as int) =~= flags.take(k as int));
            lemma_cols_taken(t, cols0, fields, f, flags, k);
        }
        assert(flags_fit(t, cols0, fields, f)) by {
            assert forall|k: int| 0 <= k < fields.len() && #[trigger] f[k] implies single(
                cols_at(t, cols0, fields, f, k as nat),
                fields[k].value,
            ) by {
                assert(flags[k]);
                assert(cols_at(t, cols0, fields, f, k as nat) == cols_at(
                    t,
                    cols0,
                    fields,
                    flags,
                    k as nat,
                ));
            }
        }
        assert(eval_static(t, cols0, fields, f));
        assert(field_static(cols_at(t, cols0, fields, f, i), fields[i as int].value));
        assert(cols_of(before.env) == cols_at(t, cols0, fields, f, i));
        assert forall|k: int| 0 <= k < i + 1 && #[trigger] more[k] implies single(
            cols_at(t, cols0, fields, more, k as nat),
            fields[k].value,
        ) by {
            assert(cols_at(t, cols0, fields, f, k as nat) == cols_at(
                t,
                cols0,
                fields,
                more,
                k as nat,
            ));
            if k < i {
                assert(flags[k]);
                assert(cols_at(t, cols0, fields, f, k as nat) == cols_at(
                    t,
                    cols0,
                    fields,
                    flags,
                    k as nat,
                ));
            }
        }
    }
}

/// A row with a field set holds no list where none is said to be, and is tidy.
proof fn lemma_field_single(t: Told, cols: Columns, name: Text, e: Expr, flag: bool, row: Record)
    requires
        apart(cols),
        tidy_row(cols, row),
        flat(value(asked(t, cols, row), e)),
        singles_hold(asked(t, cols, row)),
        flag ==> !(value(asked(t, cols, row), e) is List),
    ensures
        singles_hold(asked(t, field_cols(cols, name, e, flag), field_row(t, cols, name, e, row))),
        tidy_row(field_cols(cols, name, e, flag), field_row(t, cols, name, e, row)),
{
    hide(value);
    let (after, out) = (field_cols(cols, name, e, flag), field_row(t, cols, name, e, row));
    let v = value(asked(t, cols, row), e);
    lemma_field_apart(cols, name, e, flag);
    lemma_with_flat(row, doubled(name), v);
    lemma_unmarked_names();
    lemma_with_unmarked(row, doubled(name), v);
    assert forall|s: Text| #[trigger]
        value_at(out, s) == if s == doubled(name) {
            v
        } else {
            value_at(row, s)
        } by {
        lemma_with_at(row, doubled(name), v, s);
    }
    assert forall|other: Text|
        !known_to(after, other) || stored(after, other) != doubled(other) implies value_at(
        out,
        #[trigger] doubled(other),
    ) is Missing by {
        lemma_doubled_one(other, name);
        assert(other != name);
        assert(stored(after, other) == stored(cols, other));
        assert(value_at(row, doubled(other)) is Missing);
    }
    assert forall|other: Text| said_single(after, other) implies !(#[trigger] read(
        asked(t, after, out),
        other,
    ) is List) by {
        lemma_flat_reads(out, stored(after, other));
        lemma_flat_reads(row, stored(cols, other));
        if other != name {
            assert(stored(after, other) == stored(cols, other));
            assert(stored(after, name) == doubled(name));
            assert(stored(after, other) != stored(after, name));
            assert(said_single(cols, other));
            assert(!(read(asked(t, cols, row), other) is List));
        }
    }
}

/// Before any field nothing is said.
pub(super) proof fn lemma_flags_start(start: Lower<'_>, fields: Seq<Field>)
    ensures
        inv_flags(start, fields, Seq::empty(), 0),
{
}

/// One more field: what the lowering says of its value is so.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_flags_step(
    start: Lower<'_>,
    before: Lower<'_>,
    r: Val,
    fields: Seq<Field>,
    flags: Seq<bool>,
    i: nat,
)
    requires
        i < fields.len(),
        flags.len() == i,
        inv_cols(start, before, fields, flags, i),
        inv_flags(start, fields, flags, i),
        before.text@ == start.text@,
        (before.aggs is None) == (start.aggs is None),
        proved(fields[i as int].value) ==> gives_expr(before, r, fields[i as int].value, plain()),
    ensures
        inv_flags(start, fields, flags.push(r.one), i + 1),
{
    hide(value);
    hide(covered);
    hide(steady);
    hide(proved);
    hide(tidy_row);
    hide(singles_hold);
    hide(field_row);
    let cols0 = cols_of(start.env);
    let e = fields[i as int].value;
    assert forall|f: Seq<bool>, h: How, rows: Table, k: nat|
        #![trigger eval_asks(h, cols0, fields, rows), rows_at(h.t, cols0, fields, f, k, rows)]
        f.len() == fields.len() && f.take((i + 1) as int) == flags.push(r.one) && eval_given(
            h,
            start,
            fields,
        ) && eval_asks(h, cols0, fields, rows) && flags_fit(h.t, cols0, fields, f) && k <= i
            + 1 implies holds_well(
        h.t,
        cols_at(h.t, cols0, fields, f, k),
        rows_at(h.t, cols0, fields, f, k, rows),
    ) by {
        let t = h.t;
        lemma_take_push(f, flags, r.one, i);
        if k == i + 1 {
            let (c, had) = (cols_at(t, cols0, fields, f, i), rows_at(t, cols0, fields, f, i, rows));
            let name = named_by(t, fields[i as int]);
            assert(holds_well(t, c, had));
            assert(eval_static(t, cols0, fields, f));
            assert(steps_ask(t, cols0, fields, f, rows));
            assert(field_static(c, e));
            assert(cols_of(before.env) == c);
            lemma_cols_apart(t, cols0, fields, f, i);
            let w = choose|w: World| #[trigger] is_read(h, w);
            let (after, out) = (
                cols_at(t, cols0, fields, f, k),
                rows_at(t, cols0, fields, f, k, rows),
            );
            assert(after == field_cols(c, name, e, r.one));
            assert forall|j: int| 0 <= j < out.len() implies singles_hold(
                asked(t, after, (#[trigger] out[j]).row),
            ) && tidy_row(after, out[j].row) by {
                let row = had[j].row;
                let q = asked(t, c, row);
                assert(out[j] == field_tuple(t, c, name, e)(had[j]));
                assert(row_asks(t, c, e, had[j].row));
                let here = arbitrary::<Scope>().on(0, row);
                assert(here.row == row);
                assert(fits(before, q, w, here));
                assert(crate::told::filled::stays_worth(w, r.term, here, value(q, e)));
                assert(r.one ==> !(value(q, e) is List));
                lemma_field_single(t, c, name, e, r.one, row);
            }
        }
    }
}

/// After every field the flags are right.
pub(super) proof fn lemma_flags_end(start: Lower<'_>, fields: Seq<Field>, flags: Seq<bool>)
    requires
        flags.len() == fields.len(),
        inv_flags(start, fields, flags, fields.len()),
        inv_fit(start, fields, flags, fields.len()),
    ensures
        says_flags(start, fields, flags),
{
    hide(covered);
    hide(steady);
    hide(value);
    hide(singles_hold);
    hide(tidy_row);
    let cols = cols_of(start.env);
    assert forall|h: How, rows: Table|
        eval_given(h, start, fields) && #[trigger] eval_asks(h, cols, fields, rows) implies eval_ok(
        h.t,
        cols,
        fields,
        flags,
        rows,
    ) by {
        let t = h.t;
        assert(flags.take(fields.len() as int) =~= flags);
        assert(any_static(t, cols, fields));
        assert(flags_fit(t, cols, fields, flags));
        assert(steps_ask(t, cols, fields, flags, rows));
        assert forall|k: int| 0 <= k < fields.len() implies #[trigger] step_rows_ok(
            t,
            cols,
            fields,
            flags,
            k,
            rows,
        ) by {
            let n = k as nat;
            let (c, had) = (
                cols_at(t, cols, fields, flags, n),
                rows_at(t, cols, fields, flags, n, rows),
            );
            let (after, out) = (
                cols_at(t, cols, fields, flags, n + 1),
                rows_at(t, cols, fields, flags, n + 1, rows),
            );
            assert(holds_well(t, after, out));
            let (name, e) = (named_by(t, fields[k]), fields[k].value);
            assert forall|j: int| 0 <= j < had.len() implies #[trigger] field_row_ok(
                t,
                c,
                name,
                e,
                flags[k],
                had[j].row,
            ) by {
                assert(row_asks(t, c, e, had[j].row));
                assert(out[j] == field_tuple(t, c, name, e)(had[j]));
                assert(singles_hold(asked(t, after, out[j].row)));
            }
        }
    }
}

/// What is asked of the rows of a plan, with the flags of the lowering: it is what a proof of
/// an `EVAL` needs.
pub(super) proof fn lemma_asks_covers(
    start: Lower<'_>,
    j: Json,
    h: How,
    fields: Seq<Field>,
    flags: Seq<bool>,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        flags_fit(h.t, cols_of(start.env), fields, flags),
        says_flags(start, fields, flags),
        eval_given(h, start, fields),
        any_static(h.t, cols_of(start.env), fields),
        any_flat(h.t, cols_of(start.env), fields),
        covers_any(j, h, cols_of(start.env), fields),
        gives(j, h, cols_of(start.env), series, may),
        tidy(j, h, cols_of(start.env)),
    ensures
        eval_static(h.t, cols_of(start.env), fields, flags),
        fields_flat(h.t, cols_of(start.env), fields, flags),
        covers_eval(j, h, cols_of(start.env), fields, flags),
{
    hide(tidy_row);
    reveal(gives);
    reveal(tidy);
    reveal(covers_any);
    reveal(covers_eval);
    let cols = cols_of(start.env);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) implies (table(w, p, at) matches Ok(rows) ==> eval_ok(
        h.t,
        cols,
        fields,
        flags,
        rows,
    )) by {
        assert(gives_so(p, h, w, at, cols, series, may));
        if let Ok(rows) = table(w, p, at) {
            assert(eval_asks(h, cols, fields, rows));
        }
    }
}

/// The tables of which what is asked holds, among those that a plan may give.
pub(super) open spec fn well(
    h: How,
    cols: Columns,
    fields: Seq<Field>,
    may: spec_fn(Flow) -> bool,
) -> spec_fn(Flow) -> bool {
    |f: Flow| may(f) && f.cols == cols && eval_asks(h, cols, fields, f.rows)
}

/// The same where it is asked of each table that the plan may give.
pub(super) proof fn lemma_asks_given(
    start: Lower<'_>,
    j: Json,
    h: How,
    fields: Seq<Field>,
    flags: Seq<bool>,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        flags_fit(h.t, cols_of(start.env), fields, flags),
        says_flags(start, fields, flags),
        eval_given(h, start, fields),
        any_static(h.t, cols_of(start.env), fields),
        forall|f: Flow| #[trigger]
            may(f) && f.cols == cols_of(start.env) ==> any_asks(h.t, f.cols, fields, f.rows),
        gives(j, h, cols_of(start.env), series, may),
        tidy(j, h, cols_of(start.env)),
    ensures
        eval_static(h.t, cols_of(start.env), fields, flags),
        covers_eval(j, h, cols_of(start.env), fields, flags),
        gives(j, h, cols_of(start.env), series, well(h, cols_of(start.env), fields, may)),
{
    hide(tidy_row);
    hide(any_asks);
    reveal(gives);
    reveal(tidy);
    reveal(covers_eval);
    let cols = cols_of(start.env);
    let some = well(h, cols, fields, may);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        some,
    ) by {
        assert(gives_so(p, h, w, at, cols, series, may));
        let f = Flow { cols, rows: table(w, p, at)->Ok_0, series };
        assert(may(f));
        assert(eval_asks(h, cols, fields, f.rows));
    }
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) implies (table(w, p, at) matches Ok(rows) ==> eval_ok(
        h.t,
        cols,
        fields,
        flags,
        rows,
    )) by {
        assert(gives_so(p, h, w, at, cols, series, some));
    }
}

} // verus!
