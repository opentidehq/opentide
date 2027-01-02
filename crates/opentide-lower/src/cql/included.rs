//! What the nodes of `match()` with `include` make of one event, and why it is what
//! `match()` says of it: the columns of the rows and the events, with no node of a plan.

#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folding;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::{lemma_left, lemma_over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{merged, stored};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, digit};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, below, column, holds, one, own, place, value_at,
};

#[cfg(verus_keep_ghost)]
use super::keyed_all::meets_all;
#[cfg(verus_keep_ghost)]
use super::keyed_test::{How, folding};
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::stages::joins::{
    Include, Lookup, Mode, answered, crowded, enriched, file_row, found, match_event,
    match_event_counted, meets_cell, preferred, row_meets, taken_column,
    ignoring_case,
};
#[cfg(verus_keep_ghost)]
use super::stages::{Asked, Event, Events, in_any_order};
#[cfg(verus_keep_ghost)]
use super::unmatched::meets;
#[cfg(verus_keep_ghost)]
use super::unmatched_said::lemma_cell;
#[cfg(verus_keep_ghost)]
use crate::told::arranged::lemma_filter_once;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;

verus! {

// ----- The names of the columns that hold a row's -----
/// The column that holds the row's value of the column number `i`.
pub open spec fn held(i: int) -> Text {
    seq!['$', 'm'] + decimal(i as nat)
}

/// A digit is the character that many after `0`.
proof fn lemma_digit(d: int)
    requires
        0 <= d < 10,
    ensures
        digit(d) as int == 48 + d,
{
}

/// A number has one way to be written.
proof fn lemma_one_writing(a: nat, b: nat)
    requires
        decimal(a) == decimal(b),
    ensures
        a == b,
    decreases a,
{
    if a >= 10 && b >= 10 {
        assert(decimal(a).drop_last() =~= decimal(a / 10));
        assert(decimal(b).drop_last() =~= decimal(b / 10));
        lemma_one_writing(a / 10, b / 10);
        assert(decimal(a).last() == digit((a % 10) as int));
        assert(decimal(b).last() == digit((b % 10) as int));
        lemma_digit((a % 10) as int);
        lemma_digit((b % 10) as int);
    } else if a < 10 && b < 10 {
        assert(decimal(a)[0] == digit(a as int));
        assert(decimal(b)[0] == digit(b as int));
        lemma_digit(a as int);
        lemma_digit(b as int);
    } else if a < 10 {
        lemma_written_long(b);
    } else {
        lemma_written_long(a);
    }
}

proof fn lemma_written_long(n: nat)
    ensures
        decimal(n).len() >= 1,
        n >= 10 ==> decimal(n).len() >= 2,
    decreases n,
{
    if n >= 10 {
        lemma_written_long(n / 10);
    }
}

proof fn lemma_digits_only(n: nat)
    ensures
        forall|i: int| 0 <= i < decimal(n).len() ==> 48 <= (#[trigger] decimal(n)[i]) as int <= 57,
    decreases n,
{
    if n >= 10 {
        lemma_digits_only(n / 10);
        lemma_digit((n % 10) as int);
        let less = decimal(n / 10);
        assert forall|i: int| 0 <= i < decimal(n).len() implies 48 <= (#[trigger] decimal(
            n,
        )[i]) as int <= 57 by {
            assert(decimal(n) == less.push(digit((n % 10) as int)));
            if i < less.len() {
                assert(decimal(n)[i] == less[i]);
            }
        }
    } else {
        lemma_digit(n as int);
    }
}

/// Such a column is the module's own, is no column of the event, is not the count's, and has
/// no dot; and no two numbers have one.
pub proof fn lemma_held(i: int, j: int)
    requires
        i >= 0,
        j >= 0,
    ensures
        own(held(i)),
        !super::flow::layouts::of_the_event(held(i)),
        held(i) != "$matches"@,
        forall|k: int| 0 <= k < held(i).len() ==> #[trigger] held(i)[k] != '.',
        held(i) == held(j) ==> i == j,
{
    reveal_strlit("$matches");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    lemma_digits_only(i as nat);
    lemma_written_long(i as nat);
    let h = held(i);
    assert(h[0] == '$' && h[1] == 'm');
    assert(h[2] == decimal(i as nat)[0]);
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i');
    assert("$matches"@[2] == 'a');
    assert forall|k: int| 0 <= k < h.len() implies #[trigger] h[k] != '.' by {
        if k >= 2 {
            assert(h[k] == decimal(i as nat)[k - 2]);
        }
    }
    if held(i) == held(j) {
        assert(decimal(i as nat) =~= held(i).skip(2));
        assert(decimal(j as nat) =~= held(j).skip(2));
        lemma_one_writing(i as nat, j as nat);
    }
}

// ----- What a column of a row holds -----
/// Every column holds one string.
pub open spec fn all_one(row: Record) -> bool {
    forall|n: Text| one_string(#[trigger] value_at(row, n))
}

/// Where each prefix of a name holds one string, the name is read as its column.
pub proof fn lemma_plain_below(row: Record, name: Text, end: int)
    requires
        all_one(row),
        0 <= end <= name.len(),
    ensures
        below(Value::Map(row), name, end as nat) is Missing,
    decreases end,
{
    reveal_with_fuel(below, 2);
    reveal_with_fuel(column, 2);
    if end > 1 {
        lemma_plain_below(row, name, end - 1);
        assert(one_string(value_at(row, name.take(end - 1))));
    }
}

pub proof fn lemma_plain_column(row: Record, name: Text)
    requires
        all_one(row),
    ensures
        column(Value::Map(row), name) == value_at(row, name),
{
    reveal_with_fuel(column, 2);
    if !holds(row, name) {
        lemma_plain_below(row, name, name.len() as int);
    }
}

/// A name without a dot is read as its column.
pub proof fn lemma_undotted(row: Record, name: Text, end: int)
    requires
        forall|k: int| 0 <= k < name.len() ==> #[trigger] name[k] != '.',
        0 <= end <= name.len(),
    ensures
        below(Value::Map(row), name, end as nat) is Missing,
    decreases end,
{
    reveal_with_fuel(below, 2);
    if end > 1 {
        lemma_undotted(row, name, end - 1);
    }
}

pub proof fn lemma_undotted_column(row: Record, name: Text)
    requires
        forall|k: int| 0 <= k < name.len() ==> #[trigger] name[k] != '.',
    ensures
        column(Value::Map(row), name) == value_at(row, name),
{
    reveal_with_fuel(column, 2);
    if !holds(row, name) {
        lemma_undotted(row, name, name.len() as int);
    }
}

/// A column of two rows as one: the winner's, where it is there.
pub proof fn lemma_merged_at(row: Record, wins: Record, c: Text)
    ensures
        value_at(merged(row, wins), c) == if value_at(wins, c) is Missing {
            value_at(row, c)
        } else {
            value_at(wins, c)
        },
{
    let stays = |cell: (Text, Value)| !(value_at(wins, cell.0) is Missing) || !holds(row, cell.0);
    let taken = wins.filter(stays);
    assert(merged(row, wins) == opentide_semantics::value::over(row, taken));
    lemma_over(row, taken, c);
    lemma_left(wins, stays, c);
}

// ----- The rows of the file that an event meets -----
/// The numbers of the rows that the values meet, in their order.
pub open spec fn hits(case: Folding, refs: Seq<Record>, columns: Seq<Text>, vs: Seq<Value>) -> Seq<
    int,
> {
    Seq::new(refs.len(), |j: int| j).filter(
        |j: int| meets_all(Mode::Exact, case, vs, columns, stored(refs[j])),
    )
}

pub proof fn lemma_hits(case: Folding, refs: Seq<Record>, columns: Seq<Text>, vs: Seq<Value>)
    ensures
        hits(case, refs, columns, vs).no_duplicates(),
        forall|j: int| #[trigger]
            hits(case, refs, columns, vs).contains(j) <==> 0 <= j < refs.len() && meets_all(
                Mode::Exact,
                case,
                vs,
                columns,
                stored(refs[j]),
            ),
        forall|k: int|
            0 <= k < hits(case, refs, columns, vs).len() ==> 0 <= #[trigger] hits(
                case,
                refs,
                columns,
                vs,
            )[k] < refs.len() && meets_all(
                Mode::Exact,
                case,
                vs,
                columns,
                stored(refs[hits(case, refs, columns, vs)[k]]),
            ),
{
    let all = Seq::new(refs.len(), |j: int| j);
    let p = |j: int| meets_all(Mode::Exact, case, vs, columns, stored(refs[j]));
    let got = all.filter(p);
    broadcast use vstd::seq_lib::group_filter_ensures;

    assert(all.no_duplicates());
    lemma_filter_once(all, p);
    assert forall|j: int| #[trigger] got.contains(j) <==> 0 <= j < refs.len() && p(j) by {
        if got.contains(j) {
            all.lemma_filter_contains_rev(p, j);
            let k = choose|k: int| 0 <= k < all.len() && all[k] == j;
        }
        if 0 <= j < refs.len() && p(j) {
            assert(all[j] == j);
            all.lemma_filter_contains(p, j);
        }
    }
    assert forall|k: int| 0 <= k < got.len() implies 0 <= #[trigger] got[k] < refs.len() && p(
        got[k],
    ) by {
        assert(got.contains(got[k]));
    }
}

// ----- What match() says of one event -----
/// A lookup by these fields, of one row, by exact values, of the columns `names`.
pub open spec fn of_fields(
    t: Lookup,
    how: How,
    fields: Seq<Text>,
    columns: Seq<Text>,
    names: Seq<Text>,
) -> bool {
    &&& t.fields == fields
    &&& t.columns == columns
    &&& fields.len() == columns.len() > 0
    &&& t.mode is Exact
    &&& how.mode is Exact
    &&& t.ignore_case == how.ignore
    &&& t.include == Include::Only(names)
    &&& t.nrows == 1
}

/// What is made of an event: nothing where no row meets it, its row's columns where one
/// does, and what LogScale answers where more do.
pub open spec fn made_of(
    case: Folding,
    refs: Seq<Record>,
    t: Lookup,
    columns: Seq<Text>,
    vs: Seq<Value>,
    e: Event,
    asked: spec_fn(Text) -> Value,
) -> Events {
    let at = hits(case, refs, columns, vs);
    if at.len() == 0 {
        if t.strict {
            Seq::empty()
        } else {
            seq![e]
        }
    } else if at.len() == 1 {
        seq![enriched(e, file_row(refs[at[0]]), t)]
    } else {
        seq![answered(e, t, asked)]
    }
}

/// The rows of the events are met as the rows of the file are.
proof fn lemma_meets_as(
    q: Asked,
    how: How,
    refs: Seq<Record>,
    t: Lookup,
    fields: Seq<Text>,
    columns: Seq<Text>,
    names: Seq<Text>,
    e: Event,
    j: int,
)
    requires
        of_fields(t, how, fields, columns, names),
        forall|i: int| 0 <= i < columns.len() ==> (#[trigger] columns[i]).len() > 0,
        0 <= j < refs.len(),
        all_one(stored(refs[j])),
    ensures
        row_meets(q, t, e, file_row(refs[j])) == meets_all(
            Mode::Exact,
            folding(how, q.env),
            fields.map_values(|f: Text| e(f)),
            columns,
            stored(refs[j]),
        ),
{
    let case = folding(how, q.env);
    let vs = fields.map_values(|f: Text| e(f));
    let row = file_row(refs[j]);
    let cell = |i: int| meets(Mode::Exact, case, vs[i], columns[i], stored(refs[j]));
    let own = if t.ignore_case {
        ignoring_case(q)
    } else {
        Case::Exact
    };
    assert(own == case);
    let one_of = |i: int| meets_cell(Mode::Exact, own, e(t.fields[i]), row(t.columns[i]));
    assert forall|i: int| 0 <= i < columns.len() implies #[trigger] cell(i) == one_of(i) by {
        lemma_cell(refs[j], columns[i]);
        assert(vs[i] == e(fields[i]));
    }
    if row_meets(q, t, e, row) {
        assert forall|i: int| 0 <= i < columns.len() implies meets(
            Mode::Exact,
            case,
            #[trigger] vs[i],
            columns[i],
            stored(refs[j]),
        ) by {
            assert(one_of(i)) by {
                assert(t.fields[i] == fields[i]);
            }
            assert(cell(i) == one_of(i));
        }
    }
    if meets_all(Mode::Exact, case, vs, columns, stored(refs[j])) {
        assert forall|i: int| 0 <= i < t.fields.len() implies meets_cell(
            t.mode,
            own,
            e(#[trigger] t.fields[i]),
            row(t.columns[i]),
        ) by {
            assert(meets(Mode::Exact, case, vs[i], columns[i], stored(refs[j])));
            assert(cell(i) == one_of(i));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub proof fn lemma_event_said(
    q: Asked,
    how: How,
    refs: Seq<Record>,
    t: Lookup,
    fields: Seq<Text>,
    columns: Seq<Text>,
    names: Seq<Text>,
    e: Event,
    asked: spec_fn(Text) -> Value,
)
    requires
        of_fields(t, how, fields, columns, names),
        forall|i: int| 0 <= i < columns.len() ==> (#[trigger] columns[i]).len() > 0,
        forall|j: int| 0 <= j < refs.len() ==> all_one(#[trigger] stored(refs[j])),
    ensures
        match_event_counted(
            q,
            refs.map_values(|r: Record| file_row(r)),
            t,
            e,
            made_of(
                folding(how, q.env),
                refs,
                t,
                columns,
                fields.map_values(|f: Text| e(f)),
                e,
                asked,
            ),
            asked,
        ),
{
    let case = folding(how, q.env);
    let rows = refs.map_values(|r: Record| file_row(r));
    let vs = fields.map_values(|f: Text| e(f));
    let at = hits(case, refs, columns, vs);
    lemma_hits(case, refs, columns, vs);
    assert forall|j: int| 0 <= j < rows.len() implies row_meets(q, t, e, #[trigger] rows[j])
        == at.contains(j) by {
        assert(all_one(stored(refs[j])));
        lemma_meets_as(q, how, refs, t, fields, columns, names, e, j);
    }
    let made = made_of(case, refs, t, columns, vs, e, asked);
    if at.len() > 1 {
        assert forall|i: int| 0 <= i < at.len() implies 0 <= #[trigger] at[i] < rows.len()
            && row_meets(q, t, e, rows[at[i]]) by {
            assert(at.contains(at[i]));
        }
        assert(crowded(q, rows, t, e));
    } else {
        assert(!crowded(q, rows, t, e)) by {
            if crowded(q, rows, t, e) {
                let some = choose|some: Seq<int>| #[trigger]
                    some.no_duplicates() && some.len() > t.nrows && forall|i: int|
                        0 <= i < some.len() ==> 0 <= #[trigger] some[i] < rows.len() && row_meets(
                            q,
                            t,
                            e,
                            rows[some[i]],
                        );
                let a = some[0];
                let b = some[1];
                assert(0 <= a < rows.len() && row_meets(q, t, e, rows[a]));
                assert(0 <= b < rows.len() && row_meets(q, t, e, rows[b]));
                assert(at.contains(a) && at.contains(b));
            }
        }
        assert(found(q, rows, t, e, at));
        if at.len() == 1 {
            assert(made =~= at.map_values(|j: int| enriched(e, rows[j], t)));
        } else if t.strict {
            assert(made =~= Seq::<Event>::empty());
        } else {
            assert(made =~= seq![e]);
        }
        assert(match_event(q, rows, t, e, made));
    }
}

// ----- One after another -----
/// Events alike one by one, list by list, are alike one by one as one list.
pub proof fn lemma_flat_alike(a: Seq<Events>, b: Seq<Events>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> super::flow::all_alike(#[trigger] a[i], b[i]),
    ensures
        super::flow::all_alike(a.flatten(), b.flatten()),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a.flatten() =~= Seq::<Event>::empty());
        assert(b.flatten() =~= Seq::<Event>::empty());
    } else {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies super::flow::all_alike(
            #[trigger] x[i],
            y[i],
        ) by {
            assert(x[i] == a[i] && y[i] == b[i]);
        }
        lemma_flat_alike(x, y);
        assert(a =~= x.push(a.last()));
        assert(b =~= y.push(b.last()));
        x.lemma_flatten_push(a.last());
        y.lemma_flatten_push(b.last());
        assert(super::flow::all_alike(a[a.len() - 1], b[a.len() - 1]));
        assert forall|k: int| 0 <= k < a.flatten().len() implies super::flow::alike(
            #[trigger] a.flatten()[k],
            b.flatten()[k],
        ) by {
            if k < x.flatten().len() {
                assert(a.flatten()[k] == x.flatten()[k] && b.flatten()[k] == y.flatten()[k]);
            } else {
                let l = k - x.flatten().len();
                assert(a.flatten()[k] == a.last()[l] && b.flatten()[k] == b.last()[l]);
            }
        }
    }
}

} // verus!
