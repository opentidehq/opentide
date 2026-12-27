//! The proof that the two windows, one after the other, have the numbers: which rows each frame
//! has, what each column of their output says, and the map over them.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Env, Tuple};
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, key, one, over};
use opentide_semantics::words::{Edges, MissingKey};
use opentide_sigma::rule::{Correlation, Word};
use vstd::prelude::*;

use super::super::super::correlated::{
    Hit, Rules, as_a_number, as_counted, as_key, choice, counted_for, fields_of, group_of, holds_both_ends,
    is_grouped, near, numbers, on_a_grid, percent, read_for, span, under, value_below, when,
};
use super::super::are_once;
use super::super::says::{
    all_prepared, by_column, has_all_numbers, has_numbers, is_first, read_column, reading,
    same_but_made, seen, time_column, value_column,
};
use super::can_count;
use super::rows::{Count, How, Says, count_name, distinct_plan, fixed_name, plan_of, read_of};
use super::totals::{
    counted_value, fresh, kept, lemma_a_number, lemma_aggregated, lemma_counted_text, lemma_key_text,
    lemma_as_a_number, lemma_first_of, lemma_fresh_names, lemma_in_order_over, lemma_kept_field,
    lemma_kept_own, lemma_names_once, lemma_seen_kept, lemma_seen_new, plain_number, reads_as,
};
use crate::told::windowed::{
    Windowed, frame_of, frames, has_key, made_of, ones, row_with, values_of, windowed_row, windows,
};

/// The names of columns, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- the two windows ----
/// What a missing part of a key does, where there are keys that may miss one.
pub open spec fn missing_keys(e: Env) -> MissingKey {
    if choice(e, "missing_key"@, 2) == 1 {
        MissingKey::Same
    } else {
        MissingKey::Drop
    }
}

/// The same for the keys of a correlation, of which there may be none.
pub open spec fn missing_of(e: Env, once: Seq<&Word>) -> MissingKey {
    if once.len() == 0 {
        MissingKey::Same
    } else {
        missing_keys(e)
    }
}

/// Which ends belong to the frame that ends at a row.
pub open spec fn edges_of(e: Env) -> Edges {
    if holds_both_ends(e) {
        Edges::Closed
    } else {
        Edges::LeftOpen
    }
}

/// What the keys read of a row.
pub open spec fn key_reads(once: Seq<&Word>) -> Seq<spec_fn(Record) -> Value> {
    once.map_values(|w: &Word| read_of(Says::Column(by_column(w.text@))))
}

/// The part of a grid that a row lies in.
pub open spec fn bin_read(tc: Text, s: int) -> spec_fn(Record) -> Value {
    |row: Record|
        {
            let v = seen(row, tc);
            opentide_semantics::number::bin(
                v,
                Value::Duration(s),
                match one(v) {
                    Value::Time(_) => Value::Time(0),
                    Value::Duration(_) => Value::Duration(0),
                    _ => Value::Int(0),
                },
            )
        }
}

/// The window over the time frame that ends at each row.
pub open spec fn sliding_of(e: Env, once: Seq<&Word>, tc: Text, s: int) -> Windowed {
    Windowed {
        by: key_reads(once),
        missing: missing_of(e, once),
        frame: Some(
            (read_of(Says::Column(tc)), Value::Duration(-s), Value::Duration(0), edges_of(e)),
        ),
    }
}

/// The window over the part of a grid that each row lies in.
pub open spec fn grid_of(e: Env, once: Seq<&Word>, tc: Text, s: int) -> Windowed {
    Windowed { by: key_reads(once).push(bin_read(tc, s)), missing: missing_keys(e), frame: None }
}

// ---- what their aggregates are ----
/// Whether the aggregate at `n` is that of a count, under a name.
pub open spec fn laid(
    e: Env,
    aggs: Seq<means::Aggregate>,
    reads: Seq<spec_fn(Record) -> Value>,
    n: int,
    name: Text,
    c: Count,
) -> bool {
    &&& 0 <= n < aggs.len()
    &&& reads.len() == aggs.len()
    &&& aggs[n].name == name
    &&& reads_as(e, aggs[n], c.how)
    &&& forall|row: Record| #[trigger] (reads[n])(row) == (read_of(c.of))(row)
}

/// The aggregates of the two windows.
pub ghost struct Both {
    pub a1: Seq<means::Aggregate>,
    pub r1: Seq<spec_fn(Record) -> Value>,
    pub a2: Seq<means::Aggregate>,
    pub r2: Seq<spec_fn(Record) -> Value>,
}

/// Whether the aggregates at `n` are those of a count, whose column in the first is `name`.
pub open spec fn cell(e: Env, both: Both, name: Text, n: int, c: Count) -> bool {
    &&& name == count_name(n + 1)
    &&& laid(e, both.a1, both.r1, n, count_name(n + 1), c)
    &&& laid(e, both.a2, both.r2, n, fixed_name(n + 1), c)
}

/// Whether some are.
pub open spec fn has_cell(e: Env, both: Both, name: Text, c: Count) -> bool {
    exists|n: int| #[trigger] cell(e, both, name, n, c)
}

/// Whether each count of each reading has its aggregates, under the name it is read by.
pub open spec fn counted(e: Env, both: Both, plan: Seq<Seq<Count>>, names: Seq<Seq<Text>>) -> bool {
    &&& names.len() == plan.len()
    &&& forall|i: int| 0 <= i < plan.len() ==> (#[trigger] names[i]).len() == plan[i].len()
    &&& forall|i: int, k: int|
        0 <= i < plan.len() && 0 <= k < plan[i].len() ==> #[trigger] has_cell(
            e,
            both,
            names[i][k],
            plan[i][k],
        )
}

/// The count of the time of the first row.
pub open spec fn least_time(tc: Text) -> Count {
    Count { how: How::Min, of: Says::Column(tc) }
}

/// Whether the aggregates at `n` are those of the time of the first row.
pub open spec fn first_cell(e: Env, both: Both, tc: Text, n: int) -> bool {
    &&& laid(e, both.a1, both.r1, n, "sigma::first"@, least_time(tc))
    &&& laid(e, both.a2, both.r2, n, "sigma::first::fixed"@, least_time(tc))
}

/// Whether each window has columns of new names, no two of them one, the second those of a grid.
pub open spec fn named_apart(both: Both) -> bool {
    &&& forall|i: int, n: int|
        0 <= i < n < both.a1.len() ==> (#[trigger] both.a1[i]).name != (#[trigger] both.a1[n]).name
    &&& forall|i: int, n: int|
        0 <= i < n < both.a2.len() ==> (#[trigger] both.a2[i]).name != (#[trigger] both.a2[n]).name
    &&& forall|n: int| 0 <= n < both.a1.len() ==> fresh((#[trigger] both.a1[n]).name)
    &&& forall|n: int|
        0 <= n < both.a2.len() ==> (#[trigger] both.a2[n]).name == fixed_name(n + 1)
            || both.a2[n].name == "sigma::first::fixed"@
}

/// What the aggregates of the two windows are.
pub open spec fn layout(
    e: Env,
    both: Both,
    plan: Seq<Seq<Count>>,
    names: Seq<Seq<Text>>,
    inner: bool,
    tc: Text,
) -> bool {
    &&& counted(e, both, plan, names)
    &&& named_apart(both)
    &&& inner ==> exists|n: int| #[trigger] first_cell(e, both, tc, n)
}

// ---- the keys ----
/// What a key reads of a row is what the hit of the row has under a field of the group.
proof fn lemma_key_at(
    e: Env,
    rules: Rules,
    of: Correlation,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    i: int,
    k: int,
    g: int,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        0 <= i < rows.len(),
        0 <= k < once.len(),
        0 <= g < of.group_by@.len(),
        once[k].text@ == of.group_by@[g].text@,
    ensures
        ({
            let v = values_of(key_reads(once), rows[i].row)[k];
            &&& v == group_of(e, rules, of, hits[i])[g]
            &&& v is Str || v is Missing
            &&& one(v) == v
        }),
{
    let h = hits[i];
    assert(seen(rows[i].row, by_column(of.group_by@[g].text@)) == as_key(
        e,
        rules,
        of,
        of.group_by@[g],
        h,
    ));
    lemma_key_text(e, rules, of, of.group_by@[g], h);
}

/// The place in the group of the field that a key is of.
spec fn in_group(of: Correlation, once: Seq<&Word>, k: int) -> int {
    choose|g: int| 0 <= g < of.group_by@.len() && of.group_by@[g] == *once[k]
}

/// The key of the field at a place in the group.
spec fn among_keys(of: Correlation, once: Seq<&Word>, g: int) -> int {
    choose|k: int| 0 <= k < once.len() && (#[trigger] once[k]).text@ == of.group_by@[g].text@
}

/// Each key is of a field of the group, and each field has a key.
proof fn lemma_places(of: Correlation, once: Seq<&Word>)
    requires
        are_once(once, of.group_by@),
    ensures
        forall|k: int|
            0 <= k < once.len() ==> {
                let g = #[trigger] in_group(of, once, k);
                0 <= g < of.group_by@.len() && once[k].text@ == of.group_by@[g].text@
            },
        forall|g: int|
            0 <= g < of.group_by@.len() ==> {
                let k = #[trigger] among_keys(of, once, g);
                0 <= k < once.len() && once[k].text@ == of.group_by@[g].text@
            },
{
    assert forall|k: int| 0 <= k < once.len() implies {
        let g = #[trigger] in_group(of, once, k);
        0 <= g < of.group_by@.len() && once[k].text@ == of.group_by@[g].text@
    } by {
        assert(of.group_by@.contains(*once[k]));
    }
    assert forall|g: int| 0 <= g < of.group_by@.len() implies {
        let k = #[trigger] among_keys(of, once, g);
        0 <= k < once.len() && once[k].text@ == of.group_by@[g].text@
    } by {
        assert(of.group_by@[g] == of.group_by@[g]);
    }
}

/// Rows have the same keys exactly when their hits are of one group.
proof fn lemma_same_group(
    e: Env,
    rules: Rules,
    of: Correlation,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    i: int,
    j: int,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        are_once(once, of.group_by@),
        0 <= i < rows.len(),
        0 <= j < rows.len(),
    ensures
        as_keys(values_of(key_reads(once), rows[i].row)) == as_keys(
            values_of(key_reads(once), rows[j].row),
        ) <==> group_of(e, rules, of, hits[i]) == group_of(e, rules, of, hits[j]),
{
    let vi = values_of(key_reads(once), rows[i].row);
    let vj = values_of(key_reads(once), rows[j].row);
    let gi = group_of(e, rules, of, hits[i]);
    let gj = group_of(e, rules, of, hits[j]);
    lemma_places(of, once);
    if as_keys(vi) == as_keys(vj) {
        assert forall|g: int| 0 <= g < of.group_by@.len() implies gi[g] == gj[g] by {
            let k = among_keys(of, once, g);
            lemma_key_at(e, rules, of, once, hits, rows, i, k, g);
            lemma_key_at(e, rules, of, once, hits, rows, j, k, g);
            assert(as_keys(vi)[k] == key(vi[k]) && as_keys(vj)[k] == key(vj[k]));
        }
        assert(gi =~= gj);
    }
    if gi == gj {
        assert forall|k: int| 0 <= k < once.len() implies vi[k] == vj[k] by {
            let g = in_group(of, once, k);
            lemma_key_at(e, rules, of, once, hits, rows, i, k, g);
            lemma_key_at(e, rules, of, once, hits, rows, j, k, g);
        }
        assert(vi =~= vj);
    }
}

/// A row has a key exactly when its hit has a group.
proof fn lemma_grouped(
    e: Env,
    rules: Rules,
    of: Correlation,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    i: int,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        are_once(once, of.group_by@),
        0 <= i < rows.len(),
    ensures
        has_key(missing_of(e, once), values_of(key_reads(once), rows[i].row)) == is_grouped(
            e,
            rules,
            of,
            hits[i],
        ),
        ones(values_of(key_reads(once), rows[i].row)) == values_of(key_reads(once), rows[i].row),
{
    let vi = values_of(key_reads(once), rows[i].row);
    let gi = group_of(e, rules, of, hits[i]);
    lemma_places(of, once);
    assert forall|k: int| 0 <= k < once.len() implies one(#[trigger] vi[k]) == vi[k] by {
        lemma_key_at(e, rules, of, once, hits, rows, i, k, in_group(of, once, k));
    }
    assert(ones(vi) =~= vi);
    if once.len() == 0 {
        if of.group_by@.len() > 0 {
            let k = among_keys(of, once, 0);
        }
    } else if choice(e, "missing_key"@, 2) != 1 {
        if opentide_semantics::keys::lacks(vi) {
            let k = choose|k: int| 0 <= k < vi.len() && (#[trigger] vi[k]) is Missing;
            let g = in_group(of, once, k);
            lemma_key_at(e, rules, of, once, hits, rows, i, k, g);
            assert(gi[g] is Missing);
        }
        if !is_grouped(e, rules, of, hits[i]) {
            let g = choose|g: int| 0 <= g < of.group_by@.len() && (#[trigger] gi[g]) is Missing;
            let k = among_keys(of, once, g);
            lemma_key_at(e, rules, of, once, hits, rows, i, k, g);
            assert(vi[k] is Missing);
        }
    }
}

/// The keys of a row are its group.
proof fn lemma_grouping(
    e: Env,
    rules: Rules,
    of: Correlation,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    i: int,
    j: int,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        are_once(once, of.group_by@),
        0 <= i < rows.len(),
        0 <= j < rows.len(),
    ensures
        has_key(missing_of(e, once), values_of(key_reads(once), rows[i].row)) == is_grouped(
            e,
            rules,
            of,
            hits[i],
        ),
        as_keys(values_of(key_reads(once), rows[i].row)) == as_keys(
            values_of(key_reads(once), rows[j].row),
        ) <==> group_of(e, rules, of, hits[i]) == group_of(e, rules, of, hits[j]),
{
    lemma_grouped(e, rules, of, once, hits, rows, i);
    lemma_same_group(e, rules, of, once, hits, rows, i, j);
}

/// When a row happened, which is a time that a bin of the grid can be made of.
proof fn lemma_when(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    i: int,
    s: int,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        span(of) == Some(s),
        0 <= i < rows.len(),
    ensures
        seen(rows[i].row, time_column(rules, of)) == when(e, hits[i]),
        ({
            &&& when(e, hits[i]) matches Value::Time(t)
            &&& i64::MIN + s <= t <= i64::MAX
        }),
{
    let h = hits[i];
}

/// The frame that ends at a row has those that are counted for it.
proof fn lemma_sliding(
    e: Env,
    rules: Rules,
    of: Correlation,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    s: int,
    i: int,
    j: int,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        are_once(once, of.group_by@),
        span(of) == Some(s),
        s > 0,
        !on_a_grid(e),
        0 <= i < rows.len(),
        is_grouped(e, rules, of, hits[i]),
    ensures
        frames(sliding_of(e, once, time_column(rules, of), s), rows, i, j) <==> counted_for(
            e,
            rules,
            of,
            hits,
            i,
            j,
        ),
{
    if 0 <= j < rows.len() {
        lemma_grouping(e, rules, of, once, hits, rows, i, j);
        lemma_grouping(e, rules, of, once, hits, rows, j, i);
        lemma_when(e, rules, of, hits, rows, i, s);
        lemma_when(e, rules, of, hits, rows, j, s);
    }
}

/// Rounded down to a step, two numbers are one exactly when they are as many steps.
pub(in super::super) proof fn lemma_steps(a: int, b: int, s: int)
    requires
        s > 0,
    ensures
        a - s < (a / s) * s <= a,
        (a / s) * s == (b / s) * s <==> a / s == b / s,
{
    assert(a - s < (a / s) * s <= a) by (nonlinear_arith)
        requires
            s > 0,
    ;
    let (x, y) = (a / s, b / s);
    assert(x * s == y * s <==> x == y) by (nonlinear_arith)
        requires
            s > 0,
    ;
}

/// The bin of a row's time.
pub(in super::super) proof fn lemma_bin(row: Record, tc: Text, t: int, s: int)
    requires
        seen(row, tc) == Value::Time(t),
        s > 0,
        i64::MIN + s <= t <= i64::MAX,
    ensures
        (bin_read(tc, s))(row) == Value::Time((t / s) * s),
{
    lemma_steps(t, t, s);
}

/// A time behind the keys compares with them, and makes no key miss a part.
proof fn lemma_pushed_time(
    vi: Seq<Value>,
    vj: Seq<Value>,
    x: Value,
    y: Value,
    missing: MissingKey,
)
    requires
        x is Time,
        y is Time,
    ensures
        as_keys(vi.push(x)) == as_keys(vj.push(y)) <==> as_keys(vi) == as_keys(vj) && key(x) == key(
            y,
        ),
        has_key(missing, vj.push(y)) == has_key(missing, vj),
{
    assert(as_keys(vi.push(x)) =~= as_keys(vi).push(key(x)));
    assert(as_keys(vj.push(y)) =~= as_keys(vj).push(key(y)));
    let (ki, kj) = (as_keys(vi), as_keys(vj));
    assert(ki.push(key(x)) == kj.push(key(y)) <==> ki == kj && key(x) == key(y)) by {
        if ki.push(key(x)) == kj.push(key(y)) {
            assert(ki =~= ki.push(key(x)).drop_last());
            assert(kj =~= kj.push(key(y)).drop_last());
            assert(ki.push(key(x)).last() == key(x));
            assert(kj.push(key(y)).last() == key(y));
        }
    }
    let before = ones(vj);
    let after = ones(vj.push(y));
    assert(after =~= before.push(y));
    if opentide_semantics::keys::lacks(before) {
        let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k]) is Missing;
        assert(after[k] is Missing);
    }
    if opentide_semantics::keys::lacks(after) {
        let k = choose|k: int| 0 <= k < after.len() && (#[trigger] after[k]) is Missing;
        assert(before[k] is Missing);
    }
}

/// The part of a grid that a row lies in has those that are counted for it.
proof fn lemma_gridded(
    e: Env,
    rules: Rules,
    of: Correlation,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    s: int,
    i: int,
    j: int,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        are_once(once, of.group_by@),
        span(of) == Some(s),
        s > 0,
        on_a_grid(e),
        0 <= i < rows.len(),
        0 <= j < rows.len(),
        is_grouped(e, rules, of, hits[i]),
    ensures
        ({
            let by = grid_of(e, once, time_column(rules, of), s).by;
            let missing = missing_keys(e);
            (has_key(missing, values_of(by, rows[j].row)) && as_keys(values_of(by, rows[i].row))
                == as_keys(values_of(by, rows[j].row))) <==> counted_for(e, rules, of, hits, i, j)
        }),
{
    let tc = time_column(rules, of);
    let by = grid_of(e, once, tc, s).by;
    let vi = values_of(key_reads(once), rows[i].row);
    let vj = values_of(key_reads(once), rows[j].row);
    lemma_grouping(e, rules, of, once, hits, rows, i, j);
    lemma_grouping(e, rules, of, once, hits, rows, j, i);
    lemma_when(e, rules, of, hits, rows, i, s);
    lemma_when(e, rules, of, hits, rows, j, s);
    let a = when(e, hits[i])->Time_0;
    let b = when(e, hits[j])->Time_0;
    lemma_bin(rows[i].row, tc, a, s);
    lemma_bin(rows[j].row, tc, b, s);
    lemma_steps(a, b, s);
    lemma_steps(b, a, s);
    let (x, y) = (Value::Time((a / s) * s), Value::Time((b / s) * s));
    assert(values_of(by, rows[i].row) =~= vi.push(x));
    assert(values_of(by, rows[j].row) =~= vj.push(y));
    lemma_pushed_time(vi, vj, x, y, missing_keys(e));
    if once.len() == 0 {
        if of.group_by@.len() > 0 {
            let k = choose|k: int|
                0 <= k < once.len() && (#[trigger] once[k]).text@ == (
                #[trigger] of.group_by@[0]).text@;
        }
        assert(vj =~= Seq::<Value>::empty());
        assert(ones(vj) =~= vj);
        assert(!opentide_semantics::keys::lacks(vj));
    }
}

// ---- the numbers ----
/// Whether a count gives a value of the rows of a frame, and reads numbers where it needs them.
spec fn given_by(e: Env, c: Count, rows: Seq<Tuple>, order: Seq<int>, v: Value) -> bool {
    let every = every_of(c.of, rows, order);
    &&& counted_value(e, c.how, every) == v
    &&& !(c.how is Min)
    &&& c.how is Sum || c.how is Avg || c.how is Percentile ==> forall|t: int|
        0 <= t < every.len() ==> plain_number(#[trigger] every[t])
}

/// Whether the counts of a reading give these values.
spec fn all_given(
    e: Env,
    read: Seq<Count>,
    rows: Seq<Tuple>,
    order: Seq<int>,
    all: Seq<Value>,
) -> bool {
    &&& all.len() == read.len()
    &&& forall|k: int| 0 <= k < read.len() ==> given_by(e, #[trigger] read[k], rows, order, all[k])
}

/// The rows of a frame are rows of the input.
spec fn in_rows(order: Seq<int>, rows: Seq<Tuple>) -> bool {
    forall|t: int| 0 <= t < order.len() ==> 0 <= #[trigger] order[t] < rows.len()
}

/// Of the rules of the rows, or of the events.
proof fn lemma_of_events(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    order: Seq<int>,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        in_rows(order, rows),
    ensures
        near(of.kind->0.text@) ==> given_by(
            e,
            Count { how: How::Distinct, of: Says::Column("sigma::rule"@) },
            rows,
            order,
            super::super::super::correlated::how_many(hits, order, |hit: Hit| Value::Int(hit.rule)),
        ),
        given_by(
            e,
            Count { how: How::Distinct, of: Says::Column("$id"@) },
            rows,
            order,
            super::super::super::correlated::how_many(hits, order, |hit: Hit| hit.id),
        ),
{
    let kind = of.kind->0.text@;
    if near(kind) {
        let says = Says::Column("sigma::rule"@);
        let value = |hit: Hit| Value::Int(hit.rule);
        assert forall|t: int| 0 <= t < order.len() implies #[trigger] every_of(says, rows, order)[t]
            == value(hits[order[t]]) by {
            let i = order[t];
            let h = hits[i];
            assert(seen(rows[i].row, "sigma::rule"@) == Value::Int(h.rule));
        }
        assert(every_of(says, rows, order) =~= order.map_values(|j: int| value(hits[j])));
    }
    let says = Says::Column("$id"@);
    let value = |hit: Hit| hit.id;
    assert forall|t: int| 0 <= t < order.len() implies #[trigger] every_of(says, rows, order)[t]
        == value(hits[order[t]]) by {
        let i = order[t];
        let h = hits[i];
        assert(seen(rows[i].row, "$id"@) == h.id);
        opentide_semantics::value::lemma_one_is_settled(
            opentide_semantics::value::column(Value::Map(rows[i].row), "$id"@),
        );
    }
    assert(every_of(says, rows, order) =~= order.map_values(|j: int| value(hits[j])));
}

/// Of each field by itself.
proof fn lemma_of_field(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    order: Seq<int>,
    k: int,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        of.kind->0.text@ == "value_count"@,
        in_rows(order, rows),
        0 <= k < fields_of(of).len(),
    ensures
        given_by(
            e,
            Count { how: How::Distinct, of: Says::Column(value_column(fields_of(of)[k].text@)) },
            rows,
            order,
            super::super::super::correlated::how_many(
                hits,
                order,
                |hit: Hit| as_counted(e, rules, of, fields_of(of)[k], hit),
            ),
        ),
{
    let name = fields_of(of)[k];
    let says = Says::Column(value_column(name.text@));
    let value = |hit: Hit| as_counted(e, rules, of, name, hit);
    assert forall|t: int| 0 <= t < order.len() implies #[trigger] every_of(says, rows, order)[t]
        == value(hits[order[t]]) by {
        lemma_field_value(e, rules, of, hits, rows, order[t], k);
    }
    assert(every_of(says, rows, order) =~= order.map_values(|j: int| value(hits[j])));
}

/// Of several fields as one.
proof fn lemma_of_fields(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    order: Seq<int>,
    absent: bool,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        of.kind->0.text@ == "value_count"@,
        in_rows(order, rows),
        fields_of(of).len() > 1,
    ensures
        ({
            let names = super::rows::column_names(fields_of(of));
            let says = if absent {
                Says::Marked(names)
            } else {
                Says::Whole(names)
            };
            given_by(
                e,
                Count { how: How::Distinct, of: says },
                rows,
                order,
                super::super::super::correlated::how_many(
                    hits,
                    order,
                    |hit: Hit|
                        super::super::super::correlated::combined(
                            e,
                            rules,
                            of,
                            fields_of(of),
                            absent,
                            hit,
                        ),
                ),
            )
        }),
{
    let names = super::rows::column_names(fields_of(of));
    let says = if absent {
        Says::Marked(names)
    } else {
        Says::Whole(names)
    };
    let value = |hit: Hit|
        super::super::super::correlated::combined(e, rules, of, fields_of(of), absent, hit);
    assert forall|t: int| 0 <= t < order.len() implies #[trigger] every_of(says, rows, order)[t]
        == value(hits[order[t]]) by {
        lemma_combined(e, rules, of, hits, rows, order[t], absent);
    }
    assert(every_of(says, rows, order) =~= order.map_values(|j: int| value(hits[j])));
}

/// The counts of a `value_count`.
proof fn lemma_of_distinct(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    order: Seq<int>,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        of.kind->0.text@ == "value_count"@,
        in_rows(order, rows),
        fields_of(of).len() > 0,
    ensures
        ({
            let r = reading(e, of);
            &&& 0 <= r < distinct_plan(fields_of(of)).len()
            &&& all_given(
                e,
                distinct_plan(fields_of(of))[r],
                rows,
                order,
                numbers(e, rules, of, hits, order),
            )
        }),
{
    super::rows::lemma_kinds();
    let fields = fields_of(of);
    let r = reading(e, of);
    let read = distinct_plan(fields)[r];
    let all = numbers(e, rules, of, hits, order);
    let how = choice(e, "value_fields"@, 3);
    if fields.len() == 1 || how == 2 {
        assert(all.len() == read.len() == fields.len());
        assert forall|k: int| 0 <= k < read.len() implies given_by(
            e,
            #[trigger] read[k],
            rows,
            order,
            all[k],
        ) by {
            lemma_of_field(e, rules, of, hits, rows, order, k);
        }
    } else {
        assert(all.len() == 1);
        assert(read.len() == 1);
        lemma_of_fields(e, rules, of, hits, rows, order, how == 1);
    }
}

/// The counts of a field's numbers.
proof fn lemma_of_numbers(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    order: Seq<int>,
    how: How,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        of.kind->0.text@ != "value_count"@,
        in_rows(order, rows),
        fields_of(of).len() == 1,
        how is Sum || how is Avg || how is Percentile,
    ensures
        ({
            let values = super::super::super::correlated::values_in(
                hits,
                order,
                |hit: Hit| as_a_number(e, under(rules, of, fields_of(of)[0], hit)),
            );
            given_by(
                e,
                Count { how, of: Says::Column(value_column(fields_of(of)[0].text@)) },
                rows,
                order,
                if values.len() == 0 {
                    Value::Missing
                } else {
                    match how {
                        How::Sum => opentide_semantics::aggregate::total(values),
                        How::Avg => opentide_semantics::aggregate::mean(values),
                        How::Percentile(p) => value_below(e, values, p),
                        _ => Value::Missing,
                    }
                },
            )
        }),
{
    let name = fields_of(of)[0];
    let says = Says::Column(value_column(name.text@));
    let value = |hit: Hit| as_a_number(e, under(rules, of, name, hit));
    assert forall|t: int| 0 <= t < order.len() implies #[trigger] every_of(says, rows, order)[t]
        == value(hits[order[t]]) && plain_number(value(hits[order[t]])) by {
        lemma_field_value(e, rules, of, hits, rows, order[t], 0);
        lemma_as_a_number(e, under(rules, of, name, hits[order[t]]));
    }
    assert(every_of(says, rows, order) =~= order.map_values(|j: int| value(hits[j])));
}

/// The counts of a correlation give, of the rows of a frame, its numbers.
proof fn lemma_numbers(
    e: Env,
    rules: Rules,
    of: Correlation,
    nested: bool,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    order: Seq<int>,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        can_count(of, nested),
        in_rows(order, rows),
    ensures
        ({
            let r = reading(e, of);
            &&& 0 <= r < plan_of(of).len()
            &&& all_given(e, plan_of(of)[r], rows, order, numbers(e, rules, of, hits, order))
        }),
{
    let kind = of.kind->0.text@;
    super::rows::lemma_kinds();
    assert(near(kind) <==> kind == "temporal"@ || kind == "temporal_ordered"@);
    if kind == "temporal"@ || kind == "event_count"@ {
        lemma_of_events(e, rules, of, hits, rows, order);
    } else if kind == "value_count"@ {
        lemma_of_distinct(e, rules, of, hits, rows, order);
    } else if kind == "value_sum"@ {
        lemma_of_numbers(e, rules, of, hits, rows, order, How::Sum);
    } else if kind == "value_avg"@ {
        lemma_of_numbers(e, rules, of, hits, rows, order, How::Avg);
    } else if kind == "value_median"@ {
        lemma_of_numbers(e, rules, of, hits, rows, order, How::Percentile(50));
    } else {
        lemma_of_numbers(e, rules, of, hits, rows, order, How::Percentile(percent(of)->0));
    }
}

/// What each row of a frame has of what is read.
pub open spec fn every_of(of: Says, rows: Seq<Tuple>, order: Seq<int>) -> Seq<Value> {
    order.map_values(|j: int| one((read_of(of))(rows[j].row)))
}

/// What a row has in the column of a field's value.
proof fn lemma_field_value(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    i: int,
    k: int,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        0 <= i < rows.len(),
        0 <= k < fields_of(of).len(),
    ensures
        ({
            let name = fields_of(of)[k];
            let v = (read_of(Says::Column(value_column(name.text@))))(rows[i].row);
            &&& one(v) == v
            &&& v == if of.kind->0.text@ == "value_count"@ {
                as_counted(e, rules, of, name, hits[i])
            } else {
                as_a_number(e, under(rules, of, name, hits[i]))
            }
        }),
{
    let name = fields_of(of)[k];
    let h = hits[i];
    opentide_semantics::value::lemma_one_is_settled(
        opentide_semantics::value::column(Value::Map(rows[i].row), value_column(name.text@)),
    );
}

/// Several fields as one are what the columns of their values give as one.
proof fn lemma_combined(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    i: int,
    absent: bool,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        of.kind->0.text@ == "value_count"@,
        0 <= i < rows.len(),
        fields_of(of).len() > 1,
    ensures
        ({
            let names = super::rows::column_names(fields_of(of));
            let says = if absent {
                Says::Marked(names)
            } else {
                Says::Whole(names)
            };
            one((read_of(says))(rows[i].row)) == super::super::super::correlated::combined(
                e,
                rules,
                of,
                fields_of(of),
                absent,
                hits[i],
            )
        }),
{
    let fields = fields_of(of);
    let names = super::rows::column_names(fields);
    let under_them = super::rows::under_names(names, rows[i].row);
    let all = fields.map_values(|name: Word| as_counted(e, rules, of, name, hits[i]));
    assert forall|k: int| 0 <= k < fields.len() implies #[trigger] under_them[k] == all[k] by {
        lemma_field_value(e, rules, of, hits, rows, i, k);
    }
    assert(under_them =~= all);
    assert forall|k: int| 0 <= k < fields.len() implies (#[trigger] all[k]) is Str
        || all[k] is Missing by {
        lemma_counted_text(e, rules, of, fields[k], hits[i]);
    }
    if absent {
        letters!["="];
        let marks = all.map_values(
            |v: Value|
                match v {
                    Value::Str(text) => Value::Str(seq!['='] + text),
                    _ => Value::Str(Seq::empty()),
                },
        );
        assert forall|k: int| 0 <= k < fields.len() implies super::rows::marked(all[k])
            == #[trigger] marks[k] by {
            assert(all[k] is Str || all[k] is Missing);
            assert("="@ =~= seq!['=']);
        }
        assert(under_them.map_values(|v: Value| super::rows::marked(v)) =~= marks);
    } else {
        if forall|k: int| 0 <= k < all.len() ==> crate::told::there(#[trigger] all[k]) {
            assert forall|k: int| 0 <= k < all.len() implies !((#[trigger] all[k]) is Missing) by {
                assert(crate::told::there(all[k]));
            }
        } else {
            let k = choose|k: int| 0 <= k < all.len() && !crate::told::there(#[trigger] all[k]);
            assert(all[k] is Str || all[k] is Missing);
            assert(all[k] is Missing);
        }
    }
}

// ---- the columns that the counts read ----
/// Whether what is read is of columns that no window sets.
pub open spec fn says_kept(of: Says) -> bool {
    match of {
        Says::Column(name) => kept(name),
        Says::Whole(names) => forall|i: int| 0 <= i < names.len() ==> kept(#[trigger] names[i]),
        Says::Marked(names) => forall|i: int| 0 <= i < names.len() ==> kept(#[trigger] names[i]),
    }
}

/// The counts of a correlation read such columns.
proof fn lemma_plan_kept(of: Correlation, nested: bool)
    requires
        can_count(of, nested),
    ensures
        forall|i: int, k: int|
            0 <= i < plan_of(of).len() && 0 <= k < plan_of(of)[i].len() ==> says_kept(
                (#[trigger] plan_of(of)[i][k]).of,
            ),
{
    super::rows::lemma_kinds();
    let fields = fields_of(of);
    let names = super::rows::column_names(fields);
    assert forall|n: int| 0 <= n < names.len() implies kept(#[trigger] names[n]) by {
        lemma_kept_own(fields[n].text@);
    }
    lemma_kept_own(fields[0].text@);
    assert forall|i: int, k: int|
        0 <= i < plan_of(of).len() && 0 <= k < plan_of(of)[i].len() implies says_kept(
        (#[trigger] plan_of(of)[i][k]).of,
    ) by {
        if fields.len() > 1 && i == 2 {
            lemma_kept_own(fields[k].text@);
        }
    }
}

/// The same of several columns.
proof fn lemma_under_kept(names: Seq<Text>, a: Record, b: Record)
    requires
        forall|i: int| 0 <= i < names.len() ==> kept(#[trigger] names[i]),
        forall|name: Text| kept(name) ==> #[trigger] seen(a, name) == seen(b, name),
    ensures
        super::rows::under_names(names, a) == super::rows::under_names(names, b),
{
    assert(super::rows::under_names(names, a) =~= super::rows::under_names(names, b));
}

/// Two rows that have the same in such columns are read the same.
proof fn lemma_read_kept(of: Says, a: Record, b: Record)
    requires
        says_kept(of),
        forall|name: Text| kept(name) ==> #[trigger] seen(a, name) == seen(b, name),
    ensures
        (read_of(of))(a) == (read_of(of))(b),
{
    match of {
        Says::Column(name) => {},
        Says::Whole(names) => lemma_under_kept(names, a, b),
        Says::Marked(names) => lemma_under_kept(names, a, b),
    }
}

/// The columns that a window sets.
pub open spec fn set_of(
    w: World,
    aggs: Seq<means::Aggregate>,
    reads: Seq<spec_fn(Record) -> Value>,
    rows: Seq<Tuple>,
    order: Seq<int>,
) -> Record {
    Seq::new(aggs.len(), |a: int| (aggs[a].name, frame_value(w, aggs[a], reads[a], rows, order)))
}

/// What an aggregate gives of the rows of a frame.
pub open spec fn frame_value(
    w: World,
    a: means::Aggregate,
    says: spec_fn(Record) -> Value,
    rows: Seq<Tuple>,
    order: Seq<int>,
) -> Value {
    crate::told::windowed::aggregate_of(w, a, says, rows, order)
}

/// A column that a window sets has what its count gives of the rows of the frame.
proof fn lemma_column(
    w: World,
    aggs: Seq<means::Aggregate>,
    reads: Seq<spec_fn(Record) -> Value>,
    rows: Seq<Tuple>,
    order: Seq<int>,
    row: Record,
    n: int,
    c: Count,
    from: Seq<Tuple>,
    among: Seq<int>,
)
    requires
        0 <= n < aggs.len(),
        reads_as(w.env, aggs[n], c.how),
        forall|i: int, k: int|
            0 <= i < k < aggs.len() ==> (#[trigger] aggs[i]).name != (#[trigger] aggs[k]).name,
        order.len() == among.len(),
        forall|t: int|
            0 <= t < order.len() ==> (reads[n])(rows[#[trigger] order[t]].row) == (read_of(c.of))(
                from[among[t]].row,
            ),
        c.how is Sum || c.how is Avg || c.how is Percentile ==> forall|t: int|
            0 <= t < among.len() ==> plain_number(#[trigger] every_of(c.of, from, among)[t]),
    ensures
        seen(over(row, set_of(w, aggs, reads, rows, order)), aggs[n].name) == one(
            counted_value(w.env, c.how, every_of(c.of, from, among)),
        ),
{
    let cols = set_of(w, aggs, reads, rows, order);
    assert forall|i: int, k: int| 0 <= i < k < cols.len() implies (#[trigger] cols[i]).0 != (
    #[trigger] cols[k]).0 by {
        assert(cols[i].0 == aggs[i].name && cols[k].0 == aggs[k].name);
    }
    lemma_seen_new(row, cols, n);
    let every = order.map_values(|j: int| one((reads[n])(rows[j].row)));
    let ours = every_of(c.of, from, among);
    assert forall|t: int| 0 <= t < order.len() implies #[trigger] every[t] == ours[t] by {
        assert((reads[n])(rows[order[t]].row) == (read_of(c.of))(from[among[t]].row));
    }
    assert(every =~= ours);
    lemma_aggregated(w.env, aggs[n], c.how, every);
}

/// A column that a window does not set is read as before.
proof fn lemma_untouched(
    w: World,
    aggs: Seq<means::Aggregate>,
    reads: Seq<spec_fn(Record) -> Value>,
    rows: Seq<Tuple>,
    order: Seq<int>,
    row: Record,
    name: Text,
)
    requires
        forall|n: int| 0 <= n < aggs.len() ==> !(#[trigger] aggs[n]).name.is_prefix_of(name),
    ensures
        seen(over(row, set_of(w, aggs, reads, rows, order)), name) == seen(row, name),
{
    let cols = set_of(w, aggs, reads, rows, order);
    assert forall|n: int| 0 <= n < cols.len() implies !(#[trigger] cols[n]).0.is_prefix_of(
        name,
    ) by {
        assert(cols[n].0 == aggs[n].name);
    }
    lemma_seen_kept(row, cols, name);
}

// ---- a row of the second window ----
/// No column of a grid starts that of a count over the other frame.
proof fn lemma_apart(both: Both, n: int)
    requires
        named_apart(both),
        0 <= n,
    ensures
        forall|x: int|
            0 <= x < both.a2.len() ==> !(#[trigger] both.a2[x]).name.is_prefix_of(
                count_name(n + 1),
            ),
        forall|x: int|
            0 <= x < both.a2.len() ==> !(#[trigger] both.a2[x]).name.is_prefix_of("sigma::first"@),
{
    letters!["sigma::first" "sigma::first::fixed" "sigma::count::" "::fixed"];
    assert forall|x: int| 0 <= x < both.a2.len() implies !(#[trigger] both.a2[x]).name.is_prefix_of(
        count_name(n + 1),
    ) by {
        if both.a2[x].name == fixed_name(x + 1) {
            lemma_names_once((x + 1) as nat, (n + 1) as nat);
        } else {
            let first = "sigma::first::fixed"@;
            if first.is_prefix_of(count_name(n + 1)) {
                assert(first =~= count_name(n + 1).subrange(0, first.len() as int));
                assert(count_name(n + 1)[7] == 'c');
                assert(first[7] == 'f');
            }
        }
    }
    assert forall|x: int| 0 <= x < both.a2.len() implies !(#[trigger] both.a2[x]).name.is_prefix_of(
        "sigma::first"@,
    ) by {
        if both.a2[x].name == fixed_name(x + 1) {
            let name = fixed_name(x + 1);
            assert(name.len() > 14);
        } else {
            assert("sigma::first::fixed"@.len() > "sigma::first"@.len());
        }
    }
}

/// What the rows of the second window have, of the row of the input that each is of.
pub open spec fn has_row(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    i: int,
    t: Tuple,
    names: Seq<Seq<Text>>,
) -> bool {
    &&& t.behind == rows[i].behind
    &&& opentide_semantics::value::in_order(t.row)
    &&& forall|name: Text| kept(name) ==> #[trigger] seen(t.row, name) == seen(rows[i].row, name)
    &&& has_numbers(e, rules, of, hits, i, t.row, names)
    &&& inner ==> is_first(e, rules, of, hits, i, seen(t.row, read_column(e, "sigma::first"@)))
}

/// The least time of the rows that are counted for one is that of the first of them.
proof fn lemma_least_time(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    s: int,
    i: int,
    order: Seq<int>,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        span(of) == Some(s),
        s > 0,
        0 <= i < rows.len(),
        is_grouped(e, rules, of, hits[i]),
        read_for(e, rules, of, hits, i, order),
        in_rows(order, rows),
    ensures
        ({
            let every = every_of(Says::Column(time_column(rules, of)), rows, order);
            let v = counted_value(e, How::Min, every);
            &&& one(v) == v
            &&& is_first(e, rules, of, hits, i, v)
        }),
{
    let every = every_of(Says::Column(time_column(rules, of)), rows, order);
    assert forall|t: int| 0 <= t < order.len() implies #[trigger] every[t] == when(
        e,
        hits[order[t]],
    ) && every[t] is Time by {
        lemma_when(e, rules, of, hits, rows, order[t], s);
    }
    // A row is counted for itself.
    assert(order.contains(i)) by {
        lemma_when(e, rules, of, hits, rows, i, s);
        assert(counted_for(e, rules, of, hits, i, i));
    }
    super::totals::lemma_present_all(every);
    lemma_first_of(every);
    let least = opentide_semantics::function::extreme(every, false);
    assert(counted_value(e, How::Min, every) == least);
    let q = choose|q: int| 0 <= q < every.len() && #[trigger] every[q] == least;
    assert(every[q] is Time);
    assert(order.contains(order[q]));
    assert(counted_for(e, rules, of, hits, i, order[q]) && when(e, hits[order[q]]) == least);
    assert forall|j: int| #[trigger] counted_for(e, rules, of, hits, i, j) implies (when(
        e,
        hits[j],
    ) matches Value::Time(t) && least matches Value::Time(first) && first <= t) by {
        assert(order.contains(j));
        let t = choose|t: int| 0 <= t < order.len() && order[t] == j;
        assert(every[t] == when(e, hits[j]));
    }
}

/// How the rows of the second window stand to those of the frame which the product takes: the
/// frame that ends at the row, read by the first window, or that of the grid, read by the second.
spec fn taken_from(
    w: World,
    both: Both,
    rows: Seq<Tuple>,
    order: Seq<int>,
    out1: Seq<Tuple>,
    which1: Seq<int>,
    order1: Seq<int>,
    order2: Seq<int>,
    row1: Record,
    row2: Record,
) -> bool {
    &&& in_rows(order, rows)
    &&& row2 == over(row1, set_of(w, both.a2, both.r2, out1, order2))
    &&& !on_a_grid(w.env) ==> order == order1 && exists|before: Record|
        row1 == #[trigger] over(before, set_of(w, both.a1, both.r1, rows, order1))
    &&& on_a_grid(w.env) ==> order.len() == order2.len() && forall|t: int|
        0 <= t < order2.len() ==> {
            &&& 0 <= #[trigger] order2[t] < out1.len()
            &&& order[t] == which1[order2[t]]
            &&& same_kept(out1[order2[t]].row, rows[order[t]].row)
        }
}

/// Whether two rows have the same in the columns that no window sets.
spec fn same_kept(a: Record, b: Record) -> bool {
    forall|name: Text| kept(name) ==> #[trigger] seen(a, name) == seen(b, name)
}

/// A column of the second window has what its count gives of the rows of the frame of a grid.
proof fn lemma_grid_column(
    w: World,
    both: Both,
    rows: Seq<Tuple>,
    order: Seq<int>,
    out1: Seq<Tuple>,
    which1: Seq<int>,
    order2: Seq<int>,
    row1: Record,
    n: int,
    c: Count,
)
    requires
        on_a_grid(w.env),
        named_apart(both),
        laid(w.env, both.a2, both.r2, n, both.a2[n].name, c),
        says_kept(c.of),
        in_rows(order, rows),
        order.len() == order2.len(),
        forall|t: int|
            0 <= t < order2.len() ==> {
                &&& 0 <= #[trigger] order2[t] < out1.len()
                &&& order[t] == which1[order2[t]]
                &&& same_kept(out1[order2[t]].row, rows[order[t]].row)
            },
        c.how is Sum || c.how is Avg || c.how is Percentile ==> forall|t: int|
            0 <= t < order.len() ==> plain_number(#[trigger] every_of(c.of, rows, order)[t]),
    ensures
        seen(over(row1, set_of(w, both.a2, both.r2, out1, order2)), both.a2[n].name) == one(
            counted_value(w.env, c.how, every_of(c.of, rows, order)),
        ),
{
    assert forall|t: int| 0 <= t < order2.len() implies (both.r2[n])(out1[#[trigger] order2[t]].row)
        == (read_of(c.of))(rows[order[t]].row) by {
        assert((both.r2[n])(out1[order2[t]].row) == (read_of(c.of))(out1[order2[t]].row));
        lemma_read_kept(c.of, out1[order2[t]].row, rows[order[t]].row);
    }
    lemma_column(w, both.a2, both.r2, out1, order2, row1, n, c, rows, order);
}

/// A column of the first window, which the second does not set, has what its count gives of the
/// rows of the frame that ends at the row.
proof fn lemma_slid_column(
    w: World,
    both: Both,
    rows: Seq<Tuple>,
    out1: Seq<Tuple>,
    order1: Seq<int>,
    order2: Seq<int>,
    before: Record,
    n: int,
    c: Count,
)
    requires
        named_apart(both),
        laid(w.env, both.a1, both.r1, n, both.a1[n].name, c),
        in_rows(order1, rows),
        forall|x: int|
            0 <= x < both.a2.len() ==> !(#[trigger] both.a2[x]).name.is_prefix_of(both.a1[n].name),
        c.how is Sum || c.how is Avg || c.how is Percentile ==> forall|t: int|
            0 <= t < order1.len() ==> plain_number(#[trigger] every_of(c.of, rows, order1)[t]),
    ensures
        seen(
            over(
                over(before, set_of(w, both.a1, both.r1, rows, order1)),
                set_of(w, both.a2, both.r2, out1, order2),
            ),
            both.a1[n].name,
        ) == one(counted_value(w.env, c.how, every_of(c.of, rows, order1))),
{
    assert forall|t: int| 0 <= t < order1.len() implies (both.r1[n])(rows[#[trigger] order1[t]].row)
        == (read_of(c.of))(rows[order1[t]].row) by {
        assert((both.r1[n])(rows[order1[t]].row) == (read_of(c.of))(rows[order1[t]].row));
    }
    lemma_column(w, both.a1, both.r1, rows, order1, before, n, c, rows, order1);
    lemma_untouched(
        w,
        both.a2,
        both.r2,
        out1,
        order2,
        over(before, set_of(w, both.a1, both.r1, rows, order1)),
        both.a1[n].name,
    );
}

/// A column of a count is that of the frame which the product takes.
proof fn lemma_count_column(
    w: World,
    both: Both,
    rows: Seq<Tuple>,
    order: Seq<int>,
    out1: Seq<Tuple>,
    which1: Seq<int>,
    order1: Seq<int>,
    order2: Seq<int>,
    row1: Record,
    row2: Record,
    name: Text,
    c: Count,
    v: Value,
)
    requires
        named_apart(both),
        has_cell(w.env, both, name, c),
        says_kept(c.of),
        taken_from(w, both, rows, order, out1, which1, order1, order2, row1, row2),
        given_by(w.env, c, rows, order, v),
    ensures
        seen(row2, read_column(w.env, name)) == v,
        plain_number(v),
{
    let e = w.env;
    let n = choose|n: int| #[trigger] cell(e, both, name, n, c);
    lemma_a_number(e, c.how, every_of(c.of, rows, order));
    lemma_fresh_names(n + 1);
    assert(one(v) == v);
    if on_a_grid(e) {
        letters!["::fixed"];
        assert(read_column(e, name) == fixed_name(n + 1));
        lemma_grid_column(w, both, rows, order, out1, which1, order2, row1, n, c);
    } else {
        let before = choose|before: Record|
            row1 == #[trigger] over(before, set_of(w, both.a1, both.r1, rows, order1));
        lemma_apart(both, n);
        lemma_slid_column(w, both, rows, out1, order1, order2, before, n, c);
    }
}

/// The column of the first time is that of the frame which the product takes.
proof fn lemma_first_column(
    w: World,
    both: Both,
    tc: Text,
    rows: Seq<Tuple>,
    order: Seq<int>,
    out1: Seq<Tuple>,
    which1: Seq<int>,
    order1: Seq<int>,
    order2: Seq<int>,
    row1: Record,
    row2: Record,
)
    requires
        named_apart(both),
        exists|n: int| #[trigger] first_cell(w.env, both, tc, n),
        says_kept(Says::Column(tc)),
        taken_from(w, both, rows, order, out1, which1, order1, order2, row1, row2),
    ensures
        seen(row2, read_column(w.env, "sigma::first"@)) == one(
            counted_value(w.env, How::Min, every_of(Says::Column(tc), rows, order)),
        ),
{
    let e = w.env;
    let n = choose|n: int| #[trigger] first_cell(e, both, tc, n);
    let c = least_time(tc);
    assert(c.of == Says::Column(tc));
    if on_a_grid(e) {
        letters!["sigma::first" "sigma::first::fixed" "::fixed"];
        assert(read_column(e, "sigma::first"@) =~= "sigma::first::fixed"@);
        lemma_grid_column(w, both, rows, order, out1, which1, order2, row1, n, c);
    } else {
        let before = choose|before: Record|
            row1 == #[trigger] over(before, set_of(w, both.a1, both.r1, rows, order1));
        lemma_apart(both, 0);
        lemma_slid_column(w, both, rows, out1, order1, order2, before, n, c);
    }
}

/// A row of a window's output: the row of its input that it is of, with a column for each
/// aggregate of a frame.
proof fn lemma_made(
    w: World,
    aggs: Seq<means::Aggregate>,
    of: Windowed,
    reads: Seq<spec_fn(Record) -> Value>,
    rows: Seq<Tuple>,
    out: Seq<Tuple>,
    which: Seq<int>,
    k: int,
) -> (order: Seq<int>)
    requires
        windows(w, aggs, of, reads, rows, out, which),
        forall|n: int| 0 <= n < aggs.len() ==> fresh((#[trigger] aggs[n]).name),
        0 <= k < out.len(),
    ensures
        0 <= which[k] < rows.len(),
        has_key(of.missing, values_of(of.by, rows[which[k]].row)),
        frame_of(of, rows, which[k], order),
        in_rows(order, rows),
        out[k].behind == rows[which[k]].behind,
        out[k].row == over(rows[which[k]].row, set_of(w, aggs, reads, rows, order)),
        same_kept(out[k].row, rows[which[k]].row),
{
    assert(made_of(w, aggs, of, reads, rows, which[k], out[k]));
    let i = which[k];
    let order = choose|order: Seq<int>| #[trigger]
        frame_of(of, rows, i, order) && out[k] == windowed_row(w, aggs, reads, rows, i, order);
    assert(which.contains(i));
    assert forall|t: int| 0 <= t < order.len() implies 0 <= #[trigger] order[t] < rows.len() by {
        assert(order.contains(order[t]));
        assert(frames(of, rows, i, order[t]));
    }
    assert(set_of(w, aggs, reads, rows, order) =~= Seq::new(
        aggs.len(),
        |a: int|
            (aggs[a].name, crate::told::windowed::aggregate_of(w, aggs[a], reads[a], rows, order)),
    ));
    assert forall|name: Text| kept(name) implies #[trigger] seen(out[k].row, name) == seen(
        rows[i].row,
        name,
    ) by {
        assert forall|n: int| 0 <= n < aggs.len() implies !(#[trigger] aggs[n]).name.is_prefix_of(
            name,
        ) by {
            assert(fresh(aggs[n].name));
        }
        lemma_untouched(w, aggs, reads, rows, order, rows[i].row, name);
    }
    order
}

/// The frame of a grid, read by the second window over the rows of the first, has the rows of the
/// input that are counted.
proof fn lemma_grid_order(
    e: Env,
    rules: Rules,
    of: Correlation,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    s: int,
    out1: Seq<Tuple>,
    which1: Seq<int>,
    m: int,
    order2: Seq<int>,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        are_once(once, of.group_by@),
        span(of) == Some(s),
        s > 0,
        on_a_grid(e),
        which1.len() == out1.len(),
        which1.no_duplicates(),
        forall|i: int| #[trigger]
            which1.contains(i) <==> 0 <= i < rows.len() && is_grouped(e, rules, of, hits[i]),
        forall|x: int|
            0 <= x < out1.len() ==> same_kept((#[trigger] out1[x]).row, rows[which1[x]].row),
        0 <= m < out1.len(),
        frame_of(grid_of(e, once, time_column(rules, of), s), out1, m, order2),
    ensures
        read_for(e, rules, of, hits, which1[m], order2.map_values(|x: int| which1[x])),
        forall|t: int|
            0 <= t < order2.len() ==> {
                &&& 0 <= #[trigger] order2[t] < out1.len()
                &&& order2.map_values(|x: int| which1[x])[t] == which1[order2[t]]
                &&& same_kept(out1[order2[t]].row, rows[which1[order2[t]]].row)
            },
{
    let tc = time_column(rules, of);
    let grid = grid_of(e, once, tc, s);
    let order = order2.map_values(|x: int| which1[x]);
    let i = which1[m];
    assert(which1.contains(i));
    assert forall|t: int| 0 <= t < order2.len() implies {
        &&& 0 <= #[trigger] order2[t] < out1.len()
        &&& order[t] == which1[order2[t]]
        &&& same_kept(out1[order2[t]].row, rows[which1[order2[t]]].row)
    } by {
        assert(order2.contains(order2[t]));
        assert(frames(grid, out1, m, order2[t]));
        assert(same_kept(out1[order2[t]].row, rows[which1[order2[t]]].row));
    }
    assert forall|a: int, b: int|
        0 <= a < order.len() && 0 <= b < order.len() && a != b implies order[a] != order[b] by {
        let (x, y) = (order2[a], order2[b]);
        assert(x != y);
        assert(0 <= x < which1.len() && 0 <= y < which1.len());
    }
    assert forall|j: int| #[trigger]
        order.contains(j) <==> counted_for(e, rules, of, hits, i, j) by {
        if order.contains(j) {
            let t = choose|t: int| 0 <= t < order.len() && order[t] == j;
            let x = order2[t];
            assert(order2.contains(x));
            assert(frames(grid, out1, m, x));
            assert(which1.contains(which1[x]));
            assert(same_kept(out1[m].row, rows[which1[m]].row));
            assert(same_kept(out1[x].row, rows[which1[x]].row));
            lemma_same_keys(rules, of, once, rows, e, s, out1[m].row, i);
            lemma_same_keys(rules, of, once, rows, e, s, out1[x].row, j);
            lemma_gridded(e, rules, of, once, hits, rows, s, i, j);
        }
        if counted_for(e, rules, of, hits, i, j) {
            assert(is_grouped(e, rules, of, hits[j]));
            assert(which1.contains(j));
            let x = choose|x: int| 0 <= x < which1.len() && which1[x] == j;
            assert(same_kept(out1[m].row, rows[which1[m]].row));
            assert(same_kept(out1[x].row, rows[which1[x]].row));
            lemma_same_keys(rules, of, once, rows, e, s, out1[m].row, i);
            lemma_same_keys(rules, of, once, rows, e, s, out1[x].row, j);
            lemma_gridded(e, rules, of, once, hits, rows, s, i, j);
            assert(frames(grid, out1, m, x));
            assert(order2.contains(x));
            let t = choose|t: int| 0 <= t < order2.len() && order2[t] == x;
            assert(order[t] == j);
        }
    }
}

/// The frame that ends at a row has the rows of the input that are counted.
proof fn lemma_slid_order(
    e: Env,
    rules: Rules,
    of: Correlation,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    s: int,
    i: int,
    order: Seq<int>,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        are_once(once, of.group_by@),
        span(of) == Some(s),
        s > 0,
        !on_a_grid(e),
        0 <= i < rows.len(),
        is_grouped(e, rules, of, hits[i]),
        frame_of(sliding_of(e, once, time_column(rules, of), s), rows, i, order),
    ensures
        read_for(e, rules, of, hits, i, order),
{
    assert forall|j: int| #[trigger]
        order.contains(j) <==> counted_for(e, rules, of, hits, i, j) by {
        lemma_sliding(e, rules, of, once, hits, rows, s, i, j);
    }
}

/// A row has its numbers, where each column of a count has what its count gives of the frame.
proof fn lemma_has_numbers(
    w: World,
    rules: Rules,
    of: Correlation,
    nested: bool,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    both: Both,
    i: int,
    order: Seq<int>,
    out1: Seq<Tuple>,
    which1: Seq<int>,
    order1: Seq<int>,
    order2: Seq<int>,
    row1: Record,
    row2: Record,
    names: Seq<Seq<Text>>,
)
    requires
        all_prepared(w.env, rules, of, hits, rows),
        can_count(of, nested),
        named_apart(both),
        counted(w.env, both, plan_of(of), names),
        read_for(w.env, rules, of, hits, i, order),
        taken_from(w, both, rows, order, out1, which1, order1, order2, row1, row2),
    ensures
        has_numbers(w.env, rules, of, hits, i, row2, names),
{
    let e = w.env;
    lemma_numbers(e, rules, of, nested, hits, rows, order);
    lemma_plan_kept(of, nested);
    let r = reading(e, of);
    let read = names[r];
    let all = numbers(e, rules, of, hits, order);
    assert(read.len() == plan_of(of)[r].len());
    assert forall|n: int| 0 <= n < read.len() implies seen(row2, read_column(e, #[trigger] read[n]))
        == all[n] && super::super::says::is_a_number(all[n]) by {
        let c = plan_of(of)[r][n];
        assert(has_cell(e, both, names[r][n], plan_of(of)[r][n]));
        assert(says_kept(plan_of(of)[r][n].of));
        assert(given_by(e, plan_of(of)[r][n], rows, order, all[n]));
        lemma_count_column(
            w,
            both,
            rows,
            order,
            out1,
            which1,
            order1,
            order2,
            row1,
            row2,
            read[n],
            c,
            all[n],
        );
    }
    assert(read_for(e, rules, of, hits, i, order));
}

/// The row of the second window at `k` has what it should, of the row of the input it is of.
proof fn lemma_row(
    w: World,
    rules: Rules,
    of: Correlation,
    nested: bool,
    inner: bool,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    s: int,
    both: Both,
    out1: Seq<Tuple>,
    which1: Seq<int>,
    out2: Seq<Tuple>,
    which2: Seq<int>,
    names: Seq<Seq<Text>>,
    k: int,
)
    requires
        all_prepared(w.env, rules, of, hits, rows),
        are_once(once, of.group_by@),
        span(of) == Some(s),
        s > 0,
        can_count(of, nested),
        windows(
            w,
            both.a1,
            sliding_of(w.env, once, time_column(rules, of), s),
            both.r1,
            rows,
            out1,
            which1,
        ),
        windows(
            w,
            both.a2,
            grid_of(w.env, once, time_column(rules, of), s),
            both.r2,
            out1,
            out2,
            which2,
        ),
        layout(w.env, both, plan_of(of), names, inner, time_column(rules, of)),
        0 <= k < out2.len(),
    ensures
        0 <= which2[k] < out1.len(),
        0 <= which1[which2[k]] < rows.len(),
        is_grouped(w.env, rules, of, hits[which1[which2[k]]]),
        has_row(w.env, rules, of, inner, hits, rows, which1[which2[k]], out2[k], names),
{
    hide(all_prepared);
    hide(windows);
    let e = w.env;
    let tc = time_column(rules, of);
    let sliding = sliding_of(e, once, tc, s);
    let grid = grid_of(e, once, tc, s);
    lemma_all_fresh(both);
    let order2 = lemma_made(w, both.a2, grid, both.r2, out1, out2, which2, k);
    let m = which2[k];
    let order1 = lemma_made(w, both.a1, sliding, both.r1, rows, out1, which1, m);
    let i = which1[m];
    lemma_first_of_two(e, rules, of, once, hits, rows, s, w, both, out1, which1);
    assert(is_grouped(e, rules, of, hits[i])) by {
        assert(which1.contains(i));
    }
    let row1 = out1[m].row;
    let row2 = out2[k].row;
    let order = if on_a_grid(e) {
        order2.map_values(|x: int| which1[x])
    } else {
        order1
    };
    if on_a_grid(e) {
        lemma_grid_order(e, rules, of, once, hits, rows, s, out1, which1, m, order2);
    } else {
        lemma_slid_order(e, rules, of, once, hits, rows, s, i, order1);
    }
    assert(in_rows(order, rows)) by {
        assert(hits.len() == rows.len()) by {
            reveal(all_prepared);
        }
        assert forall|t: int| 0 <= t < order.len() implies 0 <= #[trigger] order[t]
            < rows.len() by {
            assert(order.contains(order[t]));
            assert(counted_for(e, rules, of, hits, i, order[t]));
        }
    }
    assert(row1 == over(rows[i].row, set_of(w, both.a1, both.r1, rows, order1)));
    assert(taken_from(w, both, rows, order, out1, which1, order1, order2, row1, row2));
    assert(opentide_semantics::value::in_order(row2)) by {
        assert(opentide_semantics::value::in_order(rows[i].row)) by {
            lemma_row_in_order(e, rules, of, hits, rows, i);
        }
        lemma_in_order_over(rows[i].row, set_of(w, both.a1, both.r1, rows, order1));
        lemma_in_order_over(row1, set_of(w, both.a2, both.r2, out1, order2));
    }
    assert forall|name: Text| kept(name) implies #[trigger] seen(row2, name) == seen(
        rows[i].row,
        name,
    ) by {
        assert(seen(out2[k].row, name) == seen(out1[m].row, name));
        assert(seen(out1[m].row, name) == seen(rows[which1[m]].row, name));
    }
    lemma_has_numbers(
        w,
        rules,
        of,
        nested,
        hits,
        rows,
        both,
        i,
        order,
        out1,
        which1,
        order1,
        order2,
        row1,
        row2,
        names,
    );
    if inner {
        lemma_kept_own(Seq::empty());
        assert(says_kept(Says::Column(tc)));
        lemma_least_time(e, rules, of, hits, rows, s, i, order);
        lemma_first_column(w, both, tc, rows, order, out1, which1, order1, order2, row1, row2);
    }
}

/// A row that is prepared keeps its names in order.
proof fn lemma_row_in_order(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    i: int,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        0 <= i < rows.len(),
    ensures
        opentide_semantics::value::in_order(rows[i].row),
{
    let h = hits[i];
}

/// The new names are new.
proof fn lemma_all_fresh(both: Both)
    requires
        named_apart(both),
    ensures
        forall|n: int| 0 <= n < both.a1.len() ==> fresh((#[trigger] both.a1[n]).name),
        forall|n: int| 0 <= n < both.a2.len() ==> fresh((#[trigger] both.a2[n]).name),
{
    assert forall|n: int| 0 <= n < both.a2.len() implies fresh((#[trigger] both.a2[n]).name) by {
        lemma_fresh_names(n + 1);
    }
}

/// What the first window's output is, for the second.
proof fn lemma_first_of_two(
    e: Env,
    rules: Rules,
    of: Correlation,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    s: int,
    w: World,
    both: Both,
    out1: Seq<Tuple>,
    which1: Seq<int>,
)
    requires
        e == w.env,
        all_prepared(e, rules, of, hits, rows),
        are_once(once, of.group_by@),
        windows(
            w,
            both.a1,
            sliding_of(e, once, time_column(rules, of), s),
            both.r1,
            rows,
            out1,
            which1,
        ),
        forall|n: int| 0 <= n < both.a1.len() ==> fresh((#[trigger] both.a1[n]).name),
    ensures
        which1.len() == out1.len(),
        which1.no_duplicates(),
        forall|i: int| #[trigger]
            which1.contains(i) <==> 0 <= i < rows.len() && is_grouped(e, rules, of, hits[i]),
        forall|x: int|
            0 <= x < out1.len() ==> same_kept((#[trigger] out1[x]).row, rows[which1[x]].row),
{
    let sliding = sliding_of(e, once, time_column(rules, of), s);
    assert forall|i: int| #[trigger]
        which1.contains(i) <==> 0 <= i < rows.len() && is_grouped(e, rules, of, hits[i]) by {
        if 0 <= i < rows.len() {
            lemma_grouped(e, rules, of, once, hits, rows, i);
        }
    }
    assert forall|x: int| 0 <= x < out1.len() implies same_kept(
        (#[trigger] out1[x]).row,
        rows[which1[x]].row,
    ) by {
        let order = lemma_made(w, both.a1, sliding, both.r1, rows, out1, which1, x);
    }
}

/// A row that has the columns of a row of the input that are kept has its keys.
proof fn lemma_same_keys(
    rules: Rules,
    of: Correlation,
    once: Seq<&Word>,
    rows: Seq<Tuple>,
    e: Env,
    s: int,
    row: Record,
    i: int,
)
    requires
        0 <= i < rows.len() ==> same_kept(row, rows[i].row),
    ensures
        0 <= i < rows.len() ==> values_of(grid_of(e, once, time_column(rules, of), s).by, row)
            == values_of(grid_of(e, once, time_column(rules, of), s).by, rows[i].row),
{
    if 0 <= i < rows.len() {
        let tc = time_column(rules, of);
        let by = grid_of(e, once, tc, s).by;
        let a = values_of(by, row);
        let b = values_of(by, rows[i].row);
        assert forall|k: int| 0 <= k < by.len() implies #[trigger] a[k] == b[k] by {
            lemma_kept_own(Seq::empty());
            if k < once.len() {
                lemma_kept_own(once[k].text@);
                assert(seen(row, by_column(once[k].text@)) == seen(
                    rows[i].row,
                    by_column(once[k].text@),
                ));
            } else {
                assert(kept(tc));
                assert(seen(row, tc) == seen(rows[i].row, tc));
            }
        }
        assert(a =~= b);
    }
}

/// The two windows, one after the other, have each row that has a group, once, with its numbers.
pub(super) proof fn lemma_two_windows(
    w: World,
    rules: Rules,
    of: Correlation,
    nested: bool,
    inner: bool,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    s: int,
    both: Both,
    out1: Seq<Tuple>,
    which1: Seq<int>,
    out2: Seq<Tuple>,
    which2: Seq<int>,
    names: Seq<Seq<Text>>,
)
    requires
        all_prepared(w.env, rules, of, hits, rows),
        are_once(once, of.group_by@),
        span(of) == Some(s),
        s > 0,
        can_count(of, nested),
        windows(
            w,
            both.a1,
            sliding_of(w.env, once, time_column(rules, of), s),
            both.r1,
            rows,
            out1,
            which1,
        ),
        windows(
            w,
            both.a2,
            grid_of(w.env, once, time_column(rules, of), s),
            both.r2,
            out1,
            out2,
            which2,
        ),
        layout(w.env, both, plan_of(of), names, inner, time_column(rules, of)),
    ensures
        ({
            let which = which2.map_values(|m: int| which1[m]);
            &&& has_all_numbers(w.env, rules, of, false, hits, rows, out2, which, names)
            &&& forall|k: int|
                0 <= k < out2.len() ==> has_row(
                    w.env,
                    rules,
                    of,
                    inner,
                    hits,
                    rows,
                    #[trigger] which[k],
                    out2[k],
                    names,
                )
        }),
{
    let e = w.env;
    let tc = time_column(rules, of);
    let sliding = sliding_of(e, once, tc, s);
    let grid = grid_of(e, once, tc, s);
    let which = which2.map_values(|m: int| which1[m]);
    lemma_all_fresh(both);
    lemma_first_of_two(e, rules, of, once, hits, rows, s, w, both, out1, which1);
    assert forall|k: int| 0 <= k < out2.len() implies {
        &&& 0 <= which2[k] < out1.len()
        &&& 0 <= #[trigger] which[k] < rows.len()
        &&& is_grouped(e, rules, of, hits[which[k]])
        &&& has_row(e, rules, of, inner, hits, rows, which[k], out2[k], names)
    } by {
        lemma_row(
            w,
            rules,
            of,
            nested,
            inner,
            once,
            hits,
            rows,
            s,
            both,
            out1,
            which1,
            out2,
            which2,
            names,
            k,
        );
    }
    assert(which.no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < which.len() && 0 <= b < which.len() && a != b implies which[a] != which[b] by {
            assert(0 <= which[a] < rows.len() && 0 <= which[b] < rows.len());
            let (x, y) = (which2[a], which2[b]);
            assert(x != y);
            assert(0 <= x < which1.len() && 0 <= y < which1.len());
        }
    }
    assert forall|i: int| #[trigger]
        which.contains(i) <==> 0 <= i < rows.len() && is_grouped(e, rules, of, hits[i]) by {
        if which.contains(i) {
            let k = choose|k: int| 0 <= k < which.len() && which[k] == i;
            assert(0 <= which[k] < rows.len() && is_grouped(e, rules, of, hits[which[k]]));
        }
        if 0 <= i < rows.len() && is_grouped(e, rules, of, hits[i]) {
            assert(which1.contains(i));
            let m = choose|m: int| 0 <= m < which1.len() && which1[m] == i;
            // It passes the second window too.
            assert(same_kept(out1[m].row, rows[which1[m]].row));
            lemma_same_keys(rules, of, once, rows, e, s, out1[m].row, i);
            assert(has_key(grid.missing, values_of(grid.by, out1[m].row))) by {
                lemma_has_grid_key(e, rules, of, once, hits, rows, s, i);
            }
            assert(which2.contains(m));
            let k = choose|k: int| 0 <= k < which2.len() && which2[k] == m;
            assert(which[k] == i);
        }
    }
    assert forall|k: int| 0 <= k < out2.len() implies {
        let i = #[trigger] which[k];
        &&& out2[k].behind == rows[i].behind
        &&& opentide_semantics::value::in_order(out2[k].row)
        &&& same_but_made(rows[i].row, out2[k].row)
        &&& has_numbers(e, rules, of, hits, i, out2[k].row, names)
    } by {
        let i = which[k];
        assert(has_row(e, rules, of, inner, hits, rows, which[k], out2[k], names));
        assert forall|name: Text| !super::super::says::is_made(name) implies #[trigger] seen(
            rows[i].row,
            name,
        ) == seen(out2[k].row, name) by {
            lemma_kept_field(name);
            assert(seen(out2[k].row, name) == seen(rows[i].row, name));
        }
    }
}

/// A row that has a group has a key of the grid.
proof fn lemma_has_grid_key(
    e: Env,
    rules: Rules,
    of: Correlation,
    once: Seq<&Word>,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    s: int,
    i: int,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        are_once(once, of.group_by@),
        span(of) == Some(s),
        s > 0,
        0 <= i < rows.len(),
        is_grouped(e, rules, of, hits[i]),
    ensures
        has_key(
            missing_keys(e),
            values_of(grid_of(e, once, time_column(rules, of), s).by, rows[i].row),
        ),
{
    let tc = time_column(rules, of);
    let by = grid_of(e, once, tc, s).by;
    let v = values_of(key_reads(once), rows[i].row);
    lemma_grouping(e, rules, of, once, hits, rows, i, i);
    lemma_when(e, rules, of, hits, rows, i, s);
    let a = when(e, hits[i])->Time_0;
    lemma_bin(rows[i].row, tc, a, s);
    let x = Value::Time((a / s) * s);
    assert(values_of(by, rows[i].row) =~= v.push(x));
    if missing_keys(e) == MissingKey::Drop {
        let before = ones(v);
        let after = ones(v.push(x));
        assert(after =~= before.push(x));
        if once.len() == 0 {
            assert(before =~= Seq::<Value>::empty());
        }
        if opentide_semantics::keys::lacks(after) {
            let k = choose|k: int| 0 <= k < after.len() && (#[trigger] after[k]) is Missing;
            assert(before[k] is Missing);
        }
    }
}

// ---- the map over them ----
/// What the map reads for the column of the first time.
pub open spec fn first_read(e: Env) -> spec_fn(Record) -> Value {
    |row: Record| seen(row, read_column(e, "sigma::first"@))
}

/// The rows of the map.
pub open spec fn marked_rows(e: Env, tc: Text, of: Seq<Tuple>) -> Seq<Tuple> {
    let names = seq!["sigma::first"@, "sigma::last"@];
    let says = seq![first_read(e), read_of(Says::Column(tc))];
    of.map_values(|t: Tuple| Tuple { row: row_with(names, says, t.row), ..t })
}

/// The columns that the map sets.
pub open spec fn marks(e: Env, tc: Text, row: Record) -> Record {
    seq![
        ("sigma::first"@, (first_read(e))(row)),
        ("sigma::last"@, (read_of(Says::Column(tc)))(row)),
    ]
}

/// What the map's columns say, and that it leaves the others.
proof fn lemma_marks(e: Env, tc: Text, row: Record)
    ensures
        seen(over(row, marks(e, tc, row)), "sigma::first"@) == one((first_read(e))(row)),
        seen(over(row, marks(e, tc, row)), "sigma::last"@) == one((read_of(Says::Column(tc)))(row)),
        forall|name: Text|
            name.len() <= 7 || name[0] != 's' || name[7] != 'f' && name[7] != 'l'
                ==> #[trigger] seen(over(row, marks(e, tc, row)), name) == seen(row, name),
{
    letters!["sigma::first" "sigma::last"];
    let cols = marks(e, tc, row);
    assert("sigma::first"@[7] != "sigma::last"@[7]);
    assert(cols[0].0 != cols[1].0);
    lemma_seen_new(row, cols, 0);
    lemma_seen_new(row, cols, 1);
    assert forall|name: Text|
        name.len() <= 7 || name[0] != 's' || name[7] != 'f' && name[7]
            != 'l' implies #[trigger] seen(over(row, cols), name) == seen(row, name) by {
        assert forall|n: int| 0 <= n < cols.len() implies !(#[trigger] cols[n]).0.is_prefix_of(
            name,
        ) by {
            let f = cols[n].0;
            if f.is_prefix_of(name) {
                assert(f =~= name.subrange(0, f.len() as int));
                assert(f[0] == name[0]);
                assert(f[7] == name[7]);
            }
        }
        lemma_seen_kept(row, cols, name);
    }
}

/// The map leaves the numbers of a row as they are.
proof fn lemma_marked_numbers(
    e: Env,
    rules: Rules,
    of: Correlation,
    both: Both,
    hits: Seq<Hit>,
    i: int,
    row: Record,
    names: Seq<Seq<Text>>,
    tc: Text,
)
    requires
        counted(e, both, plan_of(of), names),
        0 <= reading(e, of) < plan_of(of).len(),
        has_numbers(e, rules, of, hits, i, row, names),
    ensures
        has_numbers(e, rules, of, hits, i, over(row, marks(e, tc, row)), names),
{
    let row3 = over(row, marks(e, tc, row));
    lemma_marks(e, tc, row);
    let r = reading(e, of);
    let read = names[r];
    let order = choose|order: Seq<int>| #[trigger]
        read_for(e, rules, of, hits, i, order) && {
            let all = numbers(e, rules, of, hits, order);
            &&& all.len() == read.len()
            &&& forall|n: int|
                0 <= n < read.len() ==> seen(row, read_column(e, #[trigger] read[n])) == all[n]
                    && super::super::says::is_a_number(all[n])
        };
    let all = numbers(e, rules, of, hits, order);
    assert(read.len() == plan_of(of)[r].len());
    assert forall|n: int| 0 <= n < read.len() implies seen(row3, read_column(e, #[trigger] read[n]))
        == all[n] by {
        assert(has_cell(e, both, names[r][n], plan_of(of)[r][n]));
        let x = choose|x: int| #[trigger] cell(e, both, names[r][n], x, plan_of(of)[r][n]);
        lemma_count_letter(x + 1);
        let col = read_column(e, read[n]);
        assert(col.len() > 7 && col[7] == 'c');
        assert(seen(row3, col) == seen(row, col));
    }
    assert(read_for(e, rules, of, hits, i, order));
}

/// The columns of the counts are told from others by their eighth letter.
proof fn lemma_count_letter(n: int)
    ensures
        count_name(n).len() > 7,
        count_name(n)[7] == 'c',
        fixed_name(n).len() > 7,
        fixed_name(n)[7] == 'c',
        fixed_name(n) == count_name(n) + "::fixed"@,
{
    letters!["sigma::count::" "::fixed"];
}

/// The map leaves the fields of a row, and its columns in their order.
proof fn lemma_marked_fields(e: Env, tc: Text, before: Record, row: Record)
    requires
        opentide_semantics::value::in_order(row),
        forall|name: Text| kept(name) ==> #[trigger] seen(row, name) == seen(before, name),
    ensures
        opentide_semantics::value::in_order(over(row, marks(e, tc, row))),
        same_but_made(before, over(row, marks(e, tc, row))),
{
    let cols = marks(e, tc, row);
    let row3 = over(row, cols);
    lemma_marks(e, tc, row);
    lemma_in_order_over(row, cols);
    assert forall|name: Text| !super::super::says::is_made(name) implies #[trigger] seen(
        before,
        name,
    ) == seen(row3, name) by {
        lemma_kept_field(name);
        lemma_fresh_names(0);
        assert forall|n: int| 0 <= n < cols.len() implies !(#[trigger] cols[n]).0.is_prefix_of(
            name,
        ) by {
            assert(fresh(cols[n].0));
        }
        lemma_seen_kept(row, cols, name);
        assert(seen(row, name) == seen(before, name));
    }
}

/// The map leaves the parts of a key.
proof fn lemma_marked_key(e: Env, tc: Text, before: Record, row: Record, field: Text)
    requires
        forall|name: Text| kept(name) ==> #[trigger] seen(row, name) == seen(before, name),
    ensures
        seen(over(row, marks(e, tc, row)), by_column(field)) == seen(before, by_column(field)),
{
    letters!["sigma::by::"];
    lemma_marks(e, tc, row);
    lemma_kept_own(field);
    assert(by_column(field)[7] == 'b');
    assert(seen(row, by_column(field)) == seen(before, by_column(field)));
}

/// What the map's column of the first time says is what the window over the rows gave.
proof fn lemma_marked_first(e: Env, tc: Text, row: Record)
    ensures
        seen(over(row, marks(e, tc, row)), "sigma::first"@) == seen(
            row,
            read_column(e, "sigma::first"@),
        ),
{
    lemma_marks(e, tc, row);
    opentide_semantics::value::lemma_one_is_settled(
        opentide_semantics::value::column(Value::Map(row), read_column(e, "sigma::first"@)),
    );
}

/// The map leaves the fields of a row, and its keys and times are those of the hit.
proof fn lemma_marked_times(
    e: Env,
    rules: Rules,
    of: Correlation,
    s: int,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    i: int,
    row: Record,
    names: Seq<Seq<Text>>,
    t: Tuple,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        span(of) == Some(s),
        0 <= i < rows.len(),
        has_row(e, rules, of, true, hits, rows, i, t, names),
    ensures
        ({
            let row3 = over(t.row, marks(e, time_column(rules, of), t.row));
            &&& opentide_semantics::value::in_order(row3)
            &&& same_but_made(rows[i].row, row3)
            &&& super::super::says::is_marked(e, rules, of, hits, i, row3)
        }),
{
    hide(all_prepared);
    hide(has_numbers);
    hide(is_first);
    let tc = time_column(rules, of);
    let row = t.row;
    let before = rows[i].row;
    let row3 = over(row, marks(e, tc, row));
    lemma_marks(e, tc, row);
    lemma_marked_fields(e, tc, before, row);
    assert forall|g: int| 0 <= g < of.group_by@.len() implies seen(
        row3,
        by_column((#[trigger] of.group_by@[g]).text@),
    ) == as_key(e, rules, of, of.group_by@[g], hits[i]) by {
        let field = of.group_by@[g].text@;
        lemma_marked_key(e, tc, before, row, field);
        assert(seen(before, by_column(field)) == as_key(
            e,
            rules,
            of,
            of.group_by@[g],
            hits[i],
        )) by {
            reveal(all_prepared);
            let h = hits[i];
        }
    }
    assert(seen(row3, "sigma::last"@) == when(e, hits[i])) by {
        lemma_kept_own(Seq::empty());
        assert(seen(row, tc) == seen(before, tc));
        lemma_when(e, rules, of, hits, rows, i, s);
    }
    lemma_marked_first(e, tc, row);
}

/// The map over them gives the times of the first and the last event.
pub proof fn lemma_marked_rows(
    e: Env,
    rules: Rules,
    of: Correlation,
    both: Both,
    s: int,
    hits: Seq<Hit>,
    rows: Seq<Tuple>,
    out: Seq<Tuple>,
    which: Seq<int>,
    names: Seq<Seq<Text>>,
)
    requires
        all_prepared(e, rules, of, hits, rows),
        span(of) == Some(s),
        counted(e, both, plan_of(of), names),
        0 <= reading(e, of) < plan_of(of).len(),
        has_all_numbers(e, rules, of, false, hits, rows, out, which, names),
        forall|k: int|
            0 <= k < out.len() ==> has_row(
                e,
                rules,
                of,
                true,
                hits,
                rows,
                #[trigger] which[k],
                out[k],
                names,
            ),
    ensures
        has_all_numbers(
            e,
            rules,
            of,
            true,
            hits,
            rows,
            marked_rows(e, time_column(rules, of), out),
            which,
            names,
        ),
{
    hide(all_prepared);
    hide(has_numbers);
    hide(has_row);
    let tc = time_column(rules, of);
    let made = marked_rows(e, tc, out);
    assert forall|k: int| 0 <= k < made.len() implies {
        let i = #[trigger] which[k];
        &&& made[k].behind == rows[i].behind
        &&& opentide_semantics::value::in_order(made[k].row)
        &&& same_but_made(rows[i].row, made[k].row)
        &&& has_numbers(e, rules, of, hits, i, made[k].row, names)
        &&& super::super::says::is_marked(e, rules, of, hits, i, made[k].row)
    } by {
        let i = which[k];
        let row = out[k].row;
        assert(which.contains(i));
        assert(has_row(e, rules, of, true, hits, rows, which[k], out[k], names));
        assert(made[k].row == over(row, marks(e, tc, row))) by {
            let ns = seq!["sigma::first"@, "sigma::last"@];
            let says = seq![first_read(e), read_of(Says::Column(tc))];
            assert(Seq::new(ns.len(), |n: int| (ns[n], values_of(says, row)[n])) =~= marks(
                e,
                tc,
                row,
            ));
        }
        assert(has_numbers(e, rules, of, hits, i, row, names));
        lemma_marked_numbers(e, rules, of, both, hits, i, row, names, tc);
        lemma_marked_times(e, rules, of, s, hits, rows, i, row, names, out[k]);
    }
}

} // verus!
