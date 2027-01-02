//! A field of `STATS` that computes with what its aggregate gives, `MV_SLICE(VALUES(x), 0, 9)`:
//! the aggregate under the field's own name, and then an `EVAL` of that column.
//!
//! [`lemma_over_gives`] says that the two give what
//! [`stages::stats_command`](super::stages::stats_command) says of the one `STATS`
//! ([`over_step`]). What it is proved for is [`over_ready`].
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Call, Expr, Field, Says, Stats};
use opentide_semantics::env::{Scope, Table};
use opentide_semantics::json::Json;
use opentide_semantics::keys::{Group, with_ints};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Record, Text, Value, column, holds, in_order, one, place, texts, value_at, with,
};
use vstd::prelude::*;

use super::chained_proof::{lemma_tidy_given, tidy_flow};
use super::columns_proof::{
    flat_row, known_to, lemma_doubled_one, lemma_flat_reads, lemma_unmarked_names, marked, tidy,
    tidy_row, unmarked,
};
use super::evaluated_proof::{
    chained, cols_at, eval_static, field_cols, field_row, field_static, named_by, rows_at,
};
use super::fits::typed;
use super::flags_proof::{any_asks, any_static, flags_fit, well};
use super::meaning::{
    self, Asked, Columns, call_single, called, chain_type, chain_value, is_value_argument, read,
    source_at, stored, type_of, value, written, written_whole,
};
use super::staged::{How, gives, gives_so, is_read, then};
use super::stages::{
    Flow, Told, all_titled, asked, call_is, empties, field_is, given_columns, group_values,
    has_aggregate, is_aggregate_call, key_written, keyed_row, may_empty, maybe_over_constant,
    over_constant, over_single, over_type, over_value, put, put_all, stats_command, stats_groups,
    title, titles, within as part_of,
};
use super::stats_proof::tidied::{lemma_named_apart, lemma_stats_apart, named_apart};
use super::stats_proof::{
    agg_proved, alike_rows, arg_proved, bared, call_in, field_ready, is_key, key_ready,
    names_differ, names_once, rendered, rows_cols, stats_cols, stats_ready, stats_step,
};
use super::stats_weighed_proof::{above_in, below_in, quotient_of};
use super::stats_whole::{covers_stats, own_column, quiet_keys, scan_finds};
use super::value::{Ty, doubled};
use crate::made::says_plan;

pub(super) mod helpers;
pub(super) mod spine;

use spine::{
    Leaf, has_spine, is_worth, lemma_leaf_more, lemma_spine, lemma_spine_parts, spine_ok, spined,
    step_told, times, times_upto,
};

verus! {

// What is split --------------------------------------------------------------------
/// The name of the column that a field makes, in a query of this text.
pub(super) open spec fn named(text: Text, f: Field) -> Option<Text> {
    match f.name {
        opentide_esql::reading::Title::Name(n) => Some(n@),
        opentide_esql::reading::Title::Text => Some(source_at(text, f.at)),
        opentide_esql::reading::Title::Parameter => None,
    }
}

/// Whether the column of a field, the one at `j`, holds an aggregate of the field at `p`, for
/// what is computed of it: it is that field's own column, or one that nothing is computed of,
/// over the same rows.
pub(super) open spec fn leaf_from(
    text: Text,
    alone: Seq<Field>,
    places: Seq<int>,
    p: int,
    j: int,
    n: Text,
    a: Expr,
) -> bool {
    &&& 0 <= j < alone.len() && (j == p || !places.contains(j))
    &&& named(text, alone[j]) == Some(n) && alone[j].value == a
    &&& alone[j].only == alone[p].only && alone[j].is_filter == alone[p].is_filter
}

/// The columns that hold the aggregates of the field at `p`.
pub(super) open spec fn leaf_at(text: Text, alone: Seq<Field>, places: Seq<int>, p: int) -> Leaf {
    |n: Text, a: Expr| exists|j: int| #[trigger] leaf_from(text, alone, places, p, j, n, a)
}

/// Whether a field is that of an aggregate alone, and another computes of its column, and of
/// those that the `helpers` make, what the field of the query does.
pub(super) open spec fn field_split(
    text: Text,
    f: Field,
    alone: Field,
    then: Field,
    helpers: Seq<Field>,
) -> bool {
    &&& named(text, f) is Some && named(text, then) == named(text, f)
    &&& then.only is None && !then.is_filter
    &&& spined(f.value, then.value, leaf_at(text, seq![alone] + helpers, Seq::empty(), 0))
}

/// Whether the first `n` fields are split: `alone` has the first aggregate of each, `helpers`
/// the others, and `after` the fields computed of them, those at `places`.
pub(super) open spec fn split_upto(
    text: Text,
    of: Seq<Field>,
    alone: Seq<Field>,
    helpers: Seq<Field>,
    after: Seq<Field>,
    places: Seq<int>,
    n: int,
) -> bool {
    &&& alone.len() == n
    &&& after.len() == places.len()
    &&& forall|j: int, k: int|
        0 <= j < k < places.len() ==> #[trigger] places[j] < #[trigger] places[k]
    &&& forall|k: int|
        0 <= k < places.len() ==> 0 <= #[trigger] places[k] < n && field_split(
            text,
            of[places[k]],
            alone[places[k]],
            after[k],
            helpers,
        )
    &&& forall|i: int|
        0 <= i < n ==> {
            &&& named(text, #[trigger] alone[i]) == named(text, of[i])
            &&& alone[i].only == of[i].only && alone[i].is_filter == of[i].is_filter
            &&& alone[i].value == of[i].value || places.contains(i)
            &&& is_aggregate_call(alone[i].value) && part_of(alone[i].value, of[i].value)
        }
}

/// Whether `inner` is the `STATS` with each aggregate alone, and `after` the fields computed
/// of them: those at `places`.
#[verifier::opaque]
pub(super) open spec fn split_so(
    text: Text,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
) -> bool {
    &&& inner.by@ == of.by@
    &&& inner.gives@.len() == of.gives@.len()
    &&& after.len() == places.len()
    &&& forall|j: int, k: int|
        0 <= j < k < places.len() ==> #[trigger] places[j] < #[trigger] places[k]
    &&& forall|k: int|
        0 <= k < places.len() ==> 0 <= #[trigger] places[k] < of.gives@.len() && named(
            text,
            of.gives@[places[k]],
        ) is Some && named(text, after[k]) == named(text, of.gives@[places[k]]) && spined(
            of.gives@[places[k]].value,
            after[k].value,
            leaf_at(text, inner.gives@, places, places[k]),
        ) && after[k].only is None && !after[k].is_filter
    &&& forall|i: int|
        0 <= i < of.gives@.len() ==> {
            &&& named(text, #[trigger] inner.gives@[i]) == named(text, of.gives@[i])
            &&& inner.gives@[i].only == of.gives@[i].only && inner.gives@[i].is_filter
                == of.gives@[i].is_filter
            &&& inner.gives@[i].value == of.gives@[i].value || places.contains(i)
            &&& is_aggregate_call(inner.gives@[i].value) && part_of(
                inner.gives@[i].value,
                of.gives@[i].value,
            )
        }
}

/// Whether a field holds an aggregate of another, over the same rows.
pub(super) open spec fn is_from(one: Field, f: Field) -> bool {
    part_of(one.value, f.value) && one.only == f.only && one.is_filter == f.is_filter
}

/// Whether a field is one that the lowering adds to a `STATS`, for an aggregate that stands
/// beside another in a field of it: no other column has its name.
pub(super) open spec fn is_helper(text: Text, of: Stats, gives: Seq<Field>, j: int) -> bool {
    let n = of.gives@.len() as int;
    &&& gives[j].name is Name && is_aggregate_call(gives[j].value)
    &&& exists|p: int| 0 <= p < n && is_from(gives[j], #[trigger] of.gives@[p])
    &&& forall|i: int| 0 <= i < n ==> named(text, #[trigger] of.gives@[i]) != named(text, gives[j])
    &&& forall|k: int|
        0 <= k < of.by@.len() ==> named(text, #[trigger] of.by@[k]) != named(text, gives[j])
    &&& forall|i: int| n <= i < j ==> named(text, #[trigger] gives[i]) != named(text, gives[j])
}

/// Whether `wide` is a `STATS` and, after its fields, those that the lowering adds.
pub(super) open spec fn widened(text: Text, of: Stats, wide: Stats) -> bool {
    &&& wide.by@ == of.by@
    &&& wide.gives@.len() >= of.gives@.len()
    &&& forall|i: int| 0 <= i < of.gives@.len() ==> #[trigger] wide.gives@[i] == of.gives@[i]
    &&& forall|j: int|
        of.gives@.len() <= j < wide.gives@.len() ==> #[trigger] is_helper(text, of, wide.gives@, j)
}

/// One field more.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_split_more(
    text: Text,
    of: Seq<Field>,
    held: Seq<Field>,
    alone: Seq<Field>,
    had: Seq<Field>,
    helpers: Seq<Field>,
    computed: Seq<Field>,
    after: Seq<Field>,
    at: Seq<int>,
    places: Seq<int>,
    n: int,
)
    requires
        0 <= n < of.len(),
        split_upto(text, of, held, had, computed, at, n),
        alone.len() == n + 1,
        alone.drop_last() == held,
        had.len() <= helpers.len(),
        forall|j: int| 0 <= j < had.len() ==> #[trigger] helpers[j] == had[j],
        named(text, alone[n]) == named(text, of[n]),
        alone[n].only == of[n].only,
        alone[n].is_filter == of[n].is_filter,
        is_aggregate_call(alone[n].value) && part_of(alone[n].value, of[n].value),
        after == computed && places == at && alone[n].value == of[n].value || after.len()
            == computed.len() + 1 && after.drop_last() == computed && places == at.push(n)
            && field_split(text, of[n], alone[n], after.last(), helpers),
    ensures
        split_upto(text, of, alone, helpers, after, places, n + 1),
{
    hide(spined);
    assert forall|i: int| 0 <= i < n implies alone[i] == #[trigger] held[i] by {
        assert(alone.drop_last()[i] == alone[i]);
    }
    assert forall|k: int| 0 <= k < places.len() implies 0 <= #[trigger] places[k] < n + 1
        && field_split(text, of[places[k]], alone[places[k]], after[k], helpers) by {
        if k < at.len() {
            assert(places[k] == at[k]);
            assert(held[at[k]] == alone[at[k]]);
            if after != computed {
                assert(after.drop_last()[k] == after[k]);
            }
            let less = seq![alone[places[k]]] + had;
            let more = seq![alone[places[k]]] + helpers;
            let (a, b) = (
                leaf_at(text, less, Seq::empty(), 0),
                leaf_at(text, more, Seq::empty(), 0),
            );
            assert forall|m: Text, x: Expr| #[trigger] a(m, x) implies b(m, x) by {
                let j = choose|j: int| #[trigger] leaf_from(text, less, Seq::empty(), 0, j, m, x);
                assert(less[j] == more[j]);
                assert(leaf_from(text, more, Seq::empty(), 0, j, m, x));
            }
            lemma_leaf_more(of[places[k]].value, after[k].value, a, b);
        }
    }
    assert forall|i: int| 0 <= i < n + 1 implies {
        &&& named(text, #[trigger] alone[i]) == named(text, of[i])
        &&& alone[i].only == of[i].only && alone[i].is_filter == of[i].is_filter
        &&& alone[i].value == of[i].value || places.contains(i)
        &&& is_aggregate_call(alone[i].value) && part_of(alone[i].value, of[i].value)
    } by {
        if i < n {
            assert(held[i] == alone[i]);
            if at.contains(i) {
                let k = choose|k: int| 0 <= k < at.len() && at[k] == i;
                assert(places[k] == i);
            }
        } else if places != at {
            assert(places[at.len() as int] == n);
        }
    }
}

/// The fields once all are split, with those that are added.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_split_all(
    text: Text,
    of: Stats,
    wide: Stats,
    inner: Stats,
    alone: Seq<Field>,
    helpers: Seq<Field>,
    after: Seq<Field>,
    places: Seq<int>,
)
    requires
        split_upto(text, of.gives@, alone, helpers, after, places, of.gives@.len() as int),
        wide.by@ == of.by@ && inner.by@ == of.by@,
        wide.gives@ == of.gives@ + helpers,
        inner.gives@ == alone + helpers,
        forall|j: int| 0 <= j < helpers.len() ==> is_aggregate_call((#[trigger] helpers[j]).value),
    ensures
        split_so(text, wide, inner, after, places),
{
    hide(spined);
    reveal(split_so);
    let n = of.gives@.len() as int;
    assert forall|k: int| 0 <= k < places.len() implies 0 <= #[trigger] places[k]
        < wide.gives@.len() && named(text, wide.gives@[places[k]]) is Some && named(text, after[k])
        == named(text, wide.gives@[places[k]]) && spined(
        wide.gives@[places[k]].value,
        after[k].value,
        leaf_at(text, inner.gives@, places, places[k]),
    ) && after[k].only is None && !after[k].is_filter by {
        let p = places[k];
        assert(field_split(text, of.gives@[p], alone[p], after[k], helpers));
        let few = seq![alone[p]] + helpers;
        let (a, b) = (leaf_at(text, few, Seq::empty(), 0), leaf_at(text, inner.gives@, places, p));
        assert forall|m: Text, x: Expr| #[trigger] a(m, x) implies b(m, x) by {
            let j = choose|j: int| #[trigger] leaf_from(text, few, Seq::empty(), 0, j, m, x);
            let i = if j == 0 {
                p
            } else {
                n + j - 1
            };
            assert(inner.gives@[i] == few[j]);
            assert(inner.gives@[p] == few[0]);
            assert(i != p ==> !places.contains(i));
            assert(leaf_from(text, inner.gives@, places, p, i, m, x));
        }
        lemma_leaf_more(of.gives@[p].value, after[k].value, a, b);
    }
    assert forall|i: int| 0 <= i < wide.gives@.len() implies {
        &&& named(text, #[trigger] inner.gives@[i]) == named(text, wide.gives@[i])
        &&& inner.gives@[i].only == wide.gives@[i].only && inner.gives@[i].is_filter
            == wide.gives@[i].is_filter
        &&& inner.gives@[i].value == wide.gives@[i].value || places.contains(i)
        &&& is_aggregate_call(inner.gives@[i].value) && part_of(
            inner.gives@[i].value,
            wide.gives@[i].value,
        )
    } by {
        if i < n {
            assert(inner.gives@[i] == alone[i]);
            assert(wide.gives@[i] == of.gives@[i]);
        } else {
            assert(inner.gives@[i] == helpers[i - n] && wide.gives@[i] == helpers[i - n]);
            assert(part_of(helpers[i - n].value, helpers[i - n].value));
        }
    }
}

/// A query of this text.
pub(super) open spec fn told_of(text: Text) -> Told {
    Told { text, ..arbitrary::<Told>() }
}

// What is proved -------------------------------------------------------------------
/// How many of the aggregates in the first `n` fields are this one, which holds the place where
/// it stands.
pub(super) open spec fn times_fields(of: Seq<Field>, n: nat, a: Expr) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        times_fields(of, (n - 1) as nat, a) + times(of[n - 1].value, a)
    }
}

/// Whether no aggregate stands twice in a `STATS`, its place in the text included.
pub(super) open spec fn each_once(of: Stats) -> bool {
    forall|a: Expr| #[trigger] times_fields(of.gives@, of.gives@.len(), a) <= 1
}

/// How many of some fields are this aggregate alone.
pub(super) open spec fn held_by(of: Seq<Field>, a: Expr) -> nat
    decreases of.len(),
{
    if of.len() == 0 {
        0
    } else {
        held_by(of.drop_last(), a) + if of.last().value == a {
            1nat
        } else {
            0nat
        }
    }
}

/// One field more.
pub(super) proof fn lemma_held_push(of: Seq<Field>, f: Field, a: Expr)
    ensures
        held_by(of.push(f), a) == held_by(of, a) + if f.value == a {
            1nat
        } else {
            0nat
        },
{
    assert(of.push(f).drop_last() =~= of);
}

/// Two lists of fields.
pub(super) proof fn lemma_held_both(of: Seq<Field>, more: Seq<Field>, a: Expr)
    ensures
        held_by(of + more, a) == held_by(of, a) + held_by(more, a),
    decreases more.len(),
{
    if more.len() == 0 {
        assert(of + more =~= of);
    } else {
        lemma_held_both(of, more.drop_last(), a);
        assert((of + more).drop_last() =~= of + more.drop_last());
        assert((of + more).last() == more.last());
    }
}

/// A field counts.
proof fn lemma_held_at(of: Seq<Field>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        held_by(of, of[i].value) >= 1,
    decreases of.len(),
{
    if i < of.len() - 1 {
        lemma_held_at(of.drop_last(), i);
        assert(of.drop_last()[i] == of[i]);
    }
}

/// Where none is held twice, no two are one.
pub(super) proof fn lemma_held_apart(of: Seq<Field>)
    requires
        forall|a: Expr| #[trigger] held_by(of, a) <= 1,
    ensures
        apart_values(of),
{
    assert forall|i: int, j: int| 0 <= i < j < of.len() implies (#[trigger] of[i]).value != (
    #[trigger] of[j]).value by {
        if of[i].value == of[j].value {
            let a = of[i].value;
            let first = of.take(j + 1);
            assert(first.drop_last()[i] == of[i]);
            lemma_held_at(first.drop_last(), i);
            assert(first.last() == of[j]);
            assert(held_by(first, a) >= 2);
            assert(of =~= first + of.skip(j + 1));
            lemma_held_both(first, of.skip(j + 1), a);
            assert(held_by(of, a) <= 1);
        }
    }
}

/// What the proof asks of each aggregate of the fields, whatever the column is named that it is
/// given: what it asks of a field that is that aggregate alone.
pub(super) open spec fn parts_ready(t: Told, cols: Columns, of: Stats) -> bool {
    forall|i: int, one: Field|
        0 <= i < of.gives@.len() && is_aggregate_call(one.value) && #[trigger] is_from(
            one,
            #[trigger] of.gives@[i],
        ) ==> field_ready(t, cols, of, one) && forall|k: int|
            0 <= k < of.by@.len() ==> own_column(t, cols, #[trigger] of.by@[k]) || !scan_finds(
                one,
                title(t, of.by@[k])->Some_0,
            )
}

/// The `STATS` that are proved to be an aggregate for each field and then an `EVAL`: each field
/// has a spine, and each aggregate is one that is proved. Nothing here speaks of how the fields
/// are split.
pub(super) open spec fn over_ready(t: Told, cols: Columns, of: Stats) -> bool {
    &&& exists|i: int|
        0 <= i < of.gives@.len() && !is_aggregate_call((#[trigger] of.gives@[i]).value)
    &&& forall|i: int|
        0 <= i < of.gives@.len() ==> {
            &&& title(t, #[trigger] of.gives@[i]) is Some
            &&& has_spine(of.gives@[i].value)
            &&& spine_ok(t, super::stats_proof::rows_cols(t, cols, of), of.by@, of.gives@[i].value)
        }
    &&& all_titled(t, of.by@)
    &&& names_once(t, of.by@) && names_once(t, of.gives@) && names_differ(t, of.by@, of.gives@)
    &&& forall|k: int| 0 <= k < of.by@.len() ==> key_ready(t, cols, #[trigger] of.by@[k])
    &&& parts_ready(t, cols, of)
    &&& each_once(of)
}

/// What is asked can hold: it does of `STATS r = -COUNT(*)`, of any table.
proof fn lemma_over_speaks(t: Told, cols: Columns, of: Stats, x: Expr)
    requires
        of.by@.len() == 0,
        of.gives@.len() == 1,
        title(t, of.gives@[0]) is Some,
        of.gives@[0].only is None,
        of.gives@[0].value.says matches Says::Minus(y) && *y == x,
        is_aggregate_call(x),
        x.says matches Says::Call(c) && c.name@ == "count"@ && c.args@.len() == 1
            && c.args@[0].says is Star,
    ensures
        over_ready(t, cols, of),
{
    let e = of.gives@[0].value;
    reveal_with_fuel(has_spine, 3);
    reveal_with_fuel(spine_ok, 3);
    reveal_with_fuel(times, 3);
    reveal_with_fuel(times_fields, 3);
    assert(has_spine(e));
    assert(spine_ok(t, super::stats_proof::rows_cols(t, cols, of), of.by@, e));
    assert(each_once(of));
    reveal_with_fuel(part_of, 3);
    assert forall|i: int, one: Field|
        0 <= i < of.gives@.len() && is_aggregate_call(one.value) && #[trigger] is_from(
            one,
            #[trigger] of.gives@[i],
        ) implies field_ready(t, cols, of, one) by {
        assert(part_of(one.value, e));
        assert(one.value == x);
    }
    assert(parts_ready(t, cols, of));
    assert(!is_aggregate_call(of.gives@[0].value));
}

/// Nor does the quotient that is written for a `WEIGHTED_AVG` of two columns of whole numbers
/// miss what is asked: `STATS r = TO_DOUBLE(SUM(x * w)) / SUM(w)`.
proof fn lemma_over_weighs(t: Told, cols: Columns, of: Stats, a: Expr)
    requires
        of.by@.len() == 0,
        of.gives@.len() == 1,
        title(t, of.gives@[0]) is Some,
        of.gives@[0].only is None,
        quotient_of(a, of.gives@[0].value),
        sums_whole(cols, above_in(of.gives@[0].value)),
        sums_whole(cols, below_in(of.gives@[0].value)),
    ensures
        over_ready(t, cols, of),
{
    let e = of.gives@[0].value;
    let (above, below) = (above_in(e), below_in(e));
    let (p, w) = (call_in(above).args@[0], call_in(below).args@[0]);
    letters!["sum" "to_double" "count" "min" "max" "count_distinct"];
    reveal_with_fuel(has_spine, 4);
    reveal_with_fuel(spine_ok, 4);
    reveal_with_fuel(times, 4);
    reveal_with_fuel(times_upto, 4);
    reveal_with_fuel(times_fields, 3);
    reveal_with_fuel(part_of, 4);
    reveal(step_told);
    assert(has_spine(e));
    assert(rows_cols(t, cols, of) == cols);
    assert(spine_ok(t, cols, of.by@, e));
    if p == w {
        lemma_no_self(p);
    }
    assert(above != below);
    assert(each_once(of));
    assert forall|i: int, one: Field|
        0 <= i < of.gives@.len() && is_aggregate_call(one.value) && #[trigger] is_from(
            one,
            #[trigger] of.gives@[i],
        ) implies field_ready(t, cols, of, one) by {
        let v = one.value;
        if let Says::Chain(first, _) = e.says {
            assert(part_of(v, *first) || part_of(v, below));
            assert(part_of(v, *first) ==> part_of(v, above));
            assert(part_of(v, above) ==> v == above || part_of(v, p));
            assert(part_of(v, below) ==> v == below || part_of(v, w));
            assert(!has_aggregate(p) && !has_aggregate(w));
        }
        assert(v == above || v == below);
    }
    assert(parts_ready(t, cols, of));
}

/// No expression is a part of itself.
proof fn lemma_no_self(e: Expr)
    requires
        e.says matches Says::Chain(_, rest) && rest@.len() == 1 && rest@[0].1 == e,
    ensures
        false,
    decreases e,
{
    if let Says::Chain(_, rest) = e.says {
        lemma_no_self(rest@[0].1);
    }
}

/// Whether what a call reads first is proved, and a `long` that the query says.
spec fn sums_whole(cols: Columns, call: Expr) -> bool {
    let x = call_in(call).args@[0];
    arg_proved(x) && typed(cols, x) && type_of(cols, x) is Long
}

/// Whichever way the fields are split, the aggregates alone are a `STATS` that is proved.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_parts_alone(
    t: Told,
    cols: Columns,
    of: Stats,
    wide: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
)
    requires
        over_ready(t, cols, of),
        widened(t.text, of, wide),
        split_so(t.text, wide, inner, after, places),
    ensures
        stats_ready(t, cols, inner),
        quiet_keys(t, cols, inner),
{
    hide(spined);
    hide(spine_ok);
    hide(has_spine);
    hide(each_once);
    hide(field_ready);
    hide(key_ready);
    hide(part_of);
    reveal(split_so);
    let n = of.gives@.len() as int;
    assert(forall|f: Field| #[trigger] title(t, f) == named(t.text, f));
    // Each holds an aggregate of a field of the query.
    assert forall|j: int| 0 <= j < inner.gives@.len() implies field_ready(
        t,
        cols,
        inner,
        #[trigger] inner.gives@[j],
    ) && title(t, inner.gives@[j]) == title(t, wide.gives@[j]) && title(t, inner.gives@[j]) is Some
        && forall|k: int|
        0 <= k < of.by@.len() ==> own_column(t, cols, #[trigger] of.by@[k]) || !scan_finds(
            inner.gives@[j],
            title(t, of.by@[k])->Some_0,
        ) by {
        let one = inner.gives@[j];
        assert(named(t.text, one) == named(t.text, wide.gives@[j]));
        let i = if j < n {
            assert(wide.gives@[j] == of.gives@[j]);
            j
        } else {
            assert(is_helper(t.text, of, wide.gives@, j));
            let p = choose|p: int| 0 <= p < n && is_from(wide.gives@[j], #[trigger] of.gives@[p]);
            lemma_part_part(one.value, wide.gives@[j].value, of.gives@[p].value);
            p
        };
        assert(is_from(one, of.gives@[i]));
        lemma_ready_same(t, cols, of, inner, one);
    }
    assert(all_titled(t, inner.gives@) && all_titled(t, inner.by@));
    assert forall|a: int, b: int| 0 <= a < b < inner.gives@.len() implies title(
        t,
        #[trigger] inner.gives@[a],
    ) != title(t, #[trigger] inner.gives@[b]) by {
        assert(title(t, inner.gives@[a]) == title(t, wide.gives@[a]));
        assert(title(t, inner.gives@[b]) == title(t, wide.gives@[b]));
        if b >= n {
            assert(is_helper(t.text, of, wide.gives@, b));
            if a < n {
                assert(wide.gives@[a] == of.gives@[a]);
            }
        } else {
            assert(wide.gives@[a] == of.gives@[a] && wide.gives@[b] == of.gives@[b]);
        }
    }
    assert forall|k: int, j: int|
        0 <= k < inner.by@.len() && 0 <= j < inner.gives@.len() implies title(
        t,
        #[trigger] inner.by@[k],
    ) != title(t, #[trigger] inner.gives@[j]) by {
        assert(title(t, inner.gives@[j]) == title(t, wide.gives@[j]));
        if j >= n {
            assert(is_helper(t.text, of, wide.gives@, j));
        } else {
            assert(wide.gives@[j] == of.gives@[j]);
        }
    }
}

/// A part of a part is one of the whole.
pub(super) proof fn lemma_part_part(a: Expr, b: Expr, e: Expr)
    requires
        part_of(a, b),
        part_of(b, e),
    ensures
        part_of(a, e),
    decreases e,
{
    if b != e {
        match e.says {
            Says::Call(c) => {
                let i = choose|i: int| 0 <= i < c.args@.len() && part_of(b, #[trigger] c.args@[i]);
                lemma_part_part(a, b, c.args@[i]);
            },
            Says::All(parts) => {
                let i = choose|i: int| 0 <= i < parts@.len() && part_of(b, #[trigger] parts@[i]);
                lemma_part_part(a, b, parts@[i]);
            },
            Says::Any(parts) => {
                let i = choose|i: int| 0 <= i < parts@.len() && part_of(b, #[trigger] parts@[i]);
                lemma_part_part(a, b, parts@[i]);
            },
            Says::Chain(first, rest) => {
                if part_of(b, *first) {
                    lemma_part_part(a, b, *first);
                } else {
                    let i = choose|i: int|
                        0 <= i < rest@.len() && part_of(b, (#[trigger] rest@[i]).1);
                    lemma_part_part(a, b, rest@[i].1);
                }
            },
            Says::Compare(_, left, right) => {
                if part_of(b, *left) {
                    lemma_part_part(a, b, *left);
                } else {
                    lemma_part_part(a, b, *right);
                }
            },
            Says::Minus(x) => lemma_part_part(a, b, *x),
            Says::Cast(x, _) => lemma_part_part(a, b, *x),
            Says::Not(x) => lemma_part_part(a, b, *x),
            Says::IsNull(x, _) => lemma_part_part(a, b, *x),
            Says::In(x, _, values) => {
                if part_of(b, *x) {
                    lemma_part_part(a, b, *x);
                } else {
                    let i = choose|i: int|
                        0 <= i < values@.len() && part_of(b, #[trigger] values@[i]);
                    lemma_part_part(a, b, values@[i]);
                }
            },
            Says::List(items) => {
                let i = choose|i: int|
                    0 <= i < items@.len() && part_of(b, (#[trigger] items@[i]).1);
                lemma_part_part(a, b, items@[i].1);
            },
            Says::InTuples(operands, _) => {
                let i = choose|i: int|
                    0 <= i < operands@.len() && part_of(b, #[trigger] operands@[i]);
                lemma_part_part(a, b, operands@[i]);
            },
            Says::Like(like) => lemma_part_part(a, b, *like.of),
            Says::Match(field, asked) => {
                if part_of(b, *field) {
                    lemma_part_part(a, b, *field);
                } else {
                    lemma_part_part(a, b, *asked);
                }
            },
            _ => {},
        }
    }
}

/// What is asked of a field asks of its `STATS` the keys alone.
proof fn lemma_ready_same(t: Told, cols: Columns, of: Stats, inner: Stats, one: Field)
    requires
        inner.by@ == of.by@,
        field_ready(t, cols, of, one),
    ensures
        field_ready(t, cols, inner, one),
{
}

/// Whether no two aggregates are one expression, which holds the place where it stands.
pub(super) open spec fn apart_values(gives: Seq<Field>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < gives.len() ==> (#[trigger] gives[i]).value != (#[trigger] gives[j]).value
}

/// What the proof asks of the fields with those that are added.
pub(super) open spec fn wide_ready(t: Told, cols: Columns, of: Stats, inner: Stats) -> bool {
    &&& forall|i: int|
        0 <= i < of.gives@.len() ==> spine_ok(
            t,
            super::stats_proof::rows_cols(t, cols, of),
            of.by@,
            (#[trigger] of.gives@[i]).value,
        )
    &&& stats_ready(t, cols, inner) && apart_values(inner.gives@)
}

/// Whether the rows of a table are what every row is: its names in order, and no value a map or
/// a list of lists.
pub(super) open spec fn plain_rows(rows: Table) -> bool {
    forall|j: int|
        0 <= j < rows.len() ==> in_order((#[trigger] rows[j]).row) && flat_row(rows[j].row)
}

/// The same of the rows after each of the fields.
pub(super) open spec fn plain_after(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    rows: Table,
) -> bool {
    forall|k: nat|
        k <= fields.len() ==> plain_rows(#[trigger] rows_at(t, cols, fields, flags, k, rows))
}

/// What the proof asks of the rows that come, of whichever way the fields are split: that of
/// the `STATS`, and of the `EVAL` what a proof of an `EVAL` does, whichever of its columns are
/// said to hold no list (`flags_proof`).
pub(super) open spec fn covers_over(
    j: Json,
    h: How,
    cols: Columns,
    of: Stats,
    may: spec_fn(Flow) -> bool,
) -> bool {
    forall|wide: Stats, inner: Stats, after: Seq<Field>, places: Seq<int>|
        #![trigger widened(h.t.text, of, wide), split_so(h.t.text, wide, inner, after, places)]
        widened(h.t.text, of, wide) && split_so(h.t.text, wide, inner, after, places)
            && apart_values(inner.gives@) ==> covers_split(j, h, cols, inner, after, may)
}

/// The same of one way to split them.
pub(super) open spec fn covers_split(
    j: Json,
    h: How,
    cols: Columns,
    inner: Stats,
    after: Seq<Field>,
    may: spec_fn(Flow) -> bool,
) -> bool {
    &&& covers_stats(j, h, cols, inner)
    &&& any_static(h.t, stats_cols(h.t, cols, inner), after)
    &&& forall|mid: Flow| #[trigger]
        then(may, stats_step(h.t, inner))(mid) ==> any_asks(h.t, mid.cols, after, mid.rows)
            && any_plain(h.t, mid.cols, after, mid.rows)
}

/// That the rows after each of the fields are plain, whichever columns are said to hold no
/// list.
pub(super) open spec fn any_plain(t: Told, cols: Columns, fields: Seq<Field>, rows: Table) -> bool {
    forall|f: Seq<bool>|
        flags_fit(t, cols, fields, f) ==> #[trigger] plain_after(t, cols, fields, f, rows)
}

// What it gives --------------------------------------------------------------------
/// Whether two columns are one but for what is said of whether it may hold a list, which the
/// lowering knows better of a column that it computes.
pub(super) open spec fn alike_column(a: meaning::Column, b: meaning::Column) -> bool {
    a.stored == b.stored && a.ty == b.ty
}

/// The same of all the columns.
pub(super) open spec fn alike_cols(a: Columns, b: Columns) -> bool {
    &&& a.clock == b.clock && a.open == b.open && a.ecs == b.ecs
    &&& forall|name: Text| #[trigger] a.known.contains_key(name) == b.known.contains_key(name)
    &&& forall|name: Text| #[trigger]
        a.known.contains_key(name) ==> alike_column(a.known[name], b.known[name])
}

/// Whether a row of the module reads as one of the meaning under every name: a null column is
/// one that is not there, a list of one its value, and a key that is a whole number is one.
pub(super) open spec fn reads_alike(row: Record, bare: Record, keys: Seq<Text>) -> bool {
    forall|name: Text| #[trigger]
        one(value_at(row, name)) == one(value_at(rendered(bare, keys), name))
}

/// A function that never gives a column of one value.
pub(super) open spec fn never_single(name: Text) -> bool {
    name == "split"@ || name == "mv_append"@ || name == "mv_dedupe"@ || name == "mv_intersection"@
        || name == "mv_difference"@ || name == "mv_union"@ || name == "mv_sort"@ || name
        == "mv_slice"@ || name == "field_extract"@
}

/// A function that gives one value only of a first argument that is one.
pub(super) open spec fn passes_single(name: Text) -> bool {
    name == "coalesce"@ || name == "to_string"@ || name == "to_text"@ || name == "to_version"@
        || name == "to_long"@ || name == "to_integer"@ || name == "to_unsigned_long"@ || name
        == "to_double"@ || name == "to_boolean"@ || name == "to_ip"@ || name == "to_datetime"@
        || name == "to_date_nanos"@ || name == "to_lower"@ || name == "to_upper"@
}

/// What the query itself says of whether a field of a `STATS` may be one value: an aggregate
/// gives one or not ([`over_single`](super::stages::over_single): `COUNT`, `SUM`, `AVG`, `MIN`,
/// `MAX` and so on), and what computes of it gives none where its function never does.
pub(super) open spec fn may_be_single(cols: Columns, e: Expr) -> bool
    decreases e,
{
    if is_aggregate_call(e) {
        over_single(cols, e)
    } else {
        match e.says {
            Says::Call(c) => !never_single(c.name@) && (passes_single(c.name@) && c.args@.len() > 0
                ==> may_be_single(cols, c.args@[0])),
            _ => true,
        }
    }
}

/// The columns of a `STATS` that the lowering says are one value are so as the query says, or
/// are those of a field that may be.
pub(super) open spec fn singles_bounded(t: Told, cols: Columns, of: Stats, after: Columns) -> bool {
    forall|name: Text| #[trigger]
        after.known.contains_key(name) && after.known[name].single ==> stats_cols(
            t,
            cols,
            of,
        ).known[name].single || exists|i: int|
            0 <= i < of.gives@.len() && title(t, #[trigger] of.gives@[i]) == Some(name)
                && may_be_single(super::stats_proof::rows_cols(t, cols, of), of.gives@[i].value)
}

/// A function that never gives one value, or only of one, is said so by [`call_single`].
pub(super) proof fn lemma_call_bounded(name: Text, each: bool, gives: Ty)
    requires
        call_single(name, each, gives),
    ensures
        !never_single(name),
        passes_single(name) ==> each,
{
    letters!["split" "mv_append" "mv_dedupe" "mv_intersection" "mv_difference" "mv_union"
        "mv_sort" "mv_slice" "field_extract" "coalesce" "case" "to_string" "to_text" "to_version"
        "to_long" "to_integer" "to_unsigned_long" "to_double" "to_boolean" "to_ip" "to_datetime"
        "to_date_nanos" "to_lower" "to_upper" "ceil" "floor" "round"];
}

/// What computes of the columns of aggregates is one value only where the field may be.
proof fn lemma_spine_single(cols: Columns, kc: Columns, e: Expr, to: Expr, leaf: Leaf)
    requires
        spined(e, to, leaf),
        forall|n: Text, a: Expr| #[trigger]
            leaf(n, a) ==> cols.known.contains_key(n) && cols.known[n].single == over_single(kc, a),
        meaning::single(cols, to),
    ensures
        may_be_single(kc, e),
    decreases e,
{
    if is_aggregate_call(e) {
        let n = match to.says {
            Says::Name(Some(n)) => n@,
            _ => arbitrary(),
        };
        assert(leaf(n, e));
    } else if let Says::Call(c) = e.says {
        let d = match to.says {
            Says::Call(d) => d,
            _ => arbitrary(),
        };
        let n = d.args@.len();
        if c.name@ == "round"@ && n == 2 {
            letters!["split" "mv_append" "mv_dedupe" "mv_intersection" "mv_difference"
                "mv_union" "mv_sort" "mv_slice" "field_extract" "coalesce" "to_string"
                "to_text" "to_version" "to_long" "to_integer" "to_unsigned_long" "to_double"
                "to_boolean" "to_ip" "to_datetime" "to_date_nanos" "to_lower" "to_upper"
                "round"];
        } else {
            lemma_call_bounded(
                d.name@,
                meaning::singles_to(cols, to, n),
                meaning::type_of(cols, to),
            );
            if passes_single(c.name@) && n > 0 {
                lemma_first_single(cols, to, n);
                letters!["case" "coalesce" "to_string" "to_text" "to_version" "to_long"
                    "to_integer" "to_unsigned_long" "to_double" "to_boolean" "to_ip"
                    "to_datetime" "to_date_nanos" "to_lower" "to_upper"];
                lemma_spine_single(cols, kc, c.args@[0], d.args@[0], leaf);
            }
        }
    }
}

/// Of arguments that are all one value, the first is.
proof fn lemma_first_single(cols: Columns, of: Expr, n: nat)
    requires
        n > 0,
        meaning::singles_to(cols, of, n),
    ensures
        meaning::single_at(cols, of, 0),
    decreases n,
{
    if n > 1 {
        lemma_first_single(cols, of, (n - 1) as nat);
    }
}

/// A column that the aggregates give is one value where its aggregate says so.
proof fn lemma_given_single(t: Told, kc: Columns, gives: Seq<Field>, to: Columns, i: int)
    requires
        0 <= i < gives.len(),
        forall|j: int| 0 <= j < gives.len() ==> title(t, #[trigger] gives[j]) is Some,
        forall|j: int, k: int|
            0 <= j < k < gives.len() ==> title(t, #[trigger] gives[j]) != title(
                t,
                #[trigger] gives[k],
            ),
    ensures
        ({
            let c = given_columns(t, kc, gives, true, to);
            let name = title(t, gives[i])->0;
            &&& c.known.contains_key(name)
            &&& c.known[name].single == over_single(kc, gives[i].value)
        }),
    decreases gives.len(),
{
    let less = gives.drop_last();
    if i < gives.len() - 1 {
        assert(less[i] == gives[i]);
        assert forall|j: int| 0 <= j < less.len() implies title(t, #[trigger] less[j]) is Some by {
            assert(less[j] == gives[j]);
        }
        assert forall|j: int, k: int| 0 <= j < k < less.len() implies title(t, #[trigger] less[j])
            != title(t, #[trigger] less[k]) by {
            assert(less[j] == gives[j] && less[k] == gives[k]);
        }
        lemma_given_single(t, kc, less, to, i);
        assert(title(t, gives[i]) != title(t, gives[gives.len() - 1]));
        assert(title(t, gives.last()) is Some);
    } else {
        assert(gives.last() == gives[i]);
    }
}

/// The columns after the aggregates and the `EVAL` are one value only as the query bounds it.
#[verifier::spinoff_prover]
proof fn lemma_bounded_over(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
)
    requires
        split_read(t, of, inner, after, places),
        flags_fit(t, stats_cols(t, cols, inner), after, flags),
    ensures
        singles_bounded(
            t,
            cols,
            of,
            cols_at(t, stats_cols(t, cols, inner), after, flags, after.len()),
        ),
{
    hide(spined);
    let kc = super::stats_proof::rows_cols(t, cols, of);
    let to = super::stages::key_columns(t, cols, of.by@, true, super::stages::closed(Map::empty()));
    let c = stats_cols(t, cols, inner);
    let a = cols_at(t, c, after, flags, after.len());
    let b = stats_cols(t, cols, of);
    let names = titles(t, of.gives@);
    assert(super::stats_proof::rows_cols(t, cols, inner) == kc);
    lemma_titled(t, of, inner, after, places);
    lemma_cols_after(t, c, after, flags, after.len());
    assert forall|name: Text| #[trigger]
        a.known.contains_key(name) && a.known[name].single implies b.known[name].single || exists|
        i: int,
    |
        0 <= i < of.gives@.len() && title(t, #[trigger] of.gives@[i]) == Some(name)
            && may_be_single(kc, of.gives@[i].value) by {
        lemma_given_at(t, kc, inner.gives@, to, name);
        lemma_given_at(t, kc, of.gives@, to, name);
        if exists|i: int| 0 <= i < names.len() && #[trigger] names[i] == name {
            let i = choose|i: int| 0 <= i < names.len() && #[trigger] names[i] == name;
            assert(title(t, of.gives@[i]) == Some(name));
            assert(title(t, inner.gives@[i]) == Some(name));
            lemma_given_single(t, kc, inner.gives@, to, i);
            lemma_given_single(t, kc, of.gives@, to, i);
            if exists|k: int| 0 <= k < places.len() && #[trigger] places[k] == i {
                let k = choose|k: int| 0 <= k < places.len() && #[trigger] places[k] == i;
                assert(named_by(t, after[k]) == name);
                let at = cols_at(t, c, after, flags, k as nat);
                assert(flags[k]);
                assert(meaning::single(at, after[k].value));
                lemma_leaf_cols(t, cols, of, inner, after, places, flags, k);
                lemma_spine_single(
                    at,
                    kc,
                    of.gives@[i].value,
                    after[k].value,
                    leaf_at(t.text, inner.gives@, places, i),
                );
            } else {
                assert(!places.contains(i));
                assert(inner.gives@[i].value == of.gives@[i].value);
                assert forall|l: int| 0 <= l < after.len() implies named_by(t, #[trigger] after[l])
                    != name by {
                    assert(places[l] != i);
                    if places[l] < i {
                        assert(names[places[l]] != names[i]);
                    } else {
                        assert(names[i] != names[places[l]]);
                    }
                }
                assert(a.known.contains_key(name) == c.known.contains_key(name));
            }
        } else {
            assert forall|i: int| 0 <= i < of.gives@.len() implies title(t, #[trigger] of.gives@[i])
                != Some(name) by {
                assert(names[i] != name);
            }
            assert forall|i: int| 0 <= i < of.gives@.len() implies title(
                t,
                #[trigger] inner.gives@[i],
            ) != Some(name) by {
                assert(names[i] != name);
                assert(title(t, of.gives@[i]) == Some(names[i]));
            }
            assert forall|l: int| 0 <= l < after.len() implies named_by(t, #[trigger] after[l])
                != name by {
                assert(names[places[l]] != name);
            }
            assert(a.known.contains_key(name) == c.known.contains_key(name));
        }
    }
}

/// `STATS`: from the table its input gives to one that reads as the rows
/// [`stages::stats_command`](super::stages::stats_command) says, and each is tidy.
pub(super) open spec fn over_step(t: Told, of: Stats) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        exists|bare: Flow| #[trigger]
            stats_command(t, of.by@, of.gives@, before, bare) && over_alike(
                after,
                bare,
                titles(t, of.by@),
            ) && tidy_flow(after)
}

/// Whether a table reads as another.
pub(super) open spec fn over_alike(after: Flow, bare: Flow, keys: Seq<Text>) -> bool {
    &&& alike_cols(after.cols, bare.cols)
    &&& after.series == bare.series
    &&& after.rows.len() == bare.rows.len()
    &&& forall|i: int|
        0 <= i < after.rows.len() ==> reads_alike(
            (#[trigger] after.rows[i]).row,
            bare.rows[i].row,
            keys,
        ) && after.rows[i].behind == bare.rows[i].behind
}

// What a row has under a name ---------------------------------------------------------
/// A row whose values are changed name by name.
proof fn lemma_mapped_at(r: Record, f: spec_fn((Text, Value)) -> (Text, Value), name: Text)
    requires
        forall|c: (Text, Value)| (#[trigger] f(c)).0 == c.0,
    ensures
        holds(r.map_values(f), name) == holds(r, name),
        holds(r, name) ==> value_at(r.map_values(f), name) == f((name, value_at(r, name))).1,
{
    lemma_mapped_place(r, f, name);
    if holds(r, name) {
        lemma_place_named(r, name);
        let c = r[place(r, name)];
        assert(c == (c.0, c.1));
    }
}

/// The names of such a row stand where they did.
proof fn lemma_mapped_place(r: Record, f: spec_fn((Text, Value)) -> (Text, Value), name: Text)
    requires
        forall|c: (Text, Value)| (#[trigger] f(c)).0 == c.0,
    ensures
        place(r.map_values(f), name) == place(r, name),
    decreases r.len(),
{
    let to = r.map_values(f);
    if r.len() > 0 {
        assert(to.drop_last() =~= r.drop_last().map_values(f));
        lemma_mapped_place(r.drop_last(), f, name);
        assert(to.last() == f(r.last()));
    }
}

/// A row without some of its columns.
proof fn lemma_left_at(r: Record, keep: spec_fn((Text, Value)) -> bool, name: Text)
    requires
        in_order(r),
    ensures
        value_at(r.filter(keep), name) == if holds(r, name) && keep((name, value_at(r, name))) {
            value_at(r, name)
        } else {
            Value::Missing
        },
        holds(r.filter(keep), name) ==> holds(r, name),
    decreases r.len(),
{
    reveal(Seq::filter);
    if r.len() > 0 {
        let less = r.drop_last();
        let last = r.last();
        assert(last == r[r.len() - 1]);
        assert(last == (last.0, last.1));
        assert(in_order(less)) by {
            assert forall|i: int, j: int| 0 <= i < j < less.len() implies texts(
                (#[trigger] less[i]).0,
                (#[trigger] less[j]).0,
            ) is Before by {
                assert(less[i] == r[i] && less[j] == r[j]);
            }
        }
        lemma_left_at(less, keep, name);
        opentide_semantics::demand::lemma_place(less, name);
        opentide_semantics::demand::lemma_place(less.filter(keep), name);
        if last.0 == name && holds(less, name) {
            let i = place(less, name);
            lemma_place_named(less, name);
            assert(texts(r[i].0, r[r.len() - 1].0) is Before);
            opentide_semantics::records::lemma_texts(name, name);
        }
        if keep(last) {
            assert(r.filter(keep) =~= less.filter(keep).push(last));
            assert(less.filter(keep).push(last).drop_last() =~= less.filter(keep));
        }
    }
}

/// A name that a row has stands at its place.
proof fn lemma_place_named(r: Record, name: Text)
    requires
        holds(r, name),
    ensures
        0 <= place(r, name) < r.len(),
        r[place(r, name)].0 == name,
    decreases r.len(),
{
    opentide_semantics::demand::lemma_place(r, name);
    if r.last().0 != name {
        lemma_place_named(r.drop_last(), name);
    }
}

/// What a row has under a name once its null columns are away and its lists of one are values.
pub(super) proof fn lemma_bared_at(r: Record, name: Text)
    requires
        in_order(r),
    ensures
        value_at(bared(r), name) == one(value_at(r, name)),
{
    let single = |c: (Text, Value)| (c.0, one(c.1));
    let there = |c: (Text, Value)| !(c.1 is Missing);
    let settled = r.map_values(single);
    lemma_mapped_at(r, single, name);
    assert(in_order(settled)) by {
        assert forall|i: int, j: int| 0 <= i < j < settled.len() implies texts(
            (#[trigger] settled[i]).0,
            (#[trigger] settled[j]).0,
        ) is Before by {
            assert(texts(r[i].0, r[j].0) is Before);
        }
    }
    lemma_left_at(settled, there, name);
    assert(settled == super::stats_proof::settled(r));
    assert(bared(r) == settled.filter(there));
}

/// What a row has under a name once its keys are written as the module does.
pub(super) proof fn lemma_rendered_at(r: Record, keys: Seq<Text>, name: Text)
    ensures
        value_at(rendered(r, keys), name) == if is_key(keys, name) && holds(r, name) {
            with_ints(value_at(r, name))
        } else {
            value_at(r, name)
        },
{
    let f = |c: (Text, Value)|
        if is_key(keys, c.0) {
            (c.0, with_ints(c.1))
        } else {
            c
        };
    lemma_mapped_at(r, f, name);
    assert(rendered(r, keys) == r.map_values(f));
}

/// What a row has under a name once a column is written.
proof fn lemma_put_at(r: Record, name: Text, v: Value, s: Text)
    requires
        in_order(r),
    ensures
        value_at(put(r, name, v), s) == if s == name {
            v
        } else {
            value_at(r, s)
        },
        s != name ==> holds(put(r, name, v), s) == holds(r, s),
        in_order(put(r, name, v)),
{
    lemma_put_in_order(r, name, v);
    if v is Missing {
        lemma_left_at(r, other_than(name), s);
        lemma_holds_left(r, name, s);
        lemma_put_null(r, name);
    } else {
        opentide_semantics::kept_columns::lemma_with(r, name, v, s);
    }
}

/// Whether a column has another name.
spec fn other_than(name: Text) -> spec_fn((Text, Value)) -> bool {
    |c: (Text, Value)| c.0 != name
}

/// A null column is one that the row lacks.
proof fn lemma_put_null(r: Record, name: Text)
    ensures
        put(r, name, Value::Missing) == r.filter(other_than(name)),
{
    assert forall|g: spec_fn((Text, Value)) -> bool|
        (forall|c: (Text, Value)| #[trigger] g(c) == (c.0 != name)) implies #[trigger] r.filter(g)
        == r.filter(other_than(name)) by {
        assert(g =~= other_than(name));
    }
    let v = Value::Missing;
    assert(put(r, name, v) == if v is Missing {
        r.filter(|c: (Text, Value)| c.0 != name)
    } else {
        with(r, name, v)
    });
}

/// A column written in a row leaves its names in order.
proof fn lemma_put_in_order(r: Record, name: Text, v: Value)
    requires
        in_order(r),
    ensures
        in_order(put(r, name, v)),
{
    if v is Missing {
        lemma_kept_order(r, other_than(name));
        lemma_put_null(r, name);
    } else {
        crate::told::applied::lemma_with_in_order(r, name, v);
    }
}

/// What stays of a row has its names in order, and none that the row lacks.
proof fn lemma_kept_order(r: Record, keep: spec_fn((Text, Value)) -> bool)
    requires
        in_order(r),
    ensures
        in_order(r.filter(keep)),
        forall|i: int| 0 <= i < r.filter(keep).len() ==> r.contains(#[trigger] r.filter(keep)[i]),
    decreases r.len(),
{
    reveal(Seq::filter);
    if r.len() > 0 {
        let less = r.drop_last();
        assert(in_order(less)) by {
            assert forall|i: int, j: int| 0 <= i < j < less.len() implies texts(
                (#[trigger] less[i]).0,
                (#[trigger] less[j]).0,
            ) is Before by {
                assert(less[i] == r[i] && less[j] == r[j]);
            }
        }
        lemma_kept_order(less, keep);
        let kept = less.filter(keep);
        assert forall|i: int| 0 <= i < kept.len() implies r.contains(#[trigger] kept[i]) && texts(
            kept[i].0,
            r.last().0,
        ) is Before by {
            let k = choose|k: int| 0 <= k < less.len() && less[k] == kept[i];
            assert(less.contains(kept[i]));
            assert(r[k] == kept[i]);
            assert(texts(r[k].0, r[r.len() - 1].0) is Before);
        }
        if keep(r.last()) {
            assert(r[r.len() - 1] == r.last());
        }
    }
}

/// A row without a column has the others.
proof fn lemma_holds_left(r: Record, name: Text, s: Text)
    ensures
        s != name ==> holds(r.filter(other_than(name)), s) == holds(r, s),
    decreases r.len(),
{
    reveal(Seq::filter);
    let other = other_than(name);
    if r.len() > 0 {
        let less = r.drop_last();
        lemma_holds_left(less, name, s);
        opentide_semantics::demand::lemma_place(less, s);
        opentide_semantics::demand::lemma_place(less.filter(other), s);
        if other(r.last()) {
            assert(r.filter(other) =~= less.filter(other).push(r.last()));
            assert(less.filter(other).push(r.last()).drop_last() =~= less.filter(other));
        }
    }
}

/// What a row has under a name once several columns are written, no two of one name.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_put_all_at(r: Record, names: Seq<Text>, values: Seq<Value>, s: Text)
    requires
        in_order(r),
        names.len() == values.len(),
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
    ensures
        in_order(put_all(r, names, values)),
        forall|i: int|
            0 <= i < names.len() && doubled(#[trigger] names[i]) == s ==> value_at(
                put_all(r, names, values),
                s,
            ) == values[i],
        (forall|i: int| 0 <= i < names.len() ==> doubled(#[trigger] names[i]) != s) ==> value_at(
            put_all(r, names, values),
            s,
        ) == value_at(r, s) && holds(put_all(r, names, values), s) == holds(r, s),
    decreases names.len(),
{
    if names.len() > 0 {
        let n = names.len() - 1;
        let (fewer, less) = (names.drop_last(), values.drop_last());
        assert forall|i: int, j: int| 0 <= i < j < fewer.len() implies #[trigger] fewer[i]
            != #[trigger] fewer[j] by {
            assert(names[i] != names[j]);
        }
        lemma_put_all_at(r, fewer, less, s);
        lemma_put_at(put_all(r, fewer, less), doubled(names.last()), values.last(), s);
        assert forall|i: int|
            0 <= i < names.len() && doubled(#[trigger] names[i]) == s implies value_at(
            put_all(r, names, values),
            s,
        ) == values[i] by {
            if i < n {
                assert(fewer[i] == names[i]);
                assert(names[i] != names[n]);
                lemma_doubled_one(names[i], names[n]);
            }
        }
        if forall|i: int| 0 <= i < names.len() ==> doubled(#[trigger] names[i]) != s {
            assert(doubled(names[n]) != s);
            assert forall|i: int| 0 <= i < fewer.len() implies doubled(#[trigger] fewer[i])
                != s by {
                assert(fewer[i] == names[i]);
            }
        }
    }
}

// The columns and the rows after the EVAL ------------------------------------------------
/// Whether no two of some fields make columns of one name, and each has one.
pub(super) open spec fn apart_names(t: Told, fields: Seq<Field>) -> bool {
    forall|j: int, k: int|
        0 <= j < k < fields.len() ==> named_by(t, #[trigger] fields[j]) != named_by(
            t,
            #[trigger] fields[k],
        )
}

/// The columns after the first `k` fields: each of them is its own, the others are as before.
#[verifier::spinoff_prover]
proof fn lemma_cols_after(t: Told, cols: Columns, fields: Seq<Field>, flags: Seq<bool>, k: nat)
    requires
        apart_names(t, fields),
        k <= fields.len() == flags.len(),
    ensures
        ({
            let c = cols_at(t, cols, fields, flags, k);
            &&& c.clock == cols.clock && c.open == cols.open && c.ecs == cols.ecs
            &&& forall|l: int|
                0 <= l < k ==> {
                    let name = named_by(t, #[trigger] fields[l]);
                    c.known.contains_key(name) && c.known[name].stored == doubled(name)
                        && c.known[name].single == flags[l] && c.known[name].ty == type_of(
                        cols_at(t, cols, fields, flags, l as nat),
                        fields[l].value,
                    )
                }
            &&& forall|name: Text|
                (forall|l: int| 0 <= l < k ==> named_by(t, #[trigger] fields[l]) != name) ==> (
                #[trigger] c.known.contains_key(name)) == cols.known.contains_key(name)
                    && c.known[name] == cols.known[name]
        }),
    decreases k,
{
    if k > 0 {
        let before = (k - 1) as nat;
        lemma_cols_after(t, cols, fields, flags, before);
        let last = named_by(t, fields[k - 1]);
        let c = cols_at(t, cols, fields, flags, k);
        let b = cols_at(t, cols, fields, flags, before);
        assert forall|name: Text|
            (forall|l: int| 0 <= l < k ==> named_by(t, #[trigger] fields[l]) != name) implies (
        #[trigger] c.known.contains_key(name)) == cols.known.contains_key(name) && c.known[name]
            == cols.known[name] by {
            assert(named_by(t, fields[k - 1]) != name);
            assert(b.known.contains_key(name) == cols.known.contains_key(name));
        }
    }
}

/// A row after the first `k` fields: each of them is worth its expression on the row before
/// it, and the others are as they were.
#[verifier::spinoff_prover]
proof fn lemma_rows_after(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    rows: Table,
    k: nat,
    j: int,
)
    requires
        apart_names(t, fields),
        k <= fields.len() == flags.len(),
        0 <= j < rows.len(),
    ensures
        ({
            let made = rows_at(t, cols, fields, flags, k, rows);
            &&& made.len() == rows.len()
            &&& made[j].behind == rows[j].behind
            &&& forall|l: int|
                0 <= l < k ==> value_at(made[j].row, doubled(named_by(t, #[trigger] fields[l])))
                    == value(
                    asked(
                        t,
                        cols_at(t, cols, fields, flags, l as nat),
                        rows_at(t, cols, fields, flags, l as nat, rows)[j].row,
                    ),
                    fields[l].value,
                )
            &&& forall|s: Text|
                (forall|l: int| 0 <= l < k ==> doubled(named_by(t, #[trigger] fields[l])) != s)
                    ==> #[trigger] value_at(made[j].row, s) == value_at(rows[j].row, s)
        }),
    decreases k,
{
    hide(value);
    hide(doubled);
    hide(cols_at);
    if k > 0 {
        let before = (k - 1) as nat;
        lemma_rows_after(t, cols, fields, flags, rows, before, j);
        let last = doubled(named_by(t, fields[k - 1]));
        let made = rows_at(t, cols, fields, flags, k, rows);
        let old = rows_at(t, cols, fields, flags, before, rows);
        let c = cols_at(t, cols, fields, flags, before);
        let v = value(asked(t, c, old[j].row), fields[k - 1].value);
        assert(made[j].row == with(old[j].row, last, v));
        assert forall|s: Text| #[trigger]
            value_at(made[j].row, s) == if s == last {
                v
            } else {
                value_at(old[j].row, s)
            } by {
            opentide_semantics::kept_columns::lemma_with(old[j].row, last, v, s);
        }
        assert forall|l: int| 0 <= l < k implies value_at(
            made[j].row,
            doubled(named_by(t, #[trigger] fields[l])),
        ) == value(
            asked(
                t,
                cols_at(t, cols, fields, flags, l as nat),
                rows_at(t, cols, fields, flags, l as nat, rows)[j].row,
            ),
            fields[l].value,
        ) by {
            if l < k - 1 {
                assert(named_by(t, fields[l]) != named_by(t, fields[k - 1]));
                lemma_doubled_one(named_by(t, fields[l]), named_by(t, fields[k - 1]));
            }
        }
        assert forall|s: Text|
            (forall|l: int|
                0 <= l < k ==> doubled(named_by(t, #[trigger] fields[l]))
                    != s) implies #[trigger] value_at(made[j].row, s) == value_at(
            rows[j].row,
            s,
        ) by {
            assert(doubled(named_by(t, fields[k - 1])) != s);
            assert(value_at(old[j].row, s) == value_at(rows[j].row, s));
        }
    }
}

/// What the fields together are.
proof fn lemma_chained(
    may: spec_fn(Flow) -> bool,
    t: Told,
    fields: Seq<Field>,
    flags: Seq<bool>,
    k: nat,
    end: Flow,
) -> (mid: Flow)
    requires
        chained(may, t, fields, flags, k)(end),
        k <= fields.len() == flags.len(),
    ensures
        may(mid),
        end.cols == cols_at(t, mid.cols, fields, flags, k),
        end.rows == rows_at(t, mid.cols, fields, flags, k, mid.rows),
        end.series == mid.series,
    decreases k,
{
    if k == 0 {
        end
    } else {
        let less = (k - 1) as nat;
        let step = super::evaluated_proof::field_step(
            t,
            named_by(t, fields[k - 1]),
            fields[k - 1].value,
            flags[k - 1],
        );
        let before = choose|before: Flow| #[trigger]
            chained(may, t, fields, flags, less)(before) && step(before, end);
        lemma_chained(may, t, fields, flags, less, before)
    }
}

// The split -------------------------------------------------------------------------
/// Two `STATS` that are split so, as the proofs read it.
pub(super) open spec fn split_read(
    t: Told,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
) -> bool {
    &&& inner.by@ == of.by@
    &&& inner.gives@.len() == of.gives@.len()
    &&& after.len() == places.len()
    &&& titles(t, inner.gives@) == titles(t, of.gives@)
    &&& apart_names(t, after)
    &&& forall|i: int, j: int|
        0 <= i < j < of.gives@.len() ==> #[trigger] titles(t, of.gives@)[i] != #[trigger] titles(
            t,
            of.gives@,
        )[j]
    &&& forall|k: int|
        0 <= k < places.len() ==> 0 <= #[trigger] places[k] < of.gives@.len() && named_by(
            t,
            after[k],
        ) == titles(t, of.gives@)[places[k]] && spined(
            of.gives@[places[k]].value,
            after[k].value,
            leaf_at(t.text, inner.gives@, places, places[k]),
        )
    &&& apart_values(inner.gives@)
    &&& forall|i: int|
        0 <= i < of.gives@.len() ==> {
            &&& title(t, #[trigger] of.gives@[i]) == Some(titles(t, of.gives@)[i])
            &&& title(t, inner.gives@[i]) == Some(titles(t, of.gives@)[i])
            &&& inner.gives@[i].only == of.gives@[i].only && inner.gives@[i].is_filter
                == of.gives@[i].is_filter
            &&& agg_proved(inner.gives@[i].value)
            &&& is_aggregate_call(inner.gives@[i].value)
            &&& key_written(t, of.by@, inner.gives@[i].value) is None
            &&& !is_key(titles(t, of.by@), doubled(titles(t, of.gives@)[i]))
            &&& inner.gives@[i].value == of.gives@[i].value || places.contains(i)
        }
}

/// What a split is, read so.
#[verifier::spinoff_prover]
proof fn lemma_split_read(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
)
    requires
        split_so(t.text, of, inner, after, places),
        stats_ready(t, cols, inner),
        apart_values(inner.gives@),
    ensures
        split_read(t, of, inner, after, places),
{
    hide(spined);
    reveal(split_so);
    let names = titles(t, of.gives@);
    assert(forall|f: Field| #[trigger] title(t, f) == named(t.text, f));
    assert forall|i: int| 0 <= i < of.gives@.len() implies title(t, #[trigger] of.gives@[i])
        == Some(names[i]) && title(t, inner.gives@[i]) == Some(names[i]) && agg_proved(
        inner.gives@[i].value,
    ) && is_aggregate_call(inner.gives@[i].value) && key_written(
        t,
        of.by@,
        inner.gives@[i].value,
    ) is None && !is_key(titles(t, of.by@), doubled(names[i])) by {
        let f = inner.gives@[i];
        assert(super::stats_proof::field_ready(t, cols, inner, f));
        assert(title(t, f) is Some);
        let by = titles(t, of.by@);
        assert forall|k: int| 0 <= k < by.len() implies doubled(#[trigger] by[k]) != doubled(
            names[i],
        ) by {
            assert(title(t, inner.by@[k]) is Some);
            assert(title(t, inner.by@[k]) != title(t, f));
            lemma_doubled_one(by[k], names[i]);
        }
    }
    assert(titles(t, inner.gives@) =~= names);
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        assert(title(t, inner.gives@[i]) != title(t, inner.gives@[j]));
        assert(title(t, of.gives@[i]) == Some(names[i]) && title(t, of.gives@[j]) == Some(
            names[j],
        ));
    }
    assert forall|k: int| 0 <= k < places.len() implies 0 <= #[trigger] places[k] < of.gives@.len()
        && named_by(t, after[k]) == names[places[k]] && spined(
        of.gives@[places[k]].value,
        after[k].value,
        leaf_at(t.text, inner.gives@, places, places[k]),
    ) by {
        assert(title(t, of.gives@[places[k]]) == Some(names[places[k]]));
        assert(title(t, after[k]) == named(t.text, after[k]));
    }
    assert forall|j: int, k: int| 0 <= j < k < after.len() implies named_by(t, #[trigger] after[j])
        != named_by(t, #[trigger] after[k]) by {
        assert(places[j] < places[k]);
        assert(names[places[j]] != names[places[k]]);
    }
}

/// Whether the columns hold the aggregates that the field at `p` is computed of.
pub(super) open spec fn reads_leaves(
    t: Told,
    kc: Columns,
    inner: Seq<Field>,
    places: Seq<int>,
    p: int,
    values: Seq<Value>,
    r: Asked,
) -> bool {
    &&& r.env == t.env && r.own == t.own && r.now == t.now && r.events == t.events
    &&& forall|j: int|
        0 <= j < inner.len() && (j == p || !places.contains(j)) ==> {
            let name = titles(t, inner)[j];
            &&& read(r, name) == #[trigger] values[j]
            &&& r.cols.known.contains_key(name)
            &&& r.cols.known[name].ty == over_type(kc, inner[j].value)
        }
}

/// What the aggregate that an expression is gives, of those of the fields.
spec fn value_held(inner: Seq<Field>, values: Seq<Value>) -> spec_fn(Expr) -> Value {
    |a: Expr| values[choose|j: int| 0 <= j < inner.len() && (#[trigger] inner[j]).value == a]
}

/// It is that of its field.
proof fn lemma_value_held(inner: Seq<Field>, values: Seq<Value>, j: int)
    requires
        apart_values(inner),
        0 <= j < inner.len(),
    ensures
        value_held(inner, values)(inner[j].value) == values[j],
{
    let a = inner[j].value;
    let i = choose|i: int| 0 <= i < inner.len() && (#[trigger] inner[i]).value == a;
    assert(inner[i].value == inner[j].value);
}

/// The value of one field of a group, of what the aggregates alone give.
#[verifier::spinoff_prover]
proof fn lemma_field_over(
    t: Told,
    kc: Columns,
    by: Seq<Field>,
    f: Field,
    inner: Seq<Field>,
    places: Seq<int>,
    p: int,
    to: Expr,
    members: Seq<Record>,
    key_row: Record,
    values: Seq<Value>,
) -> (out: Value)
    requires
        0 <= p < inner.len() == values.len(),
        spined(f.value, to, leaf_at(t.text, inner, places, p)),
        f.only == inner[p].only,
        f.is_filter == inner[p].is_filter,
        spine_ok(t, kc, by, f.value),
        apart_values(inner),
        forall|j: int|
            0 <= j < inner.len() ==> {
                &&& agg_proved((#[trigger] inner[j]).value) && is_aggregate_call(inner[j].value)
                &&& title(t, inner[j]) is Some
                &&& key_written(t, by, inner[j].value) is None
                &&& field_is(t, kc, by, inner[j], members, key_row, values[j])
            },
    ensures
        field_is(t, kc, by, f, members, key_row, out),
        forall|r: Asked|
            #![trigger value(r, to)]
            reads_leaves(t, kc, inner, places, p, values, r) ==> out == value(r, to),
{
    hide(spined);
    hide(spine_ok);
    hide(agg_proved);
    let leaf = leaf_at(t.text, inner, places, p);
    let keep = |r: Record|
        match f.only {
            Some(condition) => super::stages::reads_only(asked(t, kc, r), f.is_filter, condition),
            None => true,
        };
    let read_rows = members.filter(keep);
    let said = value_held(inner, values);
    let out = over_value(t, kc, key_row, by, said, f.value);
    assert forall|a: Expr|
        #![trigger said(a)]
        part_of(a, f.value) && is_aggregate_call(a) implies call_is(
        t,
        kc,
        a,
        read_rows,
        said(a),
    ) by {
        lemma_spine_parts(f.value, to, leaf, a);
        let (n, x) = choose|n: Text, x: Expr| #[trigger] leaf(n, x) && part_of(a, x);
        let j = choose|j: int| #[trigger] leaf_from(t.text, inner, places, p, j, n, x);
        super::stats_proof::lemma_parts_of(a, x);
        lemma_value_held(inner, values, j);
        lemma_alone_is(t, kc, by, inner[j], members, key_row, values[j]);
        assert(inner[j].only == f.only);
    }
    assert(field_is(t, kc, by, f, members, key_row, out));
    assert forall|r: Asked|
        #![trigger value(r, to)]
        reads_leaves(t, kc, inner, places, p, values, r) implies out == value(r, to) by {
        assert forall|n: Text, a: Expr| #[trigger] leaf(n, a) implies read(r, n) == said(a)
            && r.cols.known.contains_key(n) && r.cols.known[n].ty == over_type(kc, a) by {
            let j = choose|j: int| #[trigger] leaf_from(t.text, inner, places, p, j, n, a);
            lemma_value_held(inner, values, j);
            assert(title(t, inner[j]) == named(t.text, inner[j]));
            assert(titles(t, inner)[j] == n);
            assert(values[j] == values[j]);
        }
        lemma_spine(t, kc, by, key_row, said, f.value, to, leaf, r);
        reveal(is_worth);
    }
    out
}

/// What the field of an aggregate alone gives is what the call does.
proof fn lemma_alone_is(
    t: Told,
    kc: Columns,
    by: Seq<Field>,
    f: Field,
    members: Seq<Record>,
    key_row: Record,
    v: Value,
)
    requires
        is_aggregate_call(f.value),
        key_written(t, by, f.value) is None,
        field_is(t, kc, by, f, members, key_row, v),
    ensures
        call_is(
            t,
            kc,
            f.value,
            members.filter(
                |r: Record|
                    match f.only {
                        Some(condition) => super::stages::reads_only(
                            asked(t, kc, r),
                            f.is_filter,
                            condition,
                        ),
                        None => true,
                    },
            ),
            v,
        ),
{
    assert(part_of(f.value, f.value));
}

/// The values of a group.
#[verifier::spinoff_prover]
proof fn lemma_group_over(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    rows: Table,
    group: Group,
    values: Seq<Value>,
    n: nat,
) -> (out: Seq<Value>)
    requires
        split_read(t, of, inner, after, places),
        n <= of.gives@.len(),
        group_values(t, cols, rows, of.by@, inner.gives@, group, values),
        forall|i: int|
            0 <= i < of.gives@.len() ==> spine_ok(
                t,
                super::stats_proof::rows_cols(t, cols, of),
                of.by@,
                (#[trigger] of.gives@[i]).value,
            ),
    ensures
        out.len() == n,
        ({
            let kc = super::stats_proof::rows_cols(t, cols, of);
            let members = group.rows.map_values(
                |i: int| keyed_row(t, cols, rows, of.by@, rows[i].row),
            );
            let key_row = put_all(Seq::empty(), titles(t, of.by@), group.values);
            &&& forall|i: int|
                0 <= i < n ==> field_is(
                    t,
                    kc,
                    of.by@,
                    of.gives@[i],
                    members,
                    key_row,
                    #[trigger] out[i],
                )
            &&& forall|i: int| 0 <= i < n && !places.contains(i) ==> #[trigger] out[i] == values[i]
            &&& forall|k: int, r: Asked|
                #![trigger value(r, after[k].value)]
                0 <= k < places.len() && places[k] < n && reads_leaves(
                    t,
                    kc,
                    inner.gives@,
                    places,
                    places[k],
                    values,
                    r,
                ) ==> out[places[k]] == value(r, after[k].value)
        }),
    decreases n,
{
    hide(field_is);
    hide(spined);
    hide(spine_ok);
    hide(reads_leaves);
    hide(agg_proved);
    let kc = super::stats_proof::rows_cols(t, cols, of);
    let members = group.rows.map_values(|i: int| keyed_row(t, cols, rows, of.by@, rows[i].row));
    let key_row = put_all(Seq::empty(), titles(t, of.by@), group.values);
    if n == 0 {
        Seq::empty()
    } else {
        let i = n - 1;
        let less = lemma_group_over(
            t,
            cols,
            of,
            inner,
            after,
            places,
            rows,
            group,
            values,
            i as nat,
        );
        assert(title(t, of.gives@[i]) is Some);
        let out = if places.contains(i) {
            let k = choose|k: int| 0 <= k < places.len() && places[k] == i;
            assert forall|j: int| 0 <= j < inner.gives@.len() implies {
                &&& agg_proved((#[trigger] inner.gives@[j]).value)
                &&& is_aggregate_call(inner.gives@[j].value)
                &&& title(t, inner.gives@[j]) is Some
                &&& key_written(t, of.by@, inner.gives@[j].value) is None
                &&& field_is(t, kc, of.by@, inner.gives@[j], members, key_row, values[j])
            } by {
                assert(title(t, of.gives@[j]) is Some);
            }
            lemma_field_over(
                t,
                kc,
                of.by@,
                of.gives@[i],
                inner.gives@,
                places,
                i,
                after[k].value,
                members,
                key_row,
                values,
            )
        } else {
            assert(field_is(t, kc, of.by@, inner.gives@[i], members, key_row, values[i]));
            lemma_field_same(
                t,
                kc,
                of.by@,
                inner.gives@[i],
                of.gives@[i],
                members,
                key_row,
                values[i],
            );
            values[i]
        };
        let all = less.push(out);
        assert forall|k: int, r: Asked|
            #![trigger value(r, after[k].value)]
            0 <= k < places.len() && places[k] < n && reads_leaves(
                t,
                kc,
                inner.gives@,
                places,
                places[k],
                values,
                r,
            ) implies all[places[k]] == value(r, after[k].value) by {
            if places[k] == i {
                let l = choose|l: int| 0 <= l < places.len() && places[l] == i;
                if l < k {
                    assert(named_by(t, after[l]) != named_by(t, after[k]));
                }
                if k < l {
                    assert(named_by(t, after[k]) != named_by(t, after[l]));
                }
            }
        }
        all
    }
}

/// A field that says the same gives the same.
proof fn lemma_field_same(
    t: Told,
    kc: Columns,
    by: Seq<Field>,
    a: Field,
    b: Field,
    members: Seq<Record>,
    key_row: Record,
    v: Value,
)
    requires
        a.value == b.value,
        a.only == b.only,
        a.is_filter == b.is_filter,
        field_is(t, kc, by, a, members, key_row, v),
    ensures
        field_is(t, kc, by, b, members, key_row, v),
{
}

/// The columns of what a `STATS` gives, under a name.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_given_at(t: Told, kc: Columns, gives: Seq<Field>, to: Columns, name: Text)
    requires
        forall|i: int| 0 <= i < gives.len() ==> title(t, #[trigger] gives[i]) is Some,
        forall|i: int, j: int|
            0 <= i < j < gives.len() ==> title(t, #[trigger] gives[i]) != title(
                t,
                #[trigger] gives[j],
            ),
    ensures
        ({
            let c = given_columns(t, kc, gives, true, to);
            &&& c.clock == to.clock && c.open == to.open && c.ecs == to.ecs
            &&& forall|i: int|
                0 <= i < gives.len() && title(t, #[trigger] gives[i]) == Some(name)
                    ==> c.known.contains_key(name) && c.known[name].stored == doubled(name)
                    && c.known[name].ty == over_type(kc, gives[i].value)
            &&& (forall|i: int|
                0 <= i < gives.len() ==> title(t, #[trigger] gives[i]) != Some(name))
                ==> c.known.contains_key(name) == to.known.contains_key(name) && c.known[name]
                == to.known[name]
        }),
    decreases gives.len(),
{
    if gives.len() > 0 {
        let less = gives.drop_last();
        let last = gives.len() - 1;
        assert forall|i: int| 0 <= i < less.len() implies title(t, #[trigger] less[i]) is Some by {
            assert(less[i] == gives[i]);
        }
        assert forall|i: int, j: int| 0 <= i < j < less.len() implies title(t, #[trigger] less[i])
            != title(t, #[trigger] less[j]) by {
            assert(title(t, gives[i]) != title(t, gives[j]));
        }
        lemma_given_at(t, kc, less, to, name);
        assert(gives.last() == gives[last]);
        assert(title(t, gives[last]) is Some);
        assert forall|i: int|
            0 <= i < gives.len() && title(t, #[trigger] gives[i]) == Some(name) implies ({
            let c = given_columns(t, kc, gives, true, to);
            c.known.contains_key(name) && c.known[name].stored == doubled(name) && c.known[name].ty
                == over_type(kc, gives[i].value)
        }) by {
            if i < last {
                assert(title(t, gives[i]) != title(t, gives[last]));
                assert(less[i] == gives[i]);
            }
        }
        if forall|i: int| 0 <= i < gives.len() ==> title(t, #[trigger] gives[i]) != Some(name) {
            assert forall|i: int| 0 <= i < less.len() implies title(t, #[trigger] less[i]) != Some(
                name,
            ) by {
                assert(less[i] == gives[i]);
            }
        }
    }
}

/// The names of a row stay in order as columns are put.
proof fn lemma_put_all_order(r: Record, names: Seq<Text>, values: Seq<Value>)
    requires
        in_order(r),
    ensures
        in_order(put_all(r, names, values)),
    decreases names.len(),
{
    if names.len() > 0 && values.len() > 0 {
        lemma_put_all_order(r, names.drop_last(), values.drop_last());
        lemma_put_in_order(
            put_all(r, names.drop_last(), values.drop_last()),
            doubled(names.last()),
            values.last(),
        );
    }
}

/// The columns that the aggregates alone give, under the name of each.
#[verifier::spinoff_prover]
proof fn lemma_inner_cols(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    i: int,
)
    requires
        split_read(t, of, inner, after, places),
        0 <= i < of.gives@.len(),
    ensures
        ({
            let name = titles(t, of.gives@)[i];
            let c = stats_cols(t, cols, inner);
            let kc = super::stats_proof::rows_cols(t, cols, of);
            &&& c.known.contains_key(name) && c.known[name].stored == doubled(name)
            &&& c.known[name].ty == over_type(kc, inner.gives@[i].value)
        }),
{
    let names = titles(t, of.gives@);
    let kc = super::stats_proof::rows_cols(t, cols, of);
    assert(super::stats_proof::rows_cols(t, cols, inner) == kc);
    lemma_titled(t, of, inner, after, places);
    lemma_given_at(
        t,
        kc,
        inner.gives@,
        super::stages::key_columns(t, cols, of.by@, true, super::stages::closed(Map::empty())),
        names[i],
    );
    assert(title(t, inner.gives@[i]) == Some(names[i])) by {
        assert(title(t, of.gives@[i]) == Some(names[i]));
    }
}

/// The fields of both have names, no two alike.
proof fn lemma_titled(t: Told, of: Stats, inner: Stats, after: Seq<Field>, places: Seq<int>)
    requires
        split_read(t, of, inner, after, places),
    ensures
        forall|i: int| 0 <= i < of.gives@.len() ==> title(t, #[trigger] of.gives@[i]) is Some,
        forall|i: int| 0 <= i < of.gives@.len() ==> title(t, #[trigger] inner.gives@[i]) is Some,
        forall|i: int, j: int|
            0 <= i < j < of.gives@.len() ==> title(t, #[trigger] of.gives@[i]) != title(
                t,
                #[trigger] of.gives@[j],
            ),
        forall|i: int, j: int|
            0 <= i < j < of.gives@.len() ==> title(t, #[trigger] inner.gives@[i]) != title(
                t,
                #[trigger] inner.gives@[j],
            ),
{
    let names = titles(t, of.gives@);
    assert forall|i: int| 0 <= i < of.gives@.len() implies title(
        t,
        #[trigger] inner.gives@[i],
    ) is Some by {
        assert(title(t, of.gives@[i]) is Some);
    }
    assert forall|i: int, j: int| 0 <= i < j < of.gives@.len() implies title(
        t,
        #[trigger] of.gives@[i],
    ) != title(t, #[trigger] of.gives@[j]) by {
        assert(names[i] != names[j]);
    }
    assert forall|i: int, j: int| 0 <= i < j < of.gives@.len() implies title(
        t,
        #[trigger] inner.gives@[i],
    ) != title(t, #[trigger] inner.gives@[j]) by {
        assert(title(t, of.gives@[i]) != title(t, of.gives@[j]));
    }
}

/// No field before the one at `k` is computed under the name of a column that it reads.
proof fn lemma_leaf_apart(
    t: Told,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    k: int,
    j: int,
)
    requires
        split_read(t, of, inner, after, places),
        0 <= k < places.len(),
        0 <= j < of.gives@.len(),
        j == places[k] || !places.contains(j),
    ensures
        forall|l: int|
            0 <= l < k ==> named_by(t, #[trigger] after[l]) != titles(t, of.gives@)[j] && doubled(
                named_by(t, after[l]),
            ) != doubled(titles(t, of.gives@)[j]),
{
    hide(spined);
    hide(agg_proved);
    let names = titles(t, of.gives@);
    assert forall|l: int| 0 <= l < k implies named_by(t, #[trigger] after[l]) != names[j]
        && doubled(named_by(t, after[l])) != doubled(names[j]) by {
        assert(0 <= places[l] < of.gives@.len());
        if j == places[k] {
            assert(named_by(t, after[l]) != named_by(t, after[k]));
        } else {
            assert(places[l] != j);
            if places[l] < j {
                assert(names[places[l]] != names[j]);
            } else {
                assert(names[j] != names[places[l]]);
            }
        }
        lemma_doubled_one(named_by(t, after[l]), names[j]);
    }
}

/// What is known of the columns that the field at `k` reads.
#[verifier::spinoff_prover]
proof fn lemma_leaf_cols(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
    k: int,
)
    requires
        split_read(t, of, inner, after, places),
        flags.len() == after.len(),
        0 <= k < places.len(),
    ensures
        forall|n: Text, a: Expr| #[trigger]
            leaf_at(t.text, inner.gives@, places, places[k])(n, a) ==> {
                let at = cols_at(t, stats_cols(t, cols, inner), after, flags, k as nat);
                let kc = super::stats_proof::rows_cols(t, cols, of);
                &&& at.known.contains_key(n)
                &&& at.known[n].ty == over_type(kc, a)
                &&& at.known[n].single == over_single(kc, a)
            },
{
    hide(spined);
    hide(agg_proved);
    let c = stats_cols(t, cols, inner);
    let kc = super::stats_proof::rows_cols(t, cols, of);
    let to = super::stages::key_columns(t, cols, of.by@, true, super::stages::closed(Map::empty()));
    assert(super::stats_proof::rows_cols(t, cols, inner) == kc);
    let at = cols_at(t, c, after, flags, k as nat);
    let p = places[k];
    lemma_cols_after(t, c, after, flags, k as nat);
    lemma_titled(t, of, inner, after, places);
    assert forall|n: Text, a: Expr| #[trigger]
        leaf_at(t.text, inner.gives@, places, p)(n, a) implies at.known.contains_key(n)
        && at.known[n].ty == over_type(kc, a) && at.known[n].single == over_single(kc, a) by {
        let j = choose|j: int| #[trigger] leaf_from(t.text, inner.gives@, places, p, j, n, a);
        assert(title(t, inner.gives@[j]) == named(t.text, inner.gives@[j]));
        assert(title(t, of.gives@[j]) is Some);
        assert(titles(t, of.gives@)[j] == n);
        lemma_inner_cols(t, cols, of, inner, after, places, j);
        lemma_given_single(t, kc, inner.gives@, to, j);
        lemma_leaf_apart(t, of, inner, after, places, k, j);
        assert(at.known.contains_key(n) == c.known.contains_key(n));
    }
}

/// What a computed field reads of a row before its `EVAL`: what the group gives of its
/// aggregates.
#[verifier::spinoff_prover]
proof fn lemma_reads_value(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
    rows: Table,
    j: int,
    key_row: Record,
    values: Seq<Value>,
    k: int,
    i: int,
)
    requires
        split_read(t, of, inner, after, places),
        flags.len() == after.len(),
        values.len() == of.gives@.len(),
        0 <= j < rows.len(),
        0 <= k < places.len(),
        0 <= i < of.gives@.len() && (i == places[k] || !places.contains(i)),
        in_order(key_row),
        rendered(put_all(key_row, titles(t, of.gives@), values), titles(t, of.by@)) == bared(
            rows[j].row,
        ),
        plain_after(t, stats_cols(t, cols, inner), after, flags, rows),
    ensures
        ({
            let c = stats_cols(t, cols, inner);
            let r = asked(
                t,
                cols_at(t, c, after, flags, k as nat),
                rows_at(t, c, after, flags, k as nat, rows)[j].row,
            );
            let name = titles(t, of.gives@)[i];
            &&& read(r, name) == values[i]
            &&& r.cols.known.contains_key(name)
            &&& r.cols.known[name].ty == over_type(
                super::stats_proof::rows_cols(t, cols, of),
                inner.gives@[i].value,
            )
        }),
{
    hide(spined);
    hide(agg_proved);
    hide(stats_cols);
    let names = titles(t, of.gives@);
    let by = titles(t, of.by@);
    let c = stats_cols(t, cols, inner);
    let name = names[i];
    let own = doubled(name);
    lemma_inner_cols(t, cols, of, inner, after, places, i);
    lemma_cols_after(t, c, after, flags, k as nat);
    lemma_rows_after(t, c, after, flags, rows, k as nat, j);
    let made = rows_at(t, c, after, flags, k as nat, rows);
    let first = rows_at(t, c, after, flags, 0, rows);
    assert(first == rows);
    assert(plain_rows(made));
    assert(plain_rows(first));
    assert(in_order(first[j].row));
    assert(flat_row(made[j].row));
    lemma_leaf_apart(t, of, inner, after, places, k, i);
    let at = cols_at(t, c, after, flags, k as nat);
    assert(at.known.contains_key(name) == c.known.contains_key(name));
    assert(meaning::stored(at, name) == own);
    lemma_flat_reads(made[j].row, own);
    assert(value_at(made[j].row, own) == value_at(rows[j].row, own));
    lemma_bared_at(rows[j].row, own);
    let bare = put_all(key_row, names, values);
    lemma_rendered_at(bare, by, own);
    assert(title(t, of.gives@[i]) == Some(names[i]));
    lemma_put_all_at(key_row, names, values, own);
}

/// What the row of a group has under a name that no computed field has.
#[verifier::spinoff_prover]
proof fn lemma_row_kept(
    t: Told,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    row: Record,
    key_row: Record,
    values: Seq<Value>,
    out: Seq<Value>,
    s: Text,
)
    requires
        split_read(t, of, inner, after, places),
        in_order(key_row) && in_order(row) && flat_row(row),
        values.len() == out.len() == of.gives@.len(),
        forall|i: int| 0 <= i < out.len() && !places.contains(i) ==> #[trigger] out[i] == values[i],
        rendered(put_all(key_row, titles(t, of.gives@), values), titles(t, of.by@)) == bared(row),
        forall|k: int| 0 <= k < after.len() ==> doubled(named_by(t, #[trigger] after[k])) != s,
    ensures
        one(value_at(row, s)) == one(
            value_at(rendered(put_all(key_row, titles(t, of.gives@), out), titles(t, of.by@)), s),
        ),
{
    hide(spined);
    let names = titles(t, of.gives@);
    let by = titles(t, of.by@);
    let bare = put_all(key_row, names, values);
    let bare_out = put_all(key_row, names, out);
    lemma_rendered_at(bare_out, by, s);
    lemma_put_all_at(key_row, names, out, s);
    lemma_bared_at(row, s);
    lemma_rendered_at(bare, by, s);
    lemma_put_all_at(key_row, names, values, s);
    lemma_flat_reads(row, s);
    if exists|i: int| 0 <= i < names.len() && doubled(#[trigger] names[i]) == s {
        let i = choose|i: int| 0 <= i < names.len() && doubled(#[trigger] names[i]) == s;
        if places.contains(i) {
            let k = choose|k: int| 0 <= k < places.len() && places[k] == i;
            assert(doubled(named_by(t, after[k])) == s);
        }
        assert(out[i] == values[i]);
    }
    assert(value_at(bare_out, s) == value_at(bare, s));
    let v = value_at(row, s);
    if let Value::List(items) = v {
        if items.len() == 1 {
            assert(!(items[0] is List));
        }
    }
    reveal_with_fuel(one, 3);
    assert(one(one(v)) == one(v));
}

/// What it has under the name of a computed field.
proof fn lemma_row_made(
    t: Told,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    key_row: Record,
    out: Seq<Value>,
    k: int,
)
    requires
        split_read(t, of, inner, after, places),
        in_order(key_row),
        out.len() == of.gives@.len(),
        0 <= k < after.len(),
    ensures
        value_at(
            rendered(put_all(key_row, titles(t, of.gives@), out), titles(t, of.by@)),
            doubled(named_by(t, after[k])),
        ) == out[places[k]],
{
    hide(spined);
    let names = titles(t, of.gives@);
    let by = titles(t, of.by@);
    let i = places[k];
    let s = doubled(named_by(t, after[k]));
    let bare_out = put_all(key_row, names, out);
    lemma_rendered_at(bare_out, by, s);
    lemma_put_all_at(key_row, names, out, s);
    assert(title(t, of.gives@[i]) == Some(names[i]));
    assert(names[i] == named_by(t, after[k]));
}

/// A row after the first `k` fields holds the aggregates that the next reads.
#[verifier::spinoff_prover]
proof fn lemma_reads_at(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
    rows: Table,
    j: int,
    key_row: Record,
    values: Seq<Value>,
    k: int,
)
    requires
        split_read(t, of, inner, after, places),
        flags.len() == after.len(),
        values.len() == of.gives@.len(),
        0 <= j < rows.len(),
        0 <= k < places.len(),
        in_order(key_row),
        rendered(put_all(key_row, titles(t, of.gives@), values), titles(t, of.by@)) == bared(
            rows[j].row,
        ),
        plain_after(t, stats_cols(t, cols, inner), after, flags, rows),
    ensures
        reads_leaves(
            t,
            super::stats_proof::rows_cols(t, cols, of),
            inner.gives@,
            places,
            places[k],
            values,
            asked(
                t,
                cols_at(t, stats_cols(t, cols, inner), after, flags, k as nat),
                rows_at(t, stats_cols(t, cols, inner), after, flags, k as nat, rows)[j].row,
            ),
        ),
{
    hide(stats_cols);
    hide(spined);
    let c = stats_cols(t, cols, inner);
    let kc = super::stats_proof::rows_cols(t, cols, of);
    let r = asked(
        t,
        cols_at(t, c, after, flags, k as nat),
        rows_at(t, c, after, flags, k as nat, rows)[j].row,
    );
    assert forall|i: int|
        0 <= i < inner.gives@.len() && (i == places[k] || !places.contains(i)) implies {
        let name = titles(t, inner.gives@)[i];
        &&& read(r, name) == #[trigger] values[i]
        &&& r.cols.known.contains_key(name)
        &&& r.cols.known[name].ty == over_type(kc, inner.gives@[i].value)
    } by {
        lemma_reads_value(t, cols, of, inner, after, places, flags, rows, j, key_row, values, k, i);
    }
}

/// A row after the computed fields reads as the row of the group that the `STATS` gives.
#[verifier::spinoff_prover]
proof fn lemma_row_over(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
    before: Table,
    group: Group,
    rows: Table,
    j: int,
    values: Seq<Value>,
) -> (out: Seq<Value>)
    requires
        split_read(t, of, inner, after, places),
        flags.len() == after.len(),
        0 <= j < rows.len(),
        group_values(t, cols, before, of.by@, inner.gives@, group, values),
        forall|i: int|
            0 <= i < of.gives@.len() ==> spine_ok(
                t,
                super::stats_proof::rows_cols(t, cols, of),
                of.by@,
                (#[trigger] of.gives@[i]).value,
            ),
        rendered(
            put_all(
                put_all(Seq::empty(), titles(t, of.by@), group.values),
                titles(t, of.gives@),
                values,
            ),
            titles(t, of.by@),
        ) == bared(rows[j].row),
        plain_after(t, stats_cols(t, cols, inner), after, flags, rows),
    ensures
        group_values(t, cols, before, of.by@, of.gives@, group, out),
        reads_alike(
            rows_at(t, stats_cols(t, cols, inner), after, flags, after.len(), rows)[j].row,
            put_all(
                put_all(Seq::empty(), titles(t, of.by@), group.values),
                titles(t, of.gives@),
                out,
            ),
            titles(t, of.by@),
        ),
{
    hide(field_is);
    hide(spined);
    hide(spine_ok);
    hide(stats_cols);
    hide(reads_leaves);
    hide(value);
    let n = of.gives@.len();
    let out = lemma_group_over(t, cols, of, inner, after, places, before, group, values, n);
    let names = titles(t, of.gives@);
    let by = titles(t, of.by@);
    let c = stats_cols(t, cols, inner);
    let key_row = put_all(Seq::empty(), by, group.values);
    lemma_put_all_order(Seq::empty(), by, group.values);
    let bare = put_all(key_row, names, values);
    let bare_out = put_all(key_row, names, out);
    let made = rows_at(t, c, after, flags, after.len(), rows);
    lemma_rows_after(t, c, after, flags, rows, after.len(), j);
    assert(rows_at(t, c, after, flags, 0, rows) == rows);
    assert(plain_rows(rows));
    assert(in_order(rows[j].row) && flat_row(rows[j].row));
    assert forall|s: Text| #[trigger]
        one(value_at(made[j].row, s)) == one(value_at(rendered(bare_out, by), s)) by {
        if exists|k: int| 0 <= k < after.len() && doubled(named_by(t, #[trigger] after[k])) == s {
            let k = choose|k: int|
                0 <= k < after.len() && doubled(named_by(t, #[trigger] after[k])) == s;
            lemma_reads_at(t, cols, of, inner, after, places, flags, rows, j, key_row, values, k);
            assert(out[places[k]] == value(
                asked(
                    t,
                    cols_at(t, c, after, flags, k as nat),
                    rows_at(t, c, after, flags, k as nat, rows)[j].row,
                ),
                after[k].value,
            ));
            lemma_row_made(t, of, inner, after, places, key_row, out, k);
        } else {
            lemma_row_kept(t, of, inner, after, places, rows[j].row, key_row, values, out, s);
        }
    }
    out
}

/// No aggregate of the fields empties the `STATS`, as none of the aggregates alone does.
#[verifier::spinoff_prover]
proof fn lemma_over_empties(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
)
    requires
        split_read(t, of, inner, after, places),
        stats_ready(t, cols, inner),
    ensures
        !over_constant(t, of.gives@) && !maybe_over_constant(t, of.gives@),
        !over_constant(t, inner.gives@) && !maybe_over_constant(t, inner.gives@),
{
    super::stats_proof::lemma_none_empties(t, cols, inner);
    let (gives, alone) = (of.gives@, inner.gives@);
    if over_constant(t, gives) {
        let (i, a) = choose|i: int, a: Expr|
            0 <= i < gives.len() && part_of(a, (#[trigger] gives[i]).value) && #[trigger] empties(
                t,
                a,
            );
        let j = lemma_part_held(t, of, inner, after, places, i, a);
        assert(part_of(a, alone[j].value));
    }
    if maybe_over_constant(t, gives) {
        let (i, a) = choose|i: int, a: Expr|
            0 <= i < gives.len() && part_of(a, (#[trigger] gives[i]).value) && #[trigger] may_empty(
                t,
                a,
            );
        let j = lemma_part_held(t, of, inner, after, places, i, a);
        assert(part_of(a, alone[j].value));
    }
}

/// An aggregate of a field is in one of the aggregates alone.
proof fn lemma_part_held(
    t: Told,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    i: int,
    a: Expr,
) -> (j: int)
    requires
        split_read(t, of, inner, after, places),
        0 <= i < of.gives@.len(),
        part_of(a, of.gives@[i].value),
        is_aggregate_call(a),
    ensures
        0 <= j < inner.gives@.len(),
        part_of(a, inner.gives@[j].value),
{
    assert(title(t, of.gives@[i]) is Some);
    if places.contains(i) {
        let k = choose|k: int| 0 <= k < places.len() && places[k] == i;
        let leaf = leaf_at(t.text, inner.gives@, places, i);
        lemma_spine_parts(of.gives@[i].value, after[k].value, leaf, a);
        let (n, x) = choose|n: Text, x: Expr| #[trigger] leaf(n, x) && part_of(a, x);
        choose|j: int| #[trigger] leaf_from(t.text, inner.gives@, places, i, j, n, x)
    } else {
        i
    }
}

/// A column after the computed fields is that of the `STATS`, but for what is said of lists.
#[verifier::spinoff_prover]
proof fn lemma_col_over(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
    name: Text,
)
    requires
        split_read(t, of, inner, after, places),
        flags.len() == after.len(),
        forall|k: int|
            0 <= k < after.len() ==> type_of(
                cols_at(t, stats_cols(t, cols, inner), after, flags, k as nat),
                (#[trigger] after[k]).value,
            ) == over_type(super::stats_proof::rows_cols(t, cols, of), of.gives@[places[k]].value),
    ensures
        ({
            let a = cols_at(t, stats_cols(t, cols, inner), after, flags, after.len());
            let b = stats_cols(t, cols, of);
            &&& a.known.contains_key(name) == b.known.contains_key(name)
            &&& a.known.contains_key(name) ==> alike_column(a.known[name], b.known[name])
        }),
{
    hide(spined);
    let kc = super::stats_proof::rows_cols(t, cols, of);
    let to = super::stages::key_columns(t, cols, of.by@, true, super::stages::closed(Map::empty()));
    let c = stats_cols(t, cols, inner);
    let a = cols_at(t, c, after, flags, after.len());
    let b = stats_cols(t, cols, of);
    let names = titles(t, of.gives@);
    lemma_titled(t, of, inner, after, places);
    lemma_cols_after(t, c, after, flags, after.len());
    lemma_given_at(t, kc, inner.gives@, to, name);
    lemma_given_at(t, kc, of.gives@, to, name);
    if exists|i: int| 0 <= i < names.len() && #[trigger] names[i] == name {
        let i = choose|i: int| 0 <= i < names.len() && #[trigger] names[i] == name;
        assert(title(t, of.gives@[i]) == Some(name));
        assert(title(t, inner.gives@[i]) == Some(name));
        if exists|k: int| 0 <= k < places.len() && #[trigger] places[k] == i {
            let k = choose|k: int| 0 <= k < places.len() && #[trigger] places[k] == i;
            assert(named_by(t, after[k]) == name);
        } else {
            assert(!places.contains(i));
            assert forall|l: int| 0 <= l < after.len() implies named_by(t, #[trigger] after[l])
                != name by {
                assert(places[l] != i);
                if places[l] < i {
                    assert(names[places[l]] != names[i]);
                } else {
                    assert(names[i] != names[places[l]]);
                }
            }
            assert(a.known.contains_key(name) == c.known.contains_key(name));
        }
    } else {
        assert forall|i: int| 0 <= i < of.gives@.len() implies title(t, #[trigger] of.gives@[i])
            != Some(name) by {
            assert(names[i] != name);
        }
        assert forall|i: int| 0 <= i < of.gives@.len() implies title(t, #[trigger] inner.gives@[i])
            != Some(name) by {
            assert(names[i] != name);
            assert(title(t, of.gives@[i]) == Some(names[i]));
        }
        assert forall|l: int| 0 <= l < after.len() implies named_by(t, #[trigger] after[l])
            != name by {
            assert(names[places[l]] != name);
        }
        assert(a.known.contains_key(name) == c.known.contains_key(name));
    }
}

/// What is said of the names that are no known column.
proof fn lemma_cols_open(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
)
    requires
        split_read(t, of, inner, after, places),
        flags.len() == after.len(),
    ensures
        ({
            let a = cols_at(t, stats_cols(t, cols, inner), after, flags, after.len());
            let b = stats_cols(t, cols, of);
            a.clock == b.clock && a.open == b.open && a.ecs == b.ecs
        }),
{
    hide(spined);
    let kc = super::stats_proof::rows_cols(t, cols, of);
    let to = super::stages::key_columns(t, cols, of.by@, true, super::stages::closed(Map::empty()));
    lemma_titled(t, of, inner, after, places);
    lemma_cols_after(t, stats_cols(t, cols, inner), after, flags, after.len());
    lemma_given_at(t, kc, inner.gives@, to, Seq::empty());
    lemma_given_at(t, kc, of.gives@, to, Seq::empty());
}

/// The columns are those of the `STATS`, but for what is said of lists.
#[verifier::spinoff_prover]
proof fn lemma_cols_over(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
)
    requires
        split_read(t, of, inner, after, places),
        flags.len() == after.len(),
        forall|k: int|
            0 <= k < after.len() ==> type_of(
                cols_at(t, stats_cols(t, cols, inner), after, flags, k as nat),
                (#[trigger] after[k]).value,
            ) == over_type(super::stats_proof::rows_cols(t, cols, of), of.gives@[places[k]].value),
    ensures
        alike_cols(
            cols_at(t, stats_cols(t, cols, inner), after, flags, after.len()),
            stats_cols(t, cols, of),
        ),
{
    hide(split_read);
    hide(stats_cols);
    let a = cols_at(t, stats_cols(t, cols, inner), after, flags, after.len());
    let b = stats_cols(t, cols, of);
    lemma_cols_open(t, cols, of, inner, after, places, flags);
    assert forall|name: Text| #[trigger]
        a.known.contains_key(name) == b.known.contains_key(name) by {
        lemma_col_over(t, cols, of, inner, after, places, flags, name);
    }
    assert forall|name: Text| #[trigger] a.known.contains_key(name) implies alike_column(
        a.known[name],
        b.known[name],
    ) by {
        lemma_col_over(t, cols, of, inner, after, places, flags, name);
    }
}

/// The type of a computed field, as the `EVAL` reads it.
#[verifier::spinoff_prover]
proof fn lemma_types_over(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
    k: int,
)
    requires
        split_read(t, of, inner, after, places),
        flags.len() == after.len(),
        0 <= k < after.len(),
        spine_ok(t, super::stats_proof::rows_cols(t, cols, of), of.by@, of.gives@[places[k]].value),
    ensures
        type_of(cols_at(t, stats_cols(t, cols, inner), after, flags, k as nat), after[k].value)
            == over_type(super::stats_proof::rows_cols(t, cols, of), of.gives@[places[k]].value),
{
    hide(stats_cols);
    hide(agg_proved);
    let kc = super::stats_proof::rows_cols(t, cols, of);
    let at = cols_at(t, stats_cols(t, cols, inner), after, flags, k as nat);
    let p = places[k];
    lemma_leaf_cols(t, cols, of, inner, after, places, flags, k);
    let leaf = leaf_at(t.text, inner.gives@, places, p);
    let r = asked(t, at, Seq::empty());
    let said = |a: Expr| read(r, name_held(inner.gives@, t, a));
    assert forall|n: Text, a: Expr| #[trigger] leaf(n, a) implies read(r, n) == said(a) by {
        let j = choose|j: int| #[trigger] leaf_from(t.text, inner.gives@, places, p, j, n, a);
        let i = choose|i: int|
            0 <= i < inner.gives@.len() && (#[trigger] inner.gives@[i]).value == a;
        assert(inner.gives@[i].value == inner.gives@[j].value);
        assert(i == j);
        assert(title(t, inner.gives@[j]) == named(t.text, inner.gives@[j]));
    }
    lemma_spine(t, kc, of.by@, Seq::empty(), said, of.gives@[p].value, after[k].value, leaf, r);
    reveal(is_worth);
}

/// The name of the column that holds an aggregate.
spec fn name_held(inner: Seq<Field>, t: Told, a: Expr) -> Text {
    titles(t, inner)[choose|j: int| 0 <= j < inner.len() && (#[trigger] inner[j]).value == a]
}

/// Whether a table has a row for each of these groups, as `STATS` says.
spec fn groups_said(
    t: Told,
    cols: Columns,
    before: Table,
    by: Seq<Field>,
    gives: Seq<Field>,
    groups: Seq<Group>,
    after: Table,
) -> bool {
    &&& after.len() == groups.len()
    &&& forall|g: int|
        0 <= g < groups.len() ==> {
            &&& (#[trigger] after[g]).behind == opentide_semantics::env::behind(
                opentide_semantics::keys::those(before, groups[g].rows),
            )
            &&& exists|values: Seq<Value>|
                {
                    &&& #[trigger] group_values(t, cols, before, by, gives, groups[g], values)
                    &&& after[g].row == put_all(
                        put_all(Seq::empty(), titles(t, by), groups[g].values),
                        titles(t, gives),
                        values,
                    )
                }
        }
}

/// The groups of a `STATS`.
#[verifier::spinoff_prover]
proof fn lemma_command_groups(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    gives: Seq<Field>,
    before: Flow,
    after: Flow,
) -> (groups: Seq<Group>)
    requires
        stats_command(t, by, gives, before, after),
        before.cols == cols,
    ensures
        stats_groups(t, cols, before.rows, by, gives, groups),
        groups_said(t, cols, before.rows, by, gives, groups, after.rows),
{
    hide(stats_groups);
    hide(group_values);
    choose|groups: Seq<Group>| #[trigger]
        stats_groups(t, cols, before.rows, by, gives, groups) && groups_said(
            t,
            cols,
            before.rows,
            by,
            gives,
            groups,
            after.rows,
        )
}

/// Whether these are the values of a group, and a row reads as theirs.
spec fn group_good(
    t: Told,
    cols: Columns,
    before: Table,
    of: Stats,
    group: Group,
    row: Record,
    out: Seq<Value>,
) -> bool {
    &&& group_values(t, cols, before, of.by@, of.gives@, group, out)
    &&& reads_alike(
        row,
        put_all(put_all(Seq::empty(), titles(t, of.by@), group.values), titles(t, of.gives@), out),
        titles(t, of.by@),
    )
}

/// The rows after the computed fields are those of the groups that the `STATS` gives.
#[verifier::spinoff_prover]
proof fn lemma_table_over(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
    before: Table,
    groups: Seq<Group>,
    bare: Table,
    rows: Table,
) -> (to: Table)
    requires
        split_read(t, of, inner, after, places),
        forall|i: int|
            0 <= i < of.gives@.len() ==> spine_ok(
                t,
                super::stats_proof::rows_cols(t, cols, of),
                of.by@,
                (#[trigger] of.gives@[i]).value,
            ),
        flags.len() == after.len(),
        groups_said(t, cols, before, of.by@, inner.gives@, groups, bare),
        alike_rows(rows, bare, titles(t, of.by@)),
        plain_after(t, stats_cols(t, cols, inner), after, flags, rows),
    ensures
        groups_said(t, cols, before, of.by@, of.gives@, groups, to),
        ({
            let made = rows_at(t, stats_cols(t, cols, inner), after, flags, after.len(), rows);
            &&& made.len() == to.len()
            &&& forall|i: int|
                0 <= i < made.len() ==> reads_alike(
                    (#[trigger] made[i]).row,
                    to[i].row,
                    titles(t, of.by@),
                ) && made[i].behind == to[i].behind
        }),
{
    hide(group_values);
    hide(spined);
    hide(spine_ok);
    hide(stats_cols);
    hide(reads_alike);
    let by = titles(t, of.by@);
    let names = titles(t, of.gives@);
    assert(titles(t, inner.gives@) == names);
    let made = rows_at(t, stats_cols(t, cols, inner), after, flags, after.len(), rows);
    let good = |g: int, out: Seq<Value>|
        group_good(t, cols, before, of, groups[g], made[g].row, out);
    assert forall|g: int| #![trigger bare[g]] 0 <= g < groups.len() implies exists|out: Seq<Value>|
     #[trigger]
        good(g, out) by {
        let values = choose|values: Seq<Value>|
            {
                &&& #[trigger] group_values(
                    t,
                    cols,
                    before,
                    of.by@,
                    inner.gives@,
                    groups[g],
                    values,
                )
                &&& bare[g].row == put_all(
                    put_all(Seq::empty(), by, groups[g].values),
                    names,
                    values,
                )
            };
        let out = lemma_row_over(
            t,
            cols,
            of,
            inner,
            after,
            places,
            flags,
            before,
            groups[g],
            rows,
            g,
            values,
        );
        assert(good(g, out));
    }
    let outs = |g: int| choose|out: Seq<Value>| #[trigger] good(g, out);
    let to = Seq::new(
        groups.len(),
        |g: int|
            opentide_semantics::env::Tuple {
                row: put_all(put_all(Seq::empty(), by, groups[g].values), names, outs(g)),
                behind: bare[g].behind,
            },
    );
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& (#[trigger] to[g]).behind == opentide_semantics::env::behind(
            opentide_semantics::keys::those(before, groups[g].rows),
        )
        &&& exists|values: Seq<Value>|
            {
                &&& #[trigger] group_values(t, cols, before, of.by@, of.gives@, groups[g], values)
                &&& to[g].row == put_all(put_all(Seq::empty(), by, groups[g].values), names, values)
            }
    } by {
        assert(bare[g].behind == bare[g].behind);
        assert(good(g, outs(g)));
    }
    if rows.len() > 0 {
        lemma_rows_after(t, stats_cols(t, cols, inner), after, flags, rows, after.len(), 0);
    } else {
        lemma_rows_count(t, stats_cols(t, cols, inner), after, flags, rows, after.len());
    }
    assert forall|i: int| 0 <= i < made.len() implies reads_alike(
        (#[trigger] made[i]).row,
        to[i].row,
        by,
    ) && made[i].behind == to[i].behind by {
        lemma_rows_after(t, stats_cols(t, cols, inner), after, flags, rows, after.len(), i);
        assert(bare[i].behind == rows[i].behind);
        assert(good(i, outs(i)));
    }
    to
}

/// The fields leave as many rows.
proof fn lemma_rows_count(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    rows: Table,
    k: nat,
)
    ensures
        rows_at(t, cols, fields, flags, k, rows).len() == rows.len(),
    decreases k,
{
    if k > 0 {
        lemma_rows_count(t, cols, fields, flags, rows, (k - 1) as nat);
    }
}

/// The rows of groups that are said are what the command gives.
#[verifier::spinoff_prover]
proof fn lemma_groups_command(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    gives: Seq<Field>,
    groups: Seq<Group>,
    before: Flow,
    to: Flow,
)
    requires
        before.cols == cols,
        stats_groups(t, cols, before.rows, by, gives, groups),
        groups_said(t, cols, before.rows, by, gives, groups, to.rows),
        to.cols == given_columns(
            t,
            super::stages::key_columns(t, cols, by, false, cols),
            gives,
            true,
            super::stages::key_columns(t, cols, by, true, super::stages::closed(Map::empty())),
        ),
        !to.series,
    ensures
        stats_command(t, by, gives, before, to),
{
    hide(stats_groups);
    hide(group_values);
    hide(given_columns);
    hide(super::stages::key_columns);
    hide(put_all);
    let after = to.rows;
    assert(after.len() == groups.len());
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& (#[trigger] after[g]).behind == opentide_semantics::env::behind(
            opentide_semantics::keys::those(before.rows, groups[g].rows),
        )
        &&& exists|values: Seq<Value>|
            {
                &&& #[trigger] group_values(
                    t,
                    before.cols,
                    before.rows,
                    by,
                    gives,
                    groups[g],
                    values,
                )
                &&& after[g].row == put_all(
                    put_all(Seq::empty(), titles(t, by), groups[g].values),
                    titles(t, gives),
                    values,
                )
            }
    } by {
        let values = choose|values: Seq<Value>|
            {
                &&& #[trigger] group_values(t, cols, before.rows, by, gives, groups[g], values)
                &&& after[g].row == put_all(
                    put_all(Seq::empty(), titles(t, by), groups[g].values),
                    titles(t, gives),
                    values,
                )
            };
        assert(group_values(t, before.cols, before.rows, by, gives, groups[g], values));
    }
    assert(stats_groups(t, before.cols, before.rows, by, gives, groups));
}

/// The aggregates and then the `EVAL` give what the `STATS` says.
#[verifier::spinoff_prover]
proof fn lemma_over(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
    before: Flow,
    mid: Flow,
    end: Flow,
)
    requires
        split_so(t.text, of, inner, after, places),
        wide_ready(t, cols, of, inner),
        flags.len() == after.len(),
        before.cols == cols,
        stats_step(t, inner)(before, mid),
        plain_after(t, mid.cols, after, flags, mid.rows),
        end.cols == cols_at(t, mid.cols, after, flags, after.len()),
        end.rows == rows_at(t, mid.cols, after, flags, after.len(), mid.rows),
        end.series == mid.series,
    ensures
        over_step(t, of)(before, end),
{
    hide(tidy_flow);
    hide(plain_after);
    hide(rows_at);
    hide(cols_at);
    hide(stats_groups);
    hide(group_values);
    hide(spined);
    hide(spine_ok);
    hide(stats_ready);
    hide(reads_alike);
    hide(alike_cols);
    hide(split_read);
    lemma_split_read(t, cols, of, inner, after, places);
    lemma_over_empties(t, cols, of, inner, after, places);
    assert(inner.by@ == of.by@) by {
        reveal(split_so);
    }
    let bare = choose|bare: Flow| #[trigger]
        stats_command(t, inner.by@, inner.gives@, before, bare) && mid.cols == bare.cols
            && mid.series == bare.series && alike_rows(mid.rows, bare.rows, titles(t, inner.by@));
    assert(mid.cols == stats_cols(t, cols, inner));
    assert(tidy_flow(mid));
    assert(tidy_flow(end)) by {
        reveal(split_read);
        lemma_over_tidy(t, cols, inner, after, flags, mid, end);
    }
    let groups = lemma_command_groups(t, cols, of.by@, inner.gives@, before, bare);
    let rows = lemma_table_over(
        t,
        cols,
        of,
        inner,
        after,
        places,
        flags,
        before.rows,
        groups,
        bare.rows,
        mid.rows,
    );
    let to = Flow { cols: stats_cols(t, cols, of), rows, series: false };
    assert(stats_groups(t, cols, before.rows, of.by@, of.gives@, groups)) by {
        reveal(stats_groups);
    }
    lemma_groups_command(t, cols, of.by@, of.gives@, groups, before, to);
    lemma_types_all(t, cols, of, inner, after, places, flags);
    lemma_cols_over(t, cols, of, inner, after, places, flags);
    assert(over_alike(end, to, titles(t, of.by@)));
}

/// The columns after the fields are apart where those before them are.
proof fn lemma_named_after(t: Told, cols: Columns, fields: Seq<Field>, flags: Seq<bool>, k: nat)
    requires
        named_apart(cols),
    ensures
        named_apart(cols_at(t, cols, fields, flags, k)),
        forall|name: Text|
            cols.known.contains_key(name) ==> #[trigger] cols_at(
                t,
                cols,
                fields,
                flags,
                k,
            ).known.contains_key(name),
    decreases k,
{
    if !(k == 0 || k > fields.len() || k > flags.len()) {
        lemma_named_after(t, cols, fields, flags, (k - 1) as nat);
        let before = cols_at(t, cols, fields, flags, (k - 1) as nat);
        assert forall|name: Text| cols.known.contains_key(name) implies #[trigger] cols_at(
            t,
            cols,
            fields,
            flags,
            k,
        ).known.contains_key(name) by {
            assert(before.known.contains_key(name));
        }
    }
}

/// The rows after the `EVAL` are tidy.
#[verifier::spinoff_prover]
proof fn lemma_over_tidy(
    t: Told,
    cols: Columns,
    inner: Stats,
    after: Seq<Field>,
    flags: Seq<bool>,
    mid: Flow,
    end: Flow,
)
    requires
        apart_names(t, after),
        flags.len() == after.len(),
        mid.cols == stats_cols(t, cols, inner),
        tidy_flow(mid),
        plain_after(t, mid.cols, after, flags, mid.rows),
        end.cols == cols_at(t, mid.cols, after, flags, after.len()),
        end.rows == rows_at(t, mid.cols, after, flags, after.len(), mid.rows),
    ensures
        tidy_flow(end),
{
    hide(stats_cols);
    lemma_stats_apart(t, cols, inner);
    lemma_named_apart(mid.cols);
    lemma_named_after(t, mid.cols, after, flags, after.len());
    lemma_named_apart(end.cols);
    lemma_cols_after(t, mid.cols, after, flags, after.len());
    lemma_rows_count(t, mid.cols, after, flags, mid.rows, after.len());
    assert(plain_rows(rows_at(t, mid.cols, after, flags, after.len(), mid.rows)));
    assert forall|i: int| 0 <= i < end.rows.len() implies tidy_row(
        end.cols,
        (#[trigger] end.rows[i]).row,
    ) by {
        assert(tidy_row(mid.cols, mid.rows[i].row));
        lemma_rows_after(t, mid.cols, after, flags, mid.rows, after.len(), i);
        assert(unmarked(end.rows[i].row)) by {
            lemma_unmarked_names();
            assert forall|c: Text| marked(c) implies #[trigger] value_at(
                end.rows[i].row,
                c,
            ) is Missing by {
                assert forall|l: int| 0 <= l < after.len() implies doubled(
                    named_by(t, #[trigger] after[l]),
                ) != c by {}
            }
        }
        assert forall|name: Text|
            !known_to(end.cols, name) || stored(end.cols, name) != doubled(name) implies value_at(
            end.rows[i].row,
            #[trigger] doubled(name),
        ) is Missing by {
            assert(!known_to(mid.cols, name));
            assert forall|l: int| 0 <= l < after.len() implies doubled(
                named_by(t, #[trigger] after[l]),
            ) != doubled(name) by {
                lemma_doubled_one(named_by(t, after[l]), name);
            }
        }
    }
}

/// What gives the rows of a computed `STATS` is tidy.
pub(super) proof fn lemma_over_made_tidy(
    j: Json,
    h: How,
    cols: Columns,
    inner: Stats,
    after: Seq<Field>,
    flags: Seq<bool>,
    of: Stats,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(
            j,
            h,
            cols_at(h.t, stats_cols(h.t, cols, inner), after, flags, after.len()),
            false,
            then(may, over_step(h.t, of)),
        ),
    ensures
        tidy(j, h, cols_at(h.t, stats_cols(h.t, cols, inner), after, flags, after.len())),
{
    hide(stats_cols);
    let end = cols_at(h.t, stats_cols(h.t, cols, inner), after, flags, after.len());
    lemma_stats_apart(h.t, cols, inner);
    lemma_named_after(h.t, stats_cols(h.t, cols, inner), after, flags, after.len());
    lemma_named_apart(end);
    let all = then(may, over_step(h.t, of));
    assert forall|f: Flow| #[trigger] all(f) && f.cols == end implies tidy_flow(f) by {
        let before = choose|before: Flow| #[trigger] may(before) && over_step(h.t, of)(before, f);
        assert(over_step(h.t, of)(before, f));
    }
    lemma_tidy_given(j, h, end, false, all);
}

/// The types of the computed fields.
proof fn lemma_types_all(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
)
    requires
        split_read(t, of, inner, after, places),
        flags.len() == after.len(),
        forall|i: int|
            0 <= i < of.gives@.len() ==> spine_ok(
                t,
                super::stats_proof::rows_cols(t, cols, of),
                of.by@,
                (#[trigger] of.gives@[i]).value,
            ),
    ensures
        forall|k: int|
            0 <= k < after.len() ==> type_of(
                cols_at(t, stats_cols(t, cols, inner), after, flags, k as nat),
                (#[trigger] after[k]).value,
            ) == over_type(super::stats_proof::rows_cols(t, cols, of), of.gives@[places[k]].value),
{
    hide(spined);
    hide(spine_ok);
    hide(stats_cols);
    assert forall|k: int| 0 <= k < after.len() implies type_of(
        cols_at(t, stats_cols(t, cols, inner), after, flags, k as nat),
        (#[trigger] after[k]).value,
    ) == over_type(super::stats_proof::rows_cols(t, cols, of), of.gives@[places[k]].value) by {
        assert(title(t, of.gives@[places[k]]) is Some);
        lemma_types_over(t, cols, of, inner, after, places, flags, k);
    }
}

// The plans -------------------------------------------------------------------------
/// What a plan may give, with the columns that it has.
pub(super) open spec fn known_may(may: spec_fn(Flow) -> bool, cols: Columns) -> spec_fn(
    Flow,
) -> bool {
    |f: Flow| may(f) && f.cols == cols
}

/// A plan gives no other columns.
pub(super) proof fn lemma_known_may(
    j: Json,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(j, h, cols, series, may),
    ensures
        gives(j, h, cols, series, known_may(may, cols)),
{
    reveal(gives);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        known_may(may, cols),
    ) by {
        assert(gives_so(p, h, w, at, cols, series, may));
    }
}

/// What the theorem takes of the `STATS`, of the one way that its fields are split.
pub(super) proof fn lemma_over_ready(
    j: Json,
    h: How,
    cols: Columns,
    of: Stats,
    wide: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    may: spec_fn(Flow) -> bool,
)
    requires
        widened(h.t.text, of, wide),
        split_so(h.t.text, wide, inner, after, places),
        over_ready(h.t, cols, of),
        apart_values(inner.gives@),
        covers_over(j, h, cols, of, may),
    ensures
        wide_ready(h.t, cols, wide, inner),
        stats_ready(h.t, cols, inner),
        quiet_keys(h.t, cols, inner),
        covers_split(j, h, cols, inner, after, may),
{
    hide(spined);
    hide(spine_ok);
    hide(stats_ready);
    hide(parts_ready);
    hide(each_once);
    let t = h.t;
    let kc = super::stats_proof::rows_cols(t, cols, of);
    lemma_parts_alone(t, cols, of, wide, inner, after, places);
    assert(super::stats_proof::rows_cols(t, cols, wide) == kc);
    assert forall|i: int| 0 <= i < wide.gives@.len() implies spine_ok(
        t,
        kc,
        wide.by@,
        (#[trigger] wide.gives@[i]).value,
    ) by {
        if i < of.gives@.len() {
            assert(wide.gives@[i] == of.gives@[i]);
        } else {
            assert(is_helper(t.text, of, wide.gives@, i));
            lemma_helper_ok(t, cols, wide, inner, after, places, i);
        }
    }
}

/// An aggregate alone is no key that is written.
proof fn lemma_helper_ok(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    i: int,
)
    requires
        split_so(t.text, of, inner, after, places),
        stats_ready(t, cols, inner),
        0 <= i < of.gives@.len(),
        is_aggregate_call(of.gives@[i].value),
    ensures
        spine_ok(t, super::stats_proof::rows_cols(t, cols, of), of.by@, of.gives@[i].value),
{
    reveal(split_so);
    let e = of.gives@[i].value;
    let j = if places.contains(i) {
        let k = choose|k: int| 0 <= k < places.len() && places[k] == i;
        assert(0 <= places[k] < of.gives@.len());
        let n = match after[k].value.says {
            Says::Name(Some(n)) => n@,
            _ => arbitrary(),
        };
        assert(leaf_at(t.text, inner.gives@, places, i)(n, e));
        choose|j: int| #[trigger] leaf_from(t.text, inner.gives@, places, i, j, n, e)
    } else {
        assert(named(t.text, inner.gives@[i]) == named(t.text, of.gives@[i]));
        i
    };
    assert(super::stats_proof::field_ready(t, cols, inner, inner.gives@[j]));
}

/// What a plan may give, said of fewer things.
proof fn lemma_gives_weaker(
    j: Json,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    more: spec_fn(Flow) -> bool,
)
    requires
        gives(j, h, cols, series, may),
        forall|f: Flow| #[trigger] may(f) ==> more(f),
    ensures
        gives(j, h, cols, series, more),
{
    reveal(gives);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        more,
    ) by {
        assert(gives_so(p, h, w, at, cols, series, may));
    }
}

/// The tables that the aggregates give.
pub(super) open spec fn over_mids(
    may: spec_fn(Flow) -> bool,
    t: Told,
    cols: Columns,
    inner: Stats,
) -> spec_fn(Flow) -> bool {
    then(known_may(may, cols), stats_step(t, inner))
}

/// What the `EVAL` asks of the plan of the aggregates.
pub(super) proof fn lemma_over_covers(
    j: Json,
    h: How,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    may: spec_fn(Flow) -> bool,
)
    requires
        split_so(h.t.text, of, inner, after, places),
        covers_split(j, h, cols, inner, after, may),
    ensures
        any_static(h.t, stats_cols(h.t, cols, inner), after),
        forall|f: Flow| #[trigger]
            over_mids(may, h.t, cols, inner)(f) ==> any_asks(h.t, f.cols, after, f.rows),
        super::evaluated_proof::all_values_proved(after),
        super::stages::all_titled(h.t, after),
{
    assert forall|f: Flow| #[trigger] over_mids(may, h.t, cols, inner)(f) implies any_asks(
        h.t,
        f.cols,
        after,
        f.rows,
    ) by {
        assert(then(may, stats_step(h.t, inner))(f));
    }
    let flags = Seq::new(after.len(), |k: int| false);
    assert(eval_static(h.t, stats_cols(h.t, cols, inner), after, flags));
    assert forall|k: int| 0 <= k < after.len() implies super::fits::proved(
        (#[trigger] after[k]).value,
    ) && title(h.t, after[k]) is Some by {
        let n = k as nat;
        assert(field_static(
            cols_at(h.t, stats_cols(h.t, cols, inner), after, flags, n),
            after[n as int].value,
        ));
        reveal(split_so);
        assert(0 <= places[k] < of.gives@.len());
        assert(title(h.t, after[k]) == named(h.t.text, after[k]));
    }
}

/// The columns after the aggregates and the `EVAL` are those of the `STATS`, but for what
/// is said of lists.
pub(super) proof fn lemma_over_cols(
    t: Told,
    cols: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
)
    requires
        split_so(t.text, of, inner, after, places),
        wide_ready(t, cols, of, inner),
        flags_fit(t, stats_cols(t, cols, inner), after, flags),
    ensures
        alike_cols(
            cols_at(t, stats_cols(t, cols, inner), after, flags, after.len()),
            stats_cols(t, cols, of),
        ),
        singles_bounded(
            t,
            cols,
            of,
            cols_at(t, stats_cols(t, cols, inner), after, flags, after.len()),
        ),
{
    hide(spined);
    hide(spine_ok);
    hide(stats_cols);
    hide(alike_cols);
    hide(split_read);
    hide(stats_ready);
    lemma_split_read(t, cols, of, inner, after, places);
    lemma_types_all(t, cols, of, inner, after, places, flags);
    lemma_cols_over(t, cols, of, inner, after, places, flags);
    lemma_bounded_over(t, cols, of, inner, after, places, flags);
}

/// From the plan of the aggregates and the `EVAL` after it to the `STATS` that is both.
pub(super) proof fn lemma_over_gives(
    j: Json,
    last: Json,
    h: How,
    h1: How,
    cols: Columns,
    end: Columns,
    of: Stats,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    flags: Seq<bool>,
    may: spec_fn(Flow) -> bool,
    between: How,
    mid_cols: Columns,
)
    requires
        h1.t == h.t,
        split_so(h.t.text, of, inner, after, places),
        wide_ready(h.t, cols, of, inner),
        covers_split(j, h, cols, inner, after, may),
        flags_fit(h.t, stats_cols(h.t, cols, inner), after, flags),
        gives(
            last,
            h1,
            end,
            false,
            chained(
                well(between, mid_cols, after, over_mids(may, h.t, cols, inner)),
                h.t,
                after,
                flags,
                after.len(),
            ),
        ),
    ensures
        gives(last, h1, end, false, then(may, over_step(h.t, of))),
{
    let t = h.t;
    let known = known_may(may, cols);
    let first = well(between, mid_cols, after, over_mids(may, t, cols, inner));
    let all = chained(first, t, after, flags, after.len());
    assert forall|f: Flow| #[trigger] all(f) implies then(may, over_step(t, of))(f) by {
        let mid = lemma_chained(first, t, after, flags, after.len(), f);
        assert(over_mids(may, t, cols, inner)(mid));
        let before = choose|before: Flow| #[trigger]
            known(before) && stats_step(t, inner)(before, mid);
        assert(then(may, stats_step(t, inner))(mid));
        assert(plain_after(t, mid.cols, after, flags, mid.rows));
        lemma_over(t, cols, of, inner, after, places, flags, before, mid, f);
    }
    lemma_gives_weaker(last, h1, end, false, all, then(may, over_step(t, of)));
}

} // verus!
