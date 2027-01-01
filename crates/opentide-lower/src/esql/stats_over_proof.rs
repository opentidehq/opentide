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
    flat_row, known_to, lemma_doubled_one, lemma_flat_reads, lemma_unmarked_names, tidy, tidy_row,
    unmarked,
};
use super::evaluated_proof::{
    chained, cols_at, eval_static, field_cols, field_row, field_static, named_by, rows_at,
};
use super::flags_proof::{any_asks, any_static, flags_fit, well};
use super::meaning::{
    self, Asked, Columns, call_single, called, chain_type, chain_value, is_value_argument, read,
    source_at, stored, type_of, value, written, written_whole,
};
use super::staged::{How, gives, gives_so, is_read, then};
use super::stages::{
    Flow, Told, asked, call_is, empties, field_is, given_columns, group_values, has_aggregate,
    is_aggregate_call, key_written, keyed_row, may_empty, maybe_over_constant, over_args,
    over_chain, over_chain_type, over_constant, over_single, over_type, over_types, over_value,
    plain_literal, put, put_all, stats_command, stats_groups, title, titles, within as part_of,
};
use super::stats_proof::tidied::{lemma_named_apart, lemma_stats_apart, named_apart};
use super::stats_proof::{
    alike_rows, bared, call_in, is_key, names_differ, names_once, rendered, stats_cols,
    stats_ready, stats_step,
};
use super::stats_whole::{covers_stats, quiet_keys};
use super::value::{Ty, doubled};
use crate::made::says_plan;

verus! {

// What is split --------------------------------------------------------------------
/// The functions that may stand around an aggregate, each of which reads its first argument
/// and constants after it.
pub(super) open spec fn around(name: Text) -> bool {
    ||| name == "mv_slice"@ || name == "mv_dedupe"@ || name == "mv_sum"@ || name == "mv_count"@
    ||| name == "mv_avg"@ || name == "mv_concat"@ || name == "round"@ || name == "ceil"@
    ||| name == "floor"@ || name == "abs"@
}

/// Whether an expression is an aggregate, or computes with one alone: a call of [`around`] or
/// a chain whose first part is so and whose other parts are literals.
pub(super) open spec fn has_spine(e: Expr) -> bool
    decreases e,
{
    is_aggregate_call(e) || match e.says {
        Says::Call(c) => {
            &&& c.kind is Scalar && around(c.name@)
            &&& c.args@.len() > 0 && has_spine(c.args@[0])
            &&& forall|i: int| 1 <= i < c.args@.len() ==> plain_literal(#[trigger] c.args@[i])
        },
        Says::Chain(first, rest) => {
            &&& has_spine(*first)
            &&& forall|i: int| 0 <= i < rest@.len() ==> plain_literal((#[trigger] rest@[i]).1)
        },
        _ => false,
    }
}

/// A chain with another part than a literal after its first has none.
pub(super) proof fn lemma_no_spine(e: Expr, i: int)
    requires
        e.says matches Says::Chain(_, rest) && 0 <= i < rest@.len() && !plain_literal(rest@[i].1),
    ensures
        !has_spine(e),
{
}

/// Whether `call` is the aggregate of an expression, and `to` the expression with a column of
/// this name in its place.
pub(super) open spec fn spined(e: Expr, name: Text, call: Expr, to: Expr) -> bool
    decreases e,
{
    if is_aggregate_call(e) {
        call == e && (to.says matches Says::Name(Some(n)) && n@ == name)
    } else {
        match e.says {
            Says::Call(c) => to.says matches Says::Call(d) && {
                &&& c.kind is Scalar && around(c.name@)
                &&& d.name@ == c.name@ && d.kind == c.kind
                &&& 0 < c.args@.len() == d.args@.len()
                &&& spined(c.args@[0], name, call, d.args@[0])
                &&& forall|i: int|
                    1 <= i < c.args@.len() ==> plain_literal(#[trigger] c.args@[i]) && d.args@[i]
                        == c.args@[i]
            },
            Says::Chain(first, rest) => to.says matches Says::Chain(start, more) && {
                &&& more@ == rest@
                &&& spined(*first, name, call, *start)
                &&& forall|i: int| 0 <= i < rest@.len() ==> plain_literal((#[trigger] rest@[i]).1)
            },
            _ => false,
        }
    }
}

/// The name of the column that a field makes, in a query of this text.
pub(super) open spec fn named(text: Text, f: Field) -> Option<Text> {
    match f.name {
        opentide_esql::reading::Title::Name(n) => Some(n@),
        opentide_esql::reading::Title::Text => Some(source_at(text, f.at)),
        opentide_esql::reading::Title::Parameter => None,
    }
}

/// Whether a field is that of an aggregate alone, and another computes of its column what the
/// field of the query does.
pub(super) open spec fn field_split(text: Text, f: Field, alone: Field, then: Field) -> bool {
    named(text, f) matches Some(name) && named(text, then) == Some(name) && spined(
        f.value,
        name,
        alone.value,
        then.value,
    )
}

/// Whether the first `n` fields are split: `alone` has the aggregates, and `after` the fields
/// computed of them, those at `places`.
pub(super) open spec fn split_upto(
    text: Text,
    of: Seq<Field>,
    alone: Seq<Field>,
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
        )
    &&& forall|i: int|
        0 <= i < n ==> {
            &&& named(text, #[trigger] alone[i]) == named(text, of[i])
            &&& alone[i].only == of[i].only && alone[i].is_filter == of[i].is_filter
            &&& alone[i].value == of[i].value || places.contains(i)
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
    &&& split_upto(text, of.gives@, inner.gives@, after, places, of.gives@.len() as int)
}

/// One field more.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_split_more(
    text: Text,
    of: Seq<Field>,
    held: Seq<Field>,
    alone: Seq<Field>,
    computed: Seq<Field>,
    after: Seq<Field>,
    at: Seq<int>,
    places: Seq<int>,
    n: int,
)
    requires
        0 <= n < of.len(),
        split_upto(text, of, held, computed, at, n),
        alone.len() == n + 1,
        alone.drop_last() == held,
        named(text, alone[n]) == named(text, of[n]),
        alone[n].only == of[n].only,
        alone[n].is_filter == of[n].is_filter,
        after == computed && places == at && alone[n].value == of[n].value || after.len()
            == computed.len() + 1 && after.drop_last() == computed && places == at.push(n)
            && field_split(text, of[n], alone[n], after.last()),
    ensures
        split_upto(text, of, alone, after, places, n + 1),
{
    assert forall|i: int| 0 <= i < n implies alone[i] == #[trigger] held[i] by {
        assert(alone.drop_last()[i] == alone[i]);
    }
    assert forall|k: int| 0 <= k < places.len() implies 0 <= #[trigger] places[k] < n + 1
        && field_split(text, of[places[k]], alone[places[k]], after[k]) by {
        if k < at.len() {
            assert(places[k] == at[k]);
            assert(held[at[k]] == alone[at[k]]);
            if after != computed {
                assert(after.drop_last()[k] == after[k]);
            }
        }
    }
    assert forall|i: int| 0 <= i < n + 1 implies {
        &&& named(text, #[trigger] alone[i]) == named(text, of[i])
        &&& alone[i].only == of[i].only && alone[i].is_filter == of[i].is_filter
        &&& alone[i].value == of[i].value || places.contains(i)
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

/// A query of this text.
pub(super) open spec fn told_of(text: Text) -> Told {
    Told { text, ..arbitrary::<Told>() }
}

// What is proved -------------------------------------------------------------------
/// What the proof asks of the parts around an aggregate: none is written as a key, and none
/// divides the column of an aggregate itself where only the mapping says its type.
pub(super) open spec fn spine_ok(t: Told, cols: Columns, by: Seq<Field>, e: Expr) -> bool
    decreases e,
{
    &&& key_written(t, by, e) is None
    &&& !is_aggregate_call(e) ==> match e.says {
        Says::Call(c) => {
            &&& c.args@.len() > 0 && spine_ok(t, cols, by, c.args@[0])
            &&& forall|i: int|
                1 <= i < c.args@.len() ==> key_written(t, by, #[trigger] c.args@[i]) is None
        },
        Says::Chain(first, rest) => {
            &&& spine_ok(t, cols, by, *first)
            &&& is_aggregate_call(*first) ==> !(over_type(cols, *first) is Unknown)
            &&& forall|i: int|
                0 <= i < rest@.len() ==> key_written(t, by, (#[trigger] rest@[i]).1) is None
                    && !meaning::written_unsigned(rest@[i].1)
        },
        _ => true,
    }
}

/// The `STATS` that are proved to be an aggregate for each field and then an `EVAL`: each field
/// has a spine, and the aggregates alone are a `STATS` that is proved.
pub(super) open spec fn over_ready(t: Told, cols: Columns, of: Stats) -> bool {
    &&& exists|i: int|
        0 <= i < of.gives@.len() && !is_aggregate_call((#[trigger] of.gives@[i]).value)
    &&& forall|i: int|
        0 <= i < of.gives@.len() ==> {
            &&& title(t, #[trigger] of.gives@[i]) is Some
            &&& has_spine(of.gives@[i].value)
            &&& spine_ok(t, super::stats_proof::rows_cols(t, cols, of), of.by@, of.gives@[i].value)
        }
    &&& forall|inner: Stats, after: Seq<Field>, places: Seq<int>| #[trigger]
        split_so(t.text, of, inner, after, places) ==> stats_ready(t, cols, inner) && quiet_keys(
            t,
            cols,
            inner,
        )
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
    forall|inner: Stats, after: Seq<Field>, places: Seq<int>| #[trigger]
        split_so(h.t.text, of, inner, after, places) ==> {
            &&& covers_stats(j, h, cols, inner)
            &&& any_static(h.t, stats_cols(h.t, cols, inner), after)
            &&& forall|mid: Flow| #[trigger]
                then(may, stats_step(h.t, inner))(mid) ==> any_asks(h.t, mid.cols, after, mid.rows)
                    && any_plain(h.t, mid.cols, after, mid.rows)
        }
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

/// What computes of an aggregate's column is one value only where the field may be.
proof fn lemma_spine_single(cols: Columns, kc: Columns, e: Expr, name: Text, call: Expr, to: Expr)
    requires
        spined(e, name, call, to),
        cols.known.contains_key(name),
        cols.known[name].single == over_single(kc, call),
        meaning::single(cols, to),
    ensures
        may_be_single(kc, e),
    decreases e,
{
    if !is_aggregate_call(e) {
        if let Says::Call(c) = e.says {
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
                if passes_single(c.name@) {
                    lemma_first_single(cols, to, n);
                    letters!["case" "coalesce" "to_string" "to_text" "to_version" "to_long"
                        "to_integer" "to_unsigned_long" "to_double" "to_boolean" "to_ip"
                        "to_datetime" "to_date_nanos" "to_lower" "to_upper"];
                    lemma_spine_single(cols, kc, c.args@[0], name, call, d.args@[0]);
                }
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
                lemma_cols_after(t, c, after, flags, k as nat);
                assert forall|l: int| 0 <= l < k implies named_by(t, #[trigger] after[l])
                    != name by {
                    assert(named_by(t, after[l]) != named_by(t, after[k]));
                }
                assert(at.known.contains_key(name) == c.known.contains_key(name));
                assert(spined(
                    of.gives@[places[k]].value,
                    named_by(t, after[k]),
                    inner.gives@[places[k]].value,
                    after[k].value,
                ));
                lemma_spine_single(
                    at,
                    kc,
                    of.gives@[i].value,
                    name,
                    inner.gives@[i].value,
                    after[k].value,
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

/// The first part of a chain.
spec fn first_in(of: Expr) -> Expr {
    match of.says {
        Says::Chain(first, _) => *first,
        _ => arbitrary(),
    }
}

/// The parts of a chain after the first.
spec fn rest_in(of: Expr) -> Seq<(opentide_esql::reading::Sign, Expr)> {
    match of.says {
        Says::Chain(_, rest) => rest@,
        _ => arbitrary(),
    }
}

// The expression around an aggregate ----------------------------------------------------
/// A call of [`around`] of the same values gives the same whatever row and columns it stands
/// on, and whatever its first argument is written as.
#[verifier::spinoff_prover]
proof fn lemma_called_alike(
    q: Asked,
    r: Asked,
    c: Call,
    d: Call,
    args: Seq<Value>,
    types: Seq<Ty>,
    ids: Seq<Text>,
    others: Seq<Text>,
)
    requires
        around(c.name@),
        d.name@ == c.name@,
        d.kind == c.kind,
        c.args@.len() == d.args@.len(),
        args.len() == c.args@.len(),
        forall|i: int| 1 <= i < c.args@.len() ==> d.args@[i] == #[trigger] c.args@[i],
        q.env == r.env && q.own == r.own && q.now == r.now,
    ensures
        called(q, c, args, types, ids) == called(r, d, args, types, others),
{
    reveal(called);
    letters!["mv_slice" "mv_dedupe" "mv_sum" "mv_count" "mv_avg" "mv_concat" "round" "ceil" "floor"
        "abs" "mv_min" "mv_max"];
    assert(written(c, 1) == written(d, 1));
    assert(written(c, 2) == written(d, 2));
    assert(written_whole(c, 1) == written_whole(d, 1));
    assert(written_whole(c, 2) == written_whole(d, 2));
    lemma_no_other(c.name@);
    assert(c.args@.len() < 3 ==> args.len() < 3);
}

/// A name of [`around`] is no other function that `called` tells from the rest.
proof fn lemma_no_other(name: Text)
    requires
        around(name),
    ensures
        name != "mv_min"@ && name != "mv_max"@ && name != "coalesce"@ && !meaning::clamps(name),
        name != "log"@ && name != "greatest"@ && name != "least"@ && name != "substring"@,
        name != "locate"@ && name != "replace"@ && name != "hash"@ && name != "field_extract"@,
        name != "date_diff"@ && name != "date_extract"@ && name != "date_format"@,
        name != "date_parse"@ && name != "date_trunc"@ && name != "bucket"@ && name != "tbucket"@,
        name != "day_name"@ && name != "month_name"@ && name != "mv_union"@ && name != "mv_sort"@,
        name != "to_dateperiod"@ && name != "to_timeduration"@ && name != "case"@,
        name != "to_unsigned_long"@,
        !meaning::is_full_text(name),
        name.len() > 0 && name[0] != '?',
{
    letters!["mv_slice" "mv_dedupe" "mv_sum" "mv_count" "mv_avg" "mv_concat" "round" "ceil" "floor"
        "abs" "mv_min" "mv_max" "coalesce" "clamp" "clamp_max" "clamp_min" "log" "greatest" "least"
        "substring" "locate" "replace" "hash" "field_extract" "date_diff" "date_extract"
        "date_format" "date_parse" "date_trunc" "bucket" "tbucket" "day_name" "month_name"
        "mv_union" "mv_sort" "to_dateperiod" "to_timeduration" "to_unsigned_long" "case" "match" "match_phrase" "kql"
        "qstr"];
    let all = seq![
        "mv_slice"@,
        "mv_dedupe"@,
        "mv_sum"@,
        "mv_count"@,
        "mv_avg"@,
        "mv_concat"@,
        "round"@,
        "ceil"@,
        "floor"@,
        "abs"@,
    ];
    assert(name[0] == 'm' || name[0] == 'r' || name[0] == 'c' || name[0] == 'f' || name[0] == 'a');
    assert(name[0] == 'c' ==> name.len() == 4 && name[1] == 'e');
    assert(name[0] == 'f' ==> name[1] == 'l');
    assert(name[0] == 'r' ==> name[1] == 'o');
    assert(name[0] == 'm' ==> name[1] == 'v' && name[3] != 'm');
    assert(name[0] == 'm' ==> name[3] != 'u' && (name[3] == 's' ==> name[4] != 'o'));
}

/// A literal is worth the same on every row.
#[verifier::spinoff_prover]
proof fn lemma_literal(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    r: Asked,
)
    requires
        plain_literal(e),
        key_written(t, by, e) is None,
    ensures
        over_value(t, cols, row, by, said, e) == value(r, e),
        over_type(cols, e) == type_of(r.cols, e),
        !has_aggregate(e),
{
    assert(!has_aggregate(e)) by {
        assert forall|a: Expr| #[trigger] part_of(a, e) implies !is_aggregate_call(a) by {
            assert(a == e);
        }
    }
}

/// The expression of the query over what its aggregate gives is the one that reads the column
/// of the aggregate.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_spine(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    name: Text,
    call: Expr,
    to: Expr,
    r: Asked,
)
    requires
        spined(e, name, call, to),
        spine_ok(t, cols, by, e),
        r.env == t.env && r.own == t.own && r.now == t.now,
        read(r, name) == said(call),
        r.cols.known.contains_key(name),
        r.cols.known[name].ty == over_type(cols, call),
    ensures
        over_value(t, cols, key_row, by, said, e) == value(r, to),
        over_type(cols, e) == type_of(r.cols, to),
        part_of(call, e) && is_aggregate_call(call),
        is_aggregate_call(e) || !(to.says is Name),
        !meaning::written_unsigned(to),
        has_aggregate(e) && is_value_argument(to),
    decreases e,
{
    let q = asked(t, cols, key_row);
    if is_aggregate_call(e) {
        assert(part_of(call, e));
    } else {
        match e.says {
            Says::Call(c) => {
                let d = call_in(to);
                lemma_spine(t, cols, by, key_row, said, c.args@[0], name, call, d.args@[0], r);
                lemma_spine_call(t, cols, by, key_row, said, e, to, r);
                assert(part_of(call, e)) by {
                    assert(part_of(call, c.args@[0]));
                }
            },
            Says::Chain(first, rest) => {
                let start = first_in(to);
                lemma_spine(t, cols, by, key_row, said, *first, name, call, start, r);
                assert(part_of(call, e));
                lemma_spine_chain(t, cols, by, key_row, said, e, to, r);
            },
            _ => {},
        }
    }
}

/// The same of a call, once it is so of its first argument.
#[verifier::spinoff_prover]
proof fn lemma_spine_call(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
)
    requires
        r.env == t.env && r.own == t.own && r.now == t.now,
        key_written(t, by, e) is None,
        has_aggregate(call_in(e).args@[0]),
        is_value_argument(call_in(to).args@[0]),
        e.says matches Says::Call(c) && to.says matches Says::Call(d) && {
            &&& c.kind is Scalar && around(c.name@)
            &&& d.name@ == c.name@ && d.kind == c.kind
            &&& 0 < c.args@.len() == d.args@.len()
            &&& over_value(t, cols, key_row, by, said, c.args@[0]) == value(r, d.args@[0])
            &&& over_type(cols, c.args@[0]) == type_of(r.cols, d.args@[0])
            &&& forall|i: int|
                1 <= i < c.args@.len() ==> plain_literal(#[trigger] c.args@[i]) && d.args@[i]
                    == c.args@[i] && key_written(t, by, c.args@[i]) is None
        },
    ensures
        over_value(t, cols, key_row, by, said, e) == value(r, to),
        over_type(cols, e) == type_of(r.cols, to),
        !meaning::written_unsigned(to),
{
    let q = asked(t, cols, key_row);
    let c = call_in(e);
    let d = call_in(to);
    let n = c.args@.len();
    lemma_has_aggregate(e);
    lemma_no_other(c.name@);
    lemma_call_args(t, cols, by, key_row, said, e, to, r, n);
    let args = over_args(t, cols, key_row, by, said, e, n);
    let types = over_types(cols, e, n);
    let given = meaning::argument_types(r, d);
    assert(types =~= given) by {
        assert forall|i: int| 0 <= i < types.len() implies types[i] == #[trigger] given[i] by {
            if i > 0 {
                assert(plain_literal(c.args@[i]));
            }
            assert(is_value_argument(d.args@[i]));
            assert(written(d, i) == Some(d.args@[i]));
        }
    }
    lemma_called_alike(
        q,
        r,
        c,
        d,
        args,
        types,
        meaning::argument_ids(q, c),
        meaning::argument_ids(r, d),
    );
    lemma_first_typed(types);
    assert(value(r, to) == meaning::call_value(r, to, meaning::values_to(r, to, n)));
}

/// An expression whose first part has an aggregate has one.
proof fn lemma_has_aggregate(e: Expr)
    requires
        match e.says {
            Says::Call(c) => c.args@.len() > 0 && has_aggregate(c.args@[0]),
            Says::Chain(first, _) => has_aggregate(*first),
            _ => false,
        },
    ensures
        has_aggregate(e),
{
    let first = match e.says {
        Says::Call(c) => c.args@[0],
        _ => first_in(e),
    };
    let a = choose|a: Expr| #[trigger] part_of(a, first) && is_aggregate_call(a);
    assert(part_of(a, e));
}

/// The same of a chain, once it is so of its first part.
#[verifier::spinoff_prover]
proof fn lemma_spine_chain(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
)
    requires
        r.env == t.env && r.own == t.own && r.now == t.now,
        key_written(t, by, e) is None,
        has_aggregate(first_in(e)),
        e.says matches Says::Chain(first, rest) && to.says matches Says::Chain(start, more) && {
            &&& more@ == rest@
            &&& over_value(t, cols, key_row, by, said, *first) == value(r, *start)
            &&& over_type(cols, *first) == type_of(r.cols, *start)
            &&& start.says is Name ==> !(over_type(cols, *first) is Unknown)
            &&& !meaning::written_unsigned(*start)
            &&& forall|i: int|
                0 <= i < rest@.len() ==> plain_literal((#[trigger] rest@[i]).1) && key_written(
                    t,
                    by,
                    rest@[i].1,
                ) is None && !meaning::written_unsigned(rest@[i].1)
        },
    ensures
        over_value(t, cols, key_row, by, said, e) == value(r, to),
        over_type(cols, e) == type_of(r.cols, to),
        !meaning::written_unsigned(to),
{
    lemma_has_aggregate(e);
    lemma_chain(t, cols, by, key_row, said, e, to, r, rest_in(e).len());
    assert(!meaning::written_unsigned(to));
}

/// The type of the first argument that has one, however it is said.
proof fn lemma_first_typed(types: Seq<Ty>)
    ensures
        super::stages::first_typed(types) == typed_first(types),
    decreases types.len(),
{
    let known = |t: Ty| !(t is Null);
    if types.len() > 0 {
        let rest = types.skip(1);
        lemma_first_typed(rest);
        assert(types =~= seq![types[0]] + rest);
        Seq::filter_distributes_over_add(seq![types[0]], rest, known);
        assert(seq![types[0]].filter(known) =~= if known(types[0]) {
            seq![types[0]]
        } else {
            Seq::empty()
        }) by {
            reveal_with_fuel(Seq::filter, 2);
            assert(seq![types[0]].drop_last() =~= Seq::empty());
        }
    } else {
        reveal(Seq::filter);
    }
}

/// The first type that is not that of a null, as a call takes it.
spec fn typed_first(types: Seq<Ty>) -> Ty {
    let known = types.filter(|t: Ty| !(t is Null));
    if known.len() == 0 {
        Ty::Null
    } else {
        known[0]
    }
}

/// The arguments of such a call.
#[verifier::spinoff_prover]
proof fn lemma_call_args(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
    n: nat,
)
    requires
        e.says matches Says::Call(c) && to.says matches Says::Call(d) && {
            &&& n <= c.args@.len() == d.args@.len()
            &&& c.args@.len() > 0
            &&& over_value(t, cols, key_row, by, said, c.args@[0]) == value(r, d.args@[0])
            &&& over_type(cols, c.args@[0]) == type_of(r.cols, d.args@[0])
            &&& forall|i: int|
                1 <= i < c.args@.len() ==> plain_literal(#[trigger] c.args@[i]) && d.args@[i]
                    == c.args@[i] && key_written(t, by, c.args@[i]) is None
        },
    ensures
        over_args(t, cols, key_row, by, said, e, n) == meaning::values_to(r, to, n),
        over_types(cols, e, n) == meaning::types_to(r.cols, to, n),
        over_types(cols, e, n).len() == n,
        over_args(t, cols, key_row, by, said, e, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] over_types(cols, e, n)[i] == type_of(
                r.cols,
                call_in(to).args@[i],
            ),
    decreases n,
{
    if n > 0 {
        let before = (n - 1) as nat;
        lemma_call_args(t, cols, by, key_row, said, e, to, r, before);
        let c = call_in(e);
        let d = call_in(to);
        let last = n - 1;
        if last > 0 {
            assert(plain_literal(c.args@[last]));
            lemma_literal(t, cols, by, key_row, said, c.args@[last], r);
        }
        assert(meaning::value_at(r, to, last) == value(r, d.args@[last]));
        assert(meaning::type_at(r.cols, to, last) == type_of(r.cols, d.args@[last]));
    }
}

/// The steps of a chain.
#[verifier::spinoff_prover]
proof fn lemma_chain(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
    n: nat,
)
    requires
        r.env == t.env && r.own == t.own && r.now == t.now,
        e.says matches Says::Chain(first, rest) && to.says matches Says::Chain(start, more) && {
            &&& more@ == rest@
            &&& n <= rest@.len()
            &&& over_value(t, cols, key_row, by, said, *first) == value(r, *start)
            &&& over_type(cols, *first) == type_of(r.cols, *start)
            &&& start.says is Name ==> !(over_type(cols, *first) is Unknown)
            &&& !meaning::written_unsigned(*start)
            &&& forall|i: int|
                0 <= i < rest@.len() ==> plain_literal((#[trigger] rest@[i]).1) && key_written(
                    t,
                    by,
                    rest@[i].1,
                ) is None && !meaning::written_unsigned(rest@[i].1)
        },
    ensures
        over_chain(t, cols, key_row, by, said, e, n) == chain_value(r, to, n),
        over_chain_type(cols, e, n) == chain_type(r.cols, to, n),
    decreases n,
{
    if n > 0 {
        let before = (n - 1) as nat;
        lemma_chain(t, cols, by, key_row, said, e, to, r, before);
        let rest = rest_in(e);
        let first = first_in(e);
        let start = first_in(to);
        assert(plain_literal(rest[n - 1].1));
        lemma_literal(t, cols, by, key_row, said, rest[n - 1].1, r);
        reveal(meaning::operate);
        assert(!meaning::unsigned_after(start, rest, n));
    }
}

/// The aggregates in an expression are those in the one aggregate that it computes with.
proof fn lemma_spine_parts(e: Expr, name: Text, call: Expr, to: Expr, a: Expr)
    requires
        spined(e, name, call, to),
        part_of(a, e),
        is_aggregate_call(a),
    ensures
        part_of(a, call),
    decreases e,
{
    if !is_aggregate_call(e) {
        match e.says {
            Says::Call(c) => {
                let i = choose|i: int| 0 <= i < c.args@.len() && part_of(a, #[trigger] c.args@[i]);
                if i == 0 {
                    lemma_spine_parts(c.args@[0], name, call, call_in(to).args@[0], a);
                } else {
                    assert(plain_literal(c.args@[i]));
                    assert(a == c.args@[i]);
                }
            },
            Says::Chain(first, rest) => {
                if part_of(a, *first) {
                    lemma_spine_parts(*first, name, call, first_in(to), a);
                } else {
                    let i = choose|i: int|
                        0 <= i < rest@.len() && part_of(a, (#[trigger] rest@[i]).1);
                    assert(plain_literal(rest@[i].1));
                    assert(a == rest@[i].1);
                }
            },
            _ => {},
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
            named_by(t, after[k]),
            inner.gives@[places[k]].value,
            after[k].value,
        )
    &&& forall|i: int|
        0 <= i < of.gives@.len() ==> {
            &&& title(t, #[trigger] of.gives@[i]) == Some(titles(t, of.gives@)[i])
            &&& title(t, inner.gives@[i]) == Some(titles(t, of.gives@)[i])
            &&& inner.gives@[i].only == of.gives@[i].only && inner.gives@[i].is_filter
                == of.gives@[i].is_filter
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
    ensures
        split_read(t, of, inner, after, places),
{
    reveal(split_so);
    let names = titles(t, of.gives@);
    assert(forall|f: Field| #[trigger] title(t, f) == named(t.text, f));
    assert forall|i: int| 0 <= i < of.gives@.len() implies title(t, #[trigger] of.gives@[i])
        == Some(names[i]) && title(t, inner.gives@[i]) == Some(names[i]) && is_aggregate_call(
        inner.gives@[i].value,
    ) && key_written(t, of.by@, inner.gives@[i].value) is None && !is_key(
        titles(t, of.by@),
        doubled(names[i]),
    ) by {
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
        named_by(t, after[k]),
        inner.gives@[places[k]].value,
        after[k].value,
    ) by {
        assert(field_split(t.text, of.gives@[places[k]], inner.gives@[places[k]], after[k]));
        assert(title(t, of.gives@[places[k]]) == Some(names[places[k]]));
        assert(title(t, after[k]) == named(t.text, after[k]));
    }
    assert forall|j: int, k: int| 0 <= j < k < after.len() implies named_by(t, #[trigger] after[j])
        != named_by(t, #[trigger] after[k]) by {
        assert(places[j] < places[k]);
        assert(names[places[j]] != names[places[k]]);
    }
}

/// What the fields computed of the aggregates of a group are worth.
spec fn turned(
    t: Told,
    cols: Columns,
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
    values: Seq<Value>,
    out: Seq<Value>,
) -> bool {
    &&& out.len() == values.len()
    &&& forall|i: int| 0 <= i < out.len() && !places.contains(i) ==> #[trigger] out[i] == values[i]
    &&& forall|k: int, r: Asked|
        #![trigger value(r, after[k].value)]
        0 <= k < places.len() && r.env == t.env && r.own == t.own && r.now == t.now && read(
            r,
            named_by(t, after[k]),
        ) == values[places[k]] && r.cols.known.contains_key(named_by(t, after[k]))
            && r.cols.known[named_by(t, after[k])].ty == over_type(
            cols,
            inner.gives@[places[k]].value,
        ) ==> out[places[k]] == value(r, after[k].value)
}

/// The value of one field of a group, of what the aggregate alone gives.
#[verifier::spinoff_prover]
proof fn lemma_field_over(
    t: Told,
    kc: Columns,
    by: Seq<Field>,
    f: Field,
    alone: Field,
    name: Text,
    to: Expr,
    members: Seq<Record>,
    key_row: Record,
    v: Value,
) -> (out: Value)
    requires
        spined(f.value, name, alone.value, to),
        f.only == alone.only,
        f.is_filter == alone.is_filter,
        spine_ok(t, kc, by, f.value),
        is_aggregate_call(alone.value),
        key_written(t, by, alone.value) is None,
        field_is(t, kc, by, alone, members, key_row, v),
    ensures
        field_is(t, kc, by, f, members, key_row, out),
        forall|r: Asked|
            #![trigger value(r, to)]
            r.env == t.env && r.own == t.own && r.now == t.now && read(r, name) == v
                && r.cols.known.contains_key(name) && r.cols.known[name].ty == over_type(
                kc,
                alone.value,
            ) ==> out == value(r, to),
{
    let read_rows = members.filter(
        |r: Record|
            match alone.only {
                Some(condition) => super::stages::reads_only(
                    asked(t, kc, r),
                    alone.is_filter,
                    condition,
                ),
                None => true,
            },
    );
    let said = choose|said: spec_fn(Expr) -> Value|
        {
            &&& forall|a: Expr|
                #![trigger said(a)]
                part_of(a, alone.value) && is_aggregate_call(a) ==> call_is(
                    t,
                    kc,
                    a,
                    read_rows,
                    said(a),
                )
            &&& v == #[trigger] over_value(t, kc, key_row, by, said, alone.value)
        };
    assert(v == said(alone.value));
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
        lemma_spine_parts(f.value, name, alone.value, to, a);
    }
    assert forall|r: Asked|
        #![trigger value(r, to)]
        r.env == t.env && r.own == t.own && r.now == t.now && read(r, name) == v
            && r.cols.known.contains_key(name) && r.cols.known[name].ty == over_type(
            kc,
            alone.value,
        ) implies out == value(r, to) by {
        lemma_spine(t, kc, by, key_row, said, f.value, name, alone.value, to, r);
    }
    out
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
                0 <= k < places.len() && places[k] < n && r.env == t.env && r.own == t.own && r.now
                    == t.now && read(r, named_by(t, after[k])) == values[places[k]]
                    && r.cols.known.contains_key(named_by(t, after[k])) && r.cols.known[named_by(
                    t,
                    after[k],
                )].ty == over_type(kc, inner.gives@[places[k]].value) ==> out[places[k]] == value(
                    r,
                    after[k].value,
                )
        }),
    decreases n,
{
    hide(field_is);
    hide(spined);
    hide(spine_ok);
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
        assert(field_is(t, kc, of.by@, inner.gives@[i], members, key_row, values[i]));
        assert(title(t, of.gives@[i]) is Some);
        let out = if places.contains(i) {
            let k = choose|k: int| 0 <= k < places.len() && places[k] == i;
            lemma_field_over(
                t,
                kc,
                of.by@,
                of.gives@[i],
                inner.gives@[i],
                named_by(t, after[k]),
                after[k].value,
                members,
                key_row,
                values[i],
            )
        } else {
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
            0 <= k < places.len() && places[k] < n && r.env == t.env && r.own == t.own && r.now
                == t.now && read(r, named_by(t, after[k])) == values[places[k]]
                && r.cols.known.contains_key(named_by(t, after[k])) && r.cols.known[named_by(
                t,
                after[k],
            )].ty == over_type(kc, inner.gives@[places[k]].value) implies all[places[k]] == value(
            r,
            after[k].value,
        ) by {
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

/// What a computed field reads of a row before its `EVAL`: what the group gives of its
/// aggregate.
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
        ({
            let c = stats_cols(t, cols, inner);
            let r = asked(
                t,
                cols_at(t, c, after, flags, k as nat),
                rows_at(t, c, after, flags, k as nat, rows)[j].row,
            );
            let name = named_by(t, after[k]);
            &&& read(r, name) == values[places[k]]
            &&& r.cols.known.contains_key(name)
            &&& r.cols.known[name].ty == over_type(
                super::stats_proof::rows_cols(t, cols, of),
                inner.gives@[places[k]].value,
            )
        }),
{
    hide(spined);
    hide(stats_cols);
    let names = titles(t, of.gives@);
    let by = titles(t, of.by@);
    let c = stats_cols(t, cols, inner);
    let i = places[k];
    let name = named_by(t, after[k]);
    let own = doubled(name);
    assert(name == names[i]);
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
    assert forall|l: int| 0 <= l < k implies doubled(named_by(t, #[trigger] after[l])) != own
        && named_by(t, after[l]) != name by {
        assert(named_by(t, after[l]) != named_by(t, after[k]));
        lemma_doubled_one(named_by(t, after[l]), name);
    }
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
            lemma_reads_value(
                t,
                cols,
                of,
                inner,
                after,
                places,
                flags,
                rows,
                j,
                key_row,
                values,
                k,
            );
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
    assert forall|i: int, a: Expr|
        0 <= i < gives.len() && part_of(a, (#[trigger] gives[i]).value) && is_aggregate_call(
            a,
        ) implies #[trigger] part_of(a, alone[i].value) by {
        assert(title(t, gives[i]) is Some);
        if places.contains(i) {
            let k = choose|k: int| 0 <= k < places.len() && places[k] == i;
            lemma_spine_parts(
                gives[i].value,
                named_by(t, after[k]),
                alone[i].value,
                after[k].value,
                a,
            );
        }
    }
    if over_constant(t, gives) {
        let (i, a) = choose|i: int, a: Expr|
            0 <= i < gives.len() && part_of(a, (#[trigger] gives[i]).value) && #[trigger] empties(
                t,
                a,
            );
        assert(part_of(a, alone[i].value));
    }
    if maybe_over_constant(t, gives) {
        let (i, a) = choose|i: int, a: Expr|
            0 <= i < gives.len() && part_of(a, (#[trigger] gives[i]).value) && #[trigger] may_empty(
                t,
                a,
            );
        assert(part_of(a, alone[i].value));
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
    let c = stats_cols(t, cols, inner);
    let kc = super::stats_proof::rows_cols(t, cols, of);
    let i = places[k];
    let name = named_by(t, after[k]);
    lemma_inner_cols(t, cols, of, inner, after, places, i);
    lemma_cols_after(t, c, after, flags, k as nat);
    let at = cols_at(t, c, after, flags, k as nat);
    assert forall|l: int| 0 <= l < k implies named_by(t, #[trigger] after[l]) != name by {
        assert(named_by(t, after[l]) != named_by(t, after[k]));
    }
    assert(at.known.contains_key(name) == c.known.contains_key(name));
    let r = asked(t, at, Seq::empty());
    let v = read(r, name);
    let said = |a: Expr| v;
    lemma_spine(
        t,
        kc,
        of.by@,
        Seq::empty(),
        said,
        of.gives@[i].value,
        name,
        inner.gives@[i].value,
        after[k].value,
        r,
    );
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
        over_ready(t, cols, of),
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
    assert(stats_ready(t, cols, inner));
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
            assert forall|c: Text| "$lookup."@.is_prefix_of(c) implies #[trigger] value_at(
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
    inner: Stats,
    after: Seq<Field>,
    places: Seq<int>,
)
    requires
        split_so(h.t.text, of, inner, after, places),
        over_ready(h.t, cols, of),
    ensures
        stats_ready(h.t, cols, inner),
        quiet_keys(h.t, cols, inner),
{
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
        covers_over(j, h, cols, of, may),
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
        assert(field_split(h.t.text, of.gives@[places[k]], inner.gives@[places[k]], after[k]));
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
        over_ready(t, cols, of),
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
        over_ready(h.t, cols, of),
        covers_over(j, h, cols, of, may),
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
