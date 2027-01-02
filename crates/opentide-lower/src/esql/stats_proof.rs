//! What a `group` of the module gives of the rows a `STATS` reads: the rows that
//! [`stages::stats_command`](super::stages::stats_command) says.
//!
//! The part of the language it is proved for is [`stats_ready`]: keys that are
//! columns or computed of the row, and fields that are each one aggregate of [`agg_proved`]. What it
//! asks of the rows is [`stats_row_ok`].
//!
//! Only ghost code: a normal build has none of it.
pub(super) mod ends;
pub(super) mod fixed;
pub(super) mod tidied;
pub(super) mod tops;

use opentide_esql::reading::{Call, Expr, Field, Kind, Says, Stats};
use opentide_semantics::env::{Env, Scope, Site, Table, Tuple, behind, taken};
use opentide_semantics::function::{different, present};
use opentide_semantics::keys::with_ints;
use opentide_semantics::keys::{Group, as_keys, choices, those};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::records::lemma_texts;
use opentide_semantics::text::read_number;
use opentide_semantics::value::{
    Order, Record, Text, Value, in_order, key, listed, one, over, scaled, texts, two_to, value_at,
    with,
};
use opentide_semantics::words::{ListKey, MissingKey, OnEmpty};
use vstd::prelude::*;

use self::ends::{
    end_ok, ends, gives_one, is_last, lemma_agg_ends, lemma_ends_apart, named, pair_read, stamped,
};
use self::tidied::lemma_tidy_group;
use self::tops::{is_top_of, lemma_agg_tops, lemma_top_written, tops};
use super::chained_proof::tidy_flow;
use super::columns_proof::{flat as is_flat, flat_row, tidy_row};
use super::evaluated_proof::plain;
use super::expr::Stands;
#[cfg(verus_keep_ghost)]
use super::fits::{
    covered, proved, said_of, said_single, singles_hold, steady, steady_under, typed, written_only,
};
use super::meaning::{
    Columns, mapping_id, number_type, row_free, single, stored, type_of, whole_type,
};
use super::staged::{How, singles};
use super::stages::{
    Flow, Told, aggregate_type, all_titled, as_sorted, asked, asks_order, call_is, column_of_rows,
    empties, field_is, group_values, has_aggregate, is_aggregate_call, is_extreme, key_columns,
    key_term, key_written, keyed_row, may_empty, maybe_over_constant, on, over_constant,
    over_single, over_value, put, put_all, read_values, reads_only, row_keys_of, stats_command,
    stats_groups, title, titles, unfolded, within as part_of,
};
use super::stats_fixed::{fixes, is_there, shown_fixed};
use super::stats_values::{
    flat, is_plain, lemma_extreme_taken, lemma_plain_whole, lemma_present_taken, lemma_read_rows,
    lemma_values_arranged, whole_value,
};
use super::value::{Ty, doubled};
use crate::told::applied::{lemma_keys, lemma_over_in_order, lemma_with_in_order, lemma_with_map};
use crate::told::doubles::{lemma_two_to_above, lemma_two_to_add};
use crate::told::gives as term_gives;
use crate::told::groups::each::{
    are_groups, is_exactly, is_ranked, is_row_each, is_told, lemma_group_each, lemma_key_parts,
    read_each, read_of, reads_as,
};
use crate::told::groups::{counted, is_grouped, keys_by, keys_in, rises};
use crate::told::rows::within;
use opentide_semantics::env::as_map;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Method, OfOne, Over};

verus! {

// What is proved -------------------------------------------------------------------
/// The column that an expression is the name of.
pub(super) open spec fn name_of(of: Expr) -> Option<Text> {
    match of.says {
        Says::Name(Some(n)) => Some(n@),
        _ => None,
    }
}

/// Whether an aggregate is the number of its rows, or is worked out of it: `COUNT()`, `COUNT(*)`
/// and `COUNT` of a constant, and the other aggregates of one ([`fixes`]).
pub(super) open spec fn counts_rows(c: Call) -> bool {
    numbers_rows(c) || fixes(c)
}

/// Whether an aggregate is the number of its rows.
pub(super) open spec fn numbers_rows(c: Call) -> bool {
    c.name@ == "count"@ && (c.args@.len() == 0 || (c.args@.len() == 1 && (c.args@[0].says is Star
        || is_there(c.args@[0]))))
}

/// Whether an aggregate is `MIN` or `MAX`.
pub(super) open spec fn ranks(c: Call) -> bool {
    (c.name@ == "min"@ || c.name@ == "max"@) && !fixes(c)
}

/// Whether an aggregate depends on how its values are ordered: `MIN`, `MAX` or `TOP`.
pub(super) open spec fn sorts(c: Call) -> bool {
    ranks(c) || tops(c)
}

/// Whether an aggregate is a `WEIGHTED_AVG` by a constant, which leaves the mean.
pub(super) open spec fn weighed(c: Call) -> bool {
    c.name@ == "weighted_avg"@ && c.args@.len() == 2 && super::stages::is_folded(c.args@[1])
}

/// Whether an aggregate is the mean: `AVG`, or such a `WEIGHTED_AVG`.
pub(super) open spec fn means(c: Call) -> bool {
    (c.name@ == "avg"@ || weighed(c)) && !fixes(c)
}

/// Whether an aggregate is `SUM` or `AVG`.
pub(super) open spec fn adds(c: Call) -> bool {
    c.name@ == "sum"@ && !fixes(c) || means(c)
}

/// Whether an aggregate is `COUNT_DISTINCT`.
pub(super) open spec fn differs(c: Call) -> bool {
    c.name@ == "count_distinct"@ && !fixes(c)
}

/// Whether an aggregate is `VALUES`.
pub(super) open spec fn gathers(c: Call) -> bool {
    c.name@ == "values"@
}

/// Whether an aggregate is `PRESENT` or `ABSENT`: a count of the values, compared with 0.
pub(super) open spec fn presence(c: Call) -> bool {
    c.name@ == "present"@ || c.name@ == "absent"@
}

/// Whether the column of an aggregate is worked out of a count.
pub(super) open spec fn flags(c: Call) -> bool {
    presence(c) || fixes(c)
}

/// Whether no field is one whose column is compared, not taken.
pub(super) open spec fn plain_gives(gives: Seq<Field>) -> bool {
    forall|i: int| 0 <= i < gives.len() ==> !flags(call_in((#[trigger] gives[i]).value))
}

/// What a column gives of the value of its aggregate.
pub(super) open spec fn shown(c: Call, v: Value) -> Value {
    if fixes(c) {
        shown_fixed(c, v)
    } else if c.name@ == "present"@ {
        Value::Bool(v->Int_0 > 0)
    } else if c.name@ == "absent"@ {
        Value::Bool(v->Int_0 == 0)
    } else {
        v
    }
}

/// Whether an aggregate is `MEDIAN` or `PERCENTILE`: a value between ranks.
pub(super) open spec fn splits(c: Call) -> bool {
    (c.name@ == "median"@ || c.name@ == "percentile"@) && !fixes(c)
}

/// 100 as a double.
pub(super) spec const HUNDRED: u64 = 0x4059_0000_0000_0000u64;

/// The number from 0 to 100 that an expression writes out, a whole one or a fraction.
pub(super) open spec fn percent_in(of: Expr) -> Option<Value> {
    match of.says {
        Says::Number(s) => match read_number(s@) {
            Some(Value::Int(n)) => if 0 <= n <= 100 {
                Some(Value::Int(n))
            } else {
                None
            },
            Some(Value::Real(bits)) => if bits <= HUNDRED {
                Some(Value::Real(bits))
            } else {
                None
            },
            _ => None,
        },
        _ => None,
    }
}

/// Whether an expression is such a number.
pub(super) open spec fn is_percent(of: Expr) -> bool {
    percent_in(of) is Some
}

/// The `p` of a `MEDIAN` or a `PERCENTILE`.
pub(super) open spec fn p_of(c: Call) -> Value {
    if c.name@ == "median"@ {
        Value::Int(50)
    } else {
        percent_in(c.args@[1])->0
    }
}

/// It is not past 100, nor below 0.
pub(super) proof fn lemma_percent_within(of: Expr)
    requires
        is_percent(of),
    ensures
        !super::stages::past_percent(percent_in(of)->0),
{
    if let Value::Real(bits) = percent_in(of)->0 {
        lemma_within_hundred(bits);
    }
}

/// The doubles up to 100 by their bits are those up to it by their value.
proof fn lemma_within_hundred(bits: u64)
    requires
        bits <= HUNDRED,
    ensures
        0 <= scaled(bits) <= 100 * two_to(1074),
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    assert(two_to(46) == 0x4000_0000_0000) by (compute);
    let (power, digits) = (bits as nat / two_to(52) % 2048, bits as nat % two_to(52));
    let own = two_to(1028);
    lemma_two_to_add(46, 1028);
    assert(power <= 1029);
    assert(power == 1029 ==> digits <= 0x9_0000_0000_0000);
    if power == 1029 {
        assert((two_to(52) + digits) * own <= 100 * two_to(46) * own) by (nonlinear_arith)
            requires
                two_to(52) + digits <= 100 * two_to(46),
        ;
        assert(100 * two_to(46) * own == 100 * (two_to(46) * own)) by (nonlinear_arith);
    } else {
        let low = if power == 0 {
            0
        } else {
            (power - 1) as nat
        };
        lemma_two_to_add((1027 - low) as nat, low);
        lemma_two_to_add(1, 1027);
        assert(two_to(1) == 2) by (compute);
        lemma_two_to_above((1027 - low) as nat);
        lemma_two_to_above(low);
        let (rest, unit) = (two_to((1027 - low) as nat), two_to(low));
        assert(unit <= rest * unit) by (nonlinear_arith)
            requires
                rest >= 1,
        ;
        assert((two_to(52) + digits) * unit <= 2 * two_to(52) * (rest * unit)) by (nonlinear_arith)
            requires
                two_to(52) + digits <= 2 * two_to(52),
                unit <= rest * unit,
        ;
        assert(digits <= (two_to(52) + digits) * unit) by (nonlinear_arith)
            requires
                unit >= 1,
        ;
        assert(2 * two_to(52) * two_to(1027) <= 100 * (two_to(46) * own)) by (nonlinear_arith)
            requires
                own == 2 * two_to(1027),
                two_to(52) == 64 * two_to(46),
        ;
    }
}

/// Whether the value between ranks of these values taken in this order, and an estimate of
/// it, are what the meaning allows.
pub(super) open spec fn estimate_allowed(
    t: Told,
    values: Seq<Value>,
    p: Value,
    taken: Seq<Value>,
    site: Site,
) -> bool {
    let exact = super::stages::between_ranks(taken, p);
    let guess = (t.env.estimates)(site, exact);
    &&& is_plain(exact) && is_flat(exact)
    &&& is_plain(guess) && is_flat(guess)
    &&& super::stages::is_percentile(t, values, p, guess)
}

/// The values that the aggregate of a field reads of some rows.
pub(super) open spec fn values_at(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    i: int,
    read: Seq<int>,
) -> Seq<Value> {
    present(read_of(true, rows, read, value_of(t, cols, call_in(of.gives@[i].value))->0))
}

/// What the proof asks of the engine where a `STATS` has a `MEDIAN` or a `PERCENTILE`: of
/// any of the rows, the value between ranks of the module's `Method::Linear` is a number that
/// is there or null, and an estimate of it is one the meaning allows, which the engine's own
/// answer is.
#[verifier::opaque]
pub(super) open spec fn percentiles_told(t: Told, cols: Columns, of: Stats, rows: Table) -> bool {
    forall|i: int, read: Seq<int>, taken: Seq<Value>, site: Site|
        0 <= i < of.gives@.len() && splits(call_in(of.gives@[i].value)) && reads_one(
            call_in(of.gives@[i].value),
        ) && (forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len())
            && taken.to_multiset() == values_at(t, cols, of, rows, i, read).to_multiset()
            ==> #[trigger] estimate_allowed(
            t,
            values_at(t, cols, of, rows, i, read),
            p_of(call_in(of.gives@[i].value)),
            taken,
            site,
        )
}

/// Such a number is the one it writes.
pub(super) proof fn lemma_percent_constant(t: Told, of: Expr)
    requires
        is_percent(of),
    ensures
        super::stages::constant(t, of) == percent_in(of)->0,
{
    reveal_with_fuel(opentide_semantics::value::one, 2);
}

/// Whether an aggregate is `VARIANCE` or `STD_DEV`.
pub(super) open spec fn varies(c: Call) -> bool {
    c.name@ == "variance"@ || c.name@ == "std_dev"@
}

/// The type of what one of the aggregates that are proved gives.
pub(super) open spec fn given_type(cols: Columns, c: Call) -> Ty {
    if fixes(c) {
        aggregate_type(cols, c)
    } else if presence(c) {
        Ty::Bool
    } else if c.name@ == "count"@ || differs(c) {
        Ty::Long
    } else if means(c) || varies(c) || splits(c) {
        Ty::Double
    } else if c.name@ == "sum"@ && whole_type(type_of(cols, c.args@[0])) {
        Ty::Long
    } else {
        type_of(cols, c.args@[0])
    }
}

/// Whether an aggregate may read an expression: a column, or anything that is computed of the
/// columns of a row and is proved. Of a constant see [`fixes`]; one that is computed waits.
pub(super) open spec fn arg_proved(of: Expr) -> bool {
    &&& proved(of) && !written_only(of)
    &&& of.has_name && !row_free(of)
    &&& !has_aggregate(of)
}

/// Whether an expression is a whole number that the query writes, as the precision of a
/// `COUNT_DISTINCT`.
pub(super) open spec fn is_precision(of: Expr) -> bool {
    &&& of.says is Number && super::fits::whole_literal(of) is Some
    &&& super::fits::agrees_number(of) && super::fits::agrees_written_types(of)
}

/// Its type is known.
pub(super) proof fn lemma_precision_typed(cols: Columns, of: Expr)
    requires
        is_precision(of),
    ensures
        proved(of) && typed(cols, of) && !written_only(of),
{
    reveal_with_fuel(super::fits::everywhere, 2);
    reveal(super::fits::agrees_period);
    reveal(super::fits_call::agrees_call_types);
    reveal(super::networks::agrees_network_types);
}

/// How many different values a `COUNT_DISTINCT` counts one by one: its precision, 40,000 at
/// most, or 3,000 where it has none.
pub(super) open spec fn precision_in(t: Told, c: Call) -> int {
    super::stages::precision_of(
        if c.args@.len() > 1 {
            super::stages::constant(t, c.args@[1])
        } else {
            Value::Missing
        },
    )
}

/// Whether an aggregate reads one expression, and is one of those that are proved.
pub(super) open spec fn reads_one(c: Call) -> bool {
    &&& c.name@ == "percentile"@ ==> c.args@.len() == 2 && is_percent(c.args@[1])
    &&& c.args@.len() == 1 || c.name@ == "percentile"@ || weighed(c) || c.args@.len() == 2
        && differs(c) && is_precision(c.args@[1]) || named(c) && arg_proved(c.args@[1]) || tops(c)
    &&& arg_proved(c.args@[0]) && (c.name@ == "count"@ || ranks(c) || adds(c) || differs(c)
        || gathers(c) || varies(c) || splits(c) || flags(c) || ends(c) || tops(c))
}

/// The aggregates that are proved. The others wait: `COUNT_DISTINCT` with a precision that is
/// no whole number, `TOP` but of a number of values that the query writes, `PERCENTILE` but by a number from 0 to 100,
/// `FIRST` and `LAST` but of a column by a column, `EARLIEST` and `LATEST` but of a column
/// and with no condition of the field, `WEIGHTED_AVG` but by a constant, those that only the engine computes,
/// and each of an expression that waits or that names no column.
pub(super) open spec fn agg_proved(of: Expr) -> bool {
    of.says matches Says::Call(c) && c.kind is Aggregate && (counts_rows(c) || reads_one(c))
}

/// The call that an expression is.
pub(super) open spec fn call_in(of: Expr) -> Call {
    match of.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    }
}

/// Whether the module ranks values of a type as the engine does, and whether an aggregate
/// of one reads the values one by one: an address, a version and a type that only the
/// mapping says are asked of the engine.
pub(super) open spec fn type_ranked(ty: Ty) -> bool {
    !(ty is Ip || ty is Version || ty is Unknown)
}

/// Whether a `MIN` or a `MAX` of a type is proved: where only the mapping says the type,
/// [`orders_ok`] asks that it is none that the engine alone orders.
pub(super) open spec fn type_orders(ty: Ty) -> bool {
    !(ty is Ip || ty is Version)
}

/// The open value that says how a column whose type only the mapping says is ordered.
pub(super) open spec fn order_name(cols: Columns, x: Expr) -> Text {
    match x.says {
        Says::Name(Some(n)) => "esql:mapping:"@ + stored(cols, n@),
        _ => "esql:mapping"@,
    }
}

/// Whether the mapping says a type of its own order for what each `MIN`, `MAX` and `TOP` reads,
/// where only the mapping says the type: no address and no version.
pub(super) open spec fn orders_ok(t: Told, cols: Columns, of: Stats) -> bool {
    forall|i: int|
        0 <= i < of.gives@.len() && sorts(call_in((#[trigger] of.gives@[i]).value)) && type_of(
            cols,
            call_in(of.gives@[i].value).args@[0],
        ) is Unknown ==> {
            let x = call_in(of.gives@[i].value).args@[0];
            &&& !crate::told::second(t.env, order_name(cols, x))
            &&& !crate::told::second(t.env, order_name(rows_cols(t, cols, of), x))
        }
}

/// Whether the module adds values of a type as the engine does: numbers, and those of a column
/// whose type only the mapping says, where [`arg_ok`] asks that they are numbers.
pub(super) open spec fn type_added(ty: Ty) -> bool {
    number_type(ty) || ty is Unknown
}

/// Whether two fields give columns of two names.
pub(super) open spec fn names_differ(t: Told, a: Seq<Field>, b: Seq<Field>) -> bool {
    forall|i: int, j: int|
        0 <= i < a.len() && 0 <= j < b.len() ==> title(t, #[trigger] a[i]) != title(
            t,
            #[trigger] b[j],
        )
}

/// Whether each of some fields gives a column of its own.
pub(super) open spec fn names_once(t: Told, a: Seq<Field>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < a.len() ==> title(t, #[trigger] a[i]) != title(t, #[trigger] a[j])
}

/// The columns that the aggregates of a `STATS` read.
pub(super) open spec fn rows_cols(t: Told, cols: Columns, of: Stats) -> Columns {
    key_columns(t, cols, of.by@, false, cols)
}

/// Whether a key has a name and is an expression that is proved: a column, or anything that
/// is computed of the row, and no aggregate.
pub(super) open spec fn key_ready(t: Told, cols: Columns, f: Field) -> bool {
    &&& title(t, f) is Some
    &&& proved(f.value) && typed(cols, f.value) && !written_only(f.value)
    &&& !super::stages::is_aggregate_call(f.value) && !is_categorize(f.value)
}

/// Whether an expression is `CATEGORIZE`, which reads the values of all the rows.
pub(super) open spec fn is_categorize(of: Expr) -> bool {
    of.says matches Says::Call(c) && c.name@ == "categorize"@
}

/// Whether a field is one aggregate that is proved, with a condition that is proved or
/// none.
pub(super) open spec fn field_ready(t: Told, cols: Columns, of: Stats, f: Field) -> bool {
    &&& agg_proved(f.value)
    &&& key_written(t, of.by@, f.value) is None
    &&& f.only matches Some(c) ==> proved(c) && !written_only(c)
    &&& reads_one(call_in(f.value)) && !counts_rows(call_in(f.value)) ==> {
        let x = call_in(f.value).args@[0];
        let ty = type_of(cols, x);
        &&& typed(cols, x)
        &&& !(ty is Vector
            || ty is Summary)
        // The key that a column is keeps its type.
        &&& type_of(rows_cols(t, cols, of), x) == ty
        &&& sorts(call_in(f.value)) ==> type_orders(ty)
        &&& adds(call_in(f.value)) || varies(call_in(f.value)) || splits(call_in(f.value))
            ==> type_added(
            ty,
        )
        // Nor does a column of a `FIRST` become one that holds no list.
        &&& named(call_in(f.value)) ==> typed(cols, call_in(f.value).args@[1])
        &&& ends(call_in(f.value)) ==> single(rows_cols(t, cols, of), x) == single(
            cols,
            x,
        )
        // An `EARLIEST` leaves a condition of its field out, against the engine's pages.
        &&& stamped(call_in(f.value))
            ==> f.only is None
        // Nor does a `PRESENT` with no key look at the value of a row that meets one.
        &&& presence(call_in(f.value)) && of.by@.len() == 0 ==> f.only is None
    }
}

/// The `STATS` that are proved.
pub(super) open spec fn stats_ready(t: Told, cols: Columns, of: Stats) -> bool {
    &&& all_titled(t, of.by@) && all_titled(t, of.gives@)
    &&& names_once(t, of.by@) && names_once(t, of.gives@) && names_differ(t, of.by@, of.gives@)
    &&& forall|k: int| 0 <= k < of.by@.len() ==> key_ready(t, cols, #[trigger] of.by@[k])
    &&& forall|i: int|
        0 <= i < of.gives@.len() ==> field_ready(t, cols, of, #[trigger] of.gives@[i])
}

/// What the proof asks of a key's value on a row: no map, no list with a null, a list or a
/// map in it, and no -0.0, which Elasticsearch has a group of its own for and the module has with 0.0.
pub(super) open spec fn key_ok(v: Value) -> bool {
    forall|c: Value| #[trigger]
        choices(v, ListKey::Each).contains(c) ==> is_plain(c) && c != Value::Real(
            0x8000_0000_0000_0000u64,
        )
}

/// What it asks of the column that an aggregate reads: the lowering and the meaning agree
/// on it, it is no list with a null or a list in it, no address where the type is another,
/// and it is the same on the row with its keys set.
/// Of a `VALUES` it asks that equal values are written alike, as -0.0 and 0.0 are not.
/// Of a `COUNT_DISTINCT` it asks that there is no -0.0, which Elasticsearch counts beside
/// 0.0 and the meaning does not.
pub(super) open spec fn arg_ok(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    c: Call,
    row: Record,
) -> bool {
    let x = c.args@[0];
    let v = on(t, cols, row, x);
    &&& covered(asked(t, cols, row), false, x) && steady(asked(t, cols, row), plain(), x)
    &&& flat(v)
    &&& one(on(t, rows_cols(t, cols, of), keyed_row(t, cols, rows, of.by@, row), x)) == one(v)
    &&& ranks(c) || tops(c) ==> forall|e: Value| #[trigger]
        listed(one(v)).contains(e) ==> as_sorted(e) == e
    &&& differs(c) ==> forall|e: Value| #[trigger]
        listed(one(v)).contains(e) ==> e != Value::Real(0x8000_0000_0000_0000u64)
    &&& adds(c) || varies(c) ==> forall|e: Value| #[trigger]
        listed(one(v)).contains(e) ==> e is Int || e is Real && !whole_type(
            type_of(cols, x),
        )
        // Elasticsearch takes a `VARIANCE` of doubles: a whole number past 2^53 is rounded.
    &&& varies(c) ==> forall|e: Value| #[trigger]
        listed(one(v)).contains(e) && e is Int ==> -0x20_0000_0000_0000 <= e->Int_0
            <= 0x20_0000_0000_0000
    &&& gathers(c) ==> written_alike(t, cols, rows, x, v)
    &&& ends(c) ==> end_ok(t, cols, of, rows, c, row)
}

/// Whether each element of a value is written like each that is equal to it in the same
/// column of the rows. A `VALUES` keeps one of those that are equal, and which one is the
/// engine's choice.
pub(super) open spec fn written_alike(
    t: Told,
    cols: Columns,
    rows: Table,
    x: Expr,
    v: Value,
) -> bool {
    forall|k: int, a: Value, b: Value|
        0 <= k < rows.len() && #[trigger] listed(one(v)).contains(a) && #[trigger] listed(
            one(on(t, cols, (#[trigger] rows[k]).row, x)),
        ).contains(b) && key(a) == key(b) ==> a == b
}

/// How the condition of an aggregate stands: as one that chooses rows where the engine makes
/// it a `WHERE` of the query, and as a value elsewhere.
pub(super) open spec fn only_stands(is_filter: bool) -> Stands {
    Stands { choosing: is_filter, several: false, under_not: false }
}

/// What it asks of the condition of an aggregate: the lowering and the meaning agree on it,
/// and it says the same on the row with its keys set.
pub(super) open spec fn only_ok(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    is_filter: bool,
    c: Expr,
    row: Record,
) -> bool {
    let q = asked(t, cols, row);
    &&& covered(q, is_filter, c) && steady_under(q, only_stands(is_filter), c)
    &&& reads_only(
        asked(t, rows_cols(t, cols, of), keyed_row(t, cols, rows, of.by@, row)),
        is_filter,
        c,
    ) == reads_only(q, is_filter, c)
}

/// What the proof asks of the engine where a `STATS` has a `COUNT_DISTINCT`: of any of the
/// rows, no more different values than its precision, and an estimate of their number that
/// is one the meaning allows: the number, or what the engine answers for these values. And
/// of its mapping what [`orders_ok`] does.
pub(super) open spec fn estimates_ok(t: Told, cols: Columns, of: Stats, rows: Table) -> bool {
    &&& orders_ok(t, cols, of)
    &&& percentiles_told(t, cols, of, rows)
    &&& forall|i: int, read: Seq<int>, site: Site|
        #![trigger (t.env.estimates)(site, found_in(t, cols, of, rows, i, read))]
        0 <= i < of.gives@.len() && differs(call_in(of.gives@[i].value)) && reads_one(
            call_in(of.gives@[i].value),
        ) && (forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len()) ==> {
            &&& found_in(t, cols, of, rows, i, read)->Int_0 <= precision_in(
                t,
                call_in(of.gives@[i].value),
            )
            &&& is_plain((t.env.estimates)(site, found_in(t, cols, of, rows, i, read)))
            &&& super::stages::is_distinct(
                t,
                present(
                    read_of(true, rows, read, value_of(t, cols, call_in(of.gives@[i].value))->0),
                ),
                precision_in(t, call_in(of.gives@[i].value)),
                (t.env.estimates)(site, found_in(t, cols, of, rows, i, read)),
            )
        }
}

/// How many different values an aggregate reads of some rows.
pub(super) open spec fn found_in(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    i: int,
    read: Seq<int>,
) -> Value {
    let value = value_of(t, cols, call_in(of.gives@[i].value))->0;
    Value::Int(different(present(read_of(true, rows, read, value))).len() as int)
}

/// What the proof asks of the values of a row's keys.
pub(super) open spec fn keys_ok(t: Told, cols: Columns, of: Stats, row: Record) -> bool {
    forall|k: int| 0 <= k < of.by@.len() ==> key_ok(on(t, cols, row, (#[trigger] of.by@[k]).value))
}

/// What the proof asks of a row that a `STATS` reads.
pub(super) open spec fn stats_row_ok(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    row: Record,
) -> bool {
    &&& keys_ok(t, cols, of, row)
    &&& parts_ok(t, cols, of, rows, row)
}

/// What the proof asks of what the keys and the aggregates of a `STATS` read of a row.
pub(super) open spec fn parts_ok(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    row: Record,
) -> bool {
    &&& forall|k: int|
        0 <= k < of.by@.len() ==> covered(asked(t, cols, row), false, (#[trigger] of.by@[k]).value)
            && steady(asked(t, cols, row), plain(), of.by@[k].value)
    &&& forall|i: int|
        #![trigger of.gives@[i]]
        0 <= i < of.gives@.len() ==> {
            let f = of.gives@[i];
            &&& !counts_rows(call_in(f.value)) ==> arg_ok(t, cols, of, rows, call_in(f.value), row)
            &&& f.only matches Some(c) ==> only_ok(t, cols, of, rows, f.is_filter, c, row)
        }
}

// A row, and the columns that are null in it -------------------------------------------
/// A row without the columns that are null in it. The module's `group` gives a null key and
/// a null aggregate as columns that hold nothing, and the meaning as columns that the row
/// lacks. A list of one value is the value: a `VALUES` that finds one gives such a list, and
/// whatever reads the column reads the value.
pub(super) open spec fn bared(row: Record) -> Record {
    filled(settled(row))
}

/// A row with the value for each list of one.
pub(super) open spec fn settled(row: Record) -> Record {
    row.map_values(|c: (Text, Value)| (c.0, one(c.1)))
}

/// A row without the columns that are null in it.
pub(super) open spec fn filled(row: Record) -> Record {
    row.filter(|c: (Text, Value)| !(c.1 is Missing))
}

/// Whether a column is that of a key.
pub(super) open spec fn is_key(keys: Seq<Text>, name: Text) -> bool {
    exists|k: int| 0 <= k < keys.len() && doubled(#[trigger] keys[k]) == name
}

/// A row as the module's `group` writes it: a key that is a whole number is one, whatever its
/// type (`with_ints`: the double 1.0 as 1, which is equal to it).
pub(super) open spec fn rendered(row: Record, keys: Seq<Text>) -> Record {
    row.map_values(
        |c: (Text, Value)|
            if is_key(keys, c.0) {
                (c.0, with_ints(c.1))
            } else {
                c
            },
    )
}

/// Whether some rows are these, but for the columns that are null and for how a key that is
/// a whole number is written.
pub(super) open spec fn alike_rows(rows: Table, bare: Table, keys: Seq<Text>) -> bool {
    &&& rows.len() == bare.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> rendered((#[trigger] bare[i]).row, keys) == bared(rows[i].row)
            && bare[i].behind == rows[i].behind
}

/// `STATS`: from the table its input gives to one of the rows that
/// [`stages::stats_command`](super::stages::stats_command) says, as [`alike_rows`] has them,
/// and each is tidy.
pub(super) open spec fn stats_step(t: Told, of: Stats) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        exists|bare: Flow| #[trigger]
            stats_command(t, of.by@, of.gives@, before, bare) && after.cols == bare.cols
                && after.series == bare.series && alike_rows(
                after.rows,
                bare.rows,
                titles(t, of.by@),
            ) && tidy_flow(after) && named_in_order(after.rows)
}

/// Whether the names of each row stand in order, each once.
pub(super) open spec fn named_in_order(rows: Table) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> in_order((#[trigger] rows[i]).row)
}

/// A record without a name.
spec fn without(r: Record, name: Text) -> Record
    decreases r.len(),
{
    if r.len() == 0 {
        r
    } else if r.last().0 != name {
        without(r.drop_last(), name).push(r.last())
    } else {
        without(r.drop_last(), name)
    }
}

/// However it is said, it is that.
proof fn lemma_without(r: Record, name: Text, f: spec_fn((Text, Value)) -> bool)
    requires
        forall|c: (Text, Value)| #[trigger] f(c) == (c.0 != name),
    ensures
        r.filter(f) == without(r, name),
    decreases r.len(),
{
    reveal(Seq::filter);
    if r.len() > 0 {
        lemma_without(r.drop_last(), name, f);
    }
}

/// A column written as the meaning writes it.
proof fn lemma_put(r: Record, name: Text, v: Value)
    ensures
        put(r, name, v) == if v is Missing {
            without(r, name)
        } else {
            with(r, name, v)
        },
{
    let f = |c: (Text, Value)| c.0 != name;
    assert forall|g: spec_fn((Text, Value)) -> bool|
        (forall|c: (Text, Value)| #[trigger] g(c) == (c.0 != name)) implies #[trigger] r.filter(g)
        == without(r, name) by {
        lemma_without(r, name, g);
    }
    assert(put(r, name, v) == if v is Missing {
        r.filter(|c: (Text, Value)| c.0 != name)
    } else {
        with(r, name, v)
    });
}

/// A record of names that all stand before another has it put last.
proof fn lemma_with_last(r: Record, name: Text, v: Value)
    requires
        forall|i: int| 0 <= i < r.len() ==> texts((#[trigger] r[i]).0, name) is Before,
    ensures
        with(r, name, v) == r.push((name, v)),
        without(r, name) == r,
    decreases r.len(),
{
    reveal(Seq::filter);
    if r.len() == 0 {
        assert(with(r, name, v) =~= r.push((name, v)));
        assert(without(r, name) =~= r);
    } else {
        assert(r.last() == r[r.len() - 1]);
        let less = r.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies texts(
            (#[trigger] less[i]).0,
            name,
        ) is Before by {
            assert(less[i] == r[i]);
        }
        lemma_with_last(less, name, v);
        lemma_texts(r.last().0, name);
        assert(without(r, name) =~= r);
    }
}

/// What stays of a record has names of it.
proof fn lemma_filled_names(r: Record, name: Text)
    requires
        forall|i: int| 0 <= i < r.len() ==> texts((#[trigger] r[i]).0, name) is Before,
    ensures
        forall|i: int|
            0 <= i < filled(r).len() ==> texts((#[trigger] filled(r)[i]).0, name) is Before,
    decreases r.len(),
{
    reveal(Seq::filter);
    if r.len() > 0 {
        let less = r.drop_last();
        assert(r.last() == r[r.len() - 1]);
        assert forall|i: int| 0 <= i < less.len() implies texts(
            (#[trigger] less[i]).0,
            name,
        ) is Before by {
            assert(less[i] == r[i]);
        }
        lemma_filled_names(less, name);
    }
}

/// A column written in a row, and then the null ones taken away, is the column written as
/// the meaning writes it.
proof fn lemma_filled_with(r: Record, name: Text, v: Value)
    requires
        in_order(r),
    ensures
        filled(with(r, name, v)) == put(filled(r), name, v),
    decreases r.len(),
{
    reveal(Seq::filter);
    let there = |c: (Text, Value)| !(c.1 is Missing);
    lemma_put(filled(r), name, v);
    let row = with(r, name, v);
    if r.len() == 0 {
        assert(row =~= seq![(name, v)]);
        assert(row.drop_last() =~= Seq::<(Text, Value)>::empty());
        assert(filled(r) =~= Seq::<(Text, Value)>::empty());
        assert(filled(row) =~= put(filled(r), name, v));
    } else {
        let less = r.drop_last();
        let last = r.last();
        assert(last == r[r.len() - 1]);
        assert(in_order(less)) by {
            assert forall|i: int, j: int| 0 <= i < j < less.len() implies texts(
                (#[trigger] less[i]).0,
                (#[trigger] less[j]).0,
            ) is Before by {
                assert(less[i] == r[i] && less[j] == r[j]);
            }
        }
        lemma_texts(last.0, name);
        lemma_put(filled(less), name, v);
        match texts(last.0, name) {
            Order::Before => {
                assert forall|i: int| 0 <= i < r.len() implies texts(
                    (#[trigger] r[i]).0,
                    name,
                ) is Before by {
                    if i < r.len() - 1 {
                        assert(texts(r[i].0, r[r.len() - 1].0) is Before);
                        crate::told::rows::lemma_texts_chain(r[i].0, last.0, name);
                    }
                }
                lemma_filled_names(r, name);
                lemma_with_last(filled(r), name, v);
                assert(row.drop_last() =~= r);
                assert(row.last() == (name, v));
                assert(filled(row) =~= put(filled(r), name, v));
            },
            Order::Tied => {
                assert forall|i: int| 0 <= i < less.len() implies texts(
                    (#[trigger] less[i]).0,
                    name,
                ) is Before by {
                    assert(texts(r[i].0, r[r.len() - 1].0) is Before);
                    assert(less[i] == r[i]);
                }
                lemma_filled_names(less, name);
                lemma_with_last(filled(less), name, v);
                assert(row.drop_last() =~= less);
                assert(row.last() == (name, v));
                if there(last) {
                    assert(filled(r) =~= filled(less).push(last));
                    assert(filled(r).drop_last() =~= filled(less));
                    assert(with(filled(r), name, v) =~= filled(less).push((name, v)));
                    assert(without(filled(r), name) =~= filled(less));
                } else {
                    assert(filled(r) =~= filled(less));
                }
                assert(filled(row) =~= put(filled(r), name, v));
            },
            Order::After => {
                lemma_filled_with(less, name, v);
                assert(row =~= with(less, name, v).push(last));
                assert(row.drop_last() =~= with(less, name, v));
                assert(row.last() == last);
                if there(last) {
                    assert(filled(r) =~= filled(less).push(last));
                    assert(filled(r).drop_last() =~= filled(less));
                    assert(filled(row) =~= put(filled(less), name, v).push(last));
                    assert(with(filled(r), name, v) =~= with(filled(less), name, v).push(last));
                    assert(without(filled(r), name) =~= without(filled(less), name).push(last));
                } else {
                    assert(filled(r) =~= filled(less));
                    assert(filled(row) =~= put(filled(less), name, v));
                }
                assert(filled(row) =~= put(filled(r), name, v));
            },
        }
    }
}

/// A column written in a row, whose lists of one are then their values.
proof fn lemma_settled_with(r: Record, name: Text, v: Value)
    ensures
        settled(with(r, name, v)) == with(settled(r), name, one(v)),
    decreases r.len(),
{
    let seen = settled(r);
    if r.len() > 0 {
        let less = r.drop_last();
        lemma_settled_with(less, name, v);
        assert(seen.drop_last() =~= settled(less));
        assert(seen.last().0 == r.last().0);
    }
    assert(settled(with(r, name, v)) =~= with(seen, name, one(v)));
}

/// [`lemma_filled_with`] with the lists of one as their values too.
proof fn lemma_bared_with(r: Record, name: Text, v: Value)
    requires
        in_order(r),
    ensures
        bared(with(r, name, v)) == put(bared(r), name, one(v)),
{
    lemma_settled_with(r, name, v);
    assert(in_order(settled(r))) by {
        assert forall|i: int, j: int| 0 <= i < j < r.len() implies texts(
            (#[trigger] settled(r)[i]).0,
            (#[trigger] settled(r)[j]).0,
        ) is Before by {
            assert(texts(r[i].0, r[j].0) is Before);
        }
    }
    lemma_filled_with(settled(r), name, one(v));
}

/// A key as the module writes it, or a column as it is.
spec fn written_as(keys: Seq<Text>, name: Text, v: Value) -> Value {
    if is_key(keys, name) {
        with_ints(v)
    } else {
        v
    }
}

/// A row that lacks a name, or has a column set, is written so.
proof fn lemma_rendered_with(r: Record, keys: Seq<Text>, name: Text, v: Value)
    ensures
        rendered(without(r, name), keys) == without(rendered(r, keys), name),
        rendered(with(r, name, v), keys) == with(
            rendered(r, keys),
            name,
            written_as(keys, name, v),
        ),
    decreases r.len(),
{
    let seen = rendered(r, keys);
    if r.len() == 0 {
        assert(rendered(without(r, name), keys) =~= without(seen, name));
        assert(rendered(with(r, name, v), keys) =~= with(seen, name, written_as(keys, name, v)));
    } else {
        let less = r.drop_last();
        lemma_rendered_with(less, keys, name, v);
        assert(seen.drop_last() =~= rendered(less, keys));
        assert(seen.last().0 == r.last().0);
        assert(rendered(without(r, name), keys) =~= without(seen, name));
        assert(rendered(with(r, name, v), keys) =~= with(seen, name, written_as(keys, name, v)));
    }
}

/// The same of several columns, all of them keys or none.
proof fn lemma_rendered_all(
    r: Record,
    keys: Seq<Text>,
    names: Seq<Text>,
    values: Seq<Value>,
    inside: bool,
)
    requires
        names.len() == values.len(),
        forall|i: int|
            0 <= i < names.len() ==> is_key(keys, doubled(#[trigger] names[i])) == inside,
    ensures
        rendered(put_all(r, names, values), keys) == put_all(
            rendered(r, keys),
            names,
            if inside {
                values.map_values(|v: Value| with_ints(v))
            } else {
                values
            },
        ),
    decreases names.len(),
{
    let shown = if inside {
        values.map_values(|v: Value| with_ints(v))
    } else {
        values
    };
    if names.len() > 0 {
        let (fewer, less) = (names.drop_last(), values.drop_last());
        assert forall|i: int| 0 <= i < fewer.len() implies is_key(
            keys,
            doubled(#[trigger] fewer[i]),
        ) == inside by {
            assert(fewer[i] == names[i]);
        }
        lemma_rendered_all(r, keys, fewer, less, inside);
        assert(shown.drop_last() =~= if inside {
            less.map_values(|v: Value| with_ints(v))
        } else {
            less
        });
        let before = put_all(r, fewer, less);
        let (name, v) = (doubled(names.last()), values.last());
        assert(names.last() == names[names.len() - 1]);
        assert(shown.last() == written_as(keys, name, v));
        lemma_rendered_with(before, keys, name, v);
        lemma_put(before, name, v);
        lemma_put(rendered(before, keys), name, shown.last());
    }
}

/// The same of several columns, one after the other.
proof fn lemma_bared_over(r: Record, set: Record, names: Seq<Text>, values: Seq<Value>)
    requires
        in_order(r),
        set.len() == names.len(),
        set.len() == values.len(),
        forall|i: int| 0 <= i < set.len() ==> #[trigger] set[i] == (doubled(names[i]), values[i]),
    ensures
        in_order(over(r, set)),
        bared(over(r, set)) == put_all(bared(r), names, values.map_values(|v: Value| one(v))),
    decreases set.len(),
{
    if set.len() > 0 {
        let k = set.len() - 1;
        assert forall|i: int| 0 <= i < k implies #[trigger] set.drop_last()[i] == (
            doubled(names.drop_last()[i]),
            values.drop_last()[i],
        ) by {
            assert(set[i] == set.drop_last()[i]);
        }
        lemma_bared_over(r, set.drop_last(), names.drop_last(), values.drop_last());
        assert(set.last() == set[k]);
        assert(values.map_values(|v: Value| one(v)).drop_last() =~= values.drop_last().map_values(
            |v: Value| one(v),
        ));
        let before = over(r, set.drop_last());
        lemma_with_in_order(before, set.last().0, set.last().1);
        lemma_bared_with(before, set.last().0, set.last().1);
    }
}

// The groups --------------------------------------------------------------------------
/// The values of a row's keys.
pub(super) open spec fn key_values(t: Told, cols: Columns, by: Seq<Field>) -> spec_fn(
    Record,
) -> Seq<Value> {
    |row: Record| by.map_values(|f: Field| on(t, cols, row, f.value))
}

/// Numbers that go up and are all those below `n` are those, in order.
pub(super) proof fn lemma_all_rises(of: Seq<int>, n: nat)
    requires
        rises(of),
        forall|i: int| of.contains(i) <==> 0 <= i < n,
    ensures
        of == Seq::new(n, |i: int| i),
    decreases n,
{
    if n == 0 {
        if of.len() > 0 {
            assert(of.contains(of[0]));
        }
        assert(of =~= Seq::new(n, |i: int| i));
    } else {
        let last = n - 1;
        assert(of.contains(last));
        let at = choose|at: int| 0 <= at < of.len() && of[at] == last;
        if at < of.len() - 1 {
            assert(of[at] < of[at + 1]);
            assert(of.contains(of[at + 1]));
        }
        let less = of.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < less.len() implies #[trigger] less[i]
            < #[trigger] less[j] by {
            assert(of[i] < of[j]);
        }
        assert forall|i: int| less.contains(i) <==> 0 <= i < last by {
            if less.contains(i) {
                let k = choose|k: int| 0 <= k < less.len() && less[k] == i;
                assert(of[k] == i);
                assert(of.contains(i));
                assert(of[k] < of[of.len() - 1]);
            }
            if 0 <= i < last {
                assert(of.contains(i));
                let k = choose|k: int| 0 <= k < of.len() && of[k] == i;
                assert(k != of.len() - 1);
                assert(less[k] == i);
            }
        }
        lemma_all_rises(less, last as nat);
        assert(of =~= Seq::new(n, |i: int| i)) by {
            assert forall|k: int| 0 <= k < of.len() implies of[k] == k by {
                if k < less.len() {
                    assert(less[k] == of[k]);
                }
            }
        }
    }
}

/// No field that is proved is an aggregate that empties its `STATS`.
pub(super) proof fn lemma_none_empties(t: Told, cols: Columns, of: Stats)
    requires
        stats_ready(t, cols, of),
    ensures
        !over_constant(t, of.gives@),
        !maybe_over_constant(t, of.gives@),
{
    let gives = of.gives@;
    if over_constant(t, gives) {
        let (i, a) = choose|i: int, a: Expr|
            0 <= i < gives.len() && part_of(a, (#[trigger] gives[i]).value) && #[trigger] empties(
                t,
                a,
            );
        assert(field_ready(t, cols, of, gives[i]));
        lemma_no_empty(t, a, gives[i].value);
    }
    if maybe_over_constant(t, gives) {
        let (i, a) = choose|i: int, a: Expr|
            0 <= i < gives.len() && part_of(a, (#[trigger] gives[i]).value) && #[trigger] may_empty(
                t,
                a,
            );
        assert(field_ready(t, cols, of, gives[i]));
        lemma_no_empty(t, a, gives[i].value);
    }
}

/// None of its parts empties a `STATS`.
proof fn lemma_no_empty(t: Told, a: Expr, e: Expr)
    requires
        agg_proved(e),
        part_of(a, e),
    ensures
        !empties(t, a),
        !may_empty(t, a),
{
    lemma_parts_of(a, e);
    if a == e {
        let c = call_in(e);
        if counts_rows(c) {
            assert(!unfolded(t, c)) by {
                letters!["count" "present" "absent" "values" "sample" "first" "last" "earliest"
                    "latest" "std_dev" "variance" "st_centroid_agg" "st_extent_agg" "top"];
                assert("count"@[0] == 'c');
            }
        } else {
            lemma_typed_reads_none(c.args@[0]);
        }
    }
}

/// A constant reads no row.
proof fn lemma_typed_reads_none(of: Expr)
    ensures
        super::stages::typed_constant(of) ==> row_free(of),
    decreases of,
{
    reveal_with_fuel(row_free, 3);
}

/// No aggregate is in a constant weight.
proof fn lemma_folded_parts(a: Expr, of: Expr)
    requires
        row_free(of),
        part_of(a, of),
    ensures
        !is_aggregate_call(a),
    decreases of,
{
    if a != of {
        match of.says {
            Says::Minus(x) => lemma_folded_parts(a, *x),
            Says::Cast(x, _) => lemma_folded_parts(a, *x),
            Says::Not(x) => lemma_folded_parts(a, *x),
            Says::IsNull(x, _) => lemma_folded_parts(a, *x),
            Says::List(items) => {
                let i = choose|i: int|
                    0 <= i < items@.len() && part_of(a, (#[trigger] items@[i]).1);
                lemma_folded_parts(a, items@[i].1);
            },
            Says::Chain(first, rest) => if part_of(a, *first) {
                lemma_folded_parts(a, *first);
            } else {
                let i = choose|i: int| 0 <= i < rest@.len() && part_of(a, (#[trigger] rest@[i]).1);
                lemma_folded_parts(a, rest@[i].1);
            },
            Says::Call(c) => {
                let i = choose|i: int| 0 <= i < c.args@.len() && part_of(a, #[trigger] c.args@[i]);
                lemma_folded_parts(a, c.args@[i]);
            },
            Says::All(parts) => {
                let i = choose|i: int| 0 <= i < parts@.len() && part_of(a, #[trigger] parts@[i]);
                lemma_folded_parts(a, parts@[i]);
            },
            Says::Any(parts) => {
                let i = choose|i: int| 0 <= i < parts@.len() && part_of(a, #[trigger] parts@[i]);
                lemma_folded_parts(a, parts@[i]);
            },
            Says::In(x, _, values) => if part_of(a, *x) {
                lemma_folded_parts(a, *x);
            } else {
                let i = choose|i: int| 0 <= i < values@.len() && part_of(a, #[trigger] values@[i]);
                lemma_folded_parts(a, values@[i]);
            },
            Says::Like(like) => if part_of(a, *like.of) {
                lemma_folded_parts(a, *like.of);
            } else {
                let i = choose|i: int|
                    0 <= i < like.patterns@.len() && part_of(a, #[trigger] like.patterns@[i]);
                lemma_folded_parts(a, like.patterns@[i]);
            },
            Says::Compare(_, left, right) => if part_of(a, *left) {
                lemma_folded_parts(a, *left);
            } else {
                lemma_folded_parts(a, *right);
            },
            _ => {},
        }
    }
}

/// The parts of an aggregate that is proved: itself, and those of what it reads, of which
/// none is an aggregate.
pub(super) proof fn lemma_parts_of(a: Expr, e: Expr)
    requires
        agg_proved(e),
        part_of(a, e),
    ensures
        a == e || !is_aggregate_call(a),
{
    if a != e {
        let c = call_in(e);
        let i = choose|i: int| 0 <= i < c.args@.len() && part_of(a, #[trigger] c.args@[i]);
        assert(part_of(a, c.args@[i]));
        if weighed(c) && i == 1 {
            lemma_folded_parts(a, c.args@[1]);
        } else if counts_rows(c) {
            reveal_with_fuel(part_of, 3);
            assert(!is_aggregate_call(a));
        } else {
            assert(!has_aggregate(c.args@[0]));
        }
    }
}

/// The groups of the module's `group` are those of the `STATS`.
pub(super) proof fn lemma_groups(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    keys: means::Keyed,
    none: bool,
    groups: Seq<Group>,
)
    requires
        stats_ready(t, cols, of),
        of.by@.len() == 0 ==> none,
        of.by@.len() > 0 ==> keys.missing == Some(means::Choice::Set(MissingKey::Same)),
        of.by@.len() == 0 ==> keys.missing is None,
        keys.list == means::Choice::Set(ListKey::Each) || keys.list == means::Choice::Set(
            ListKey::Whole,
        ) && forall|i: int, k: int|
            #![trigger rows[i], of.by@[k]]
            0 <= i < rows.len() && 0 <= k < of.by@.len() ==> !(one(
                on(t, cols, rows[i].row, of.by@[k].value),
            ) is List),
        are_groups(rows, of.by@.len(), none, keys_by(e, keys, key_values(t, cols, of.by@)), groups),
    ensures
        stats_groups(t, cols, rows, of.by@, of.gives@, groups),
{
    let by = of.by@;
    let mine = keys_by(e, keys, key_values(t, cols, by));
    let theirs = |r: Record| row_keys_of(t, cols, rows, by, r);
    lemma_none_empties(t, cols, of);
    assert forall|i: int| 0 <= i < rows.len() implies mine(rows[i].row) == theirs(
        (#[trigger] rows[i]).row,
    ) by {
        let row = rows[i].row;
        let values = key_values(t, cols, by)(row);
        let terms = by.map_values(|f: Field| key_term(t, cols, rows, f.value, row));
        assert(values =~= terms) by {
            assert forall|k: int| 0 <= k < by.len() implies values[k] == terms[k] by {
                assert(key_ready(t, cols, by[k]));
            }
        }
        let a = values.map_values(|v: Value| choices(v, taken(e, keys.list)));
        let b = values.map_values(|v: Value| choices(v, ListKey::Each));
        assert(a =~= b) by {
            assert forall|k: int| 0 <= k < by.len() implies a[k] == b[k] by {
                assert(values[k] == on(t, cols, rows[i].row, by[k].value));
            }
        }
    }
    if by.len() > 0 {
        assert(is_grouped(rows, mine, groups));
        assert(is_grouped(rows, theirs, groups)) by {
            assert forall|g: int, i: int| 0 <= g < groups.len() implies (
            #[trigger] groups[g].rows.contains(i) <==> 0 <= i < rows.len()
                && crate::told::groups::has_key(theirs(rows[i].row), groups[g].values)) by {
                if 0 <= i < rows.len() {
                    assert(mine(rows[i].row) == theirs(rows[i].row));
                }
            }
            assert forall|i: int, k: int|
                0 <= i < rows.len() && 0 <= k < theirs(
                    rows[i].row,
                ).len() implies crate::told::groups::in_a_group(
                groups,
                #[trigger] theirs(rows[i].row)[k],
            ) by {
                assert(mine(rows[i].row) == theirs(rows[i].row));
                assert(crate::told::groups::in_a_group(groups, mine(rows[i].row)[k]));
            }
            assert forall|g: int| 0 <= g < groups.len() implies theirs(
                rows[(#[trigger] groups[g]).rows[0]].row,
            ).contains(groups[g].values) by {
                let first = groups[g].rows[0];
                assert(groups[g].rows.contains(first));
                assert(mine(rows[first].row) == theirs(rows[first].row));
            }
        }
    } else {
        let all = seq![Group { values: Seq::empty(), rows: Seq::new(rows.len(), |i: int| i) }];
        let nothing = Seq::<Value>::empty();
        if rows.len() == 0 {
            assert(Seq::<int>::empty() =~= Seq::new(rows.len(), |i: int| i));
            assert(groups =~= all);
        } else {
            assert(is_grouped(rows, mine, groups));
            assert forall|i: int| 0 <= i < rows.len() implies mine((#[trigger] rows[i]).row)
                == seq![nothing] by {
                let values = key_values(t, cols, by)(rows[i].row);
                assert(values =~= Seq::<Value>::empty());
                assert(values.map_values(|v: Value| choices(v, taken(e, keys.list))) =~= Seq::<
                    Seq<Value>,
                >::empty());
                reveal_with_fuel(opentide_semantics::keys::different_keys, 2);
                assert(seq![nothing].drop_last() =~= Seq::<Seq<Value>>::empty());
                assert(mine(rows[i].row) =~= seq![nothing]);
            }
            assert(mine(rows[0].row)[0] == nothing);
            assert(crate::told::groups::in_a_group(groups, mine(rows[0].row)[0]));
            assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] groups[g]).values
                == nothing by {
                let first = groups[g].rows[0];
                assert(groups[g].rows.contains(first));
                assert(mine(rows[first].row).contains(groups[g].values));
            }
            if groups.len() > 1 {
                assert(as_keys(groups[0].values) != as_keys(groups[1].values));
            }
            assert(groups.len() == 1);
            assert forall|i: int| groups[0].rows.contains(i) <==> 0 <= i < rows.len() by {
                if 0 <= i < rows.len() {
                    assert(mine(rows[i].row)[0] == nothing);
                    assert(crate::told::groups::has_key(mine(rows[i].row), nothing));
                }
            }
            lemma_all_rises(groups[0].rows, rows.len());
            assert(groups =~= all);
        }
    }
}

// What each aggregate gives ----------------------------------------------------------
/// What an aggregate reads of a row, where it reads one.
pub(super) open spec fn value_of(t: Told, cols: Columns, c: Call) -> Option<
    spec_fn(Record) -> Value,
> {
    if counts_rows(c) {
        None
    } else if ends(c) {
        Some(|row: Record| pair_read(t, cols, c, row))
    } else {
        Some(|row: Record| on(t, cols, row, c.args@[0]))
    }
}

/// Which rows it reads, where its field has a condition.
pub(super) open spec fn only_of(t: Told, cols: Columns, f: Field) -> Option<
    spec_fn(Record) -> bool,
> {
    match f.only {
        Some(c) => Some(|row: Record| reads_only(asked(t, cols, row), f.is_filter, c)),
        None => None,
    }
}

/// Whether an aggregate of the module is the one that a call stands for.
pub(super) open spec fn agg_is(c: Call, a: means::Aggregate) -> bool {
    &&& !differs(c) && !splits(c) ==> a.estimate is None
    &&& splits(c) ==> a.agg == means::Agg::Percentile(p_of(c), means::Choice::Set(Method::Linear))
    &&& differs(c) ==> a.agg is Distinct
    &&& a.empty == Some(Value::Missing)
    &&& c.name@ == "count"@ ==> a.agg is Count
    &&& counts_rows(c) ==> a.agg is Count
    &&& c.name@ == "min"@ && !fixes(c) ==> a.agg is Min
    &&& c.name@ == "max"@ && !fixes(c) ==> a.agg is Max
    &&& c.name@ == "sum"@ && !fixes(c) ==> a.agg is Sum
    &&& flags(c) ==> a.agg is Count
    &&& means(c) ==> a.agg is Avg
    &&& gathers(c) ==> a.agg is Distincts && a.max is None
    &&& tops(c) ==> is_top_of(c, a)
    &&& c.name@ == "variance"@ ==> a.agg == means::Agg::Variance(
        means::Choice::Set(Over::Population),
        means::Choice::Set(OfOne::Zero),
    )
    &&& c.name@ == "std_dev"@ ==> a.agg == means::Agg::Stdev(
        means::Choice::Set(Over::Population),
        means::Choice::Set(OfOne::Zero),
    )
    &&& !counts_rows(c) && !ends(c) ==> a.each
    &&& ends(c) ==> is_ranked(a) && (a.agg is Last <==> is_last(c))
}

/// The records of some rows that one condition keeps are those of the rows that another
/// keeps, where the two say the same.
proof fn lemma_kept_members(
    members: Seq<int>,
    records: Seq<Record>,
    of: spec_fn(int) -> Record,
    keep: spec_fn(Record) -> bool,
    stays: spec_fn(int) -> bool,
)
    requires
        records == members.map_values(of),
        forall|k: int|
            0 <= k < members.len() ==> keep(of(#[trigger] members[k])) == stays(members[k]),
    ensures
        records.filter(keep) == members.filter(stays).map_values(of),
    decreases members.len(),
{
    reveal(Seq::filter);
    if members.len() == 0 {
        assert(records.filter(keep) =~= members.filter(stays).map_values(of));
    } else {
        let less = members.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies keep(of(#[trigger] less[k])) == stays(
            less[k],
        ) by {
            assert(less[k] == members[k]);
        }
        assert(records.drop_last() =~= less.map_values(of));
        lemma_kept_members(less, records.drop_last(), of, keep, stays);
        assert(members.last() == members[members.len() - 1]);
        assert(records.last() == of(members.last()));
        assert(records.filter(keep) =~= members.filter(stays).map_values(of));
    }
}

/// A filter that every element meets keeps all.
proof fn lemma_filter_all<A>(of: Seq<A>, keep: spec_fn(A) -> bool)
    requires
        forall|x: A| #[trigger] keep(x),
    ensures
        of.filter(keep) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        lemma_filter_all(of.drop_last(), keep);
        assert(of.filter(keep) =~= of);
    } else {
        assert(of.filter(keep) =~= of);
    }
}

/// What a filter leaves are elements of what it reads.
proof fn lemma_filter_of(of: Seq<int>, keep: spec_fn(int) -> bool)
    ensures
        forall|k: int|
            0 <= k < of.filter(keep).len() ==> of.contains(#[trigger] of.filter(keep)[k]),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let less = of.drop_last();
        lemma_filter_of(less, keep);
        assert(of.last() == of[of.len() - 1]);
        assert forall|k: int| 0 <= k < of.filter(keep).len() implies of.contains(
            #[trigger] of.filter(keep)[k],
        ) by {
            let v = of.filter(keep)[k];
            if k < less.filter(keep).len() {
                assert(less.contains(less.filter(keep)[k]));
                let i = choose|i: int| 0 <= i < less.len() && less[i] == v;
                assert(of[i] == v);
            }
        }
    }
}

/// What holds of each element of some values holds of each that is read of them.
proof fn lemma_read_each(values: Seq<Value>, good: spec_fn(Value) -> bool)
    requires
        forall|k: int, e: Value|
            0 <= k < values.len() && #[trigger] listed(one(#[trigger] values[k])).contains(e)
                ==> good(e),
    ensures
        forall|j: int|
            0 <= j < read_values(values).len() ==> good(#[trigger] read_values(values)[j]),
    decreases values.len(),
{
    if values.len() > 0 {
        let less = values.drop_last();
        assert forall|k: int, e: Value|
            0 <= k < less.len() && #[trigger] listed(one(#[trigger] less[k])).contains(
                e,
            ) implies good(e) by {
            assert(less[k] == values[k]);
        }
        lemma_read_each(less, good);
        let all = read_values(values);
        let before = read_values(less);
        assert(values.last() == values[values.len() - 1]);
        assert forall|j: int| 0 <= j < all.len() implies good(#[trigger] all[j]) by {
            if j < before.len() {
                assert(all[j] == before[j]);
            } else {
                let v = one(values[values.len() - 1]);
                assert(all[j] == listed(v)[j - before.len()]);
                assert(listed(v).contains(all[j]));
            }
        }
    }
}

/// Which rows an aggregate reads, and what the engine reads of them.
#[verifier::spinoff_prover]
proof fn lemma_agg_reads(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    i: int,
    members: Seq<int>,
    read: Seq<int>,
    records: Seq<Record>,
    keep: spec_fn(Record) -> bool,
)
    requires
        stats_ready(t, cols, of),
        0 <= i < of.gives@.len(),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < rows.len(),
        read == counted(rows, members, only_of(t, cols, of.gives@[i])),
        records == members.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row)),
        forall|r: Record| #[trigger]
            keep(r) == match of.gives@[i].only {
                Some(c) => reads_only(
                    asked(t, rows_cols(t, cols, of), r),
                    of.gives@[i].is_filter,
                    c,
                ),
                None => true,
            },
    ensures
        records.filter(keep) == read.map_values(
            |n: int| keyed_row(t, cols, rows, of.by@, rows[n].row),
        ),
        forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len(),
{
    let f = of.gives@[i];
    let record = |n: int| keyed_row(t, cols, rows, of.by@, rows[n].row);
    assert(records =~= members.map_values(record));
    match f.only {
        Some(c) => {
            let stays = |n: int| reads_only(asked(t, cols, rows[n].row), f.is_filter, c);
            assert forall|k: int| 0 <= k < members.len() implies keep(record(#[trigger] members[k]))
                == stays(members[k]) by {
                let row = rows[members[k]].row;
                assert(stats_row_ok(t, cols, of, rows, row));
                assert(only_ok(t, cols, of, rows, f.is_filter, c, row));
            }
            lemma_kept_members(members, records, record, keep, stays);
            lemma_filter_of(members, stays);
            let says = only_of(t, cols, f)->Some_0;
            assert(read == members.filter(|n: int| says(rows[n].row)));
            assert(read == members.filter(stays)) by {
                assert forall|g: spec_fn(int) -> bool|
                    (forall|n: int| #[trigger] g(n) == stays(n)) implies #[trigger] members.filter(
                    g,
                ) == members.filter(stays) by {
                    lemma_kept_same(members, g, stays);
                }
            }
        },
        None => {
            lemma_filter_all(records, keep);
        },
    }
    assert forall|k: int| 0 <= k < read.len() implies 0 <= #[trigger] read[k] < rows.len() by {
        assert(members.contains(read[k]));
        let j = choose|j: int| 0 <= j < members.len() && members[j] == read[k];
        assert(0 <= members[j] < rows.len());
    }
}

/// Two conditions that say the same keep the same.
proof fn lemma_kept_same(of: Seq<int>, f: spec_fn(int) -> bool, g: spec_fn(int) -> bool)
    requires
        forall|n: int| #[trigger] f(n) == g(n),
    ensures
        of.filter(f) == of.filter(g),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        lemma_kept_same(of.drop_last(), f, g);
    }
}

/// The number of different values that a `COUNT_DISTINCT` says is one the meaning allows.
proof fn lemma_agg_differs(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    a: means::Aggregate,
    i: int,
    read: Seq<int>,
    v: Value,
)
    requires
        t.env == e,
        estimates_ok(t, cols, of, rows),
        0 <= i < of.gives@.len(),
        differs(call_in(of.gives@[i].value)),
        reads_one(call_in(of.gives@[i].value)),
        !counts_rows(call_in(of.gives@[i].value)),
        a.each,
        a.agg is Distinct,
        forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len(),
        is_told(e, a, rows, read, value_of(t, cols, call_in(of.gives@[i].value)), v),
    ensures
        super::stages::is_distinct(
            t,
            present(read_of(true, rows, read, value_of(t, cols, call_in(of.gives@[i].value))->0)),
            precision_in(t, call_in(of.gives@[i].value)),
            v,
        ),
        is_plain(v),
        is_flat(v),
{
    lemma_ends_apart(call_in(of.gives@[i].value));
    let value = value_of(t, cols, call_in(of.gives@[i].value))->0;
    let all = read_of(true, rows, read, value);
    let exact = found_in(t, cols, of, rows, i, read);
    let any = choose|any: Value| #[trigger]
        is_exactly(e, a, rows, read, Some(value), any) && (v == any || (a.estimate is Some
            && exists|site: Site| v == #[trigger] (e.estimates)(site, any)));
    let order = choose|order: Seq<int>| #[trigger]
        opentide_semantics::env::is_order(order, read_of(a.each, rows, read, value).len()) && {
            let every = order.map_values(|i: int| read_of(a.each, rows, read, value)[i]);
            any == opentide_semantics::aggregate::aggregated(e, a, every, present(every))
        };
    let every = order.map_values(|i: int| all[i]);
    assert(every =~= order.map_values(|i: int| read_of(a.each, rows, read, value)[i]));
    lemma_present_taken(all, order);
    super::stats_values::lemma_different_taken(present(all), present(every));
    assert(any == exact);
    let somewhere = (t.env.estimates)(arbitrary::<Site>(), exact);
    assert(exact->Int_0 <= precision_in(t, call_in(of.gives@[i].value))) by {
        assert((t.env.estimates)(arbitrary::<Site>(), found_in(t, cols, of, rows, i, read))
            == somewhere);
    }
}

/// A `MEDIAN` or a `PERCENTILE` gives what the meaning asks the engine for.
#[verifier::spinoff_prover]
proof fn lemma_agg_splits(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    a: means::Aggregate,
    i: int,
    read: Seq<int>,
    each: Seq<Value>,
    v: Value,
)
    requires
        t.env == e,
        percentiles_told(t, cols, of, rows),
        0 <= i < of.gives@.len(),
        splits(call_in(of.gives@[i].value)),
        reads_one(call_in(of.gives@[i].value)),
        !counts_rows(call_in(of.gives@[i].value)),
        agg_is(call_in(of.gives@[i].value), a),
        a.each,
        forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len(),
        values_at(t, cols, of, rows, i, read) == read_values(each),
        is_told(e, a, rows, read, value_of(t, cols, call_in(of.gives@[i].value)), v),
    ensures
        super::stages::is_percentile(t, read_values(each), p_of(call_in(of.gives@[i].value)), v),
        is_plain(v),
        is_flat(v),
{
    let c = call_in(of.gives@[i].value);
    lemma_ends_apart(c);
    letters!["median" "percentile" "first" "last" "earliest" "latest"];
    assert("median"@[0] == 'm' && "percentile"@[0] == 'p' && "first"@[0] == 'f' && "last"@[0] == 'l'
        && "earliest"@[0] == 'e' && "latest"@[0] == 'l' && "latest"@.len() == 6 && "median"@.len()
        == 6 && "last"@.len() == 4);
    assert(!ends(c));
    assert(!is_ranked(a)) by {
        reveal(is_ranked);
    }
    let value = value_of(t, cols, c)->0;
    let all = read_of(true, rows, read, value);
    let values = read_values(each);
    let p = p_of(c);
    reveal(percentiles_told);
    let any = choose|any: Value| #[trigger]
        is_exactly(e, a, rows, read, Some(value), any) && (v == any || (a.estimate is Some
            && exists|site: Site| v == #[trigger] (e.estimates)(site, any)));
    let order = choose|order: Seq<int>| #[trigger]
        opentide_semantics::env::is_order(order, read_of(a.each, rows, read, value).len()) && {
            let every = order.map_values(|i: int| read_of(a.each, rows, read, value)[i]);
            any == opentide_semantics::aggregate::aggregated(e, a, every, present(every))
        };
    let every = order.map_values(|i: int| all[i]);
    let there = present(every);
    assert(every =~= order.map_values(|i: int| read_of(a.each, rows, read, value)[i]));
    lemma_present_taken(all, order);
    assert(there.to_multiset() == values.to_multiset());
    let exact = super::stages::between_ranks(there, p);
    if c.name@ == "percentile"@ {
        lemma_percent_within(c.args@[1]);
    }
    assert(any == exact);
    let site = if v == any {
        arbitrary::<Site>()
    } else {
        choose|site: Site| v == #[trigger] (e.estimates)(site, any)
    };
    assert(estimate_allowed(t, values_at(t, cols, of, rows, i, read), p, there, site));
    if v == any && values.len() == 0 {
        assert(there =~= Seq::<Value>::empty()) by {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;

            assert(there.len() == there.to_multiset().len());
            assert(values.len() == values.to_multiset().len());
        }
    }
}

/// Of the values that a `VALUES` reads, those that are equal are written alike.
proof fn lemma_agg_gathers(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    i: int,
    read: Seq<int>,
    each: Seq<Value>,
)
    requires
        0 <= i < of.gives@.len(),
        gathers(call_in(of.gives@[i].value)),
        !counts_rows(call_in(of.gives@[i].value)),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len(),
        each.len() == read.len(),
        forall|k: int|
            0 <= k < read.len() ==> one(#[trigger] each[k]) == one(
                on(t, cols, rows[read[k]].row, call_in(of.gives@[i].value).args@[0]),
            ),
    ensures
        forall|a: int, b: int|
            0 <= a < read_values(each).len() && 0 <= b < read_values(each).len() && key(
                #[trigger] read_values(each)[a],
            ) == key(#[trigger] read_values(each)[b]) ==> read_values(each)[a] == read_values(
                each,
            )[b],
{
    lemma_ends_apart(call_in(of.gives@[i].value));
    let c = call_in(of.gives@[i].value);
    let x = c.args@[0];
    let held = |e: Value|
        exists|k: int|
            0 <= k < rows.len() && #[trigger] listed(
                one(on(t, cols, (#[trigger] rows[k]).row, x)),
            ).contains(e);
    assert forall|k: int, e: Value|
        0 <= k < each.len() && #[trigger] listed(one(#[trigger] each[k])).contains(e) implies held(
        e,
    ) by {
        let n = read[k];
        assert(listed(one(on(t, cols, rows[n].row, x))).contains(e));
    }
    lemma_read_each(each, held);
    let values = read_values(each);
    assert forall|a: int, b: int|
        0 <= a < values.len() && 0 <= b < values.len() && key(#[trigger] values[a]) == key(
            #[trigger] values[b],
        ) implies values[a] == values[b] by {
        assert(held(values[a]) && held(values[b]));
        let k = choose|k: int|
            0 <= k < rows.len() && #[trigger] listed(
                one(on(t, cols, (#[trigger] rows[k]).row, x)),
            ).contains(values[a]);
        assert(stats_row_ok(t, cols, of, rows, rows[k].row));
        assert(arg_ok(t, cols, of, rows, c, rows[k].row));
        assert(written_alike(t, cols, rows, x, on(t, cols, rows[k].row, x)));
    }
}

/// What a `VALUES` gives is the different values that it reads, in an order that the engine
/// picks.
#[verifier::spinoff_prover]
proof fn lemma_agg_values(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    a: means::Aggregate,
    i: int,
    read: Seq<int>,
    each: Seq<Value>,
    v: Value,
)
    requires
        0 <= i < of.gives@.len(),
        gathers(call_in(of.gives@[i].value)),
        !counts_rows(call_in(of.gives@[i].value)),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len(),
        each.len() == read.len(),
        forall|k: int|
            0 <= k < read.len() ==> one(#[trigger] each[k]) == one(
                on(t, cols, rows[read[k]].row, call_in(of.gives@[i].value).args@[0]),
            ) && flat(on(t, cols, rows[read[k]].row, call_in(of.gives@[i].value).args@[0])),
        present(read_of(true, rows, read, value_of(t, cols, call_in(of.gives@[i].value))->0))
            == read_values(each),
        a.each && a.agg is Distincts && a.max is None && a.estimate is None && a.empty == Some(
            Value::Missing,
        ),
        is_told(e, a, rows, read, value_of(t, cols, call_in(of.gives@[i].value)), v),
    ensures
        super::stages::in_any_order(different(read_values(each)), one(v)),
        is_flat(v),
        whole_value(v),
{
    hide(stats_row_ok);
    hide(on);
    lemma_ends_apart(call_in(of.gives@[i].value));
    let c = call_in(of.gives@[i].value);
    let value = value_of(t, cols, c)->0;
    let values = read_values(each);
    let all = read_of(true, rows, read, value);
    assert(is_exactly(e, a, rows, read, Some(value), v));
    let order = choose|order: Seq<int>| #[trigger]
        opentide_semantics::env::is_order(order, read_of(a.each, rows, read, value).len()) && {
            let every = order.map_values(|i: int| read_of(a.each, rows, read, value)[i]);
            v == opentide_semantics::aggregate::aggregated(e, a, every, present(every))
        };
    let every = order.map_values(|i: int| all[i]);
    let there = present(every);
    assert(every =~= order.map_values(|i: int| read_of(a.each, rows, read, value)[i]));
    lemma_present_taken(all, order);
    let no_list = |e: Value| is_plain(e);
    assert forall|k: int, e: Value|
        0 <= k < each.len() && #[trigger] listed(one(#[trigger] each[k])).contains(
            e,
        ) implies no_list(e) by {
        lemma_flat_one(on(t, cols, rows[read[k]].row, c.args@[0]), e);
    }
    lemma_read_each(each, no_list);
    lemma_agg_gathers(t, cols, of, rows, i, read, each);
    lemma_values_arranged(values, there);
    let found = different(there);
    assert(v == if found.len() == 0 {
        Value::Missing
    } else {
        Value::List(found)
    });
    reveal_with_fuel(one, 3);
    if found.len() == 1 {
        assert(!(found[0] is List));
    }
    assert(one(v) == super::stages::shaped(found));
    super::stats_values::lemma_different_of(there);
    assert forall|i: int| 0 <= i < found.len() implies !((#[trigger] found[i]) is Missing) by {
        assert(there.contains(found[i]));
        let k = choose|k: int| 0 <= k < there.len() && there[k] == found[i];
        broadcast use vstd::seq_lib::group_filter_ensures;

        assert(every.filter(|v: Value| !(v is Missing)).contains(there[k]));
    }
}

/// What the other aggregates give: the number of the values, the least or the greatest of
/// them, their sum or their mean.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_agg_folds(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    a: means::Aggregate,
    i: int,
    read: Seq<int>,
    each: Seq<Value>,
    v: Value,
)
    requires
        0 <= i < of.gives@.len(),
        field_ready(t, cols, of, of.gives@[i]),
        !counts_rows(call_in(of.gives@[i].value)),
        !differs(call_in(of.gives@[i].value)) && !gathers(call_in(of.gives@[i].value)),
        !tops(call_in(of.gives@[i].value)),
        !splits(call_in(of.gives@[i].value)),
        !ends(call_in(of.gives@[i].value)),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len(),
        each.len() == read.len(),
        forall|k: int|
            0 <= k < read.len() ==> one(#[trigger] each[k]) == one(
                on(t, cols, rows[read[k]].row, call_in(of.gives@[i].value).args@[0]),
            ) && flat(on(t, cols, rows[read[k]].row, call_in(of.gives@[i].value).args@[0])),
        present(read_of(true, rows, read, value_of(t, cols, call_in(of.gives@[i].value))->0))
            == read_values(each),
        agg_is(call_in(of.gives@[i].value), a),
        is_told(e, a, rows, read, value_of(t, cols, call_in(of.gives@[i].value)), v),
    ensures
        !(v is List),
        ({
            let c = call_in(of.gives@[i].value);
            let values = read_values(each);
            if ranks(c) {
                is_extreme(values, c.name@ == "max"@, v)
            } else if adds(c) {
                &&& c.name@ == "sum"@ ==> super::stages::is_sum(
                    values,
                    whole_type(type_of(cols, c.args@[0])),
                    v,
                )
                &&& means(c) ==> v == if values.len() == 0 {
                    Value::Missing
                } else {
                    opentide_semantics::aggregate::mean(values)
                }
            } else if c.name@ == "variance"@ {
                v == super::stages::variance_of(values)
            } else if c.name@ == "std_dev"@ {
                v == super::stages::deviation_of(values)
            } else {
                v == Value::Int(values.len() as int)
            }
        }),
        is_flat(v),
{
    hide(end_ok);
    hide(pair_read);
    hide(is_ranked);
    hide(written_alike);
    hide(covered);
    hide(steady);
    hide(only_ok);
    hide(key_ok);
    hide(on);
    lemma_ends_apart(call_in(of.gives@[i].value));
    letters!["count" "min" "max" "sum" "avg" "variance"];
    assert("count"@[0] == 'c' && "min"@[1] == 'i' && "max"@[1] == 'a' && "sum"@[0] == 's'
        && "avg"@[0] == 'a' && "variance"@[0] == 'v' && "variance"@.len() == 8 && "count"@.len()
        == 5 && "min"@.len() == 3 && "max"@.len() == 3 && "sum"@.len() == 3 && "avg"@.len() == 3);
    let c = call_in(of.gives@[i].value);
    let x = c.args@[0];
    let value = value_of(t, cols, c)->0;
    assert(!is_ranked(a)) by {
        reveal(is_ranked);
    }
    let values = read_values(each);
    let all = read_of(true, rows, read, value);
    assert(is_exactly(e, a, rows, read, Some(value), v));
    let order = choose|order: Seq<int>| #[trigger]
        opentide_semantics::env::is_order(order, read_of(a.each, rows, read, value).len()) && {
            let every = order.map_values(|i: int| read_of(a.each, rows, read, value)[i]);
            v == opentide_semantics::aggregate::aggregated(
                e,
                a,
                every,
                opentide_semantics::function::present(every),
            )
        };
    let every = order.map_values(|i: int| all[i]);
    let there = opentide_semantics::function::present(every);
    assert(every =~= order.map_values(|i: int| read_of(a.each, rows, read, value)[i]));
    lemma_present_taken(all, order);
    assert(there.to_multiset() == values.to_multiset() && there.len() == values.len());
    let no_list = |e: Value| is_plain(e);
    assert forall|k: int, e: Value|
        0 <= k < each.len() && #[trigger] listed(one(#[trigger] each[k])).contains(
            e,
        ) implies no_list(e) by {
        let raw = value(rows[read[k]].row);
        assert(one(each[k]) == one(raw) && flat(raw));
        lemma_flat_one(raw, e);
    }
    lemma_read_each(each, no_list);
    if ranks(c) {
        let as_is = |e: Value| as_sorted(e) == e;
        assert forall|k: int, e: Value|
            0 <= k < each.len() && #[trigger] listed(one(#[trigger] each[k])).contains(
                e,
            ) implies as_is(e) by {
            assert(one(each[k]) == one(value(rows[read[k]].row)));
            assert(stats_row_ok(t, cols, of, rows, rows[read[k]].row));
            assert(arg_ok(t, cols, of, rows, c, rows[read[k]].row));
        }
        lemma_read_each(each, as_is);
        let greatest = c.name@ == "max"@;
        lemma_extreme_taken(values, there, greatest);
        assert(is_extreme(values, greatest, v));
        if values.len() > 0 {
            let n = choose|n: int| 0 <= n < values.len() && v == #[trigger] values[n];
            assert(no_list(values[n]));
        }
    } else if adds(c) {
        let whole = whole_type(type_of(cols, x));
        let number = |e: Value| e is Int || e is Real && !whole;
        assert forall|k: int, e: Value|
            0 <= k < each.len() && #[trigger] listed(one(#[trigger] each[k])).contains(
                e,
            ) implies number(e) by {
            assert(one(each[k]) == one(value(rows[read[k]].row)));
            assert(stats_row_ok(t, cols, of, rows, rows[read[k]].row));
            assert(arg_ok(t, cols, of, rows, c, rows[read[k]].row));
        }
        lemma_read_each(each, number);
        super::stats_values::lemma_added_taken(values, there, whole);
        assert(v == if values.len() == 0 {
            Value::Missing
        } else if a.agg is Sum {
            opentide_semantics::aggregate::total(values)
        } else {
            opentide_semantics::aggregate::mean(values)
        });
        super::stats_values::lemma_is_sum(values, whole);
        assert(is_plain(v));
    } else if varies(c) {
        let number = |e: Value| e is Int || e is Real && !whole_type(type_of(cols, x));
        assert forall|k: int, e: Value|
            0 <= k < each.len() && #[trigger] listed(one(#[trigger] each[k])).contains(
                e,
            ) implies number(e) by {
            assert(one(each[k]) == one(value(rows[read[k]].row)));
            assert(stats_row_ok(t, cols, of, rows, rows[read[k]].row));
            assert(arg_ok(t, cols, of, rows, c, rows[read[k]].row));
        }
        lemma_read_each(each, number);
        super::stats_values::lemma_added_taken(values, there, whole_type(type_of(cols, x)));
        assert(c.name@ == "variance"@ ==> v == super::stages::variance_of(values));
        assert(c.name@ == "std_dev"@ ==> v == super::stages::deviation_of(values));
    } else {
        assert(v == Value::Int(values.len() as int));
    }
}

/// The values of a `MIN` or a `MAX` that is ready go by their own order.
proof fn lemma_own_order(t: Told, cols: Columns, of: Stats, rows: Table, i: int)
    requires
        estimates_ok(t, cols, of, rows),
        0 <= i < of.gives@.len(),
        field_ready(t, cols, of, of.gives@[i]),
        reads_one(call_in(of.gives@[i].value)),
        !counts_rows(call_in(of.gives@[i].value)),
        ranks(call_in(of.gives@[i].value)),
    ensures
        !asks_order(t, rows_cols(t, cols, of), call_in(of.gives@[i].value).args@[0]),
{
    let kc = rows_cols(t, cols, of);
    let x = call_in(of.gives@[i].value).args@[0];
    assert(type_of(kc, x) == type_of(cols, x));
    assert(order_name(kc, x) == mapping_id(asked(t, kc, Seq::empty()), x));
}

/// The same of a `FIRST` and a `LAST`.
#[verifier::spinoff_prover]
proof fn lemma_end_call(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    a: means::Aggregate,
    i: int,
    read: Seq<int>,
    v: Value,
)
    requires
        0 <= i < of.gives@.len(),
        field_ready(t, cols, of, of.gives@[i]),
        ends(call_in(of.gives@[i].value)),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len(),
        agg_is(call_in(of.gives@[i].value), a),
        is_told(e, a, rows, read, value_of(t, cols, call_in(of.gives@[i].value)), v),
    ensures
        call_is(
            t,
            rows_cols(t, cols, of),
            of.gives@[i].value,
            read.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row)),
            one(v),
        ),
        one(v) is List ==> !gives_one(cols, call_in(of.gives@[i].value)),
        is_flat(v),
        whole_value(v),
{
    hide(stats_row_ok);
    hide(field_ready);
    hide(super::stages::is_first);
    hide(on);
    hide(single);
    letters!["first" "last" "count" "present" "absent" "sum" "avg" "std_dev" "variance" "count_distinct"
        "median" "percentile" "median_absolute_deviation" "min" "max" "values" "sample" "top"];
    assert("first"@[0] == 'f' && "last"@[0] == 'l' && "count"@[0] == 'c' && "present"@[0] == 'p'
        && "absent"@[0] == 'a' && "sum"@[0] == 's' && "avg"@[0] == 'a' && "std_dev"@[0] == 's'
        && "variance"@[0] == 'v' && "count_distinct"@[0] == 'c' && "median"@[0] == 'm'
        && "percentile"@[0] == 'p' && "median_absolute_deviation"@[0] == 'm' && "min"@[0] == 'm'
        && "max"@[0] == 'm' && "values"@[0] == 'v' && "sample"@[0] == 's' && "top"@[0] == 't');
    let c = call_in(of.gives@[i].value);
    let kc = rows_cols(t, cols, of);
    lemma_ends_apart(c);
    assert(agg_proved(of.gives@[i].value) && !row_free(c.args@[0])) by {
        reveal(field_ready);
    }
    letters!["earliest" "latest"];
    assert("earliest"@[0] == 'e' && "earliest"@.len() == 8 && "latest"@[0] == 'l' && "latest"@[2]
        == 't' && "latest"@.len() == 6 && "values"@.len() == 6 && "values"@[2] == 'l'
        && "variance"@.len() == 8 && "median"@.len() == 6 && "sample"@.len() == 6 && "absent"@.len()
        == 6 && "count"@.len() == 5 && "first"@.len() == 5);
    if named(c) {
        let by = |r: Record| on(t, kc, r, c.args@[1]);
        lemma_agg_ends(t, cols, of, rows, e, a, i, read, by, v);
    } else {
        let by = |r: Record| value_at(r, stored(kc, "@timestamp"@));
        lemma_agg_ends(t, cols, of, rows, e, a, i, read, by, v);
    }
}

/// What the module's aggregate gives of the rows it reads is what the engine's gives of
/// their records, and a list only where the meaning says that there may be one.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_agg_call(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    a: means::Aggregate,
    i: int,
    read: Seq<int>,
    v: Value,
)
    requires
        t.env == e,
        estimates_ok(t, cols, of, rows),
        stats_ready(t, cols, of),
        0 <= i < of.gives@.len(),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        forall|k: int| 0 <= k < read.len() ==> 0 <= #[trigger] read[k] < rows.len(),
        agg_is(call_in(of.gives@[i].value), a),
        is_told(e, a, rows, read, value_of(t, cols, call_in(of.gives@[i].value)), v),
    ensures
        call_is(
            t,
            rows_cols(t, cols, of),
            of.gives@[i].value,
            read.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row)),
            one(shown(call_in(of.gives@[i].value), v)),
        ),
        one(v) is List ==> !gives_one(cols, call_in(of.gives@[i].value)),
        is_flat(v),
        whole_value(v),
        flags(call_in(of.gives@[i].value)) ==> v is Int,
{
    hide(is_flat);
    hide(flat);
    hide(whole_value);
    hide(written_alike);
    hide(covered);
    hide(steady);
    hide(estimates_ok);
    hide(only_ok);
    hide(keys_ok);
    hide(proved);
    hide(row_free);
    hide(has_aggregate);
    hide(typed);
    letters!["count" "min" "max" "present" "absent" "sum" "avg" "std_dev" "variance" "count_distinct" "median" "percentile"
        "median_absolute_deviation" "values" "top" "sample"];
    assert("top"@[0] == 't' && "sample"@[0] == 's' && "sample"@.len() == 6);
    assert("variance"@[0] == 'v' && "variance"@[2] == 'r' && "values"@[2] == 'l'
        && "variance"@.len() == 8 && "values"@.len() == 6 && "std_dev"@[0] == 's' && "present"@[0]
        == 'p' && "absent"@[0] == 'a');
    assert("count"@[0] == 'c' && "min"@[1] == 'i' && "max"@[1] == 'a' && "min"@.len() == 3
        && "max"@.len() == 3 && "sum"@[0] == 's' && "avg"@[0] == 'a' && "count"@.len() == 5
        && "values"@[0] == 'v');
    let kc = rows_cols(t, cols, of);
    let f = of.gives@[i];
    let c = call_in(f.value);
    assert(field_ready(t, cols, of, f));
    lemma_ends_apart(c);
    if ends(c) {
        lemma_end_call(t, cols, of, rows, e, a, i, read, v);
        return;
    }
    let records = read.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row));
    if counts_rows(c) && c.args@.len() > 0 && !(c.args@[0].says is Star) {
        assert(is_flat(v)) by {
            reveal(is_flat);
        }
        lemma_plain_whole(v);
        fixed::lemma_rows_told(t, kc, c, records, v);
        return;
    }
    if !counts_rows(c) {
        let x = c.args@[0];
        let value = value_of(t, cols, c)->Some_0;
        let each = column_of_rows(t, kc, c, 0, records);
        assert forall|k: int| 0 <= k < read.len() implies one(#[trigger] each[k]) == one(
            value(rows[read[k]].row),
        ) && flat(value(rows[read[k]].row)) by {
            assert(0 <= read[k] < rows.len());
            assert(stats_row_ok(t, cols, of, rows, rows[read[k]].row));
            assert(arg_ok(t, cols, of, rows, c, rows[read[k]].row));
            assert(each[k] == on(t, kc, records[k], x));
        }
        assert forall|k: int| 0 <= k < read.len() implies flat(
            value(rows[#[trigger] read[k]].row),
        ) by {
            assert(one(each[k]) == one(value(rows[read[k]].row)));
        }
        lemma_read_rows(rows, read, value, each);
        let values = read_values(each);
        let all = read_of(true, rows, read, value);
        if differs(c) {
            lemma_read_rows(rows, read, value, each);
            lemma_agg_differs(t, cols, of, rows, e, a, i, read, v);
            lemma_plain_whole(v);
            assert(!row_free(x));
            return;
        }
        if splits(c) {
            assert(percentiles_told(t, cols, of, rows)) by {
                reveal(estimates_ok);
            }
            assert(a.each);
            lemma_agg_splits(t, cols, of, rows, e, a, i, read, each, v);
            lemma_plain_whole(v);
            assert(!row_free(x));
            if c.name@ == "percentile"@ {
                lemma_percent_constant(t, c.args@[1]);
            }
            return;
        }
        if gathers(c) {
            lemma_agg_values(t, cols, of, rows, e, a, i, read, each, v);
            assert(!row_free(x));
            return;
        }
        if tops(c) {
            lemma_agg_tops(t, cols, of, rows, e, a, i, read, each, v);
            lemma_top_written(t, c);
            assert(!row_free(x));
            return;
        }
        lemma_agg_folds(t, cols, of, rows, e, a, i, read, each, v);
        assert(!row_free(x));
        if ranks(c) {
            lemma_own_order(t, cols, of, rows, i);
        }
        assert(!(v is Map)) by {
            reveal(is_flat);
        }
    } else {
        reveal(is_flat);
    }
    lemma_plain_whole(v);
}

/// The elements of a value that is no list with a list in it are no lists.
proof fn lemma_flat_one(v: Value, e: Value)
    requires
        flat(v),
        listed(one(v)).contains(e),
    ensures
        is_plain(e),
        e is Missing ==> v is Missing || v == Value::List(seq![Value::Missing]),
{
    let k = choose|k: int| 0 <= k < listed(one(v)).len() && listed(one(v))[k] == e;
    reveal_with_fuel(one, 2);
    if let Value::List(items) = v {
        if items.len() == 1 {
            assert(is_plain(items[0]));
            assert(one(v) == items[0]);
        } else {
            assert(is_plain(items[k]));
        }
    }
}

/// What the module gives for a field of a group is what [`field_is`] asks.
pub(super) proof fn lemma_field_is(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    a: means::Aggregate,
    i: int,
    members: Seq<int>,
    key_row: Record,
    v: Value,
)
    requires
        t.env == e,
        estimates_ok(t, cols, of, rows),
        stats_ready(t, cols, of),
        0 <= i < of.gives@.len(),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < rows.len(),
        agg_is(call_in(of.gives@[i].value), a),
        is_told(
            e,
            a,
            rows,
            counted(rows, members, only_of(t, cols, of.gives@[i])),
            value_of(t, cols, call_in(of.gives@[i].value)),
            v,
        ),
    ensures
        field_is(
            t,
            rows_cols(t, cols, of),
            of.by@,
            of.gives@[i],
            members.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row)),
            key_row,
            one(shown(call_in(of.gives@[i].value), v)),
        ),
        one(v) is List ==> !gives_one(cols, call_in(of.gives@[i].value)),
        is_flat(v),
        whole_value(v),
        flags(call_in(of.gives@[i].value)) ==> v is Int,
{
    let kc = rows_cols(t, cols, of);
    let f = of.gives@[i];
    assert(field_ready(t, cols, of, f));
    let records = members.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row));
    let read = counted(rows, members, only_of(t, cols, f));
    let got = read.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row));
    assert forall|keep: spec_fn(Record) -> bool|
        (forall|r: Record| #[trigger]
            keep(r) == match f.only {
                Some(c) => reads_only(asked(t, kc, r), f.is_filter, c),
                None => true,
            }) implies #[trigger] records.filter(keep) == got by {
        lemma_agg_reads(t, cols, of, rows, i, members, read, records, keep);
    }
    let keep = |r: Record|
        match f.only {
            Some(condition) => reads_only(asked(t, kc, r), f.is_filter, condition),
            None => true,
        };
    lemma_agg_reads(t, cols, of, rows, i, members, read, records, keep);
    lemma_agg_call(t, cols, of, rows, e, a, i, read, v);
    let said = |x: Expr| one(shown(call_in(f.value), v));
    assert forall|x: Expr|
        #![trigger said(x)]
        part_of(x, f.value) && is_aggregate_call(x) implies call_is(t, kc, x, got, said(x)) by {
        lemma_parts_of(x, f.value);
    }
    assert(one(shown(call_in(f.value), v)) == over_value(t, kc, key_row, of.by@, said, f.value));
}

// The columns after ------------------------------------------------------------------
/// The columns of what a `STATS` gives.
pub(super) open spec fn stats_cols(t: Told, cols: Columns, of: Stats) -> Columns {
    super::stages::given_columns(
        t,
        rows_cols(t, cols, of),
        of.gives@,
        true,
        key_columns(t, cols, of.by@, true, super::stages::closed(Map::empty())),
    )
}

/// The columns of some keys, each under its own name.
proof fn lemma_key_columns(t: Told, cols: Columns, by: Seq<Field>, to: Columns)
    ensures
        ({
            let after = key_columns(t, cols, by, true, to);
            &&& after.clock == to.clock && after.open == to.open && after.ecs == to.ecs
            &&& forall|name: Text| #[trigger]
                after.known.contains_key(name) ==> to.known.contains_key(name) && after.known[name]
                    == to.known[name] || after.known[name].stored == doubled(name) && exists|k: int|

                    0 <= k < by.len() && title(t, #[trigger] by[k]) == Some(name)
        }),
    decreases by.len(),
{
    if by.len() > 0 {
        let less = by.drop_last();
        lemma_key_columns(t, cols, less, to);
        let before = key_columns(t, cols, less, true, to);
        let after = key_columns(t, cols, by, true, to);
        assert forall|name: Text| #[trigger] after.known.contains_key(name) implies (
        to.known.contains_key(name) && after.known[name] == to.known[name]) || (
        after.known[name].stored == doubled(name) && exists|k: int|
            0 <= k < by.len() && title(t, #[trigger] by[k]) == Some(name)) by {
            if title(t, by.last()) == Some(name) {
                assert(by[by.len() - 1] == by.last());
            } else {
                assert(before.known.contains_key(name) && after.known[name] == before.known[name]);
                if exists|k: int|
                    0 <= k < less.len() && title(t, #[trigger] less[k]) == Some(name) {
                    let k = choose|k: int|
                        0 <= k < less.len() && title(t, #[trigger] less[k]) == Some(name);
                    assert(by[k] == less[k]);
                }
            }
        }
    }
}

/// The columns of some aggregates, each under its own name.
proof fn lemma_given_columns(t: Told, cols: Columns, gives: Seq<Field>, to: Columns)
    ensures
        ({
            let after = super::stages::given_columns(t, cols, gives, true, to);
            &&& after.clock == to.clock && after.open == to.open && after.ecs == to.ecs
            &&& forall|name: Text| #[trigger]
                after.known.contains_key(name) ==> to.known.contains_key(name) && after.known[name]
                    == to.known[name] || after.known[name].stored == doubled(name) && exists|k: int|

                    0 <= k < gives.len() && title(t, #[trigger] gives[k]) == Some(name)
        }),
    decreases gives.len(),
{
    if gives.len() > 0 {
        let less = gives.drop_last();
        lemma_given_columns(t, cols, less, to);
        let before = super::stages::given_columns(t, cols, less, true, to);
        let after = super::stages::given_columns(t, cols, gives, true, to);
        assert forall|name: Text| #[trigger] after.known.contains_key(name) implies (
        to.known.contains_key(name) && after.known[name] == to.known[name]) || (
        after.known[name].stored == doubled(name) && exists|k: int|
            0 <= k < gives.len() && title(t, #[trigger] gives[k]) == Some(name)) by {
            if title(t, gives.last()) == Some(name) {
                assert(gives[gives.len() - 1] == gives.last());
            } else {
                assert(before.known.contains_key(name) && after.known[name] == before.known[name]);
                if exists|k: int|
                    0 <= k < less.len() && title(t, #[trigger] less[k]) == Some(name) {
                    let k = choose|k: int|
                        0 <= k < less.len() && title(t, #[trigger] less[k]) == Some(name);
                    assert(gives[k] == less[k]);
                }
            }
        }
    }
}

/// Whether the column of one of some aggregates may hold a list, where no other has its name.
proof fn lemma_given_one(t: Told, cols: Columns, gives: Seq<Field>, to: Columns, k: int, name: Text)
    requires
        names_once(t, gives),
        0 <= k < gives.len(),
        title(t, gives[k]) == Some(name),
    ensures
        ({
            let after = super::stages::given_columns(t, cols, gives, true, to);
            after.known.contains_key(name) && after.known[name].single == over_single(
                cols,
                gives[k].value,
            )
        }),
    decreases gives.len(),
{
    let less = gives.drop_last();
    let last = gives.len() - 1;
    assert(gives.last() == gives[last]);
    if k < last {
        assert(names_once(t, less)) by {
            assert forall|i: int, j: int| 0 <= i < j < less.len() implies title(
                t,
                #[trigger] less[i],
            ) != title(t, #[trigger] less[j]) by {
                assert(title(t, gives[i]) != title(t, gives[j]));
            }
        }
        assert(title(t, gives[k]) != title(t, gives[last]));
        assert(less[k] == gives[k]);
        lemma_given_one(t, cols, less, to, k, name);
    }
}

/// Whether no column of a row is a list.
pub(super) open spec fn no_lists(row: Record) -> bool {
    forall|i: int| 0 <= i < row.len() ==> !((#[trigger] row[i]).1 is List)
}

/// A row with a column that is no list has none that is.
proof fn lemma_no_lists_with(r: Record, name: Text, v: Value)
    requires
        no_lists(r),
        !(v is List),
    ensures
        no_lists(with(r, name, v)),
    decreases r.len(),
{
    let row = with(r, name, v);
    if r.len() > 0 {
        let less = r.drop_last();
        assert(no_lists(less)) by {
            assert forall|i: int| 0 <= i < less.len() implies !((#[trigger] less[i]).1 is List) by {
                assert(less[i] == r[i]);
            }
        }
        lemma_no_lists_with(less, name, v);
        assert(!(r[r.len() - 1].1 is List));
        assert forall|i: int| 0 <= i < row.len() implies !((#[trigger] row[i]).1 is List) by {
            match texts(r.last().0, name) {
                Order::Before => {
                    if i < r.len() {
                        assert(row[i] == r[i]);
                    }
                },
                Order::Tied => {
                    if i < less.len() {
                        assert(row[i] == less[i]);
                    }
                },
                Order::After => {
                    if i < with(less, name, v).len() {
                        assert(row[i] == with(less, name, v)[i]);
                    }
                },
            }
        }
    }
}

/// Columns set one after the other are all there, and none is a list where none was.
proof fn lemma_over_holds(r: Record, set: Record)
    requires
        no_lists(r),
        no_lists(set),
    ensures
        no_lists(over(r, set)),
        forall|i: int|
            0 <= i < set.len() ==> as_map(over(r, set)).contains_key((#[trigger] set[i]).0),
        forall|name: Text| #[trigger]
            as_map(r).contains_key(name) ==> as_map(over(r, set)).contains_key(name),
    decreases set.len(),
{
    if set.len() > 0 {
        let less = set.drop_last();
        assert(no_lists(less)) by {
            assert forall|i: int| 0 <= i < less.len() implies !((#[trigger] less[i]).1 is List) by {
                assert(less[i] == set[i]);
            }
        }
        lemma_over_holds(r, less);
        let last = set[set.len() - 1];
        lemma_no_lists_with(over(r, less), last.0, last.1);
        lemma_with_map(over(r, less), last.0, last.1);
        assert forall|i: int| 0 <= i < set.len() implies as_map(over(r, set)).contains_key(
            (#[trigger] set[i]).0,
        ) by {
            if i < less.len() {
                assert(less[i] == set[i]);
            }
        }
    }
}

/// What stands under a name after columns are set one after the other: the last that has the
/// name, or what was there.
proof fn lemma_over_at(r: Record, set: Record, name: Text, k: int)
    requires
        -1 <= k < set.len(),
        k >= 0 ==> set[k].0 == name,
        forall|j: int| k < j < set.len() ==> (#[trigger] set[j]).0 != name,
    ensures
        k >= 0 ==> as_map(over(r, set)).contains_key(name) && as_map(over(r, set))[name]
            == set[k].1,
        k < 0 ==> as_map(over(r, set)).contains_key(name) == as_map(r).contains_key(name) && as_map(
            over(r, set),
        )[name] == as_map(r)[name],
    decreases set.len(),
{
    if set.len() > 0 {
        let less = set.drop_last();
        let last = set[set.len() - 1];
        lemma_with_map(over(r, less), last.0, last.1);
        if k < less.len() {
            assert forall|j: int| k < j < less.len() implies (#[trigger] less[j]).0 != name by {
                assert(less[j] == set[j]);
            }
            lemma_over_at(r, less, name, k);
        }
    }
}

/// A row that a `group` gives has a list only in a column that may hold one: that of a
/// `VALUES`.
proof fn lemma_given_single(t: Told, cols: Columns, of: Stats, keys: Record, more: Record)
    requires
        names_once(t, of.gives@),
        all_titled(t, of.gives@),
        keys.len() == of.by@.len(),
        forall|k: int|
            0 <= k < keys.len() ==> (#[trigger] keys[k]).0 == doubled(title(t, of.by@[k])->Some_0),
        more.len() == of.gives@.len(),
        forall|k: int|
            0 <= k < more.len() ==> (#[trigger] more[k]).0 == doubled(
                title(t, of.gives@[k])->Some_0,
            ),
        no_lists(keys),
        forall|k: int|
            0 <= k < more.len() && one((#[trigger] more[k]).1) is List ==> !over_single(
                rows_cols(t, cols, of),
                of.gives@[k].value,
            ),
    ensures
        singles_hold(asked(t, stats_cols(t, cols, of), over(over(Seq::empty(), keys), more))),
{
    let after = stats_cols(t, cols, of);
    let first = over(Seq::empty(), keys);
    let row = over(first, more);
    let q = asked(t, after, row);
    let none = super::stages::closed(Map::empty());
    let kc = rows_cols(t, cols, of);
    let gives = of.gives@;
    lemma_key_columns(t, cols, of.by@, none);
    lemma_given_columns(t, kc, gives, key_columns(t, cols, of.by@, true, none));
    lemma_over_holds(Seq::empty(), keys);
    assert forall|name: Text| said_single(after, name) implies !(#[trigger] super::meaning::read(
        q,
        name,
    ) is List) by {
        assert(after.known.contains_key(name));
        let own = doubled(name);
        assert(after.known[name].stored == own);
        if exists|k: int| 0 <= k < gives.len() && title(t, #[trigger] gives[k]) == Some(name) {
            let k = choose|k: int|
                0 <= k < gives.len() && title(t, #[trigger] gives[k]) == Some(name);
            assert forall|j: int| k < j < more.len() implies (#[trigger] more[j]).0 != own by {
                assert(title(t, gives[j]) != title(t, gives[k]));
                assert(title(t, gives[j]) is Some);
                if more[j].0 == own {
                    super::columns_proof::lemma_doubled_one(title(t, gives[j])->Some_0, name);
                }
            }
            assert(more[k].0 == own);
            lemma_over_at(first, more, own, k);
            lemma_given_one(t, kc, gives, key_columns(t, cols, of.by@, true, none), k, name);
            assert(over_single(kc, gives[k].value));
            assert(!(one(more[k].1) is List));
        } else {
            let k = choose|k: int|
                0 <= k < of.by@.len() && title(t, #[trigger] of.by@[k]) == Some(name);
            assert(keys[k].0 == own);
            assert forall|j: int| -1 < j < more.len() implies (#[trigger] more[j]).0 != own by {
                assert(title(t, gives[j]) is Some);
                if more[j].0 == own {
                    super::columns_proof::lemma_doubled_one(title(t, gives[j])->Some_0, name);
                }
            }
            lemma_over_at(first, more, own, -1);
            lemma_keys(first, own);
            lemma_place(first, own);
            assert(!(opentide_semantics::value::value_at(first, own) is List));
            assert(!(one(opentide_semantics::value::value_at(first, own)) is List));
        }
        lemma_keys(row, own);
        reveal(opentide_semantics::value::column);
        assert(opentide_semantics::value::holds(row, own));
        assert(!(one(opentide_semantics::value::value_at(row, own)) is List));
    }
}

/// What stands under a name that a record holds is one of its columns.
proof fn lemma_place(r: Record, name: Text)
    ensures
        opentide_semantics::value::place(r, name) < r.len(),
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_place(r.drop_last(), name);
    }
}

// The table ----------------------------------------------------------------------------
/// The rows that a `STATS` reads.
pub(super) open spec fn among(rows: Table) -> spec_fn(Record) -> bool {
    |row: Record| exists|k: int| 0 <= k < rows.len() && (#[trigger] rows[k]).row == row
}

/// Whether a `group`, as it is read, has the keys of a `STATS`: they have the names of the
/// query, and each reads what the query's does of each of these rows.
pub(super) open spec fn has_keys(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    w: World,
    p: means::Plan,
    at: Scope,
) -> bool {
    let good = among(rows);
    p matches means::Plan::Group { names, keys, max_groups, on_empty, .. } && {
        &&& max_groups is None
        &&& names.len() == of.by@.len()
        &&& keys.terms.len() == of.by@.len()
        &&& forall|k: int|
            0 <= k < names.len() ==> #[trigger] names[k] == doubled(title(t, of.by@[k])->Some_0)
        &&& forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < keys.terms.len()
                ==> #[trigger] term_gives(
                w,
                keys.terms[k],
                here,
                on(t, cols, here.row, of.by@[k].value),
            )
        &&& of.by@.len() == 0 ==> on_empty == Some(means::Choice::Set(OnEmpty::Row))
            && keys.missing is None
        &&& of.by@.len() > 0 ==> keys.missing == Some(means::Choice::Set(MissingKey::Same))
        &&& keys.list == means::Choice::Set(ListKey::Each) || keys.list == means::Choice::Set(
            ListKey::Whole,
        ) && forall|i: int, k: int|
            #![trigger rows[i], of.by@[k]]
            0 <= i < rows.len() && 0 <= k < of.by@.len() ==> !(on(
                t,
                cols,
                rows[i].row,
                of.by@[k].value,
            ) is List)
    }
}

/// Whether a `group`, as it is read, is the one that a `STATS` stands for: its keys and its
/// aggregates have the names of the query, and each reads what the query's does of each of
/// these rows.
pub(super) open spec fn is_stats_node(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    w: World,
    p: means::Plan,
    at: Scope,
) -> bool {
    &&& has_keys(t, cols, of, rows, w, p, at)
    &&& p matches means::Plan::Group { aggs, .. } && {
        &&& aggs.len() == of.gives@.len()
        &&& forall|i: int|
            0 <= i < aggs.len() ==> {
                &&& (#[trigger] aggs[i]).name == doubled(title(t, of.gives@[i])->Some_0)
                &&& agg_is(call_in(of.gives@[i].value), aggs[i])
                &&& reads_as(
                    w,
                    aggs[i],
                    at,
                    value_of(t, cols, call_in(of.gives@[i].value)),
                    only_of(t, cols, of.gives@[i]),
                    among(rows),
                )
            }
    }
}

/// The row of a group: its keys, then what its aggregates give.
pub(super) open spec fn row_said(
    t: Told,
    of: Stats,
    keys: Seq<Value>,
    given: Seq<Value>,
) -> Record {
    put_all(put_all(Seq::empty(), titles(t, of.by@), keys), titles(t, of.gives@), given)
}

/// The keys of a group as the module writes them.
pub(super) open spec fn keys_written(keys: Seq<Value>) -> Seq<Value> {
    keys.map_values(|v: Value| with_ints(v))
}

/// A row of the meaning, as the module writes it.
proof fn lemma_shown_row(t: Told, of: Stats, keys: Seq<Value>, given: Seq<Value>)
    requires
        all_titled(t, of.by@),
        all_titled(t, of.gives@),
        names_differ(t, of.by@, of.gives@),
        keys.len() == of.by@.len(),
        given.len() == of.gives@.len(),
    ensures
        rendered(row_said(t, of, keys, given), titles(t, of.by@)) == row_said(
            t,
            of,
            keys_written(keys),
            given,
        ),
{
    let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
    assert forall|i: int| 0 <= i < by.len() implies is_key(by, doubled(#[trigger] by[i])) by {}
    assert forall|i: int| 0 <= i < gives.len() implies !is_key(
        by,
        doubled(#[trigger] gives[i]),
    ) by {
        assert forall|k: int| 0 <= k < by.len() implies doubled(#[trigger] by[k]) != doubled(
            gives[i],
        ) by {
            assert(title(t, of.by@[k]) is Some && title(t, of.gives@[i]) is Some);
            assert(title(t, of.by@[k]) != title(t, of.gives@[i]));
            if doubled(by[k]) == doubled(gives[i]) {
                super::columns_proof::lemma_doubled_one(by[k], gives[i]);
            }
        }
    }
    lemma_rendered_all(Seq::empty(), by, by, keys, true);
    assert(rendered(Seq::empty(), by) =~= Seq::<(Text, Value)>::empty());
    lemma_rendered_all(put_all(Seq::empty(), by, keys), by, gives, given, false);
}

/// Rows that are each that of a group are those of the `STATS`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_table_said(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    groups: Seq<Group>,
    out: Table,
    gives_of: Seq<Seq<Value>>,
    series: bool,
)
    requires
        all_titled(t, of.by@),
        all_titled(t, of.gives@),
        names_differ(t, of.by@, of.gives@),
        stats_groups(t, cols, rows, of.by@, of.gives@, groups),
        out.len() == groups.len(),
        gives_of.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> {
                &&& (#[trigger] out[g]).behind == behind(those(rows, groups[g].rows))
                &&& groups[g].values.len() == of.by@.len()
                &&& group_values(t, cols, rows, of.by@, of.gives@, groups[g], gives_of[g])
                &&& bared(out[g].row) == row_said(
                    t,
                    of,
                    keys_written(groups[g].values),
                    gives_of[g],
                )
                &&& tidy_row(stats_cols(t, cols, of), out[g].row)
                &&& in_order(out[g].row)
            },
    ensures
        stats_step(t, of)(
            Flow { cols, rows, series },
            Flow { cols: stats_cols(t, cols, of), rows: out, series: false },
        ),
{
    hide(stats_groups);
    hide(rendered);
    hide(bared);
    hide(tidy_row);
    hide(in_order);
    let bare = Seq::new(
        groups.len(),
        |g: int| Tuple { row: row_said(t, of, groups[g].values, gives_of[g]), ..out[g] },
    );
    let before = Flow { cols, rows, series };
    let after = Flow { cols: stats_cols(t, cols, of), rows: bare, series: false };
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& (#[trigger] after.rows[g]).behind == behind(those(before.rows, groups[g].rows))
        &&& exists|vs: Seq<Value>|
            {
                &&& #[trigger] group_values(t, cols, rows, of.by@, of.gives@, groups[g], vs)
                &&& after.rows[g].row == put_all(
                    put_all(Seq::empty(), titles(t, of.by@), groups[g].values),
                    titles(t, of.gives@),
                    vs,
                )
            }
    } by {
        assert(after.rows[g] == bare[g] && bare[g].row == row_said(
            t,
            of,
            groups[g].values,
            gives_of[g],
        ));
        assert(bare[g].behind == out[g].behind);
        assert(group_values(t, cols, rows, of.by@, of.gives@, groups[g], gives_of[g]));
    }
    assert(stats_groups(t, before.cols, before.rows, of.by@, of.gives@, groups));
    assert(after.rows.len() == groups.len());
    assert(stats_command(t, of.by@, of.gives@, before, after));
    assert(tidy_flow(Flow { rows: out, ..after })) by {
        assert forall|g: int| 0 <= g < out.len() implies tidy_row(
            after.cols,
            (#[trigger] out[g]).row,
        ) by {
            assert(out[g].behind == behind(those(rows, groups[g].rows)));
        }
    }
    assert(named_in_order(out)) by {
        assert forall|g: int| 0 <= g < out.len() implies in_order((#[trigger] out[g]).row) by {
            assert(out[g].behind == behind(those(rows, groups[g].rows)));
        }
    }
    assert(alike_rows(out, bare, titles(t, of.by@))) by {
        assert forall|g: int| 0 <= g < out.len() implies rendered(
            (#[trigger] bare[g]).row,
            titles(t, of.by@),
        ) == bared(out[g].row) && bare[g].behind == out[g].behind by {
            assert(out[g].behind == behind(those(rows, groups[g].rows)));
            assert(group_values(t, cols, rows, of.by@, of.gives@, groups[g], gives_of[g]));
            lemma_shown_row(t, of, groups[g].values, gives_of[g]);
        }
    }
}

/// The fields of a `STATS` that is ready are aggregates that are proved.
proof fn lemma_agg_proved(t: Told, cols: Columns, of: Stats, i: int)
    requires
        stats_ready(t, cols, of),
        0 <= i < of.gives@.len(),
    ensures
        agg_proved(of.gives@[i].value),
{
    hide(agg_proved);
    assert(field_ready(t, cols, of, of.gives@[i]));
}

/// What a `VALUES` gives may be a list.
proof fn lemma_gathers_list(t: Told, cols: Columns, of: Stats, i: int)
    requires
        stats_ready(t, cols, of),
        0 <= i < of.gives@.len(),
        !gives_one(cols, call_in(of.gives@[i].value)),
    ensures
        !over_single(rows_cols(t, cols, of), of.gives@[i].value),
{
    hide(single);
    assert(field_ready(t, cols, of, of.gives@[i]));
    lemma_ends_apart(call_in(of.gives@[i].value));
    letters!["first" "last"];
    assert("first"@[0] == 'f' && "last"@[0] == 'l');
    letters!["values" "count" "min" "max" "count_distinct" "avg" "median" "percentile" "std_dev"
        "variance" "weighted_avg" "median_absolute_deviation" "sum" "present" "absent"];
    assert("count"@[0] == 'c' && "min"@[0] == 'm' && "max"@[0] == 'm' && "count_distinct"@[0] == 'c'
        && "avg"@[0] == 'a' && "median"@[0] == 'm' && "percentile"@[0] == 'p' && "std_dev"@[0]
        == 's' && "variance"@[0] == 'v' && "weighted_avg"@[0] == 'w'
        && "median_absolute_deviation"@[0] == 'm' && "sum"@[0] == 's' && "present"@[0] == 'p'
        && "absent"@[0] == 'a');
    assert("values"@[0] == 'v' && "variance"@[2] == 'r' && "values"@[2] == 'l');
}

/// The row of a group is that of the `STATS`, but for the columns that are null and for how
/// its keys are written.
#[verifier::spinoff_prover]
proof fn lemma_group_is(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    w: World,
    p: means::Plan,
    at: Scope,
    g: Group,
    row: Tuple,
) -> (values: Seq<Value>)
    requires
        t.env == w.env,
        estimates_ok(t, cols, of, rows),
        stats_ready(t, cols, of),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        is_stats_node(t, cols, of, rows, w, p, at),
        plain_gives(of.gives@),
        forall|k: int| 0 <= k < g.rows.len() ==> 0 <= #[trigger] g.rows[k] < rows.len(),
        g.values.len() == of.by@.len(),
        forall|k: int| 0 <= k < g.values.len() ==> is_plain(#[trigger] g.values[k]),
        is_row_each(
            w.env,
            rows,
            p->Group_names,
            p->Group_aggs,
            Seq::new(of.gives@.len(), |i: int| value_of(t, cols, call_in(of.gives@[i].value))),
            Seq::new(of.gives@.len(), |i: int| only_of(t, cols, of.gives@[i])),
            g,
            row,
        ),
    ensures
        row.behind == behind(those(rows, g.rows)),
        group_values(t, cols, rows, of.by@, of.gives@, g, values),
        bared(row.row) == row_said(t, of, keys_written(g.values), values),
        singles_hold(asked(t, stats_cols(t, cols, of), row.row)),
        tidy_row(stats_cols(t, cols, of), row.row),
        in_order(row.row),
{
    hide(stats_ready);
    hide(estimates_ok);
    hide(stats_row_ok);
    hide(field_is);
    hide(over_single);
    hide(agg_proved);
    lemma_ready_titled(t, cols, of);
    let (names, aggs) = (p->Group_names, p->Group_aggs);
    let reads = Seq::new(of.gives@.len(), |i: int| value_of(t, cols, call_in(of.gives@[i].value)));
    let onlys = Seq::new(of.gives@.len(), |i: int| only_of(t, cols, of.gives@[i]));
    let keys = Seq::new(names.len(), |c: int| (names[c], with_ints(g.values[c])));
    let shown = keys_written(g.values);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_told(
                w.env,
                aggs[k],
                rows,
                counted(rows, g.rows, onlys[k]),
                reads[k],
                #[trigger] said[k],
            )) && row.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(g.values[c])))),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    let more = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
    let key_row = put_all(Seq::empty(), titles(t, of.by@), g.values);
    let members = g.rows.map_values(|i: int| keyed_row(t, cols, rows, of.by@, rows[i].row));
    assert forall|i: int| 0 <= i < of.gives@.len() implies field_is(
        t,
        rows_cols(t, cols, of),
        of.by@,
        of.gives@[i],
        members,
        key_row,
        one(#[trigger] said[i]),
    ) && (one(said[i]) is List ==> !gives_one(cols, call_in(of.gives@[i].value))) && is_flat(
        said[i],
    ) by {
        assert(aggs[i].name == doubled(title(t, of.gives@[i])->Some_0));
        assert(agg_is(call_in(of.gives@[i].value), aggs[i]));
        assert(is_told(w.env, aggs[i], rows, counted(rows, g.rows, onlys[i]), reads[i], said[i]));
        assert(!flags(call_in(of.gives@[i].value)));
        lemma_field_is(t, cols, of, rows, w.env, aggs[i], i, g.rows, key_row, said[i]);
    }
    assert(more =~= Seq::new(
        of.gives@.len(),
        |k: int| (doubled(title(t, of.gives@[k])->Some_0), said[k]),
    )) by {
        assert forall|k: int| 0 <= k < more.len() implies #[trigger] more[k] == (
            doubled(title(t, of.gives@[k])->Some_0),
            said[k],
        ) by {
            assert(aggs[k].name == doubled(title(t, of.gives@[k])->Some_0));
        }
    }
    lemma_group_row(t, cols, of, rows, names, g, said, row)
}

/// The same of a row of which each column is told.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_group_row(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    names: Seq<Text>,
    g: Group,
    said: Seq<Value>,
    row: Tuple,
) -> (values: Seq<Value>)
    requires
        stats_ready(t, cols, of),
        names.len() == of.by@.len(),
        forall|k: int|
            0 <= k < names.len() ==> #[trigger] names[k] == doubled(title(t, of.by@[k])->Some_0),
        g.values.len() == of.by@.len(),
        forall|k: int| 0 <= k < g.values.len() ==> is_plain(#[trigger] g.values[k]),
        said.len() == of.gives@.len(),
        forall|i: int|
            0 <= i < of.gives@.len() ==> field_is(
                t,
                rows_cols(t, cols, of),
                of.by@,
                of.gives@[i],
                g.rows.map_values(|i: int| keyed_row(t, cols, rows, of.by@, rows[i].row)),
                put_all(Seq::empty(), titles(t, of.by@), g.values),
                one(#[trigger] said[i]),
            ) && (one(said[i]) is List ==> !gives_one(cols, call_in(of.gives@[i].value)))
                && is_flat(said[i]),
        row.behind == behind(those(rows, g.rows)),
        row.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(g.values[c])))),
            Seq::new(of.gives@.len(), |k: int| (doubled(title(t, of.gives@[k])->Some_0), said[k])),
        ),
    ensures
        group_values(t, cols, rows, of.by@, of.gives@, g, values),
        bared(row.row) == row_said(t, of, keys_written(g.values), values),
        singles_hold(asked(t, stats_cols(t, cols, of), row.row)),
        tidy_row(stats_cols(t, cols, of), row.row),
        in_order(row.row),
{
    hide(stats_ready);
    hide(field_is);
    hide(over_single);
    hide(agg_proved);
    lemma_ready_titled(t, cols, of);
    let keys = Seq::new(names.len(), |c: int| (names[c], with_ints(g.values[c])));
    let shown = keys_written(g.values);
    let more = Seq::new(
        of.gives@.len(),
        |k: int| (doubled(title(t, of.gives@[k])->Some_0), said[k]),
    );
    assert(in_order(Seq::<(Text, Value)>::empty()));
    assert(bared(Seq::empty()) =~= Seq::<(Text, Value)>::empty()) by {
        reveal(Seq::filter);
    }
    assert forall|i: int| 0 <= i < keys.len() implies #[trigger] keys[i] == (
        doubled(titles(t, of.by@)[i]),
        shown[i],
    ) by {
        assert(title(t, of.by@[i]) is Some);
        assert(names[i] == doubled(title(t, of.by@[i])->Some_0));
    }
    lemma_bared_over(Seq::empty(), keys, titles(t, of.by@), shown);
    assert forall|i: int| 0 <= i < more.len() implies #[trigger] more[i] == (
        doubled(titles(t, of.gives@)[i]),
        said[i],
    ) by {
        assert(title(t, of.gives@[i]) is Some);
    }
    lemma_bared_over(over(Seq::empty(), keys), more, titles(t, of.gives@), said);
    assert(no_lists(keys)) by {
        assert forall|i: int| 0 <= i < keys.len() implies !((#[trigger] keys[i]).1 is List) by {
            assert(!(g.values[i] is List));
        }
    }
    let values = said.map_values(|v: Value| one(v));
    assert(shown.map_values(|v: Value| one(v)) =~= shown) by {
        assert forall|i: int| 0 <= i < shown.len() implies one(#[trigger] shown[i]) == shown[i] by {
            assert(!(g.values[i] is List));
        }
    }
    assert forall|i: int|
        0 <= i < more.len() && one((#[trigger] more[i]).1) is List implies !over_single(
        rows_cols(t, cols, of),
        of.gives@[i].value,
    ) by {
        assert(more[i].1 == said[i]);
        lemma_agg_proved(t, cols, of, i);
        lemma_gathers_list(t, cols, of, i);
    }
    lemma_given_single(t, cols, of, keys, more);
    assert(flat_row(keys)) by {
        assert forall|i: int| 0 <= i < keys.len() implies is_flat((#[trigger] keys[i]).1) by {
            assert(is_plain(g.values[i]));
        }
    }
    lemma_over_in_order(Seq::empty(), keys);
    lemma_over_in_order(over(Seq::empty(), keys), more);
    lemma_tidy_group(t, cols, of, keys, more);
    values
}

/// What the keys of a row that a `STATS` may read are.
proof fn lemma_row_keys(t: Told, cols: Columns, of: Stats, rows: Table, row: Record)
    requires
        stats_row_ok(t, cols, of, rows, row),
    ensures
        keys_ok(t, cols, of, row),
{
    hide(keys_ok);
    hide(parts_ok);
}

/// The columns of a `STATS` that is ready have names.
pub(super) proof fn lemma_ready_titled(t: Told, cols: Columns, of: Stats)
    requires
        stats_ready(t, cols, of),
    ensures
        all_titled(t, of.by@),
        all_titled(t, of.gives@),
        names_once(t, of.gives@),
        names_differ(t, of.by@, of.gives@),
{
}

/// The keys of a group are no lists.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_key_no_list(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    env: Env,
    keys: means::Keyed,
    groups: Seq<Group>,
    g: int,
)
    requires
        0 <= g < groups.len(),
        is_grouped(rows, keys_by(env, keys, key_values(t, cols, of.by@)), groups),
        keys.missing is None || keys.missing == Some(means::Choice::Set(MissingKey::Same)),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        keys.list == means::Choice::Set(ListKey::Each) || keys.list == means::Choice::Set(
            ListKey::Whole,
        ) && forall|i: int, k: int|
            #![trigger rows[i], of.by@[k]]
            0 <= i < rows.len() && 0 <= k < of.by@.len() ==> !(on(
                t,
                cols,
                rows[i].row,
                of.by@[k].value,
            ) is List),
    ensures
        groups[g].values.len() == of.by@.len(),
        forall|k: int| 0 <= k < groups[g].values.len() ==> is_plain(#[trigger] groups[g].values[k]),
{
    hide(on);
    hide(stats_row_ok);
    let group = groups[g];
    let values = key_values(t, cols, of.by@);
    let mine = keys_by(env, keys, values);
    assert(group.rows.len() > 0);
    let first = group.rows[0];
    assert(group.rows.contains(first));
    let row = rows[first].row;
    assert(mine(row).contains(group.values));
    let missing = match keys.missing {
        Some(missing) => taken(env, missing),
        None => MissingKey::Same,
    };
    let list = taken(env, keys.list);
    lemma_key_parts(missing, list, values(row), group.values);
    assert(stats_row_ok(t, cols, of, rows, rows[first].row));
    lemma_row_keys(t, cols, of, rows, row);
    assert forall|k: int| 0 <= k < group.values.len() implies is_plain(
        #[trigger] group.values[k],
    ) by {
        let v = on(t, cols, row, of.by@[k].value);
        assert(values(row)[k] == v);
        assert(choices(v, list).contains(group.values[k]));
        assert(key_ok(v));
        if list is Whole {
            assert(!(v is List));
            assert(choices(v, ListKey::Each) =~= choices(v, list));
        }
    }
}

/// A `group` that [`is_stats_node`] gives what the `STATS` says of the rows that its input
/// gives.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub(super) proof fn lemma_stats_table(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    w: World,
    p: means::Plan,
    at: Scope,
    series: bool,
)
    requires
        t.env == w.env,
        estimates_ok(t, cols, of, rows),
        stats_ready(t, cols, of),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        is_stats_node(t, cols, of, rows, w, p, at),
        plain_gives(of.gives@),
        p matches means::Plan::Group { input, .. } && table(w, *input, at.part(0)) == Ok::<
            Table,
            _,
        >(rows),
    ensures
        table(w, p, at) matches Ok(out) && singles(t, stats_cols(t, cols, of), out) && stats_step(
            t,
            of,
        )(
            Flow { cols, rows, series },
            Flow { cols: stats_cols(t, cols, of), rows: out, series: false },
        ),
{
    hide(on);
    hide(stats_row_ok);
    hide(estimates_ok);
    hide(stats_ready);
    hide(stats_cols);
    hide(group_values);
    hide(agg_is);
    hide(only_of);
    hide(value_of);
    hide(bared);
    hide(row_said);
    hide(keys_written);
    lemma_ready_titled(t, cols, of);
    let (names, keys, aggs) = (p->Group_names, p->Group_keys, p->Group_aggs);
    let good = among(rows);
    let values = key_values(t, cols, of.by@);
    let reads = Seq::new(of.gives@.len(), |i: int| value_of(t, cols, call_in(of.gives@[i].value)));
    let onlys = Seq::new(of.gives@.len(), |i: int| only_of(t, cols, of.gives@[i]));
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k
            < keys.terms.len() implies #[trigger] term_gives(
        w,
        keys.terms[k],
        here,
        values(here.row)[k],
    ) by {
        assert(term_gives(w, keys.terms[k], here, on(t, cols, here.row, of.by@[k].value)));
    }
    assert(read_each(w, aggs, at, reads, onlys, good));
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {}
    lemma_group_each(w, p, at, values, reads, onlys, good);
    let out = table(w, p, at)->Ok_0;
    let none = p->Group_on_empty matches Some(o) && taken(w.env, o) is Row;
    let groups = choose|groups: Seq<Group>|
        #![trigger groups.len()]
        {
            &&& out.len() == groups.len()
            &&& are_groups(rows, names.len(), none, keys_by(w.env, keys, values), groups)
            &&& forall|g: int|
                0 <= g < groups.len() ==> is_row_each(
                    w.env,
                    rows,
                    names,
                    aggs,
                    reads,
                    onlys,
                    groups[g],
                    #[trigger] out[g],
                )
        };
    assert forall|i: int, k: int|
        #![trigger rows[i], of.by@[k]]
        0 <= i < rows.len() && 0 <= k < of.by@.len() && !(on(
            t,
            cols,
            rows[i].row,
            of.by@[k].value,
        ) is List) implies !(one(on(t, cols, rows[i].row, of.by@[k].value)) is List) by {}
    lemma_groups(t, cols, of, rows, w.env, keys, none, groups);
    let mine = keys_by(w.env, keys, values);
    let gives_of = Seq::new(
        groups.len(),
        |g: int|
            choose|vs: Seq<Value>|
                {
                    &&& #[trigger] group_values(t, cols, rows, of.by@, of.gives@, groups[g], vs)
                    &&& bared(out[g].row) == row_said(t, of, keys_written(groups[g].values), vs)
                },
    );
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& (#[trigger] out[g]).behind == behind(those(rows, groups[g].rows))
        &&& group_values(t, cols, rows, of.by@, of.gives@, groups[g], gives_of[g])
        &&& groups[g].values.len() == of.by@.len()
        &&& bared(out[g].row) == row_said(t, of, keys_written(groups[g].values), gives_of[g])
        &&& singles_hold(asked(t, stats_cols(t, cols, of), out[g].row))
        &&& tidy_row(stats_cols(t, cols, of), out[g].row)
        &&& in_order(out[g].row)
    } by {
        let group = groups[g];
        assert(is_row_each(w.env, rows, names, aggs, reads, onlys, group, out[g]));
        if rows.len() == 0 && names.len() == 0 && none {
        } else {
            assert(is_grouped(rows, mine, groups));
            assert forall|k: int| 0 <= k < group.rows.len() implies 0 <= #[trigger] group.rows[k]
                < rows.len() by {
                assert(groups[g].rows.contains(group.rows[k]));
            }
            lemma_key_no_list(t, cols, of, rows, w.env, keys, groups, g);
        }
        let vs = lemma_group_is(t, cols, of, rows, w, p, at, group, out[g]);
        assert(group_values(t, cols, rows, of.by@, of.gives@, group, vs));
    }
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& (#[trigger] out[g]).behind == behind(those(rows, groups[g].rows))
        &&& groups[g].values.len() == of.by@.len()
        &&& group_values(t, cols, rows, of.by@, of.gives@, groups[g], gives_of[g])
        &&& bared(out[g].row) == row_said(t, of, keys_written(groups[g].values), gives_of[g])
        &&& tidy_row(stats_cols(t, cols, of), out[g].row)
        &&& in_order(out[g].row)
    } by {
        let _ = out[g];
    }
    lemma_table_said(t, cols, of, rows, groups, out, gives_of, series);
    assert(singles(t, stats_cols(t, cols, of), out)) by {
        assert forall|k: int| 0 <= k < out.len() implies singles_hold(
            asked(t, stats_cols(t, cols, of), (#[trigger] out[k]).row),
        ) by {
            assert(k < groups.len());
        }
    }
}

} // verus!
