//! `summarize` (#5243): the lowering of the stage gives one row for each different key, or one
//! row in all without a key, with what each aggregate says of the rows of its group.
//!
//! A module's `group` shows a list of one as its element and a whole number of a `real` as a
//! number. So a key is covered where what it comes to is one value that is neither
//! ([`only`]). Two columns of one name, which Kusto numbers apart or refuses, are not covered.
//!
//! Which aggregates are covered [`said`] says: those that count, `dcount`, lists, sets, sums, means,
//! spreads, percentiles, the least, the greatest and any of one value, each with its test where its
//! name says one. What a module's aggregate does not say of no value, the stage makes after the
//! group (`ended`). Each reads the rows of its
//! group in an order of its own, so the rows that come may have none.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop};
use opentide_semantics::json as formal;
use opentide_semantics::keys::{Group, with_ints};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value, column, key, one, over, with};
use opentide_semantics::words::{MissingKey, OnEmpty};
use vstd::prelude::*;

use super::Kql;
use super::extended::{item_value, values_in};
use super::frame::{asked, covered, goes_on, had_room, holds, known, walks_terms, walks_test};
use super::meaning::tables::grouped::{
    aggregate_names, aggregate_type, aggregate_types, aggregates_of, boxed_aggregate, first_name,
    first_type, gives_several, is_aggregate, is_bare, key_types, keyed_plainly, keys_of, member,
    of_group, of_members, one_name, percent_name, result_prefix, stop_of, summaries, summarized,
    summary_columns, summary_names, types_given, with_types,
};
use super::meaning::tables::named::{argument_name, first_names, name_by};
use super::meaning::tables::on_row;
use super::meaning::tables::rows::{in_any_order, then};
use super::meaning::tables::shapes::{shape_of, shape_step};
use super::meaning::tables::step;
use super::meaning::values::asks;
use super::meaning::{
    self, Asked, Tabled, found, kept_as, own_function, shown, test, type_of, value,
};
use super::projected::lemma_apart;
use super::scalar::Row;
use super::sourced::lemma_map_read;
use super::staged::{
    after_stage, all_fit, at_work, bare, carries, covers_stage, fits_row, gives, gives_so,
    may_name, reads_table, runs, sees, stands, stood, walks_stage,
};
use super::tabular::asks::Which;
use super::tree::{Argument, Call, Does, Expr, Gives, Item, Name, Says, Stage};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::{Agg, Constant, Predicate, Term, Value as _};
use crate::made::nodes::{aggregate_json, is_node};
use crate::made::{dressed, each_pair, put_in, says_plan, says_term};
use crate::told::exact::{May, may_be};
use crate::told::keyed::{lemma_by_node, lemma_no_key_node};
use crate::told::outcomes::{Comes, comes};
use crate::told::windowed::ones;

mod asked;
#[cfg(verus_keep_ghost)]
mod bins;
mod ended;
mod given;
pub(in crate::kql) mod rows;
mod summed;
mod told;
pub(in crate::kql) mod turned;

pub(in crate::kql) use asked::*;
use ended::*;
pub(in crate::kql) use ended::{
    Tail, ends_one, ends_so, lemma_ends_with, lemma_ends_without, rest_made,
};
use given::*;
pub(in crate::kql) use given::{
    gives_of, lemma_asked_gives, lemma_counts_none, lemma_gives_percentiles, lemma_said_of,
    told_ps, xs_of,
};
pub(in crate::kql) use rows::{
    as_fates, keys_one, lemma_aggregate_at, lemma_grouping, lemma_members, may_say, members_of,
    row_values,
};
pub(in crate::kql) use summed::*;
use told::*;
pub(in crate::kql) use told::{
    is_good, key_values, lemma_given, lemma_key_given, lemma_key_value, lemma_keys_mean,
};

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
verus! {

// ------------------------------------------------------------------ the names
/// Whether a call that no name is given has the name of its first argument, among those that
/// the walk knows: `bin(t, 1h)` is `t`.
pub(in crate::kql) open spec fn names_first(name: Text) -> bool {
    name == "bin"@ || name == "floor"@ || name == "bin_at"@ || name == "startofday"@ || name
        == "tostring"@ || name == "tolong"@ || name == "toint"@ || name == "toreal"@ || name
        == "todouble"@ || name == "tobool"@ || name == "todatetime"@ || name == "totimespan"@
}

/// The column that an argument is, by its name. Kusto names no column after a `let` or a
/// parameter, so a name that could stand for one is none.
pub(in crate::kql) open spec fn argument_column(a: Argument) -> Option<Text> {
    match a {
        Argument::Of(e) => match e.says {
            Says::Name(n) => plain_name(n),
            _ => None,
        },
        _ => None,
    }
}

/// A name that stands for nothing but a column.
pub(in crate::kql) open spec fn plain_name(n: Name) -> Option<Text> {
    if n.stands is Nothing {
        Some(n.text@)
    } else {
        None
    }
}

/// The name of an expression that is a name, or such a call of one.
pub(in crate::kql) open spec fn own_name(e: Expr) -> Option<Text> {
    match e.says {
        Says::Name(n) => plain_name(n),
        Says::Call(c) => if names_first(c.name@) && c.args@.len() > 0 {
            argument_column(c.args@[0])
        } else {
            None
        },
        _ => None,
    }
}

/// The column that a key makes, where its item says its name.
pub(in crate::kql) open spec fn key_name(it: Item) -> Option<Text> {
    match it.gives {
        Gives::Named(name, Some(_)) => Some(name@),
        Gives::Unnamed(e) => own_name(e),
        _ => None,
    }
}

/// Whether an expression is one that Kusto names no column by.
pub(in crate::kql) open spec fn names_nothing(e: Expr) -> bool {
    match e.says {
        Says::All(_) | Says::Any(_) | Says::Not(_) | Says::Compare(..) | Says::Among(..) => true,
        Says::Between(..) | Says::Chain(..) | Says::Minus(_) | Says::Plus(_) => true,
        Says::Literal(_) | Says::Dynamic(_) => true,
        _ => false,
    }
}

/// What the name of an aggregate has of its first argument: that one's name, and nothing where
/// it has none.
pub(in crate::kql) open spec fn argument_title(c: Call) -> Option<Text> {
    if c.args@.len() == 0 {
        Some(Seq::empty())
    } else {
        match c.args@[0] {
            Argument::Of(e) => match own_name(e) {
                Some(name) => Some(name),
                None => if names_nothing(e) {
                    Some(Seq::empty())
                } else {
                    None
                },
            },
            _ => None,
        }
    }
}

/// Whether an argument has a name of its own.
pub(in crate::kql) open spec fn is_titled(c: Call) -> bool {
    c.args@.len() > 0 && (c.args@[0] matches Argument::Of(e) && own_name(e) is Some)
}

/// What a call is named by what its first argument is: `any` of a column has that one's name.
pub(in crate::kql) open spec fn name_with(c: Call, of: Text) -> Text {
    if c.name@ == "take_anyif"@ {
        if is_titled(c) {
            of
        } else {
            "anyif_arg0"@
        }
    } else if c.name@ == "take_any"@ {
        if is_titled(c) {
            of
        } else {
            "any_arg0"@
        }
    } else if c.name@ == "percentile"@ && c.args@.len() == 2 {
        "percentile_"@ + shown(of) + "_"@ + percent_name(c, 1)
    } else {
        result_prefix(c.name@) + shown(of)
    }
}

/// The column of a call of an aggregate that no name is given: `count_`, `sum_n`, `set_n` of
/// `make_set(n)`.
pub(in crate::kql) open spec fn called_name(e: Expr) -> Option<Text> {
    match e.says {
        Says::Call(c) => match (said(e), argument_title(c)) {
            (Some(_), Some(of)) => Some(name_with(c, of)),
            _ => None,
        },
        _ => None,
    }
}

/// The column of an aggregate that is covered.
pub(in crate::kql) open spec fn aggregate_name(it: Item) -> Option<Text> {
    match it.gives {
        Gives::Named(name, Some(e)) => if said(e) is Some {
            Some(name@)
        } else {
            None
        },
        Gives::Unnamed(e) => called_name(e),
        _ => None,
    }
}

/// The columns of the keys, then those of the aggregates.
pub(in crate::kql) open spec fn all_names(keys: Seq<Item>, aggs: Seq<Item>) -> Seq<Text> {
    keys.map_values(|it: Item| key_name(it)->0) + aggs.map_values(|it: Item| aggregate_name(it)->0)
}

/// Whether no two of some names are one.
pub(in crate::kql) open spec fn all_differ(names: Seq<Text>) -> bool {
    forall|i: int, j: int| 0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j]
}

/// Whether the walk that is proved takes a `summarize`: each item says its name, no two the
/// same, and each aggregate is one that is covered.
pub(in crate::kql) open spec fn tells_groups(keys: Seq<Item>, aggs: Seq<Item>) -> bool {
    &&& keys.len() + aggs.len() > 0
    &&& forall|i: int| 0 <= i < keys.len() ==> key_name(#[trigger] keys[i]) is Some
    &&& forall|i: int| 0 <= i < aggs.len() ==> aggregate_name(#[trigger] aggs[i]) is Some
    &&& all_differ(all_names(keys, aggs))
}

// ------------------------------------------------------------------ what is covered
/// Whether a value is all that an expression may come to, and a `group` shows it as it is.
pub(in crate::kql) open spec fn only(may: Comes, v: Value) -> bool {
    &&& one(v) == v
    &&& with_ints(v) == v
    &&& forall|f: Fate<Value>| #[trigger] may(f) ==> f == Ok::<Value, Stop>(v)
}

/// Whether the proof covers a key at a row, `here`, with the type that it has by the columns
/// alone, `shape`: it comes to one value, a `string` to one that is there.
pub(in crate::kql) open spec fn covers_key(here: Asked, shape: Asked, e: Expr) -> bool {
    &&& covered(here, e)
    &&& type_of(here, e) == type_of(shape, e)
    &&& exists|v: Value| #[trigger]
        only(value(here, e), v) && (type_of(shape, e) == Type::Str ==> !(v is Missing))
}

pub(in crate::kql) open spec fn covers_keys(here: Asked, shape: Asked, keys: Seq<Item>) -> bool {
    forall|k: int| 0 <= k < keys.len() ==> covers_key(here, shape, item_value(#[trigger] keys[k]))
}

/// Whether the proof covers the keys and the aggregates at a row.
pub(in crate::kql) open spec fn covers_row(
    here: Asked,
    shape: Asked,
    keys: Seq<Item>,
    aggs: Seq<Item>,
) -> bool {
    covers_keys(here, shape, keys) && covers_calls(here, shape, values_in(aggs))
}

/// Whether each group has a value for an aggregate that is the mean of numbers, by how it is asked:
/// it has a key, so there is no group of no rows, and no test. That of none is NaN, which no module
/// writes. A percentile of no value is null: a module only says that its engine estimates one, so
/// that is of an engine that estimates nothing where there is no value.
pub(in crate::kql) open spec fn has_values(shape: Asked, keys: Seq<Item>, of: Said) -> bool {
    &&& is_mean(of.which, read_type(shape, of)) ==> keys.len() > 0 && of.test is None
    &&& of.which is Percentile ==> guesses_no_null(shape.env)
}

/// Whether the proof covers a `summarize` over the rows of a table: over each that may come,
/// and over some row at all, for a table may be empty and the walk is the same.
pub(in crate::kql) open spec fn covers_groups(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
) -> bool {
    let shape = on_row(q, t, Seq::empty());
    &&& tells_groups(keys, aggs)
    &&& forall|i: int|
        0 <= i < all_names(keys, aggs).len() ==> doubled(#[trigger] all_names(keys, aggs)[i])
            == all_names(keys, aggs)[i]
    &&& forall|i: int|
        0 <= i < aggs.len() && read_of(item_value(#[trigger] aggs[i])) is Some ==> !t.sorted
    &&& forall|i: int|
        0 <= i < aggs.len() ==> has_values(shape, keys, said(item_value(#[trigger] aggs[i]))->0)
    &&& exists|row: Record|
        fits_row(q, t, row) && #[trigger] covers_row(on_row(q, t, row), shape, keys, aggs)
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> #[trigger] covers_row(
            on_row(q, t, rows[i]),
            shape,
            keys,
            aggs,
        )
}

// ------------------------------------------------------------------ the names and the types
/// The name that KQL gives such a key is its own.
pub(in crate::kql) proof fn lemma_own_name(columns: Seq<(Text, Type)>, e: Expr)
    requires
        own_name(e) is Some,
    ensures
        name_by(columns, e) == own_name(e),
{
    reveal_with_fuel(name_by, 3);
}

pub(in crate::kql) proof fn lemma_key_names(columns: Seq<(Text, Type)>, keys: Seq<Item>, n: nat)
    requires
        n <= keys.len(),
        forall|i: int| 0 <= i < keys.len() ==> key_name(#[trigger] keys[i]) is Some,
    ensures
        first_names(columns, columns, keys, n) == keys.map_values(|it: Item| key_name(it)->0).take(
            n as int,
        ),
    decreases n,
{
    let all = keys.map_values(|it: Item| key_name(it)->0);
    if n > 0 {
        lemma_key_names(columns, keys, (n - 1) as nat);
        assert(key_name(keys[n - 1]) is Some);
        if let Gives::Unnamed(e) = keys[n - 1].gives {
            lemma_own_name(columns, e);
        }
        assert(all.take(n as int) =~= all.take(n - 1).push(all[n - 1]));
    } else {
        assert(all.take(0) =~= Seq::empty());
    }
}

/// The column of a call of one that is covered, by the page.
proof fn lemma_called(t: Tabled, e: Expr)
    requires
        called_name(e) is Some,
    ensures
        said(e) is Some,
        e.says matches Says::Call(c) && Some(one_name(t, c)) == called_name(e),
{
    if let Says::Call(c) = e.says {
        lemma_plain_name(t, c);
        assert((argument_name(t.columns, c, 0) is Some) == is_titled(c)) by {
            reveal_with_fuel(name_by, 3);
            if c.args@.len() > 0 {
                if let Argument::Of(a) = c.args@[0] {
                    if own_name(a) is Some {
                        lemma_own_name(t.columns, a);
                    }
                }
            }
        }
        assert(first_name(t, c) == argument_title(c)->0) by {
            reveal_with_fuel(name_by, 3);
            if c.args@.len() > 0 {
                if let Argument::Of(a) = c.args@[0] {
                    if own_name(a) is Some {
                        lemma_own_name(t.columns, a);
                    }
                }
            }
        }
    }
}

/// Such an aggregate is named by its own name and its first argument's.
proof fn lemma_plain_name(t: Tabled, c: Call)
    requires
        which_of(c.name@) is Some,
    ensures
        (argument_name(t.columns, c, 0) is Some) == is_titled(c) ==> one_name(t, c) == name_with(
            c,
            first_name(t, c),
        ),
{
    reveal(which_of);
    letters!["count" "countif" "dcount" "dcountif" "count_distinct" "count_distinctif" "make_list"
        "makelist" "make_list_if" "make_set" "makeset" "make_set_if" "sum" "sumif" "min" "minif"
        "max" "maxif" "any" "take_any" "take_anyif" "anyif" "avg" "avgif" "stdev" "stdevif" "stdevp"
        "variance" "varianceif" "variancep" "variancepif" "binary_all_and" "binary_all_or" "binary_all_xor"
        "percentile" "covariance" "covariancep" "covarianceif" "covariancepif"];
}

/// An aggregate that is covered is one of KQL's that gives one column.
pub(in crate::kql) proof fn lemma_named_alone(t: Tabled, it: Item)
    requires
        aggregate_name(it) is Some,
    ensures
        item_value(it).says matches Says::Call(c) && is_aggregate(c.name@) && !boxed_aggregate(
            c.name@,
        ) && !gives_several(item_value(it)),
        it.gives matches Gives::Unnamed(e) ==> e.says matches Says::Call(c) && Some(one_name(t, c))
            == aggregate_name(it),
{
    let e = item_value(it);
    if it.gives is Unnamed {
        lemma_called(t, e);
    }
    lemma_gives_one_column(e);
    if let Says::Call(c) = e.says {
        let (which, tests) = which_of(c.name@)->0;
        lemma_by_name(c, which, tests);
    }
}

/// Lists of one each, joined, are what each holds.
pub(in crate::kql) proof fn lemma_flat_ones<T>(of: Seq<Seq<T>>, all: Seq<T>)
    requires
        of.len() == all.len(),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] == seq![all[i]],
    ensures
        of.flatten() == all,
    decreases of.len(),
{
    if of.len() > 0 {
        assert forall|i: int| 0 <= i < of.drop_first().len() implies #[trigger] of.drop_first()[i]
            == seq![all.drop_first()[i]] by {
            assert(of.drop_first()[i] == of[i + 1]);
        }
        lemma_flat_ones(of.drop_first(), all.drop_first());
        assert(of[0] == seq![all[0]]);
        assert(seq![all[0]] + all.drop_first() =~= all);
    } else {
        assert(all =~= Seq::empty());
    }
}

/// What holds of each value of some lists holds of all of them joined.
pub(in crate::kql) proof fn lemma_flat_ok<T>(of: Seq<Seq<Fate<T>>>)
    requires
        forall|i: int, j: int|
            0 <= i < of.len() && 0 <= j < of[i].len() ==> (#[trigger] of[i][j]) is Ok,
    ensures
        forall|k: int| 0 <= k < of.flatten().len() ==> (#[trigger] of.flatten()[k]) is Ok,
        stop_of(of.flatten()) is None,
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_first();
        assert forall|i: int, j: int| 0 <= i < rest.len() && 0 <= j < rest[i].len() implies (
        #[trigger] rest[i][j]) is Ok by {
            assert(rest[i][j] == of[i + 1][j]);
        }
        lemma_flat_ok(rest);
        assert forall|k: int| 0 <= k < of.flatten().len() implies (
        #[trigger] of.flatten()[k]) is Ok by {
            assert(of.flatten() == of[0] + rest.flatten());
            if k < of[0].len() {
                assert(of.flatten()[k] == of[0][k]);
            } else {
                assert(of.flatten()[k] == rest.flatten()[k - of[0].len()]);
            }
        }
    }
}

/// The aggregates' names, each alone.
proof fn lemma_aggregate_names(t: Tabled, keys: Seq<Item>, aggs: Seq<Item>, n: nat)
    requires
        n <= aggs.len(),
        forall|i: int| 0 <= i < aggs.len() ==> aggregate_name(#[trigger] aggs[i]) is Some,
    ensures
        aggregate_names(t, keys, aggs, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] aggregate_names(t, keys, aggs, n)[i] == seq![
                aggregate_name(aggs[i])->0,
            ],
    decreases n,
{
    if n > 0 {
        lemma_aggregate_names(t, keys, aggs, (n - 1) as nat);
        assert(aggregate_name(aggs[n - 1]) is Some);
        lemma_named_alone(t, aggs[n - 1]);
    }
}

/// The names of the columns are those that the items say.
proof fn lemma_names(t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
    ensures
        summary_names(t, s) == all_names(keys_of(s), aggregates_of(s)),
        keyed_plainly(s),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let names = all_names(keys, aggs);
    let ours = aggs.map_values(|it: Item| aggregate_name(it)->0);
    let mine = keys.map_values(|it: Item| key_name(it)->0);
    lemma_key_names(t.columns, keys, keys.len());
    assert(mine.take(keys.len() as int) =~= mine);
    lemma_aggregate_names(t, keys, aggs, aggs.len());
    lemma_flat_ones(aggregate_names(t, keys, aggs, aggs.len()), ours);
    lemma_apart(names, names.len());
    assert(names.take(names.len() as int) =~= names);
    assert forall|j: int| 0 <= j < keys.len() implies !((#[trigger] keys[j]).gives is Several) by {
        assert(key_name(keys[j]) is Some);
    }
}

pub(in crate::kql) proof fn lemma_key_types(q: Asked, t: Tabled, s: Stage, n: nat)
    requires
        s.is is Summarize,
        n <= keys_of(s).len(),
        forall|i: int| 0 <= i < keys_of(s).len() ==> key_name(#[trigger] keys_of(s)[i]) is Some,
    ensures
        key_types(q, t, s, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] key_types(q, t, s, n)[i] == type_of(
                on_row(q, t, Seq::empty()),
                item_value(keys_of(s)[i]),
            ),
    decreases n,
{
    if n > 0 {
        lemma_key_types(q, t, s, (n - 1) as nat);
        assert(key_name(keys_of(s)[n - 1]) is Some);
    }
}

/// The type of the column of one aggregate.
pub(in crate::kql) open spec fn item_type(shape: Asked, it: Item) -> Type {
    ask_type(shape, said(item_value(it))->0)
}

/// The type of the column of one that is asked.
pub(in crate::kql) open spec fn ask_type(shape: Asked, of: Said) -> Type {
    result_type(of.which, read_type(shape, of))
}

/// A call that is covered is an aggregate's, with nothing around it.
pub(in crate::kql) proof fn lemma_said_is_bare(e: Expr)
    requires
        said(e) is Some,
    ensures
        is_bare(e),
{
    if let Says::Call(c) = e.says {
        let (which, tests) = which_of(c.name@)->0;
        lemma_by_name(c, which, tests);
    }
}

/// What is said of a covered aggregate by what it asks, an expression around aggregates may
/// read of it at any row.
pub(in crate::kql) proof fn lemma_ask_within(
    q: Asked,
    t: Tabled,
    rows: Seq<Record>,
    e: Expr,
    v: Value,
)
    requires
        said(e) is Some,
        summed::ask_says(q, t, rows, said(e)->0, v),
    ensures
        forall|r: Record| value(#[trigger] of_members(q, t, rows, r), e)(Ok::<Value, Stop>(v)),
{
    given::lemma_asked_gives(q, t, e, rows, v);
    lemma_said_is_bare(e);
    assert forall|r: Record|
        value(#[trigger] of_members(q, t, rows, r), e)(Ok::<Value, Stop>(v)) by {
        super::around::lemma_bare_within(q, t, rows, r, e, Ok::<Value, Stop>(v));
    }
}

/// The types of an aggregate that gives one column.
proof fn lemma_one_type(q: Asked, t: Tabled, keys: Seq<Item>, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        !gives_several(e),
        is_bare(e),
    ensures
        types_given(q, t, keys, e) == seq![
            aggregate_type(c.name@, first_type(of_group(q, t, Seq::empty()), e)),
        ],
{
    reveal(types_given);
    reveal(first_type);
}

/// Whether an item gives one value, with a name or without.
pub(in crate::kql) open spec fn has_a_value(it: Item) -> bool {
    match it.gives {
        Gives::Named(_, Some(_)) | Gives::Unnamed(_) => true,
        _ => false,
    }
}

pub(in crate::kql) proof fn lemma_has_a_value(it: Item)
    requires
        aggregate_name(it) is Some,
    ensures
        has_a_value(it),
{
}

/// The types of the aggregates are those of the ones before and its own.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_types_go_on(q: Asked, t: Tabled, s: Stage, n: nat)
    requires
        s.is is Summarize,
        0 < n <= aggregates_of(s).len(),
        has_a_value(aggregates_of(s)[n - 1]),
    ensures
        aggregate_types(q, t, s, n) == aggregate_types(q, t, s, (n - 1) as nat) + types_given(
            q,
            t,
            keys_of(s),
            item_value(aggregates_of(s)[n - 1]),
        ),
{
    let it = aggregates_of(s)[n - 1];
    assert(aggregate_types(q, t, s, n) == aggregate_types(q, t, s, (n - 1) as nat) + types_given(
        q,
        t,
        keys_of(s),
        item_value(it),
    )) by {
        reveal(types_given);
        reveal(aggregate_types);
        match it.gives {
            Gives::Named(_, Some(e)) => assert(item_value(it) == e),
            Gives::Unnamed(e) => assert(item_value(it) == e),
            _ => {},
        }
    }
}

pub(in crate::kql) proof fn lemma_types_given(q: Asked, t: Tabled, keys: Seq<Item>, it: Item)
    requires
        aggregate_name(it) is Some,
    ensures
        types_given(q, t, keys, item_value(it)) == seq![item_type(on_row(q, t, Seq::empty()), it)],
{
    let e = item_value(it);
    let shape = on_row(q, t, Seq::empty());
    lemma_covered_said(it);
    lemma_gives_one_column(e);
    lemma_is_call(e);
    if let Says::Call(c) = e.says {
        let (which, tests) = which_of(c.name@)->0;
        let at = of_group(q, t, Seq::empty());
        lemma_by_name(c, which, tests);
        lemma_said_is_bare(e);
        lemma_one_type(q, t, keys, e, c);
        assert(aggregate_type(c.name@, first_type(at, e)) == result_type(which, first_type(at, e)));
        lemma_first_type(q, t, e, Seq::empty());
        if which is Rows {
            lemma_rows_are_long(first_type(at, e), read_type(shape, said(e)->0));
        }
    }
}

proof fn lemma_rows_are_long(a: Type, b: Type)
    ensures
        result_type(Which::Rows, a) == result_type(Which::Rows, b),
{
}

/// The first argument of one that reads a value is that value.
proof fn lemma_reads_first(e: Expr)
    requires
        said(e) is Some,
        !(said(e)->0.which is Rows),
    ensures
        e.says matches Says::Call(c) && c.args@.len() > 0 && read_of(e) is Some && c.args@[0]
            == Argument::Of(read_of(e)->0),
{
    lemma_is_call(e);
}

/// The type of a first argument, by the argument.
proof fn lemma_type_of_first(at: Asked, e: Expr, c: Call, x: Expr)
    requires
        e.says == Says::Call(c),
        c.args@.len() > 0,
        c.args@[0] == Argument::Of(x),
    ensures
        first_type(at, e) == type_of(member(at, Seq::empty()), x),
{
    reveal(first_type);
}

/// A row of the group is asked as one of the table.
proof fn lemma_same_group(q: Asked, t: Tabled, rows: Seq<Record>)
    ensures
        member(of_group(q, t, rows), Seq::empty()) == on_row(q, t, Seq::empty()),
{
}

/// The type of what an aggregate reads is that of its first argument.
pub(in crate::kql) proof fn lemma_first_type(q: Asked, t: Tabled, e: Expr, rows: Seq<Record>)
    requires
        said(e) is Some,
    ensures
        said(e)->0.which is Rows || first_type(of_group(q, t, rows), e) == read_type(
            on_row(q, t, Seq::empty()),
            said(e)->0,
        ),
{
    if !(said(e)->0.which is Rows) {
        let at = of_group(q, t, rows);
        lemma_reads_first(e);
        if let (Says::Call(c), Some(x)) = (e.says, read_of(e)) {
            lemma_type_of_first(at, e, c, x);
            lemma_same_group(q, t, rows);
        }
    }
}

/// Of no aggregates there are none.
proof fn lemma_no_types(q: Asked, t: Tabled, s: Stage)
    ensures
        aggregate_types(q, t, s, 0) == Seq::<Type>::empty(),
{
    reveal(aggregate_types);
}

proof fn lemma_aggregate_types(q: Asked, t: Tabled, s: Stage, n: nat)
    requires
        s.is is Summarize,
        n <= aggregates_of(s).len(),
        forall|i: int|
            0 <= i < aggregates_of(s).len() ==> aggregate_name(
                #[trigger] aggregates_of(s)[i],
            ) is Some,
    ensures
        aggregate_types(q, t, s, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] aggregate_types(q, t, s, n)[i] == item_type(
                on_row(q, t, Seq::empty()),
                aggregates_of(s)[i],
            ),
    decreases n,
{
    if n > 0 {
        let (aggs, last) = (aggregates_of(s), aggregates_of(s)[n - 1]);
        let less = aggregate_types(q, t, s, (n - 1) as nat);
        lemma_aggregate_types(q, t, s, (n - 1) as nat);
        assert(aggregate_name(last) is Some);
        lemma_types_given(q, t, keys_of(s), last);
        lemma_has_a_value(last);
        lemma_types_go_on(q, t, s, n);
    } else {
        lemma_no_types(q, t, s);
    }
}

/// The columns that such a stage leaves, with their types.
pub(in crate::kql) open spec fn group_columns(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
) -> Seq<(Text, Type)> {
    Seq::new(
        all_names(keys, aggs).len(),
        |i: int|
            (
                all_names(keys, aggs)[i],
                if i < keys.len() {
                    type_of(on_row(q, t, Seq::empty()), item_value(keys[i]))
                } else {
                    item_type(on_row(q, t, Seq::empty()), aggs[i - keys.len()])
                },
            ),
    )
}

/// Columns are the names with the types, where each is so.
proof fn lemma_pairs(
    names: Seq<Text>,
    first: Seq<Type>,
    then: Seq<Type>,
    columns: Seq<(Text, Type)>,
)
    requires
        names.len() == first.len() + then.len(),
        columns.len() == names.len(),
        forall|i: int| 0 <= i < first.len() ==> #[trigger] columns[i] == (names[i], first[i]),
        forall|i: int|
            first.len() <= i < names.len() ==> #[trigger] columns[i] == (
                names[i],
                then[i - first.len()],
            ),
    ensures
        with_types(names, first + then) == columns,
{
    assert(with_types(names, first + then) =~= columns);
}

/// The columns of the stage are its names with its types.
proof fn lemma_columns_are(q: Asked, t: Tabled, s: Stage)
    ensures
        summary_columns(q, t, s) == with_types(
            summary_names(t, s),
            key_types(q, t, s, keys_of(s).len()) + aggregate_types(q, t, s, aggregates_of(s).len()),
        ),
{
    reveal(aggregate_types);
}

#[verifier::spinoff_prover]
proof fn lemma_columns(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
    ensures
        summary_columns(q, t, s) == group_columns(q, t, keys_of(s), aggregates_of(s)),
{
    hide(tells_groups);
    hide(group_columns);
    hide(with_types);
    hide(all_names);
    lemma_names(t, s);
    lemma_columns_are(q, t, s);
    lemma_types_paired(q, t, s);
}

/// The names with the types of the items are the columns.
proof fn lemma_types_paired(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
    ensures
        with_types(
            all_names(keys_of(s), aggregates_of(s)),
            key_types(q, t, s, keys_of(s).len()) + aggregate_types(q, t, s, aggregates_of(s).len()),
        ) == group_columns(q, t, keys_of(s), aggregates_of(s)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    lemma_key_types(q, t, s, keys.len());
    lemma_aggregate_types(q, t, s, aggs.len());
    lemma_pairs(
        all_names(keys, aggs),
        key_types(q, t, s, keys.len()),
        aggregate_types(q, t, s, aggs.len()),
        group_columns(q, t, keys, aggs),
    );
}

// ------------------------------------------------------------------ what KQL means by the stage
/// What KQL means by the stage, and the columns of its shape. Each is said alone: to read all
/// the stages there are is what costs here.
proof fn lemma_step_is(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
    ensures
        step(q, t, s) == summarized(q, t, s),
{
}

pub(in crate::kql) proof fn lemma_shape_is(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        keyed_plainly(s),
    ensures
        shape_step(q, t, s) == (Tabled {
            given: t.given,
            ..shape_of(q, summary_columns(q, t, s), false, Map::empty())
        }),
{
}

/// The same of the stage's table, by the names and the columns that the meaning gives it.
pub(in crate::kql) proof fn lemma_after_is(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        keyed_plainly(s),
    ensures
        ({
            let u = after_stage(q, t, s);
            &&& u.columns == summary_columns(q, t, s)
            &&& !u.open
            &&& u.stored == Map::<Text, Text>::empty()
            &&& u.given == t.given
            &&& u.may == in_any_order(then(t.may, summaries(q, t, s, summary_names(t, s))))
        }),
{
    lemma_step_is(q, t, s);
    lemma_shape_is(q, t, s);
}

/// The rows that such a stage leaves, and its columns.
pub(super) proof fn lemma_after(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
    ensures
        ({
            let u = after_stage(q, t, s);
            let names = all_names(keys_of(s), aggregates_of(s));
            &&& u.columns == group_columns(q, t, keys_of(s), aggregates_of(s))
            &&& !u.open
            &&& u.stored == Map::<Text, Text>::empty()
            &&& u.given == t.given
            &&& u.may == in_any_order(then(t.may, summaries(q, t, s, names)))
        }),
{
    hide(tells_groups);
    hide(group_columns);
    hide(all_names);
    hide(after_stage);
    lemma_names(t, s);
    lemma_columns(q, t, s);
    lemma_after_is(q, t, s);
}

/// What the stage makes has the columns of its shape.
pub(in crate::kql) proof fn lemma_same_groups(q: Asked, was: Tabled, before: Tabled, s: Stage)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
    ensures
        ({
            let (is, made) = (shape_step(q, was, s), after_stage(q, before, s));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
    lemma_names(was, s);
    lemma_columns(q, was, s);
    lemma_shape_is(q, was, s);
    lemma_after(q, before, s);
    assert(on_row(q, was, Seq::empty()) == on_row(q, before, Seq::empty()));
}

// ------------------------------------------------------------------ the step of the walk
/// What the node of such a `group` has.
pub(in crate::kql) open spec fn group_members(
    input: formal::Json,
    by: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
) -> Seq<(Text, formal::Json)> {
    if by.len() > 0 {
        seq![
            ("input"@, input),
            ("keys"@, each_pair(by)),
            ("missing_key"@, MissingKey::Same.formal()),
            ("aggs"@, formal::Json::List(aggs)),
        ]
    } else {
        seq![
            ("input"@, input),
            ("keys"@, formal::Json::List(Seq::empty())),
            ("aggs"@, formal::Json::List(aggs)),
            ("on_empty"@, OnEmpty::Row.formal()),
        ]
    }
}

/// Whether each key has its item's name, and the term that the walk made of its value.
pub(in crate::kql) open spec fn keys_so(
    by: Seq<(String, Term)>,
    keys: Seq<Item>,
    made: Seq<(Term, Type)>,
) -> bool {
    &&& by.len() == keys.len()
    &&& made.len() == keys.len()
    &&& forall|i: int|
        0 <= i < keys.len() ==> Some((#[trigger] by[i]).0@) == key_name(keys[i]) && by[i].1
            == made[i].0
}

/// The type of an aggregate's column by what the walk made of its value.
pub(in crate::kql) open spec fn made_type(made: Made, of: Said) -> Type {
    result_type(
        of.which,
        match made.value {
            Some(of) => of.1,
            None => Type::Unknown,
        },
    )
}

/// Whether a module's aggregate says it with no more: its value is of a type that suits it.
pub(in crate::kql) open spec fn suits_made(made: Made, of: Said) -> bool {
    fits_type(
        of.which,
        match made.value {
            Some(of) => of.1,
            None => Type::Unknown,
        },
    )
}

pub(in crate::kql) open spec fn all_suit(made: Seq<Made>, asks: Seq<Said>) -> bool {
    forall|k: int| 0 <= k < asks.len() ==> suits_made(#[trigger] made[k], asks[k])
}

/// Whether these are the columns of the keys and of the aggregates, with the types that the
/// walk gave them.
pub(in crate::kql) open spec fn columns_so(
    columns: Seq<(String, Type)>,
    sg: Summing,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
) -> bool {
    &&& made.len() == sg.keys.len()
    &&& known(columns) == Seq::new(
        sum_names(sg).len(),
        |i: int|
            (
                sum_names(sg)[i],
                if i < sg.keys.len() {
                    made[i].1
                } else {
                    made_type(calls[i - sg.keys.len()], asked_of(sg)[i - sg.keys.len()])
                },
            ),
    )
}

/// What is so of the stage where each aggregate has a type that suits it, and the rows had no
/// order: of any other the module says more, and nothing is claimed.
pub(in crate::kql) open spec fn makes_groups(
    from: Table,
    to: Table,
    sg: Summing,
    by: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    aggs: Seq<formal::Json>,
    tail: Tail,
) -> bool {
    let (keys, items) = (sg.keys, asked_of(sg));
    &&& ends_so(tail.set, tail.from, sum_names(sg).skip(keys.len() as int), calls, items)
    &&& are_aggs(aggs, sum_names(sg).skip(made.len() as int), items, calls)
    &&& columns_so(to.columns@, sg, made, calls)
    &&& is_groups(from, to, by, aggs, tail)
}

/// Whether a table is one row of each group of another, with the columns made after it.
pub(in crate::kql) open spec fn is_groups(
    from: Table,
    to: Table,
    by: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    tail: Tail,
) -> bool {
    &&& !to.open
    &&& to.order@.len() == 0
    &&& to.copies.keeps_none()
    &&& to.split@.len() == 0
    &&& is_node(tail.group, "group"@, group_members(from.plan.formal(), by, aggs))
    &&& if tail.set.len() == 0 {
        to.plan.formal() == tail.group
    } else {
        is_node(
            to.plan.formal(),
            "map"@,
            seq![("input"@, tail.group), ("set"@, each_pair(tail.set))],
        )
    }
}

/// What such a node is read as.
proof fn lemma_groups_node(
    r: formal::Json,
    j: formal::Json,
    by: Seq<(String, Term)>,
    sg: Summing,
    made: Seq<(Term, Type)>,
    aggs: Seq<formal::Json>,
    p: means_as::Plan,
)
    requires
        is_node(r, "group"@, group_members(j, by, aggs)),
        says_plan(r, p),
        keys_so(by, sg.keys, made),
        tells_sums(sg),
    ensures
        is_told(p, sum_names(sg), made, aggs),
        p matches means_as::Plan::Group { input, .. } && says_plan(j, *input),
{
    let names = sum_names(sg);
    let few = names.take(made.len() as int);
    if by.len() > 0 {
        lemma_by_node(r, j, by, aggs, p);
        if let means_as::Plan::Group { names: said, keys: of, .. } = p {
            assert forall|k: int| 0 <= k < said.len() implies said[k] == few[k] by {
                assert(said[k] == by[k].0@);
                assert(key_name(sg.keys[k]) is Some);
            }
            assert(said =~= few);
            assert forall|k: int| 0 <= k < made.len() implies says_term(
                made[k].0.formal(),
                #[trigger] of.terms[k],
            ) by {
                assert(by[k].1 == made[k].0);
            }
        }
    } else {
        lemma_no_key_node(r, j, aggs, OnEmpty::Row, p);
        if let means_as::Plan::Group { names: said, .. } = p {
            assert(said =~= few);
        }
    }
}

/// Whether two rows are read of one table.
pub(in crate::kql) open spec fn same_table(a: Row, b: Row) -> bool {
    a.columns@ == b.columns@ && a.open == b.open && a.side is None && b.side is None
        && a.search is None && b.search is None && a.aggregates is None && b.aggregates is None
        && a.stands is None && b.stands is None
}

/// The plan of such a table gives what the stage allows.
proof fn lemma_groups_plan(
    k: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    q: Asked,
    t: Tabled,
    sg: Summing,
    by: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    aggs: Seq<formal::Json>,
    from: Table,
    to: Table,
    tail: Tail,
)
    requires
        covers_sums(q, t, sg),
        walks_terms(k, row0, mid, row1, values_in(sg.keys), made),
        walks_calls(mid, rowb, after, row2, asked_of(sg), calls),
        reads_table(k, row0, q, t),
        same_table(row0, rowb),
        had_room(k, after),
        keys_so(by, sg.keys, made),
        from.order@.len() == 0 && all_suit(calls, asked_of(sg)),
        makes_groups(from, to, sg, by, made, calls, aggs, tail),
        gives(from.plan.formal(), k.s.named(), q, t),
        super::frame::extends(k.s.named(), after.s.named()),
    ensures
        gives(to.plan.formal(), after.s.named(), q, after_sums(q, t, sg)),
{
    super::staged::lemma_more_named(from.plan.formal(), k.s.named(), after.s.named(), q, t);
    reveal(gives);
    let r = to.plan.formal();
    let u = after_sums(q, t, sg);
    let named = after.s.named();
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(u, at) implies #[trigger] gives_so(
        q,
        u,
        w,
        p,
        at,
    ) by {
        super::frame::lemma_fewer_plans(k.s.named(), after.s.named(), w);
        lemma_groups_at(
            k,
            row0,
            mid,
            row1,
            rowb,
            after,
            row2,
            q,
            t,
            sg,
            by,
            made,
            calls,
            aggs,
            from,
            to,
            tail,
            w,
            p,
            at,
        );
    }
}

/// The same of one reading of it, at one place.
proof fn lemma_groups_at(
    k: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    q: Asked,
    t: Tabled,
    sg: Summing,
    by: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    aggs: Seq<formal::Json>,
    from: Table,
    to: Table,
    tail: Tail,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        covers_sums(q, t, sg),
        walks_terms(k, row0, mid, row1, values_in(sg.keys), made),
        walks_calls(mid, rowb, after, row2, asked_of(sg), calls),
        reads_table(k, row0, q, t),
        same_table(row0, rowb),
        had_room(k, after),
        keys_so(by, sg.keys, made),
        from.order@.len() == 0 && all_suit(calls, asked_of(sg)),
        makes_groups(from, to, sg, by, made, calls, aggs, tail),
        gives(from.plan.formal(), k.s.named(), q, t),
        says_plan(to.plan.formal(), p),
        runs(q, w, after.s.named()),
        stood(after_sums(q, t, sg), at),
        super::frame::extends(k.s.named(), after.s.named()),
    ensures
        gives_so(q, after_sums(q, t, sg), w, p, at),
{
    super::staged::lemma_more_named(from.plan.formal(), k.s.named(), after.s.named(), q, t);
    super::frame::lemma_fewer_plans(k.s.named(), after.s.named(), w);
    reveal(gives);
    let (j, g, r) = (from.plan.formal(), tail.group, to.plan.formal());
    lemma_texts_known(k, row0, mid, row1, rowb, after, row2, q, t, sg, made, calls, w);
    lemma_picks_ends(q, t, sg, tail, calls);
    let under = if tail.set.len() == 0 {
        (p, at)
    } else {
        lemma_map_read(r, g, tail.set, p);
        (*p->Map_input, at.part(0))
    };
    lemma_groups_node(g, j, by, sg, made, aggs, under.0);
    if let means_as::Plan::Group { input, .. } = under.0 {
        assert(gives_so(q, t, w, *input, under.1.part(0)));
        lemma_groups_here(
            k,
            row0,
            mid,
            row1,
            rowb,
            after,
            row2,
            q,
            t,
            sg,
            made,
            calls,
            aggs,
            w,
            under.0,
            under.1,
            tail.from,
        );
    }
    if tail.set.len() == 0 {
        assert(tail.from =~= Seq::empty());
        lemma_no_ends(q, t, sg, w, p, at);
    } else {
        lemma_ends_here(q, t, sg, w, tail.set, tail.from, calls, p, at);
    }
}

/// The columns made after the group are those of the aggregates that ask for it, by the columns
/// of the table alone.
proof fn lemma_picks_ends(q: Asked, t: Tabled, sg: Summing, tail: Tail, calls: Seq<Made>)
    requires
        calls.len() == asked_of(sg).len(),
        ends_so(tail.set, tail.from, sum_names(sg).skip(sg.keys.len() as int), calls, asked_of(sg)),
        forall|k: int|
            0 <= k < calls.len() ==> made_ty(#[trigger] calls[k]) == reads_ty(
                q,
                t,
                asked_of(sg)[k],
            ),
    ensures
        picks_ends(q, t, sg, tail.from),
{
    let from = tail.from;
    assert forall|j: int| 0 <= j < from.len() implies 0 <= #[trigger] from[j] < asked_of(sg).len()
        && ends_any(q, t, sg, from[j]) by {
        assert(rest_made(calls[from[j]], asked_of(sg)[from[j]]) is Some);
    }
    assert forall|k: int|
        0 <= k < asked_of(sg).len() && #[trigger] ends_any(q, t, sg, k) implies from.contains(
        k,
    ) by {
        assert(rest_made(calls[k], asked_of(sg)[k]) is Some);
    }
}

/// The walk of covered keys goes on, whatever rows there are, and gives each its type.
pub(in crate::kql) proof fn lemma_groups_go_on(
    k: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    sg: Summing,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        walks_terms(k, row0, mid, row1, values_in(sg.keys), made),
        walks_calls(mid, rowb, after, row2, asked_of(sg), calls),
        reads_table(k, row0, q, t),
        same_table(row0, rowb),
        covers_sums(q, t, sg),
        super::staged::all_apart(k.s.named()),
        sees(q, w),
    ensures
        goes_with(unbound(q), k, after),
        had_room(k, after) ==> forall|n: int|
            0 <= n < made.len() ==> (#[trigger] made[n]).1 == type_of(
                on_row(q, t, Seq::empty()),
                item_value(sg.keys[n]),
            ),
        had_room(k, after) ==> all_suit(calls, asked_of(sg)),
        had_room(k, after) ==> forall|n: int|
            0 <= n < sg.asks.len() ==> #[trigger] made_type(calls[n], asked_of(sg)[n]) == ask_type(
                on_row(q, t, Seq::empty()),
                asked_of(sg)[n],
            ),
{
    let shape = on_row(q, t, Seq::empty());
    let row = choose|row: Record|
        fits_row(q, t, row) && #[trigger] covers_sums_row(on_row(q, t, row), shape, sg);
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: opentide_semantics::env::Site { run: arbitrary(), way: Seq::empty() },
    };
    lemma_keys_mean(k, row0, mid, row1, sg.keys, made, q, t, row, w, here);
    super::staged::lemma_reads_on(k, mid, row0, rowb, q, t);
    assert forall|n: int| 0 <= n < asked_of(sg).len() implies covers_ask(
        on_row(q, t, row),
        shape,
        #[trigger] asked_of(sg)[n],
    ) by {
        assert(sg.asks[n].said == asked_of(sg)[n]);
    }
    lemma_calls_mean(mid, rowb, after, row2, asked_of(sg), calls, q, t, row, w, here);
    let v = super::frame::lemma_run_with(q, w, after.s.named());
    lemma_keys_mean(k, row0, mid, row1, sg.keys, made, q, t, row, v, here);
    lemma_calls_mean(mid, rowb, after, row2, asked_of(sg), calls, q, t, row, v, here);
    super::frame::lemma_fewer_plans(mid.s.named(), after.s.named(), v);
    if had_room(k, after) {
        assert forall|n: int| 0 <= n < made.len() implies (#[trigger] made[n]).1 == type_of(
            shape,
            item_value(sg.keys[n]),
        ) by {
            assert(super::frame::means_term(
                made[n],
                on_row(q, t, row),
                v,
                here,
                item_value(sg.keys[n]),
            ));
            assert(covers_key(on_row(q, t, row), shape, item_value(sg.keys[n])));
        }
        assert forall|n: int| 0 <= n < sg.asks.len() implies suits_made(
            #[trigger] calls[n],
            asked_of(sg)[n],
        ) && made_type(calls[n], asked_of(sg)[n]) == ask_type(shape, asked_of(sg)[n]) by {
            let e = asked_of(sg)[n];
            assert(sg.asks[n].said == e);
            assert(means_call(calls[n], on_row(q, t, row), v, here, asked_of(sg)[n]));
            assert(covers_ask(on_row(q, t, row), shape, asked_of(sg)[n]));
            lemma_suits(calls[n], on_row(q, t, row), shape, v, here, e);
        }
    }
}

/// An aggregate that is covered has a value of a type that suits it.
pub(in crate::kql) proof fn lemma_suits(
    made: Made,
    one: Asked,
    shape: Asked,
    w: World,
    here: Scope,
    of: Said,
)
    requires
        is_asked(of),
        is_whole(made, of),
        means_call(made, one, w, here, of),
        covers_ask(one, shape, of),
    ensures
        suits_made(made, of),
        made_type(made, of) == ask_type(shape, of),
{
    if let Some(x) = of.value {
        assert(covers_read(one, shape, of.which, x));
        assert(super::frame::means_term(made.value->0, one, w, here, x));
    }
}

/// The same for one query, its rows and the table before.
pub(in crate::kql) proof fn lemma_sums_carry(
    k: Kql,
    from: Table,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    sg: Summing,
    by: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    aggs: Seq<formal::Json>,
    tail: Tail,
    to: Table,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        covers_sums(q, t, sg),
        walks_terms(k, row0, mid, row1, values_in(sg.keys), made),
        walks_calls(mid, rowb, after, row2, asked_of(sg), calls),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        same_table(row0, rowb),
        keys_so(by, sg.keys, made),
        from.order@.len() == 0 && all_suit(calls, asked_of(sg)) ==> makes_groups(
            from,
            to,
            sg,
            by,
            made,
            calls,
            aggs,
            tail,
        ),
        at_work(k, from, q, t),
        sees(q, w),
    ensures
        carries(k, from, after, to, q, t, after_sums(q, t, sg)),
{
    let (keys, items) = (sg.keys, asked_of(sg));
    let u = after_sums(q, t, sg);
    super::sourced::lemma_at_hand(k, q);
    assert(reads_table(k, row0, q, t));
    lemma_groups_go_on(k, row0, mid, row1, rowb, after, row2, sg, made, calls, q, w, t);
    if had_room(k, after) {
        assert(all_suit(calls, items));
        assert(known(to.columns@) =~= sum_columns(q, t, sg)) by {
            assert forall|i: int| 0 <= i < sum_names(sg).len() implies known(to.columns@)[i]
                == #[trigger] sum_columns(q, t, sg)[i] by {
                if i >= keys.len() {
                    let n = i - keys.len();
                    assert(made_type(calls[n], items[n]) == ask_type(
                        on_row(q, t, Seq::empty()),
                        items[n],
                    ));
                }
            }
        }
        super::staged::lemma_at_work_on(k, after, from, q, t);
        assert(at_work(after, to, q, u));
        if stands(k, from, q, t) {
            lemma_groups_plan(
                k,
                row0,
                mid,
                row1,
                rowb,
                after,
                row2,
                q,
                t,
                sg,
                by,
                made,
                calls,
                aggs,
                from,
                to,
                tail,
            );
        }
    }
}

/// Whether a step from one table to another is a group of what is asked, for every query that
/// covers it.
pub(in crate::kql) open spec fn walks_sums(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    sg: Summing,
) -> bool {
    forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(before, from, q, t), sees(q, w)]
        at_work(before, from, q, t) && sees(q, w) && covers_sums(q, t, sg) ==> carries(
            before,
            from,
            after,
            to,
            q,
            t,
            after_sums(q, t, sg),
        )
}

/// What the lowering of a group makes is such a `group` of the table it had.
pub(in crate::kql) proof fn lemma_sums(
    k: Kql,
    from: Table,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    sg: Summing,
    by: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    aggs: Seq<formal::Json>,
    tail: Tail,
    to: Table,
)
    requires
        tells_sums(sg),
        walks_terms(k, row0, mid, row1, values_in(sg.keys), made),
        walks_calls(mid, rowb, after, row2, asked_of(sg), calls),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        same_table(row0, rowb),
        keys_so(by, sg.keys, made),
        from.order@.len() == 0 && all_suit(calls, asked_of(sg)) ==> makes_groups(
            from,
            to,
            sg,
            by,
            made,
            calls,
            aggs,
            tail,
        ),
    ensures
        walks_sums(k, from, after, to, sg),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_sums(q, t, sg) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_sums(q, t, sg),
    ) by {
        lemma_sums_carry(
            k,
            from,
            row0,
            mid,
            row1,
            rowb,
            after,
            row2,
            sg,
            by,
            made,
            calls,
            aggs,
            tail,
            to,
            q,
            w,
            t,
        );
    }
}

/// A plan gives what a wider meaning with the same columns allows.
pub(in crate::kql) proof fn lemma_gives_wider(
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    u: Tabled,
    v: Tabled,
)
    requires
        u.columns == v.columns,
        u.stored == v.stored,
        u.beside == v.beside,
        forall|f: Fate<Seq<Record>>| #[trigger] (u.may)(f) ==> (v.may)(f),
        gives(j, named, q, u),
    ensures
        gives(j, named, q, v),
{
    reveal(gives);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && stood(v, at) implies #[trigger] gives_so(
        q,
        v,
        w,
        p,
        at,
    ) by {
        assert(gives_so(q, u, w, p, at));
        assert forall|rows: Seq<Record>| #[trigger] all_fit(q, u, rows) implies all_fit(
            q,
            v,
            rows,
        ) by {
            assert forall|i: int| 0 <= i < rows.len() implies fits_row(
                q,
                v,
                #[trigger] rows[i],
            ) by {
                assert(fits_row(q, u, rows[i]));
            }
        }
    }
}

/// A step that carries to the group of what a stage asks carries to the stage.
proof fn lemma_carries_stage(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    q: Asked,
    t: Tabled,
    s: Stage,
)
    requires
        s.is is Summarize,
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        carries(k, from, after, to, q, t, after_sums(q, t, summing(s))),
    ensures
        carries(k, from, after, to, q, t, after_stage(q, t, s)),
{
    hide(after_stage);
    hide(after_sums);
    hide(covers_groups);
    let (u, v) = (after_sums(q, t, summing(s)), after_stage(q, t, s));
    lemma_sums_of_stage(q, t, s);
    if after.s.large().len() == k.s.large().len() && had_room(k, after) && stands(k, from, q, t)
        && may_name(k, after, t) {
        lemma_gives_wider(to.plan.formal(), after.s.named(), q, u, v);
    }
}

/// What the lowering of `summarize` makes, a group of what the stage asks, is what the stage
/// means.
pub(in crate::kql) proof fn lemma_groups(k: Kql, from: Table, after: Kql, to: Table, s: Stage)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
        walks_sums(k, from, after, to, summing(s)),
    ensures
        walks_stage(k, from, after, to, s),
{
    let (keys, items) = (keys_of(s), aggregates_of(s));
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        if super::picked::covers_picked(q, t, keys, items) {
            super::picked::lemma_told_picks_none(keys, items);
        }
        if super::picked::alone::covers_alone(q, t, keys, items) {
            super::picked::alone::lemma_told_alone_none(keys, items);
        }
        if super::picked::beside::covers_beside(q, t, keys, items) {
            super::picked::beside::lemma_told_beside_none(keys, items);
        }
        if super::around::rounds::covers_around(q, t, keys, items) {
            super::around::walked::lemma_around_alone(keys, items);
        }
        assert(covers_groups(q, t, keys, items));
        lemma_covers_sums(q, t, keys, items);
        lemma_carries_stage(k, from, after, to, q, t, s);
    }
}

/// Whether an expression is `count()`, the aggregate.
pub(in crate::kql) open spec fn counts(e: Expr) -> bool {
    e.says matches Says::Call(c) && c.name@ == "count"@ && c.args@.len() == 0 && own_function(
        c,
    ) is None
}

/// It counts the rows, in the column `count_`.
pub(in crate::kql) proof fn lemma_counts_is(e: Expr)
    requires
        counts(e),
    ensures
        said(e) == Some(
            Said { which: Which::Rows, value: None, test: None, most: Beside::Nothing },
        ),
        called_name(e) == Some("count_"@),
{
    reveal(which_of);
    letters!["count" "count_" "_" "make_set" "makeset" "make_set_if" "make_list" "makelist"
        "make_list_if" "make_list_with_nulls" "make_bag" "make_bag_if" "make_dictionary"
        "buildschema" "tdigest_merge" "merge_tdigest" "percentiles_array"];
    assert("count"@ + "_"@ + Seq::<char>::empty() =~= "count_"@);
}

// ------------------------------------------------------------------ that plain ones are covered
/// `summarize count()` is covered, over any table.
proof fn check_a_count_of_all_is_covered(q: Asked, t: Tabled, s: Stage, it: Item, row: Record)
    requires
        s.is matches Does::Summarize(aggs, keys) && aggs@ == seq![it] && keys@.len() == 0,
        it.gives matches Gives::Unnamed(e) && counts(e),
        fits_row(q, t, row),
    ensures
        covers_stage(q, t, s),
{
    reveal_strlit("count_");
    lemma_counts_is(item_value(it));
    let names = all_names(Seq::empty(), seq![it]);
    assert(names =~= seq!["count_"@]);
    if let Does::Summarize(aggs, keys) = s.is {
        assert(keys@ =~= Seq::empty());
        assert(covers_row(on_row(q, t, row), on_row(q, t, Seq::empty()), keys@, aggs@));
        assert(covers_groups(q, t, keys@, aggs@));
    }
}

/// `summarize count() by n` is covered, of a column of whole numbers.
proof fn check_a_count_by_a_column_is_covered(
    q: Asked,
    t: Tabled,
    s: Stage,
    it: Item,
    by: Item,
    e: Expr,
    row: Record,
)
    requires
        fits_row(q, t, row),
        column(Value::Map(row), "n"@) is Int,
        s.is matches Does::Summarize(aggs, keys) && aggs@ == seq![it] && keys@ == seq![by],
        it.gives matches Gives::Unnamed(e) && counts(e),
        by.gives == Gives::Unnamed(e),
        e.says matches Says::Name(name) && name.text@ == "n"@ && name.stands is Nothing,
        t.columns == seq![("n"@, Type::Long)],
        t.stored == Map::<Text, Text>::empty(),
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> column(Value::Map(rows[i]), "n"@) is Int,
    ensures
        covers_stage(q, t, s),
{
    reveal_strlit("n");
    reveal_strlit("count_");
    lemma_counts_is(item_value(it));
    let (keys, aggs) = (seq![by], seq![it]);
    let shape = on_row(q, t, Seq::empty());
    assert(t.columns[0] == ("n"@, Type::Long));
    assert(all_names(keys, aggs) =~= seq!["n"@, "count_"@]);
    lemma_n_is_one(q, t, row, e);
    assert(covers_row(on_row(q, t, row), shape, keys, aggs));
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i
            < rows.len() implies #[trigger] covers_row(
        on_row(q, t, rows[i]),
        shape,
        keys,
        aggs,
    ) by {
        assert(column(Value::Map(rows[i]), "n"@) is Int);
        lemma_n_is_one(q, t, rows[i], e);
    }
    assert(covers_groups(q, t, keys, aggs));
}

/// `summarize m = avg(n) by n` is covered, of a column of whole numbers, and so is each other
/// aggregate of it that has no test.
proof fn check_a_mean_by_a_column_is_covered(
    q: Asked,
    t: Tabled,
    s: Stage,
    it: Item,
    by: Item,
    e: Expr,
    x: Expr,
    row: Record,
)
    requires
        fits_row(q, t, row),
        !t.sorted,
        column(Value::Map(row), "n"@) is Int,
        s.is matches Does::Summarize(aggs, keys) && aggs@ == seq![it] && keys@ == seq![by],
        it.gives matches Gives::Named(name, Some(value)) && name@ == "m"@ && value == e,
        tested(e) is None,
        read_of(e) == Some(x),
        said(e)->0.which is Percentile ==> guesses_no_null(q.env),
        by.gives == Gives::Unnamed(x),
        x.says matches Says::Name(name) && name.text@ == "n"@ && name.stands is Nothing,
        t.columns == seq![("n"@, Type::Long)],
        t.stored == Map::<Text, Text>::empty(),
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> column(Value::Map(rows[i]), "n"@) is Int,
    ensures
        covers_stage(q, t, s),
{
    reveal_strlit("n");
    reveal_strlit("m");
    let (keys, aggs) = (seq![by], seq![it]);
    let shape = on_row(q, t, Seq::empty());
    assert(t.columns[0] == ("n"@, Type::Long));
    assert(all_names(keys, aggs) =~= seq!["n"@, "m"@]);
    lemma_n_is_one(q, t, row, x);
    lemma_n_is_read(q, t, row, said(e)->0.which, x);
    assert(covers_row(on_row(q, t, row), shape, keys, aggs));
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i
            < rows.len() implies #[trigger] covers_row(
        on_row(q, t, rows[i]),
        shape,
        keys,
        aggs,
    ) by {
        assert(column(Value::Map(rows[i]), "n"@) is Int);
        lemma_n_is_one(q, t, rows[i], x);
        lemma_n_is_read(q, t, rows[i], said(e)->0.which, x);
    }
    assert(covers_groups(q, t, keys, aggs));
}

/// A whole number is no list and no `real`.
proof fn lemma_whole_is_one(v: Value)
    requires
        v is Int,
    ensures
        one(v) == v,
        with_ints(v) == v,
{
}

/// The one key of it, at a row where it is a whole number.
proof fn lemma_n_is_one(q: Asked, t: Tabled, row: Record, e: Expr)
    requires
        e.says matches Says::Name(name) && name.text@ == "n"@ && name.stands is Nothing,
        t.columns == seq![("n"@, Type::Long)],
        t.stored == Map::<Text, Text>::empty(),
        column(Value::Map(row), "n"@) is Int,
    ensures
        covers_key(on_row(q, t, row), on_row(q, t, Seq::empty()), e),
{
    reveal_strlit("n");
    assert(t.columns[0] == ("n"@, Type::Long));
    assert(found(t.columns, "n"@) == Some(Type::Long));
    let here = on_row(q, t, row);
    let v = column(Value::Map(row), "n"@);
    assert(kept_as(t.stored, "n"@) == "n"@);
    assert(value(here, e) == meaning::plain(here, e));
    assert(meaning::plain(here, e) == meaning::read(here, "n"@, Type::Long));
    assert(covered(here, e));
    lemma_whole_is_one(v);
    assert(only(value(here, e), v));
}

/// `summarize m = max(n)` is covered, of a column of whole numbers, and so is each other aggregate
/// of it that has no test, with a limit or without. The mean takes a key.
proof fn check_a_value_is_covered(
    q: Asked,
    t: Tabled,
    s: Stage,
    it: Item,
    e: Expr,
    x: Expr,
    row: Record,
)
    requires
        fits_row(q, t, row),
        !t.sorted,
        column(Value::Map(row), "n"@) is Int,
        s.is matches Does::Summarize(aggs, keys) && aggs@ == seq![it] && keys@.len() == 0,
        it.gives matches Gives::Named(name, Some(value)) && name@ == "m"@ && value == e,
        tested(e) is None,
        read_of(e) == Some(x),
        !(said(e)->0.which is Avg),
        said(e)->0.which is Percentile ==> guesses_no_null(q.env),
        x.says matches Says::Name(name) && name.text@ == "n"@ && name.stands is Nothing,
        t.columns == seq![("n"@, Type::Long)],
        t.stored == Map::<Text, Text>::empty(),
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> column(Value::Map(rows[i]), "n"@) is Int,
    ensures
        covers_stage(q, t, s),
{
    reveal_strlit("m");
    let (keys, aggs) = (Seq::<Item>::empty(), seq![it]);
    let shape = on_row(q, t, Seq::empty());
    assert(all_names(keys, aggs) =~= seq!["m"@]);
    lemma_n_is_read(q, t, row, said(e)->0.which, x);
    assert(covers_row(on_row(q, t, row), shape, keys, aggs));
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i
            < rows.len() implies #[trigger] covers_row(
        on_row(q, t, rows[i]),
        shape,
        keys,
        aggs,
    ) by {
        assert(column(Value::Map(rows[i]), "n"@) is Int);
        lemma_n_is_read(q, t, rows[i], said(e)->0.which, x);
    }
    if let Does::Summarize(own, by) = s.is {
        assert(by@ =~= keys);
        assert(covers_groups(q, t, by@, own@));
    }
}

/// The value of a column of whole numbers, at a row.
proof fn lemma_n_is_read(q: Asked, t: Tabled, row: Record, which: Which, x: Expr)
    requires
        !(which is Rows),
        x.says matches Says::Name(name) && name.text@ == "n"@ && name.stands is Nothing,
        t.columns == seq![("n"@, Type::Long)],
        t.stored == Map::<Text, Text>::empty(),
        column(Value::Map(row), "n"@) is Int,
    ensures
        covers_read(on_row(q, t, row), on_row(q, t, Seq::empty()), which, x),
{
    reveal_strlit("n");
    assert(t.columns[0] == ("n"@, Type::Long));
    assert(found(t.columns, "n"@) == Some(Type::Long));
    let here = on_row(q, t, row);
    let v = column(Value::Map(row), "n"@);
    assert(kept_as(t.stored, "n"@) == "n"@);
    assert(value(here, x) == meaning::plain(here, x));
    assert(meaning::plain(here, x) == meaning::read(here, "n"@, Type::Long));
    assert(covered(here, x));
    lemma_whole_is_one(v);
    assert(gives_one(which, Type::Long, value(here, x), v));
}

/// `make_set_if(x, p, 5)` asks for a set of `x` where `p` is true, of five values at most.
proof fn check_what_a_set_asks(e: Expr, c: Call, x: Expr, p: Expr, most: Expr)
    requires
        e.says == Says::Call(c),
        own_function(c) is None,
        c.name@ == "make_set_if"@,
        c.args@ == seq![Argument::Of(x), Argument::Of(p), Argument::Of(most)],
        most.says matches Says::Literal(five) && five.value matches Some((Constant::Int(n), _)) && n
            == 5,
        !(x.says is Star),
        !(p.says is Star),
    ensures
        said(e) == Some(
            Said { which: Which::Set, value: Some(x), test: Some(p), most: Beside::Most(5) },
        ),
{
    reveal(which_of);
    letters!["count" "countif" "dcount" "dcountif" "count_distinct" "count_distinctif" "make_list"
        "makelist" "make_list_if" "make_set" "makeset" "make_set_if"];
}

/// `summarize n = countif(f)` is covered, of a column that is true or false.
proof fn check_a_countif_is_covered(
    q: Asked,
    t: Tabled,
    s: Stage,
    it: Item,
    e: Expr,
    p: Expr,
    row: Record,
)
    requires
        fits_row(q, t, row),
        column(Value::Map(row), "f"@) is Bool,
        s.is matches Does::Summarize(aggs, keys) && aggs@ == seq![it] && keys@.len() == 0,
        it.gives matches Gives::Named(name, Some(value)) && name@ == "n"@ && value == e,
        tested(e) == Some(p),
        read_of(e) is None,
        p.says matches Says::Name(name) && name.text@ == "f"@ && name.stands is Nothing,
        t.columns == seq![("f"@, Type::Bool)],
        t.stored == Map::<Text, Text>::empty(),
        forall|rows: Seq<Record>, i: int|
            #![trigger rows[i], (t.may)(Ok(rows))]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() ==> column(Value::Map(rows[i]), "f"@) is Bool,
    ensures
        covers_stage(q, t, s),
{
    reveal_strlit("n");
    let (keys, aggs) = (Seq::<Item>::empty(), seq![it]);
    let shape = on_row(q, t, Seq::empty());
    assert(all_names(keys, aggs) =~= seq!["n"@]);
    lemma_f_settles(q, t, row, e, p);
    assert(covers_row(on_row(q, t, row), shape, keys, aggs));
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i
            < rows.len() implies #[trigger] covers_row(
        on_row(q, t, rows[i]),
        shape,
        keys,
        aggs,
    ) by {
        assert(column(Value::Map(rows[i]), "f"@) is Bool);
        lemma_f_settles(q, t, rows[i], e, p);
    }
    if let Does::Summarize(own, by) = s.is {
        assert(by@ =~= keys);
        assert(covers_groups(q, t, by@, own@));
    }
}

/// The one test of it, at a row where it is true or false.
proof fn lemma_f_settles(q: Asked, t: Tabled, row: Record, e: Expr, p: Expr)
    requires
        tested(e) == Some(p),
        read_of(e) is None,
        p.says matches Says::Name(name) && name.text@ == "f"@ && name.stands is Nothing,
        t.columns == seq![("f"@, Type::Bool)],
        t.stored == Map::<Text, Text>::empty(),
        column(Value::Map(row), "f"@) is Bool,
    ensures
        covers_call(on_row(q, t, row), on_row(q, t, Seq::empty()), e),
{
    reveal_strlit("f");
    assert(t.columns[0] == ("f"@, Type::Bool));
    assert(found(t.columns, "f"@) == Some(Type::Bool));
    let here = on_row(q, t, row);
    let v = column(Value::Map(row), "f"@);
    assert(kept_as(t.stored, "f"@) == "f"@);
    assert(value(here, p) == meaning::plain(here, p));
    assert(meaning::plain(here, p) == meaning::read(here, "f"@, Type::Bool));
    assert(covered(here, p));
    let b = if v->Bool_0 {
        Truth::True
    } else {
        Truth::False
    };
    assert(one(v) == v);
    assert(settles_on(test(here, p), b));
}

} // verus!
