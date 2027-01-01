//! `summarize` (#5243): the lowering of the stage gives one row for each different key, or one
//! row in all without a key, with what each aggregate says of the rows of its group.
//!
//! A module's `group` shows a list of one as its element and a whole number of a `real` as a
//! number. So a key is covered where what it comes to is one value that is neither
//! ([`only`]). Two columns of one name, which Kusto numbers apart or refuses, are not covered.
//!
//! Which aggregates are covered [`counts`] says: `count()`.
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
    aggregate_names, aggregate_type, aggregate_types, aggregates_of, boxed_aggregate,
    gives_several, is_aggregate, key_types, keyed_plainly, keys_of, one_name, stop_of, summaries,
    summarized, summary_columns, summary_names,
};
use super::meaning::tables::named::{first_names, name_by};
use super::meaning::tables::on_row;
use super::meaning::tables::rows::{in_any_order, then};
use super::meaning::tables::shapes::{shape_of, shape_step};
use super::meaning::tables::step;
use super::meaning::values::asks;
use super::meaning::{self, Asked, Tabled, found, kept_as, own_function, test, type_of, value};
use super::projected::lemma_apart;
use super::scalar::Row;
use super::staged::{
    after_stage, all_fit, at_work, bare, carries, covers_stage, fits_row, gives, gives_so,
    reads_table, runs, sees, stands, walks_stage,
};
use super::tree::{Argument, Does, Expr, Gives, Item, Says, Stage};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::{Agg, Predicate, Term, Value as _};
use crate::made::nodes::{aggregate_json, is_node};
use crate::made::{dressed, each_pair, put_in, says_plan, says_term};
use crate::told::exact::{May, may_be};
use crate::told::keyed::{lemma_by_node, lemma_no_key_node};
use crate::told::outcomes::{Comes, comes};
use crate::told::windowed::ones;

/// Shows what a literal is, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

mod rows;
mod tested;
mod told;

use tested::*;
use told::*;

verus! {

// ------------------------------------------------------------------ the names
/// Whether a call that no name is given has the name of its first argument, among those that
/// the walk knows: `bin(t, 1h)` is `t`.
pub(in crate::kql) open spec fn names_first(name: Text) -> bool {
    name == "bin"@ || name == "floor"@ || name == "bin_at"@ || name == "startofday"@ || name
        == "tostring"@ || name == "tolong"@ || name == "toint"@ || name == "toreal"@ || name
        == "todouble"@ || name == "tobool"@ || name == "todatetime"@ || name == "totimespan"@
}

/// The column that an argument is, by its name.
pub(in crate::kql) open spec fn argument_column(a: Argument) -> Option<Text> {
    match a {
        Argument::Of(e) => match e.says {
            Says::Name(n) => Some(n.text@),
            _ => None,
        },
        _ => None,
    }
}

/// The name of an expression that is a name, or such a call of one.
pub(in crate::kql) open spec fn own_name(e: Expr) -> Option<Text> {
    match e.says {
        Says::Name(n) => Some(n.text@),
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

/// Whether an expression is `count()`, the aggregate.
pub(in crate::kql) open spec fn counts(e: Expr) -> bool {
    e.says matches Says::Call(c) && c.name@ == "count"@ && c.args@.len() == 0 && own_function(
        c,
    ) is None
}

/// The test of `countif(p)`, the aggregate.
pub(in crate::kql) open spec fn tested(e: Expr) -> Option<Expr> {
    match e.says {
        Says::Call(c) => if c.name@ == "countif"@ && c.args@.len() == 1 && own_function(c) is None {
            match c.args@[0] {
                Argument::Of(p) => Some(p),
                _ => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// The column of an aggregate that is covered.
pub(in crate::kql) open spec fn aggregate_name(it: Item) -> Option<Text> {
    match it.gives {
        Gives::Named(name, Some(e)) => if counts(e) || tested(e) is Some {
            Some(name@)
        } else {
            None
        },
        Gives::Unnamed(e) => if counts(e) {
            Some("count_"@)
        } else {
            None
        },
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

/// Whether a test has one outcome.
pub(in crate::kql) open spec fn settles_on(may: May, b: Truth) -> bool {
    forall|f: Fate<Truth>| #[trigger] may(f) ==> f == Ok::<Truth, Stop>(b)
}

/// Whether the proof covers what an aggregate asks of a row: a test, where it has one, that has
/// one outcome.
pub(in crate::kql) open spec fn covers_call(here: Asked, e: Expr) -> bool {
    tested(e) matches Some(p) ==> holds(here, p) && exists|b: Truth| #[trigger]
        settles_on(test(here, p), b)
}

pub(in crate::kql) open spec fn covers_calls(here: Asked, of: Seq<Expr>) -> bool {
    forall|k: int| 0 <= k < of.len() ==> covers_call(here, #[trigger] of[k])
}

/// Whether the proof covers the keys and the aggregates at a row.
pub(in crate::kql) open spec fn covers_row(
    here: Asked,
    shape: Asked,
    keys: Seq<Item>,
    aggs: Seq<Item>,
) -> bool {
    covers_keys(here, shape, keys) && covers_calls(here, values_in(aggs))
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
proof fn lemma_own_name(columns: Seq<(Text, Type)>, e: Expr)
    requires
        own_name(e) is Some,
    ensures
        name_by(columns, e) == own_name(e),
{
    reveal_with_fuel(name_by, 3);
}

proof fn lemma_key_names(columns: Seq<(Text, Type)>, keys: Seq<Item>, n: nat)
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

/// `count()` is an aggregate of one value, and its column is `count_`.
proof fn lemma_count_named(t: Tabled, e: Expr)
    requires
        counts(e) || tested(e) is Some,
    ensures
        e.says matches Says::Call(c) && !gives_several(e) && is_aggregate(c.name@)
            && !boxed_aggregate(c.name@) && (counts(e) ==> one_name(t, c) == "count_"@)
            && aggregate_type(c.name@) == Type::Long,
{
    reveal(is_aggregate);
    letters!["count" "countif" "count_" "_" "arg_max" "arg_min" "argmax" "argmin" "percentiles"
        "take_any" "any" "take_anyif" "binary_all_and" "binary_all_or" "binary_all_xor"
        "percentile" "covariance" "covariancep" "covarianceif" "covariancepif" "make_set"
        "makeset" "make_set_if" "make_list" "makelist" "make_list_if" "make_list_with_nulls"
        "make_bag" "make_bag_if" "make_dictionary" "buildschema" "tdigest_merge" "merge_tdigest"
        "percentiles_array" "hll_merge" "hll" "hll_if" "percentilesw" "percentilesw_array"
        "tdigest" "percentilew"];
    if let Says::Call(c) = e.says {
        assert("count"@ + "_"@ + Seq::<char>::empty() =~= "count_"@);
        assert("count"@.len() == 5);
        assert("countif"@.len() == 7);
    }
}

/// Lists of one each, joined, are what each holds.
proof fn lemma_flat_ones<T>(of: Seq<Seq<T>>, all: Seq<T>)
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
proof fn lemma_flat_ok<T>(of: Seq<Seq<Fate<T>>>)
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
        match aggs[n - 1].gives {
            Gives::Named(_, Some(e)) => lemma_count_named(t, e),
            Gives::Unnamed(e) => lemma_count_named(t, e),
            _ => {},
        }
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

proof fn lemma_key_types(q: Asked, t: Tabled, s: Stage, n: nat)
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

proof fn lemma_aggregate_types(t: Tabled, keys: Seq<Item>, aggs: Seq<Item>, n: nat)
    requires
        n <= aggs.len(),
        forall|i: int| 0 <= i < aggs.len() ==> aggregate_name(#[trigger] aggs[i]) is Some,
    ensures
        aggregate_types(t, keys, aggs, n).len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] aggregate_types(t, keys, aggs, n)[i] == Type::Long,
    decreases n,
{
    if n > 0 {
        lemma_aggregate_types(t, keys, aggs, (n - 1) as nat);
        assert(aggregate_name(aggs[n - 1]) is Some);
        match aggs[n - 1].gives {
            Gives::Named(_, Some(e)) => lemma_count_named(t, e),
            Gives::Unnamed(e) => lemma_count_named(t, e),
            _ => {},
        }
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
                    Type::Long
                },
            ),
    )
}

proof fn lemma_columns(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
    ensures
        summary_columns(q, t, s) == group_columns(q, t, keys_of(s), aggregates_of(s)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    lemma_names(t, s);
    lemma_key_types(q, t, s, keys.len());
    lemma_aggregate_types(t, keys, aggs, aggs.len());
    assert(summary_columns(q, t, s) =~= group_columns(q, t, keys, aggs));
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

proof fn lemma_shape_is(q: Asked, t: Tabled, s: Stage)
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

/// The rows that such a stage leaves, and its columns.
proof fn lemma_after(q: Asked, t: Tabled, s: Stage)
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
    lemma_names(t, s);
    lemma_columns(q, t, s);
    lemma_step_is(q, t, s);
    lemma_shape_is(q, t, s);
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

/// Whether these are the columns of the keys, with the types that the walk gave them, and of
/// the aggregates.
pub(in crate::kql) open spec fn columns_so(
    columns: Seq<(String, Type)>,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    made: Seq<(Term, Type)>,
) -> bool {
    &&& made.len() == keys.len()
    &&& known(columns) == Seq::new(
        all_names(keys, aggs).len(),
        |i: int|
            (
                all_names(keys, aggs)[i],
                if i < keys.len() {
                    made[i].1
                } else {
                    Type::Long
                },
            ),
    )
}

/// What the walk of the tests of several aggregates promises, one after the other.
pub(in crate::kql) open spec fn walks_calls(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Expr>,
    made: Seq<Option<Predicate>>,
) -> bool {
    &&& made.len() == of.len()
    &&& forall|k: int|
        0 <= k < of.len() ==> ((#[trigger] made[k]) is Some <==> tested(of[k]) is Some)
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && covers_calls(q, of) ==> {
            &&& goes_on(before, after)
            &&& row1 == row0
            &&& had_room(before, after) ==> forall|k: int|
                0 <= k < of.len() ==> means_call(#[trigger] made[k], q, w, at, of[k])
        }
}

/// Whether what was made of an aggregate's test is what the query means by it.
pub(in crate::kql) open spec fn means_call(
    made: Option<Predicate>,
    q: Asked,
    w: World,
    at: Scope,
    e: Expr,
) -> bool {
    match (tested(e), made) {
        (Some(p), Some(meets)) => may_be(w, meets, at, test(q, p)),
        (None, None) => true,
        _ => false,
    }
}

/// One more of them.
pub(in crate::kql) proof fn lemma_one_more_call(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    k2: Kql,
    row2: Row,
    of: Seq<Expr>,
    i: int,
    made: Seq<Option<Predicate>>,
    one: Option<Predicate>,
)
    requires
        0 <= i < of.len(),
        walks_calls(k, row0, k1, row1, of.take(i), made),
        match (tested(of[i]), one) {
            (Some(p), Some(meets)) => walks_test(k1, row1, k2, row2, p, meets),
            (None, None) => k2 == k1 && row2 == row1,
            _ => false,
        },
    ensures
        walks_calls(k, row0, k2, row2, of.take(i + 1), made.push(one)),
{
    let more = of.take(i + 1);
    let all = made.push(one);
    assert forall|n: int| 0 <= n < more.len() implies ((#[trigger] all[n]) is Some <==> tested(
        more[n],
    ) is Some) by {
        if n < i {
            assert(all[n] == made[n] && more[n] == of.take(i)[n]);
        }
    }
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covers_calls(q, more) implies goes_on(k, k2) && row2
        == row0 && (had_room(k, k2) ==> forall|n: int|
        0 <= n < more.len() ==> means_call(#[trigger] all[n], q, w, at, more[n])) by {
        assert forall|n: int| 0 <= n < i implies covers_call(q, #[trigger] of.take(i)[n]) by {
            assert(more[n] == of.take(i)[n]);
        }
        assert(more[i] == of[i]);
        assert(covers_call(q, more[i]));
        assert(goes_on(k, k1) && row1 == row0);
        assert(asked(k1, row1, q));
        assert(goes_on(k1, k2) && row2 == row1);
        if had_room(k, k2) {
            assert(had_room(k, k1) && had_room(k1, k2));
            assert forall|n: int| 0 <= n < more.len() implies means_call(
                #[trigger] all[n],
                q,
                w,
                at,
                more[n],
            ) by {
                if n < i {
                    assert(all[n] == made[n] && more[n] == of.take(i)[n]);
                    assert(means_call(made[n], q, w, at, of.take(i)[n]));
                }
            }
        }
    }
}

/// An aggregate of a module that counts the rows, those alone that meet its condition where it
/// has one.
pub(in crate::kql) open spec fn count_json(
    j: formal::Json,
    name: Text,
    meets: Option<Predicate>,
) -> bool {
    match meets {
        None => dressed(j, aggregate_json(name, Agg::Rows)),
        Some(p) => exists|bare: formal::Json|
            put_in(aggregate_json(name, Agg::Rows), "where"@, p.formal(), bare)
                && #[trigger] dressed(j, bare),
    }
}

/// The aggregates of a module that count, under these names.
pub(in crate::kql) open spec fn count_rows(
    aggs: Seq<formal::Json>,
    names: Seq<Text>,
    made: Seq<Option<Predicate>>,
) -> bool {
    &&& aggs.len() == names.len()
    &&& aggs.len() == made.len()
    &&& forall|k: int| 0 <= k < aggs.len() ==> count_json(#[trigger] aggs[k], names[k], made[k])
}

/// Whether a table is one row of each group of another.
pub(in crate::kql) open spec fn is_groups(
    from: Table,
    to: Table,
    by: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
) -> bool {
    &&& !to.open
    &&& to.order@.len() == 0
    &&& to.copies.keeps_none()
    &&& is_node(to.plan.formal(), "group"@, group_members(from.plan.formal(), by, aggs))
}

/// What such a node is read as.
proof fn lemma_groups_node(
    r: formal::Json,
    j: formal::Json,
    by: Seq<(String, Term)>,
    keys: Seq<Item>,
    items: Seq<Item>,
    made: Seq<(Term, Type)>,
    aggs: Seq<formal::Json>,
    p: means_as::Plan,
)
    requires
        is_node(r, "group"@, group_members(j, by, aggs)),
        says_plan(r, p),
        keys_so(by, keys, made),
        tells_groups(keys, items),
    ensures
        is_told(p, all_names(keys, items), made, aggs),
        p matches means_as::Plan::Group { input, .. } && says_plan(j, *input),
{
    let names = all_names(keys, items);
    let few = names.take(made.len() as int);
    if by.len() > 0 {
        lemma_by_node(r, j, by, aggs, p);
        if let means_as::Plan::Group { names: said, keys: of, .. } = p {
            assert forall|k: int| 0 <= k < said.len() implies said[k] == few[k] by {
                assert(said[k] == by[k].0@);
                assert(key_name(keys[k]) is Some);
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
    s: Stage,
    by: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    meets: Seq<Option<Predicate>>,
    aggs: Seq<formal::Json>,
    from: Table,
    to: Table,
)
    requires
        s.is is Summarize,
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        walks_terms(k, row0, mid, row1, values_in(keys_of(s)), made),
        walks_calls(mid, rowb, after, row2, values_in(aggregates_of(s)), meets),
        reads_table(k, row0, q, t),
        same_table(row0, rowb),
        had_room(k, after),
        keys_so(by, keys_of(s), made),
        count_rows(aggs, all_names(keys_of(s), aggregates_of(s)).skip(made.len() as int), meets),
        is_groups(from, to, by, aggs),
        gives(from.plan.formal(), k.s.named(), q, t),
    ensures
        gives(to.plan.formal(), k.s.named(), q, after_stage(q, t, s)),
{
    reveal(gives);
    let (j, r) = (from.plan.formal(), to.plan.formal());
    let u = after_stage(q, t, s);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, k.s.named()) && bare(at) implies #[trigger] gives_so(
        q,
        u,
        w,
        p,
        at,
    ) by {
        lemma_groups_node(r, j, by, keys_of(s), aggregates_of(s), made, aggs, p);
        if let means_as::Plan::Group { input, .. } = p {
            assert(gives_so(q, t, w, *input, at.part(0)));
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
                s,
                made,
                meets,
                aggs,
                w,
                p,
                at,
            );
        }
    }
}

/// The walk of covered keys goes on, whatever rows there are, and gives each its type.
proof fn lemma_groups_go_on(
    k: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    made: Seq<(Term, Type)>,
    meets: Seq<Option<Predicate>>,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        walks_terms(k, row0, mid, row1, values_in(keys), made),
        walks_calls(mid, rowb, after, row2, values_in(aggs), meets),
        reads_table(k, row0, q, t),
        same_table(row0, rowb),
        covers_groups(q, t, keys, aggs),
        sees(q, w),
    ensures
        goes_on(k, after),
        had_room(k, after) ==> forall|n: int|
            0 <= n < made.len() ==> (#[trigger] made[n]).1 == type_of(
                on_row(q, t, Seq::empty()),
                item_value(keys[n]),
            ),
{
    let shape = on_row(q, t, Seq::empty());
    let row = choose|row: Record|
        fits_row(q, t, row) && #[trigger] covers_row(on_row(q, t, row), shape, keys, aggs);
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: opentide_semantics::env::Site { run: arbitrary(), way: Seq::empty() },
    };
    lemma_keys_mean(k, row0, mid, row1, keys, made, q, t, row, w, here);
    lemma_calls_mean(mid, rowb, after, row2, aggs, meets, q, t, row, w, here);
    if had_room(k, after) {
        assert forall|n: int| 0 <= n < made.len() implies (#[trigger] made[n]).1 == type_of(
            shape,
            item_value(keys[n]),
        ) by {
            assert(super::frame::means_term(
                made[n],
                on_row(q, t, row),
                w,
                here,
                item_value(keys[n]),
            ));
            assert(covers_key(on_row(q, t, row), shape, item_value(keys[n])));
        }
    }
}

/// The same for one query, its rows and the table before.
proof fn lemma_groups_carry(
    k: Kql,
    from: Table,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    s: Stage,
    by: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    meets: Seq<Option<Predicate>>,
    aggs: Seq<formal::Json>,
    to: Table,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        s.is is Summarize,
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
        walks_terms(k, row0, mid, row1, values_in(keys_of(s)), made),
        walks_calls(mid, rowb, after, row2, values_in(aggregates_of(s)), meets),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        same_table(row0, rowb),
        keys_so(by, keys_of(s), made),
        count_rows(aggs, all_names(keys_of(s), aggregates_of(s)).skip(made.len() as int), meets),
        columns_so(to.columns@, keys_of(s), aggregates_of(s), made),
        is_groups(from, to, by, aggs),
        at_work(k, from, q, t),
        sees(q, w),
    ensures
        carries(k, from, after, to, q, t, after_stage(q, t, s)),
{
    hide(after_stage);
    let (keys, items) = (keys_of(s), aggregates_of(s));
    let u = after_stage(q, t, s);
    assert(reads_table(k, row0, q, t));
    lemma_groups_go_on(k, row0, mid, row1, rowb, after, row2, keys, items, made, meets, q, w, t);
    lemma_after(q, t, s);
    if had_room(k, after) {
        assert(known(to.columns@) =~= group_columns(q, t, keys, items));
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
                s,
                by,
                made,
                meets,
                aggs,
                from,
                to,
            );
        }
    }
}

/// What the lowering of `summarize` makes is such a `group` of the table it had.
pub(in crate::kql) proof fn lemma_groups(
    k: Kql,
    from: Table,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    s: Stage,
    by: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    meets: Seq<Option<Predicate>>,
    aggs: Seq<formal::Json>,
    to: Table,
)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
        walks_terms(k, row0, mid, row1, values_in(keys_of(s)), made),
        walks_calls(mid, rowb, after, row2, values_in(aggregates_of(s)), meets),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        same_table(row0, rowb),
        keys_so(by, keys_of(s), made),
        count_rows(aggs, all_names(keys_of(s), aggregates_of(s)).skip(made.len() as int), meets),
        columns_so(to.columns@, keys_of(s), aggregates_of(s), made),
        is_groups(from, to, by, aggs),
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
        assert(covers_groups(q, t, keys, items));
        lemma_groups_carry(
            k,
            from,
            row0,
            mid,
            row1,
            rowb,
            after,
            row2,
            s,
            by,
            made,
            meets,
            aggs,
            to,
            q,
            w,
            t,
        );
    }
}

// ------------------------------------------------------------------ that plain ones are covered
/// `count()` has no test.
proof fn lemma_counts_is_no_test(it: Item)
    requires
        counts(item_value(it)),
    ensures
        tested(item_value(it)) is None,
{
}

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
    lemma_counts_is_no_test(it);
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
    lemma_counts_is_no_test(it);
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
        p.says matches Says::Name(name) && name.text@ == "f"@ && name.stands is Nothing,
        t.columns == seq![("f"@, Type::Bool)],
        t.stored == Map::<Text, Text>::empty(),
        column(Value::Map(row), "f"@) is Bool,
    ensures
        covers_call(on_row(q, t, row), e),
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
