//! An expression reads nothing of the columns that a `SORT` put its keys in: what it
//! gives on a row is what it gives on the row without them ([`unsorted`]).
//!
//! `meaning` reads a row in three ways. It reads a column that the query names, and none is
//! stored under the name of a sort's key ([`lemma_stored_kinds`]). It asks the engine of a
//! part that it does not know with the row, and shows it none of the module's own columns
//! (`visible`). And it asks whether the event meets the text of a `KQL` or a `QSTR`:
//! [`event_alike`] is the premise that this reads no key of a sort.
//!
//! [`lemma_value_alike`] and [`lemma_kept_alike`] are the induction over the expression, of
//! any two rows that are [`alike_rows`]. [`lemma_minds_no_sort`] and [`lemma_same_value`]
//! are what `chained_proof` and `sorting_proof` read.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Call, Expr, Says};
use opentide_semantics::meaning::visible;
use opentide_semantics::truth::{Truth, not};
use opentide_semantics::value::{Record, Text, Value, column, listed, own, value_at};
use vstd::prelude::*;

use super::among_proof::{in_left_casing, one_casing, tests_casing};
use super::cased_proof::{
    argument, casing_side, lemma_reads_under, lemma_reads_under_step, reads_proved, reads_under,
};
use super::columns_proof::{
    apart, lemma_flat_reads, lemma_stored_kinds, lemma_unsorted_at, no_other, tidy_row,
};
use super::condition_proof::{
    calm, lemma_calm, lemma_no_lone, lemma_no_test, lemma_plain_part, lemma_proved_kind,
    lemma_proved_part,
};
use super::fits::{everywhere, proved, untested};
use super::meaning::{self, Asked, Columns, Fact, filtered, stored, value};
use super::sorted_proof::{sort_column, unsorted};
use super::stages::{Told, asked};

verus! {

// Two rows that no column tells apart ---------------------------------------------------
/// Whether two questions differ in the row alone, and in the row in nothing but columns
/// that a sort put its keys in.
#[verifier::opaque]
pub(super) open spec fn alike_rows(q: Asked, r: Asked) -> bool {
    &&& r == Asked { row: r.row, ..q }
    &&& visible(r.row) == visible(q.row)
    &&& forall|s: Text|
        !sort_column(s) ==> column(Value::Map(r.row), s) == #[trigger] column(Value::Map(q.row), s)
    &&& forall|name: Text| !sort_column(#[trigger] stored(q.cols, name))
}

/// Whether the event meets the text of a `KQL` and of a `QSTR` in both rows or in none, and
/// a key that `FIELD_EXTRACT` reads is no column of a sort.
pub(super) open spec fn event_alike(q: Asked, r: Asked, of: Expr) -> bool {
    match of.says {
        Says::Call(c) => {
            &&& match meaning::written_text(c, 0) {
                Some(text) => {
                    &&& c.name@ == "kql"@ ==> (meaning::kql_reading(text) matches Some(part)
                        ==> meaning::kql_holds(q, part) == meaning::kql_holds(r, part))
                    &&& c.name@ == "qstr"@ ==> meaning::lucene_holds(q.env, q.row, text)
                        == meaning::lucene_holds(r.env, r.row, text)
                },
                None => true,
            }
            &&& c.name@ == "field_extract"@ ==> (extracted(q.cols, c) matches Some(at)
                ==> !sort_column(at))
        },
        _ => true,
    }
}

/// The column that a `FIELD_EXTRACT` reads.
pub(super) open spec fn extracted(cols: Columns, c: Call) -> Option<Text> {
    match (meaning::written(c, 0), meaning::written_text(c, 1)) {
        (Some(field), Some(key)) => match meaning::column_name(field) {
            Some(name) => Some(stored(cols, name) + "."@ + key),
            None => None,
        },
        _ => None,
    }
}

/// The same of an expression and every part of it. Of one that tests a casing of a column
/// (`fits::column_test`) the induction below says nothing, and what it is taken to be is that
/// it comes to the same on both rows.
pub(super) open spec fn events_alike(q: Asked, r: Asked, of: Expr) -> bool {
    if untested(of) {
        everywhere(of, event_told(q, r))
    } else {
        value(q, of) == value(r, of) && filtered(q, of) == filtered(r, of)
    }
}

pub(super) open spec fn event_told(q: Asked, r: Asked) -> spec_fn(Expr) -> bool {
    |e: Expr| event_alike(q, r, e)
}

/// What the induction takes of an expression.
spec fn told(q: Asked, r: Asked, of: Expr) -> bool {
    alike_rows(q, r) && proved(of) && untested(of) && everywhere(of, event_told(q, r))
}

/// A part of an expression in which nothing waits has none that does.
#[verifier::spinoff_prover]
proof fn lemma_told_parts(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
    ensures
        match of.says {
            Says::List(items) => forall|i: int|
                0 <= i < items@.len() ==> told(q, r, (#[trigger] items@[i]).1),
            Says::Minus(x) => told(q, r, *x),
            Says::Cast(x, _) => told(q, r, *x),
            Says::Not(x) => told(q, r, *x),
            Says::IsNull(x, _) => told(q, r, *x),
            Says::Chain(first, rest) => told(q, r, *first) && forall|i: int|
                0 <= i < rest@.len() ==> told(q, r, (#[trigger] rest@[i]).1),
            Says::Call(c) => forall|i: int|
                0 <= i < c.args@.len() ==> told(q, r, #[trigger] c.args@[i]),
            Says::All(parts) => forall|i: int|
                0 <= i < parts@.len() ==> told(q, r, #[trigger] parts@[i]),
            Says::Any(parts) => forall|i: int|
                0 <= i < parts@.len() ==> told(q, r, #[trigger] parts@[i]),
            Says::Compare(_, left, right) => told(q, r, *left) && told(q, r, *right),
            Says::In(x, _, values) => told(q, r, *x) && forall|i: int|
                0 <= i < values@.len() ==> told(q, r, #[trigger] values@[i]),
            Says::InQuery(x, _, _) => told(q, r, *x),
            Says::InTuples(operands, _) => forall|i: int|
                0 <= i < operands@.len() ==> told(q, r, #[trigger] operands@[i]),
            Says::Like(like) => told(q, r, *like.of),
            Says::Match(field, asked) => told(q, r, *field) && told(q, r, *asked),
            _ => true,
        },
        event_alike(q, r, of),
{
    reveal_with_fuel(everywhere, 2);
    assert(event_told(q, r)(of));
}

/// What such an expression is, by itself.
proof fn lemma_told(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
    ensures
        alike_rows(q, r),
        proved(of),
        calm(of),
        event_alike(q, r, of),
{
    reveal_with_fuel(everywhere, 2);
    assert(event_told(q, r)(of));
}

// What a value is made with -------------------------------------------------------------
/// What a column gives, and what the engine answers.
proof fn lemma_reads(q: Asked, r: Asked)
    requires
        alike_rows(q, r),
    ensures
        r == (Asked { row: r.row, ..q }),
        visible(r.row) == visible(q.row),
        forall|name: Text| #[trigger] meaning::read(r, name) == meaning::read(q, name),
        forall|name: Text|
            column(Value::Map(r.row), #[trigger] stored(q.cols, name)) == column(
                Value::Map(q.row),
                stored(q.cols, name),
            ),
{
    reveal(alike_rows);
    assert forall|name: Text| #[trigger] meaning::read(r, name) == meaning::read(q, name) by {
        assert(!sort_column(stored(q.cols, name)));
    }
    assert forall|name: Text|
        column(Value::Map(r.row), #[trigger] stored(q.cols, name)) == column(
            Value::Map(q.row),
            stored(q.cols, name),
        ) by {
        assert(!sort_column(stored(q.cols, name)));
    }
}

/// `FIELD_EXTRACT` reads one column.
#[verifier::spinoff_prover]
proof fn lemma_extract_alike(q: Asked, r: Asked, c: Call, args: Seq<Value>)
    requires
        alike_rows(q, r),
        extracted(q.cols, c) matches Some(at) ==> !sort_column(at),
    ensures
        meaning::field_extract(q, c, args) == meaning::field_extract(r, c, args),
{
    lemma_reads(q, r);
    if extracted(q.cols, c) is Some {
        let at = extracted(q.cols, c)->0;
        assert(column(Value::Map(r.row), at) == column(Value::Map(q.row), at)) by {
            reveal(alike_rows);
        }
        let held = column(Value::Map(q.row), at);
        assert(listed(held).map_values(|v: Value| meaning::flattened_text(q, c, v)) =~= listed(
            held,
        ).map_values(|v: Value| meaning::flattened_text(r, c, v)));
    }
}

/// A call gives the same of the same arguments.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_called_alike(
    q: Asked,
    r: Asked,
    c: Call,
    args: Seq<Value>,
    types: Seq<super::value::Ty>,
    ids: Seq<Text>,
)
    requires
        alike_rows(q, r),
        c.name@ == "field_extract"@ ==> (extracted(q.cols, c) matches Some(at) ==> !sort_column(
            at,
        )),
    ensures
        meaning::called(q, c, args, types, ids) == meaning::called(r, c, args, types, ids),
{
    hide(meaning::field_extract);
    lemma_reads(q, r);
    reveal(meaning::called);
    if c.name@ == "field_extract"@ {
        lemma_extract_alike(q, r, c, args);
    }
}

/// The call that an expression is, of the same values.
#[verifier::spinoff_prover]
proof fn lemma_call_alike(q: Asked, r: Asked, of: Expr, args: Seq<Value>)
    requires
        alike_rows(q, r),
        event_alike(q, r, of),
    ensures
        meaning::call_value(q, of, args) == meaning::call_value(r, of, args),
{
    lemma_reads(q, r);
    if let Says::Call(c) = of.says {
        lemma_called_alike(
            q,
            r,
            c,
            args,
            meaning::argument_types(q, c),
            meaning::argument_ids(q, c),
        );
        assert(meaning::argument_types(q, c) =~= meaning::argument_types(r, c));
        assert(meaning::argument_ids(q, c) =~= meaning::argument_ids(r, c));
        if meaning::is_full_text(c.name@) {
            reveal(meaning::full_text);
            assert forall|field: Expr, x: Value, phrase: bool| #[trigger]
                meaning::matched(q, field, x, phrase) == meaning::matched(r, field, x, phrase) by {
                lemma_matched_alike(q, r, field, x, phrase);
            }
            reveal_strlit("kql");
            reveal_strlit("qstr");
            reveal_strlit("match");
            reveal_strlit("match_phrase");
        }
    }
}

/// `:` finds the same in both.
#[verifier::spinoff_prover]
proof fn lemma_matched_alike(q: Asked, r: Asked, field: Expr, x: Value, phrase: bool)
    requires
        alike_rows(q, r),
    ensures
        meaning::matched(q, field, x, phrase) == meaning::matched(r, field, x, phrase),
{
    lemma_reads(q, r);
    reveal(meaning::matched);
    let id = meaning::mapping_id(q, field);
    let t = meaning::type_of(q.cols, field);
    assert forall|raw: Value| #[trigger]
        meaning::found(q, raw, t, id, x, phrase) == meaning::found(r, raw, t, id, x, phrase) by {
        assert forall|item: Value| #[trigger]
            meaning::equals_one(q, item, x) == meaning::equals_one(r, item, x) by {}
        assert forall|item: Value| #[trigger]
            meaning::has_words(q, item, x, phrase) == meaning::has_words(r, item, x, phrase) by {}
        if meaning::found(q, raw, t, id, x, phrase) {
            assert(meaning::found(r, raw, t, id, x, phrase));
        }
    }
}

/// A comparison of the same values.
#[verifier::spinoff_prover]
proof fn lemma_comparison_alike(
    q: Asked,
    r: Asked,
    op: opentide_esql::reading::Compare,
    left: Expr,
    right: Expr,
    a: Value,
    b: Value,
    xa: Value,
    xb: Value,
)
    requires
        alike_rows(q, r),
    ensures
        meaning::comparison(q, op, left, right, a, b, xa, xb) == meaning::comparison(
            r,
            op,
            left,
            right,
            a,
            b,
            xa,
            xb,
        ),
{
    lemma_reads(q, r);
    reveal(meaning::comparison);
    reveal(meaning::compared);
}

/// An `IN` of the same values.
#[verifier::spinoff_prover]
proof fn lemma_in_alike(q: Asked, r: Asked, x: Expr, values: Seq<Expr>, v: Value, each: Seq<Value>)
    requires
        alike_rows(q, r),
    ensures
        meaning::in_list(q, x, values, v, each) == meaning::in_list(r, x, values, v, each),
{
    lemma_reads(q, r);
    reveal(meaning::in_list);
    let one = |on: Asked|
        Seq::new(
            values.len(),
            |i: int|
                meaning::compared(
                    on,
                    opentide_esql::reading::Compare::Eq,
                    v,
                    meaning::type_of(on.cols, x),
                    meaning::text_literal(x),
                    each[i],
                    meaning::type_of(on.cols, values[i]),
                    meaning::text_literal(values[i]),
                    meaning::mapping_id(on, x),
                ),
        );
    assert(one(q) =~= one(r)) by {
        reveal(meaning::compared);
    }
}

/// A `LIKE` or `RLIKE` of the same values.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_like_alike(
    q: Asked,
    r: Asked,
    l: opentide_esql::reading::Like,
    v: Value,
    x: Value,
    negated: bool,
)
    requires
        alike_rows(q, r),
    ensures
        meaning::like_truth(q, l, v, x, negated) == meaning::like_truth(r, l, v, x, negated),
{
    lemma_reads(q, r);
    reveal(meaning::like_truth);
    let patterns = meaning::pattern_texts(l);
    let regex = l.is_regex;
    assert(patterns.map_values(
        |p: Text| meaning::matches_one(q, v, p, regex, opentide_semantics::words::Case::Exact),
    ) =~= patterns.map_values(
        |p: Text| meaning::matches_one(r, v, p, regex, opentide_semantics::words::Case::Exact),
    ));
    let of = *l.of;
    let f = |p: Text| meaning::unchanged(q, of, p);
    let g = |p: Text| meaning::unchanged(r, of, p);
    super::like_proof::lemma_filter_alike(patterns, f, g);
    let kept = patterns.filter(f);
    assert(kept.map_values(|p: Text| meaning::matches_folded(q, x, p, regex)) =~= kept.map_values(
        |p: Text| meaning::matches_folded(r, x, p, regex),
    ));
}

/// What two parts of an `AND` say of one operand.
#[verifier::spinoff_prover]
proof fn lemma_contradicted_alike(q: Asked, r: Asked, facts: Seq<Fact>)
    requires
        alike_rows(q, r),
    ensures
        meaning::contradicted(q, facts) == meaning::contradicted(r, facts),
{
    lemma_reads(q, r);
    reveal(meaning::contradicted);
    assert forall|i: int, j: int|
        0 <= i < facts.len() && 0 <= j < facts.len() implies meaning::both_stand(
        q,
        (#[trigger] facts[i]).name,
        (#[trigger] facts[j]).op,
        facts[i].constant,
        facts[j].constant,
    ) == meaning::both_stand(
        r,
        facts[i].name,
        facts[j].op,
        facts[i].constant,
        facts[j].constant,
    ) by {}
}

// The parts of an expression --------------------------------------------------------------
/// The values of the parts, one by one.
proof fn lemma_each_alike(q: Asked, r: Asked, of: Expr, n: nat)
    requires
        forall|i: int|
            0 <= i < n ==> #[trigger] meaning::value_at(q, of, i) == meaning::value_at(r, of, i),
    ensures
        meaning::values_to(q, of, n) == meaning::values_to(r, of, n),
{
    meaning::lemma_values_to(q, of, n);
    meaning::lemma_values_to(r, of, n);
    assert forall|i: int| 0 <= i < n implies meaning::values_to(q, of, n)[i] == meaning::values_to(
        r,
        of,
        n,
    )[i] by {
        assert(meaning::value_at(q, of, i) == meaning::value_at(r, of, i));
    }
    assert(meaning::values_to(q, of, n) =~= meaning::values_to(r, of, n));
}

/// The parts of a chain, from the first on.
proof fn lemma_chain_alike(q: Asked, r: Asked, of: Expr, n: nat)
    requires
        alike_rows(q, r),
        of.says matches Says::Chain(first, rest) && n <= rest@.len() && value(q, *first) == value(
            r,
            *first,
        ) && forall|i: int|
            0 <= i < rest@.len() ==> value(q, (#[trigger] rest@[i]).1) == value(r, rest@[i].1),
    ensures
        meaning::chain_value(q, of, n) == meaning::chain_value(r, of, n),
    decreases n,
{
    lemma_reads(q, r);
    if n > 0 {
        lemma_chain_alike(q, r, of, (n - 1) as nat);
        if let Says::Chain(first, rest) = of.says {
            assert(value(q, rest@[n - 1].1) == value(r, rest@[n - 1].1));
            reveal(meaning::operate);
        }
    }
}

/// The arms of a `CASE`, from one on.
proof fn lemma_case_alike(q: Asked, r: Asked, of: Expr, i: nat)
    requires
        alike_rows(q, r),
        of.says matches Says::Call(c) && forall|i: int|
            0 <= i < c.args@.len() ==> value(q, #[trigger] c.args@[i]) == value(r, c.args@[i]),
    ensures
        meaning::case_from(q, of, i) == meaning::case_from(r, of, i),
    decreases
            (match of.says {
                Says::Call(c) => c.args@.len() - i,
                _ => 0int,
            }),
{
    lemma_reads(q, r);
    if let Says::Call(c) = of.says {
        if i < c.args@.len() {
            if i + 1 < c.args@.len() {
                lemma_case_alike(q, r, of, i + 2);
            }
            assert(value(q, c.args@[i as int]) == value(r, c.args@[i as int]));
            if i + 1 < c.args@.len() {
                assert(value(q, c.args@[i as int + 1]) == value(r, c.args@[i as int + 1]));
            }
        }
    }
}

/// What the parts of an `AND` say of columns.
proof fn lemma_facts_alike(q: Asked, r: Asked, of: Expr, n: nat)
    requires
        of.says matches Says::All(parts) && n <= parts@.len() && forall|i: int|
            0 <= i < parts@.len() ==> meaning::facts(q, #[trigger] parts@[i]) == meaning::facts(
                r,
                parts@[i],
            ),
    ensures
        meaning::facts_to(q, of, n) == meaning::facts_to(r, of, n),
    decreases n,
{
    if n > 0 {
        lemma_facts_alike(q, r, of, (n - 1) as nat);
        if let Says::All(parts) = of.says {
            assert(meaning::facts(q, parts@[n - 1]) == meaning::facts(r, parts@[n - 1]));
        }
    }
}

// What `meaning` says, unfolded of one question ----------------------------------------------
/// An `AND` as a value.
#[verifier::spinoff_prover]
proof fn lemma_all_is(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::All(list) && list@ == parts,
    ensures
        value(q, of) == meaning::as_value(
            meaning::all_truth(q, meaning::facts(q, of), meaning::values_to(q, of, parts.len())),
        ),
{
}

/// A part of an `AND` as a value.
#[verifier::spinoff_prover]
proof fn lemma_all_part_is(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        of.says matches Says::All(list) && list@ == parts,
        0 <= i < parts.len(),
        !meaning::lone_in(parts[i]),
    ensures
        meaning::value_at(q, of, i) == value(q, parts[i]),
{
    hide(meaning::lone_in);
}

/// An `OR` as a value.
#[verifier::spinoff_prover]
proof fn lemma_any_is(q: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says matches Says::Any(list) && list@ == parts,
    ensures
        value(q, of) == meaning::as_value(
            opentide_semantics::truth::any(meaning::any_parts(q, of, parts.len())),
        ),
{
}

/// A part of an `OR` as a truth.
#[verifier::spinoff_prover]
proof fn lemma_any_part_is(q: Asked, of: Expr, parts: Seq<Expr>, i: int)
    requires
        of.says matches Says::Any(list) && list@ == parts,
        0 <= i < parts.len(),
        !meaning::lone_in(parts[i]),
        !meaning::one_of_several(parts, i),
        !meaning::one_of_several_others(q, parts, i),
    ensures
        meaning::any_part(q, of, i) == meaning::as_truth(value(q, parts[i])),
{
    hide(meaning::lone_in);
}

/// A comparison of the values of two expressions.
spec fn beside(q: Asked, op: opentide_esql::reading::Compare, x: Expr, y: Expr) -> Truth {
    meaning::comparison(
        q,
        op,
        x,
        y,
        value(q, x),
        value(q, y),
        meaning::uncased(q, x),
        meaning::uncased(q, y),
    )
}

/// A comparison as a value.
#[verifier::spinoff_prover]
proof fn lemma_compare_is(q: Asked, of: Expr)
    requires
        of.says matches Says::Compare(_, x, y) && meaning::one_test(q, *x) is None
            && meaning::one_test(q, *y) is None,
    ensures
        of.says matches Says::Compare(op, x, y) ==> value(q, of) == meaning::as_value(
            beside(q, op, *x, *y),
        ),
{
    reveal_with_fuel(meaning::one_test, 1);
}

/// `NOT` of what is no test of a casing.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_negation_is(q: Asked, of: Expr)
    requires
        meaning::one_test(q, of) is None,
        !meaning::lone_in(of),
    ensures
        meaning::negation_truth(q, of) == match of.says {
            Says::Not(y) => meaning::part_truth(q, *y),
            Says::Compare(op, x, y) => if op is Eq {
                beside(q, opentide_esql::reading::Compare::Ne, *x, *y)
            } else if op is Ne {
                beside(q, opentide_esql::reading::Compare::Eq, *x, *y)
            } else {
                not(meaning::as_truth(value(q, of)))
            },
            Says::In(x, is_not, values) => if values@.len() == 1 {
                beside(
                    q,
                    if is_not {
                        opentide_esql::reading::Compare::Eq
                    } else {
                        opentide_esql::reading::Compare::Ne
                    },
                    *x,
                    values@[0],
                )
            } else {
                not(meaning::as_truth(value(q, of)))
            },
            Says::Like(like) => if meaning::patterns_read(like) {
                meaning::like_truth(
                    q,
                    like,
                    value(q, *like.of),
                    meaning::uncased(q, *like.of),
                    !like.is_not,
                )
            } else {
                not(meaning::as_truth(value(q, of)))
            },
            _ => not(meaning::as_truth(value(q, of))),
        },
{
    hide(meaning::lone_in);
}

/// What a comparison says of a column, by the values and the facts of its sides.
spec fn fact_beside(
    q: Asked,
    op: opentide_esql::reading::Compare,
    x: Expr,
    y: Expr,
    a: Value,
    b: Value,
    fx: Seq<Fact>,
    fy: Seq<Fact>,
) -> Seq<Fact> {
    if meaning::subject(x) is Some && meaning::row_free(y) {
        meaning::fact(q, x, op, b)
    } else if meaning::subject(y) is Some && meaning::row_free(x) {
        meaning::fact(q, y, meaning::turned(op), a)
    } else if op is Eq && meaning::folds(q, y, true) {
        fx
    } else if op is Eq && meaning::folds(q, x, true) {
        fy
    } else {
        Seq::empty()
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_fact_beside_is(q: Asked, of: Expr)
    requires
        of.says is Compare,
    ensures
        of.says matches Says::Compare(op, x, y) ==> meaning::facts(q, of) == fact_beside(
            q,
            op,
            *x,
            *y,
            value(q, *x),
            value(q, *y),
            meaning::facts(q, *x),
            meaning::facts(q, *y),
        ),
{
    hide(meaning::row_free);
    hide(meaning::subject);
}

/// The same of an `OR` of two.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_fact_any_is(q: Asked, of: Expr)
    requires
        of.says is Any,
    ensures
        of.says matches Says::Any(parts) ==> meaning::facts(q, of) == if parts@.len() == 2
            && meaning::folds(q, parts@[1], false) {
            meaning::facts(q, parts@[0])
        } else if parts@.len() == 2 && meaning::folds(q, parts@[0], false) {
            meaning::facts(q, parts@[1])
        } else {
            Seq::empty()
        },
{
    hide(meaning::row_free);
}

/// Whether a constant is `true` or `false`.
#[verifier::spinoff_prover]
proof fn lemma_folds_alike(q: Asked, r: Asked, of: Expr)
    requires
        value(q, of) == value(r, of),
    ensures
        forall|to: bool| #[trigger] meaning::folds(q, of, to) == meaning::folds(r, of, to),
{
}

// The induction ---------------------------------------------------------------------------
/// What the induction says of one expression.
spec fn same_said(q: Asked, r: Asked, of: Expr) -> bool {
    &&& value(q, of) == value(r, of)
    &&& meaning::uncased(q, of) == meaning::uncased(r, of)
    &&& meaning::facts(q, of) == meaning::facts(r, of)
    &&& meaning::negation_truth(q, of) == meaning::negation_truth(r, of)
}

/// Whether it says so of each part.
spec fn parts_said(q: Asked, r: Asked, of: Expr) -> bool {
    match of.says {
        Says::List(items) => forall|i: int|
            0 <= i < items@.len() ==> same_said(q, r, (#[trigger] items@[i]).1),
        Says::Minus(x) => same_said(q, r, *x),
        Says::Cast(x, _) => same_said(q, r, *x),
        Says::Not(x) => same_said(q, r, *x) && parts_said_in(q, r, *x),
        Says::IsNull(x, _) => same_said(q, r, *x),
        Says::Chain(first, rest) => same_said(q, r, *first) && forall|i: int|
            0 <= i < rest@.len() ==> same_said(q, r, (#[trigger] rest@[i]).1),
        Says::Call(c) => forall|i: int|
            0 <= i < c.args@.len() ==> same_said(q, r, #[trigger] c.args@[i]),
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> same_said(q, r, #[trigger] parts@[i]),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> same_said(q, r, #[trigger] parts@[i]),
        Says::Compare(_, left, right) => same_said(q, r, *left) && same_said(q, r, *right),
        Says::In(x, _, values) => same_said(q, r, *x) && forall|i: int|
            0 <= i < values@.len() ==> same_said(q, r, #[trigger] values@[i]),
        Says::InQuery(x, _, _) => same_said(q, r, *x),
        Says::InTuples(operands, _) => forall|i: int|
            0 <= i < operands@.len() ==> same_said(q, r, #[trigger] operands@[i]),
        Says::Like(like) => same_said(q, r, *like.of),
        Says::Match(field, asked) => same_said(q, r, *field) && same_said(q, r, *asked),
        _ => true,
    }
}

/// What `NOT` reads under what it stands over: the parts of a `NOT` and of an `IN`.
spec fn parts_said_in(q: Asked, r: Asked, of: Expr) -> bool {
    match of.says {
        Says::Not(x) => same_said(q, r, *x),
        Says::In(x, _, values) => same_said(q, r, *x) && forall|i: int|
            0 <= i < values@.len() ==> same_said(q, r, #[trigger] values@[i]),
        _ => true,
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_value_list(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        of.says is List,
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(meaning::call_value);
    hide(meaning::type_of);
    lemma_told(q, r, of);
    lemma_reads(q, r);
    lemma_told_parts(q, r, of);
    if let Says::List(items) = of.says {
        assert forall|i: int| 0 <= i < items@.len() implies #[trigger] meaning::value_at(q, of, i)
            == meaning::value_at(r, of, i) by {
            assert(same_said(q, r, items@[i].1));
        }
        lemma_each_alike(q, r, of, items@.len());
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_value_minus(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        of.says is Minus,
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(meaning::call_value);
    hide(meaning::type_of);
    lemma_told(q, r, of);
    lemma_reads(q, r);
    lemma_told_parts(q, r, of);
    if let Says::Minus(x) = of.says {
        reveal(meaning::negated);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_value_chain(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        of.says is Chain,
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(meaning::call_value);
    hide(meaning::type_of);
    lemma_told(q, r, of);
    lemma_reads(q, r);
    lemma_told_parts(q, r, of);
    if let Says::Chain(first, rest) = of.says {
        assert forall|i: int| 0 <= i < rest@.len() implies value(q, (#[trigger] rest@[i]).1)
            == value(r, rest@[i].1) by {
            assert(same_said(q, r, rest@[i].1));
        }
        lemma_chain_alike(q, r, of, rest@.len());
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_value_call(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        of.says is Call,
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(meaning::call_value);
    hide(meaning::type_of);
    lemma_told(q, r, of);
    lemma_reads(q, r);
    lemma_told_parts(q, r, of);
    if let Says::Call(c) = of.says {
        assert forall|i: int| 0 <= i < c.args@.len() implies value(q, #[trigger] c.args@[i])
            == value(r, c.args@[i]) by {
            assert(same_said(q, r, c.args@[i]));
        }
        assert forall|i: int| 0 <= i < c.args@.len() implies #[trigger] meaning::value_at(q, of, i)
            == meaning::value_at(r, of, i) by {
            assert(value(q, c.args@[i]) == value(r, c.args@[i]));
        }
        lemma_case_alike(q, r, of, 0);
        lemma_each_alike(q, r, of, c.args@.len());
        lemma_call_alike(q, r, of, meaning::values_to(q, of, c.args@.len()));
    }
}

/// The value of an `AND` whose parts have the same.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_value_all(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        of.says is All,
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(value);
    hide(meaning::negation_truth);
    hide(meaning::facts);
    hide(meaning::uncased);
    hide(meaning::values_to);
    hide(meaning::value_at);
    lemma_told(q, r, of);
    lemma_told_parts(q, r, of);
    if let Says::All(list) = of.says {
        let parts = list@;
        assert forall|i: int| 0 <= i < parts.len() implies #[trigger] meaning::value_at(q, of, i)
            == meaning::value_at(r, of, i) by {
            assert(told(q, r, list@[i]) && same_said(q, r, list@[i]));
            lemma_told(q, r, parts[i]);
            lemma_no_lone(parts[i]);
            lemma_all_part_is(q, of, parts, i);
            lemma_all_part_is(r, of, parts, i);
        }
        lemma_each_alike(q, r, of, parts.len());
        lemma_facts_all(q, r, of);
        lemma_contradicted_alike(q, r, meaning::facts(q, of));
        lemma_all_is(q, of, parts);
        lemma_all_is(r, of, parts);
    }
}

/// What an `AND` says of columns.
#[verifier::spinoff_prover]
proof fn lemma_facts_all(q: Asked, r: Asked, of: Expr)
    requires
        parts_said(q, r, of),
        of.says is All,
    ensures
        meaning::facts(q, of) == meaning::facts(r, of),
{
    if let Says::All(parts) = of.says {
        assert forall|i: int| 0 <= i < parts@.len() implies meaning::facts(q, #[trigger] parts@[i])
            == meaning::facts(r, parts@[i]) by {
            assert(same_said(q, r, parts@[i]));
        }
        lemma_facts_alike(q, r, of, parts@.len());
    }
}

/// The value of an `OR` whose parts have the same.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_value_any(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        of.says is Any,
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(value);
    hide(meaning::negation_truth);
    hide(meaning::facts);
    hide(meaning::uncased);
    hide(meaning::any_part);
    hide(meaning::any_parts);
    lemma_told_parts(q, r, of);
    if let Says::Any(list) = of.says {
        let parts = list@;
        let n = parts.len();
        meaning::lemma_any_parts(q, of, n);
        meaning::lemma_any_parts(r, of, n);
        assert forall|i: int| 0 <= i < n implies #[trigger] meaning::any_parts(q, of, n)[i]
            == meaning::any_parts(r, of, n)[i] by {
            assert(told(q, r, list@[i]) && same_said(q, r, list@[i]));
            lemma_told(q, r, parts[i]);
            lemma_plain_part(q, parts, i);
            lemma_plain_part(r, parts, i);
            lemma_any_part_is(q, of, parts, i);
            lemma_any_part_is(r, of, parts, i);
        }
        assert(meaning::any_parts(q, of, n) =~= meaning::any_parts(r, of, n));
        lemma_any_is(q, of, parts);
        lemma_any_is(r, of, parts);
    }
}

/// The value of a comparison whose sides have the same.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_value_compare(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        of.says is Compare,
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(value);
    hide(meaning::negation_truth);
    hide(meaning::facts);
    hide(meaning::uncased);
    lemma_told(q, r, of);
    lemma_told_parts(q, r, of);
    if let Says::Compare(op, left, right) = of.says {
        lemma_told(q, r, *left);
        lemma_told(q, r, *right);
        lemma_no_test(q, *left);
        lemma_no_test(r, *left);
        lemma_no_test(q, *right);
        lemma_no_test(r, *right);
        lemma_compare_is(q, of);
        lemma_compare_is(r, of);
        lemma_beside_alike(q, r, op, *left, *right);
    }
}

/// A comparison of two sides that have the same.
proof fn lemma_beside_alike(
    q: Asked,
    r: Asked,
    op: opentide_esql::reading::Compare,
    x: Expr,
    y: Expr,
)
    requires
        alike_rows(q, r),
        same_said(q, r, x),
        same_said(q, r, y),
    ensures
        beside(q, op, x, y) == beside(r, op, x, y),
{
    hide(value);
    hide(meaning::negation_truth);
    hide(meaning::facts);
    hide(meaning::uncased);
    lemma_comparison_alike(
        q,
        r,
        op,
        x,
        y,
        value(q, x),
        value(q, y),
        meaning::uncased(q, x),
        meaning::uncased(q, y),
    );
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_value_in(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        of.says is In,
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(meaning::call_value);
    hide(meaning::type_of);
    lemma_told(q, r, of);
    lemma_reads(q, r);
    lemma_told_parts(q, r, of);
    if let Says::In(x, is_not, values) = of.says {
        assert forall|i: int| 0 <= i < values@.len() implies #[trigger] meaning::value_at(q, of, i)
            == meaning::value_at(r, of, i) by {
            assert(same_said(q, r, values@[i]));
        }
        lemma_each_alike(q, r, of, values@.len());
        lemma_in_alike(q, r, *x, values@, value(q, *x), meaning::values_to(q, of, values@.len()));
        if values@.len() == 1 {
            assert(same_said(q, r, values@[0]));
            lemma_comparison_alike(
                q,
                r,
                if is_not {
                    opentide_esql::reading::Compare::Ne
                } else {
                    opentide_esql::reading::Compare::Eq
                },
                *x,
                values@[0],
                value(q, *x),
                value(q, values@[0]),
                meaning::uncased(q, *x),
                meaning::uncased(q, values@[0]),
            );
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_value_tuples(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        of.says is InTuples,
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(meaning::call_value);
    hide(meaning::type_of);
    lemma_told(q, r, of);
    lemma_reads(q, r);
    lemma_told_parts(q, r, of);
    if let Says::InTuples(operands, _) = of.says {
        assert forall|i: int| 0 <= i < operands@.len() implies #[trigger] meaning::value_at(
            q,
            of,
            i,
        ) == meaning::value_at(r, of, i) by {
            assert(same_said(q, r, operands@[i]));
        }
        lemma_each_alike(q, r, of, operands@.len());
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_value_like(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        of.says is Like,
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(meaning::call_value);
    hide(meaning::type_of);
    lemma_told(q, r, of);
    lemma_reads(q, r);
    lemma_told_parts(q, r, of);
    if let Says::Like(like) = of.says {
        lemma_like_alike(
            q,
            r,
            like,
            value(q, *like.of),
            meaning::uncased(q, *like.of),
            like.is_not,
        );
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_value_match(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        of.says is Match,
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(meaning::call_value);
    hide(meaning::type_of);
    lemma_told(q, r, of);
    lemma_reads(q, r);
    lemma_told_parts(q, r, of);
    if let Says::Match(field, x) = of.says {
        lemma_matched_alike(q, r, *field, value(q, *x), false);
    }
}

/// The value of an expression whose parts have the same.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_value_step(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
    ensures
        value(q, of) == value(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(meaning::call_value);
    hide(meaning::type_of);
    lemma_told(q, r, of);
    lemma_reads(q, r);
    lemma_told_parts(q, r, of);
    lemma_proved_kind(of);
    lemma_calm(of);
    match of.says {
        Says::List(..) => lemma_value_list(q, r, of),
        Says::Minus(..) => lemma_value_minus(q, r, of),
        Says::Chain(..) => lemma_value_chain(q, r, of),
        Says::Call(..) => lemma_value_call(q, r, of),
        Says::All(..) => lemma_value_all(q, r, of),
        Says::Any(..) => lemma_value_any(q, r, of),
        Says::Compare(..) => lemma_value_compare(q, r, of),
        Says::In(..) => lemma_value_in(q, r, of),
        Says::InTuples(..) => lemma_value_tuples(q, r, of),
        Says::Like(..) => lemma_value_like(q, r, of),
        Says::Match(..) => lemma_value_match(q, r, of),
        Says::Not(x) => {
            assert(same_said(q, r, *x));
        },
        Says::Cast(x, _) => {
            assert(same_said(q, r, *x));
        },
        _ => {},
    }
}

/// What `NOT` of such an expression is.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_negation_step(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        value(q, of) == value(r, of),
    ensures
        meaning::negation_truth(q, of) == meaning::negation_truth(r, of),
{
    hide(told);
    hide(everywhere);
    hide(proved);
    hide(value);
    hide(meaning::negation_truth);
    hide(meaning::facts);
    hide(meaning::uncased);
    hide(meaning::part_truth);
    lemma_told(q, r, of);
    lemma_told_parts(q, r, of);
    lemma_no_lone(of);
    lemma_no_test(q, of);
    lemma_no_test(r, of);
    lemma_negation_is(q, of);
    lemma_negation_is(r, of);
    let (eq, ne) = (opentide_esql::reading::Compare::Eq, opentide_esql::reading::Compare::Ne);
    match of.says {
        Says::Not(y) => {
            assert(same_said(q, r, *y));
            lemma_told(q, r, *y);
            lemma_no_lone(*y);
            lemma_part_is(q, *y);
            lemma_part_is(r, *y);
        },
        Says::Compare(_, x, y) => {
            lemma_beside_alike(q, r, eq, *x, *y);
            lemma_beside_alike(q, r, ne, *x, *y);
        },
        Says::In(x, _, values) => {
            if values@.len() == 1 {
                assert(same_said(q, r, values@[0]));
                lemma_beside_alike(q, r, eq, *x, values@[0]);
                lemma_beside_alike(q, r, ne, *x, values@[0]);
            }
        },
        Says::Like(like) => {
            assert(same_said(q, r, *like.of));
            lemma_like_alike(
                q,
                r,
                like,
                value(q, *like.of),
                meaning::uncased(q, *like.of),
                !like.is_not,
            );
        },
        _ => {},
    }
}

/// A part that is no `IN` of one text said twice is its value.
#[verifier::spinoff_prover]
proof fn lemma_part_is(q: Asked, of: Expr)
    requires
        !meaning::lone_in(of),
    ensures
        meaning::part_truth(q, of) == meaning::as_truth(value(q, of)),
{
    hide(meaning::lone_in);
}

/// What a comparison, or one under `NOT`, says of a column.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_facts_one(q: Asked, r: Asked, of: Expr)
    requires
        alike_rows(q, r),
        parts_said(q, r, of),
        !(of.says is All),
    ensures
        meaning::facts(q, of) == meaning::facts(r, of),
{
    hide(value);
    hide(meaning::facts);
    hide(meaning::negation_truth);
    hide(meaning::uncased);
    match of.says {
        Says::Any(parts) => {
            lemma_fact_any_is(q, of);
            lemma_fact_any_is(r, of);
            if parts@.len() == 2 {
                assert(same_said(q, r, parts@[0]) && same_said(q, r, parts@[1]));
                lemma_folds_alike(q, r, parts@[0]);
                lemma_folds_alike(q, r, parts@[1]);
            }
        },
        Says::Compare(_, x, y) => {
            lemma_fact_beside_is(q, of);
            lemma_fact_beside_is(r, of);
            assert(same_said(q, r, *x) && same_said(q, r, *y));
            lemma_folds_alike(q, r, *x);
            lemma_folds_alike(q, r, *y);
            lemma_reads(q, r);
        },
        _ => lemma_facts_rest(q, r, of),
    }
}

/// The same of an `IN`, a `LIKE` and a `NOT`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_facts_rest(q: Asked, r: Asked, of: Expr)
    requires
        alike_rows(q, r),
        parts_said(q, r, of),
        !(of.says is All || of.says is Any || of.says is Compare),
    ensures
        meaning::facts(q, of) == meaning::facts(r, of),
{
    hide(meaning::type_of);
    hide(meaning::row_free);
    hide(meaning::subject);
    hide(meaning::one_text);
    lemma_reads(q, r);
    match of.says {
        Says::In(x, _, values) => {
            if values@.len() == 1 {
                assert(same_said(q, r, values@[0]));
            }
        },
        Says::Not(x) => match x.says {
            Says::Not(y) => {
                assert(same_said(q, r, *y));
            },
            Says::In(_, _, values) => {
                if values@.len() == 1 {
                    assert(same_said(q, r, values@[0]));
                }
            },
            _ => {},
        },
        _ => {},
    }
}

/// What such an expression says of a column, and what stands under its casing.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_facts_step(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
        parts_said(q, r, of),
        value(q, of) == value(r, of),
    ensures
        meaning::facts(q, of) == meaning::facts(r, of),
        meaning::uncased(q, of) == meaning::uncased(r, of),
{
    hide(told);
    hide(value);
    hide(meaning::facts);
    hide(meaning::negation_truth);
    hide(meaning::uncased);
    lemma_told(q, r, of);
    match of.says {
        Says::All(_) => lemma_facts_all(q, r, of),
        _ => lemma_facts_one(q, r, of),
    }
    lemma_uncased_step(q, r, of);
}

/// What stands under a casing of such an expression.
#[verifier::spinoff_prover]
proof fn lemma_uncased_step(q: Asked, r: Asked, of: Expr)
    requires
        parts_said(q, r, of),
        value(q, of) == value(r, of),
    ensures
        meaning::uncased(q, of) == meaning::uncased(r, of),
{
    if let Says::Call(c) = of.says {
        if meaning::is_casing(of) {
            assert(same_said(q, r, c.args@[0]));
        }
    }
}

/// An expression in which nothing waits gives the same on two rows that no column tells
/// apart.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_same_said(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
    ensures
        same_said(q, r, of),
        parts_said(q, r, of),
    decreases of,
{
    hide(same_said);
    hide(told);
    lemma_told_parts(q, r, of);
    match of.says {
        Says::List(items) => {
            assert forall|i: int| 0 <= i < items@.len() implies same_said(
                q,
                r,
                (#[trigger] items@[i]).1,
            ) by {
                lemma_same_said(q, r, items@[i].1);
            }
        },
        Says::Minus(x) => lemma_same_said(q, r, *x),
        Says::Cast(x, _) => lemma_same_said(q, r, *x),
        Says::Not(x) => lemma_same_said(q, r, *x),
        Says::IsNull(x, _) => lemma_same_said(q, r, *x),
        Says::Chain(first, rest) => {
            lemma_same_said(q, r, *first);
            assert forall|i: int| 0 <= i < rest@.len() implies same_said(
                q,
                r,
                (#[trigger] rest@[i]).1,
            ) by {
                lemma_same_said(q, r, rest@[i].1);
            }
        },
        Says::Call(c) => {
            assert forall|i: int| 0 <= i < c.args@.len() implies same_said(
                q,
                r,
                #[trigger] c.args@[i],
            ) by {
                lemma_same_said(q, r, c.args@[i]);
            }
        },
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies same_said(
                q,
                r,
                #[trigger] parts@[i],
            ) by {
                lemma_same_said(q, r, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies same_said(
                q,
                r,
                #[trigger] parts@[i],
            ) by {
                lemma_same_said(q, r, parts@[i]);
            }
        },
        Says::Compare(_, left, right) => {
            lemma_same_said(q, r, *left);
            lemma_same_said(q, r, *right);
        },
        Says::In(x, _, values) => {
            lemma_same_said(q, r, *x);
            assert forall|i: int| 0 <= i < values@.len() implies same_said(
                q,
                r,
                #[trigger] values@[i],
            ) by {
                lemma_same_said(q, r, values@[i]);
            }
        },
        Says::InQuery(x, _, _) => lemma_same_said(q, r, *x),
        Says::InTuples(operands, _) => {
            assert forall|i: int| 0 <= i < operands@.len() implies same_said(
                q,
                r,
                #[trigger] operands@[i],
            ) by {
                lemma_same_said(q, r, operands@[i]);
            }
        },
        Says::Like(like) => lemma_same_said(q, r, *like.of),
        Says::Match(field, x) => {
            lemma_same_said(q, r, *field);
            lemma_same_said(q, r, *x);
        },
        _ => {},
    }
    lemma_value_step(q, r, of);
    lemma_negation_step(q, r, of);
    lemma_facts_step(q, r, of);
    reveal(same_said);
}

/// Whether what is worked out before a row is read is the same of both.
spec fn same_settled(q: Asked, r: Asked, of: Expr) -> bool {
    &&& meaning::decided(q, of, true) == meaning::decided(r, of, true)
    &&& meaning::decided(q, of, false) == meaning::decided(r, of, false)
    &&& meaning::null_for_all(q, of) == meaning::null_for_all(r, of)
}

/// What parts say of an `AND`, an `OR` and a `NOT` that is worked out.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_decided_step(q: Asked, r: Asked, of: Expr, to: bool)
    requires
        alike_rows(q, r),
        value(q, of) == value(r, of),
        meaning::facts(q, of) == meaning::facts(r, of),
        match of.says {
            Says::Not(x) => same_settled(q, r, *x),
            Says::All(parts) => forall|i: int|
                0 <= i < parts@.len() ==> same_settled(q, r, #[trigger] parts@[i]),
            Says::Any(parts) => forall|i: int|
                0 <= i < parts@.len() ==> same_settled(q, r, #[trigger] parts@[i]),
            _ => true,
        },
    ensures
        meaning::decided(q, of, to) == meaning::decided(r, of, to),
{
    hide(value);
    hide(meaning::facts);
    hide(meaning::null_for_all);
    hide(meaning::row_free);
    lemma_contradicted_alike(q, r, meaning::facts(q, of));
}

/// The same of what is null before a row is read.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_null_step(q: Asked, r: Asked, of: Expr)
    requires
        alike_rows(q, r),
        value(q, of) == value(r, of),
        meaning::decided(q, of, false) == meaning::decided(r, of, false),
        match of.says {
            Says::Minus(x) => same_settled(q, r, *x),
            Says::Cast(x, _) => same_settled(q, r, *x),
            Says::Not(x) => same_settled(q, r, *x),
            Says::Like(like) => same_settled(q, r, *like.of),
            Says::In(x, _, _) => same_settled(q, r, *x),
            Says::Compare(_, left, right) => same_settled(q, r, *left) && same_settled(
                q,
                r,
                *right,
            ),
            Says::Chain(first, rest) => same_settled(q, r, *first) && forall|i: int|
                0 <= i < rest@.len() ==> same_settled(q, r, (#[trigger] rest@[i]).1),
            Says::All(parts) => forall|i: int|
                0 <= i < parts@.len() ==> same_settled(q, r, #[trigger] parts@[i]),
            Says::Any(parts) => forall|i: int|
                0 <= i < parts@.len() ==> same_settled(q, r, #[trigger] parts@[i]),
            _ => true,
        },
    ensures
        meaning::null_for_all(q, of) == meaning::null_for_all(r, of),
{
    hide(value);
    hide(meaning::decided);
    hide(meaning::row_free);
    hide(meaning::type_of);
    lemma_reads(q, r);
}

/// The same of what is worked out before a row is read.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_settled_alike(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
    ensures
        same_settled(q, r, of),
    decreases of,
{
    hide(value);
    hide(told);
    hide(same_settled);
    hide(meaning::facts);
    hide(meaning::uncased);
    hide(meaning::negation_truth);
    hide(parts_said);
    lemma_told(q, r, of);
    lemma_told_parts(q, r, of);
    lemma_same_said(q, r, of);
    match of.says {
        Says::Minus(x) => lemma_settled_alike(q, r, *x),
        Says::Cast(x, _) => lemma_settled_alike(q, r, *x),
        Says::Not(x) => lemma_settled_alike(q, r, *x),
        Says::Like(like) => lemma_settled_alike(q, r, *like.of),
        Says::In(x, _, _) => lemma_settled_alike(q, r, *x),
        Says::Compare(_, left, right) => {
            lemma_settled_alike(q, r, *left);
            lemma_settled_alike(q, r, *right);
        },
        Says::Chain(first, rest) => {
            lemma_settled_alike(q, r, *first);
            assert forall|i: int| 0 <= i < rest@.len() implies same_settled(
                q,
                r,
                (#[trigger] rest@[i]).1,
            ) by {
                lemma_settled_alike(q, r, rest@[i].1);
            }
        },
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies same_settled(
                q,
                r,
                #[trigger] parts@[i],
            ) by {
                lemma_settled_alike(q, r, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies same_settled(
                q,
                r,
                #[trigger] parts@[i],
            ) by {
                lemma_settled_alike(q, r, parts@[i]);
            }
        },
        _ => {},
    }
    lemma_decided_step(q, r, of, true);
    lemma_decided_step(q, r, of, false);
    lemma_null_step(q, r, of);
    reveal(same_settled);
}

/// The truths of the parts of an `AND` and of an `OR` where rows are chosen.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_filtered_parts(q: Asked, r: Asked, of: Expr, parts: Seq<Expr>)
    requires
        of.says is All || of.says is Any,
        parts == super::fits::parts_of(of),
        forall|i: int|
            0 <= i < parts.len() ==> told(q, r, #[trigger] parts[i]) && same_settled(q, r, parts[i])
                && filtered(q, parts[i]) == filtered(r, parts[i]),
    ensures
        meaning::filtered_all(q, of, parts.len()) == meaning::filtered_all(r, of, parts.len()),
        meaning::filtered_any(q, of, parts.len()) == meaning::filtered_any(r, of, parts.len()),
{
    hide(told);
    hide(proved);
    hide(meaning::decided);
    hide(meaning::open_in);
    let n = parts.len();
    meaning::lemma_filtered_all(q, of, n);
    meaning::lemma_filtered_all(r, of, n);
    meaning::lemma_filtered_any(q, of, n);
    meaning::lemma_filtered_any(r, of, n);
    assert forall|i: int| 0 <= i < n implies #[trigger] meaning::filtered_all_part(q, of, i)
        == meaning::filtered_all_part(r, of, i) && meaning::filtered_any_part(q, of, i)
        == meaning::filtered_any_part(r, of, i) by {
        assert(told(q, r, parts[i]));
        lemma_told(q, r, parts[i]);
        lemma_plain_part(q, parts, i);
        lemma_plain_part(r, parts, i);
        match of.says {
            Says::All(list) => {
                assert(parts =~= list@);
            },
            Says::Any(list) => {
                assert(parts =~= list@);
            },
            _ => {},
        }
    }
    assert(meaning::filtered_all(q, of, n) =~= meaning::filtered_all(r, of, n)) by {
        assert forall|i: int| 0 <= i < n implies meaning::filtered_all(q, of, n)[i]
            == meaning::filtered_all(r, of, n)[i] by {
            assert(meaning::filtered_all_part(q, of, i) == meaning::filtered_all_part(r, of, i));
        }
    }
    assert(meaning::filtered_any(q, of, n) =~= meaning::filtered_any(r, of, n)) by {
        assert forall|i: int| 0 <= i < n implies meaning::filtered_any(q, of, n)[i]
            == meaning::filtered_any(r, of, n)[i] by {
            assert(meaning::filtered_all_part(q, of, i) == meaning::filtered_all_part(r, of, i));
        }
    }
}

/// A `WHERE` keeps both rows or neither.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_filtered_alike(q: Asked, r: Asked, of: Expr)
    requires
        told(q, r, of),
    ensures
        filtered(q, of) == filtered(r, of),
    decreases of,
{
    hide(value);
    hide(told);
    hide(proved);
    hide(parts_said);
    hide(meaning::facts);
    hide(meaning::uncased);
    hide(meaning::negation_truth);
    hide(meaning::null_for_all);
    hide(meaning::decided);
    lemma_told(q, r, of);
    lemma_told_parts(q, r, of);
    lemma_same_said(q, r, of);
    lemma_settled_alike(q, r, of);
    match of.says {
        Says::Not(x) => {
            lemma_filtered_alike(q, r, *x);
            lemma_told(q, r, *x);
            lemma_no_test(q, *x);
            lemma_no_test(r, *x);
        },
        Says::All(list) => {
            let parts = super::fits::parts_of(of);
            assert(parts =~= list@);
            assert forall|i: int| 0 <= i < parts.len() implies told(q, r, #[trigger] parts[i])
                && same_settled(q, r, parts[i]) && filtered(q, parts[i]) == filtered(
                r,
                parts[i],
            ) by {
                assert(told(q, r, list@[i]));
                lemma_filtered_alike(q, r, list@[i]);
                lemma_settled_alike(q, r, list@[i]);
            }
            lemma_filtered_parts(q, r, of, parts);
        },
        Says::Any(list) => {
            let parts = super::fits::parts_of(of);
            assert(parts =~= list@);
            assert forall|i: int| 0 <= i < parts.len() implies told(q, r, #[trigger] parts[i])
                && same_settled(q, r, parts[i]) && filtered(q, parts[i]) == filtered(
                r,
                parts[i],
            ) by {
                assert(told(q, r, list@[i]));
                lemma_filtered_alike(q, r, list@[i]);
                lemma_settled_alike(q, r, list@[i]);
            }
            lemma_filtered_parts(q, r, of, parts);
        },
        _ => {},
    }
}

// One test of a casing -------------------------------------------------------------------
/// A casing gives the same of both rows where what stands under it is proved.
#[verifier::spinoff_prover]
proof fn lemma_casing_alike(q: Asked, r: Asked, whole: Expr, at: Expr)
    requires
        alike_rows(q, r),
        reads_proved(whole),
        reads_under(whole, argument(at)),
        events_alike(q, r, at),
        untested(at),
        meaning::is_casing(at),
    ensures
        value(q, at) == value(r, at),
        meaning::uncased(q, at) == meaning::uncased(r, at),
    decreases at,
{
    hide(proved);
    hide(meaning::call_value);
    let x = argument(at);
    assert(at.says matches Says::Call(c) && c.args@.len() == 1 && c.args@[0] == x);
    lemma_reads_under(at);
    assert(everywhere(at, event_told(q, r)));
    assert(everywhere(x, event_told(q, r)));
    if meaning::is_casing(x) {
        lemma_reads_under_step(whole, x);
        lemma_casing_alike(q, r, whole, x);
    } else {
        assert(proved(x));
        assert(told(q, r, x));
        lemma_same_said(q, r, x);
    }
    assert(event_alike(q, r, at)) by {
        reveal_with_fuel(everywhere, 2);
        assert(event_told(q, r)(at));
    }
    if let Says::Call(c) = at.says {
        assert(meaning::value_at(q, at, 0) == meaning::value_at(r, at, 0)) by {
            assert(value(q, c.args@[0]) == value(r, c.args@[0]));
        }
        lemma_each_alike(q, r, at, 1);
        lemma_call_alike(q, r, at, meaning::values_to(q, at, 1));
        reveal_strlit("case");
        reveal_strlit("to_lower");
        reveal_strlit("to_upper");
        assert(c.name@ != "case"@) by {
            assert("case"@.len() == 4 && "to_lower"@.len() == 8 && "to_upper"@.len() == 8);
        }
    }
}

/// The sides of one test of a casing: one is a casing, and the other a text.
spec fn casing_sides(of: Expr) -> Option<(Expr, Expr)> {
    match of.says {
        Says::Compare(_, x, y) => Some((*x, *y)),
        Says::In(x, _, values) => Some((*x, values@[0])),
        _ => None,
    }
}

/// Whether a side gives the same of both rows, and is no test by itself.
spec fn side_alike(q: Asked, r: Asked, x: Expr) -> bool {
    &&& value(q, x) == value(r, x)
    &&& meaning::uncased(q, x) == meaning::uncased(r, x)
    &&& meaning::one_test(q, x) is None
    &&& meaning::one_test(r, x) is None
    &&& !(x.says is Bool)
    &&& !(x.says is In)
}

/// The side that is a casing, of the test `of`.
proof fn lemma_casing_side(q: Asked, r: Asked, x: Expr)
    requires
        alike_rows(q, r),
        reads_proved(x),
        events_alike(q, r, x),
        untested(x),
        meaning::is_casing(x),
    ensures
        side_alike(q, r, x),
{
    lemma_reads_under(x);
    lemma_casing_alike(q, r, x, x);
    reveal_with_fuel(meaning::one_test, 1);
}

/// The side that is a text.
proof fn lemma_text_side(q: Asked, r: Asked, x: Expr)
    requires
        meaning::text_literal(x) is Some,
    ensures
        side_alike(q, r, x),
{
    reveal_with_fuel(meaning::one_test, 1);
}

/// Each side gives the same of both rows.
#[verifier::spinoff_prover]
proof fn lemma_sides_alike(q: Asked, r: Asked, of: Expr)
    requires
        alike_rows(q, r),
        one_casing(of),
        events_alike(q, r, of),
        untested(of),
    ensures
        casing_sides(of) matches Some((x, y)) && side_alike(q, r, x) && side_alike(q, r, y),
{
    hide(side_alike);
    hide(reads_proved);
    hide(value);
    hide(meaning::uncased);
    reveal_with_fuel(everywhere, 2);
    match of.says {
        Says::Compare(_, x, y) => {
            if casing_side(*x, *y) == *x && meaning::is_casing(*x) {
                lemma_casing_side(q, r, *x);
                lemma_text_side(q, r, *y);
            } else {
                lemma_casing_side(q, r, *y);
                lemma_text_side(q, r, *x);
            }
        },
        Says::In(x, _, values) => {
            let v = values@[0];
            assert(events_alike(q, r, v));
            if in_left_casing(*x, v) {
                lemma_casing_side(q, r, *x);
                lemma_text_side(q, r, v);
            } else {
                lemma_casing_side(q, r, v);
                lemma_text_side(q, r, *x);
            }
        },
        _ => {},
    }
}

/// The test that a casing beside a value is, of both rows.
#[verifier::spinoff_prover]
proof fn lemma_test_alike(q: Asked, r: Asked, x: Expr, v: Value, s: Value, nots: nat)
    requires
        alike_rows(q, r),
    ensures
        meaning::test_of(q, x, v, s, nots) == meaning::test_of(r, x, v, s, nots),
{
    lemma_reads(q, r);
}

/// What one test of a casing is to the engine is the same of both rows.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_one_test_alike(q: Asked, r: Asked, of: Expr)
    requires
        alike_rows(q, r),
        one_casing(of),
        casing_sides(of) matches Some((x, y)) && side_alike(q, r, x) && side_alike(q, r, y),
    ensures
        meaning::one_test(q, of) == meaning::one_test(r, of),
        !meaning::lone_in(of),
{
    hide(meaning::test_of);
    hide(meaning::row_free);
    hide(reads_proved);
    reveal_with_fuel(meaning::one_test, 1);
    let (x, y) = casing_sides(of)->0;
    assert forall|nots: nat| #[trigger]
        meaning::test_of(q, x, meaning::uncased(q, x), value(q, y), nots) == meaning::test_of(
            r,
            x,
            meaning::uncased(r, x),
            value(r, y),
            nots,
        ) by {
        lemma_test_alike(q, r, x, meaning::uncased(q, x), value(q, y), nots);
    }
    assert forall|nots: nat| #[trigger]
        meaning::test_of(q, y, meaning::uncased(q, y), value(q, x), nots) == meaning::test_of(
            r,
            y,
            meaning::uncased(r, y),
            value(r, x),
            nots,
        ) by {
        lemma_test_alike(q, r, y, meaning::uncased(q, y), value(q, x), nots);
    }
}

/// What the engine makes of such a test is the same of both rows.
#[verifier::spinoff_prover]
proof fn lemma_casing_truth_alike(q: Asked, r: Asked, t: meaning::OneTest)
    requires
        alike_rows(q, r),
    ensures
        meaning::casing_truth(q, t) == meaning::casing_truth(r, t),
{
    lemma_reads(q, r);
}

/// An `IN` of one value is the comparison with it.
#[verifier::spinoff_prover]
proof fn lemma_in_one_is(q: Asked, of: Expr)
    requires
        of.says matches Says::In(_, _, values) && values@.len() == 1,
    ensures
        of.says matches Says::In(x, is_not, values) ==> value(q, of) == meaning::as_value(
            beside(
                q,
                if is_not {
                    opentide_esql::reading::Compare::Ne
                } else {
                    opentide_esql::reading::Compare::Eq
                },
                *x,
                values@[0],
            ),
        ),
{
}

/// One test of a casing is the same of both rows, and so is `NOT` of it.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_one_casing_alike(q: Asked, r: Asked, of: Expr)
    requires
        alike_rows(q, r),
        one_casing(of),
        events_alike(q, r, of),
        untested(of),
    ensures
        value(q, of) == value(r, of),
        meaning::negation_truth(q, of) == meaning::negation_truth(r, of),
        meaning::one_test(q, of) == meaning::one_test(r, of),
{
    hide(value);
    hide(meaning::uncased);
    hide(meaning::negation_truth);
    hide(events_alike);
    hide(reads_proved);
    hide(beside);
    lemma_sides_alike(q, r, of);
    lemma_one_test_alike(q, r, of);
    let (x, y) = casing_sides(of)->0;
    let (eq, ne) = (opentide_esql::reading::Compare::Eq, opentide_esql::reading::Compare::Ne);
    lemma_sides_beside(q, r, eq, x, y);
    lemma_sides_beside(q, r, ne, x, y);
    if let Says::Compare(..) = of.says {
        lemma_compare_is(q, of);
        lemma_compare_is(r, of);
    } else {
        lemma_in_one_is(q, of);
        lemma_in_one_is(r, of);
    }
    if let Some(t) = meaning::one_test(q, of) {
        lemma_casing_truth_alike(q, r, meaning::under_not(t));
        lemma_negated_test_is(q, of);
        lemma_negated_test_is(r, of);
    } else {
        lemma_negation_is(q, of);
        lemma_negation_is(r, of);
    }
}

/// A comparison of two sides that give the same.
proof fn lemma_sides_beside(
    q: Asked,
    r: Asked,
    op: opentide_esql::reading::Compare,
    x: Expr,
    y: Expr,
)
    requires
        alike_rows(q, r),
        side_alike(q, r, x),
        side_alike(q, r, y),
    ensures
        beside(q, op, x, y) == beside(r, op, x, y),
{
    hide(value);
    hide(meaning::uncased);
    lemma_comparison_alike(
        q,
        r,
        op,
        x,
        y,
        value(q, x),
        value(q, y),
        meaning::uncased(q, x),
        meaning::uncased(q, y),
    );
}

/// `NOT` of one test of a casing.
#[verifier::spinoff_prover]
proof fn lemma_negated_test_is(q: Asked, of: Expr)
    requires
        meaning::one_test(q, of) is Some,
        !meaning::lone_in(of),
    ensures
        meaning::negation_truth(q, of) == meaning::casing_truth(
            q,
            meaning::under_not(meaning::one_test(q, of)->0),
        ),
{
    hide(meaning::lone_in);
    hide(meaning::casing_truth);
}

/// What a `WHERE` of one test of a casing takes, and of `NOT` of one.
#[verifier::spinoff_prover]
proof fn lemma_tested_is(q: Asked, of: Expr)
    requires
        tests_casing(of),
    ensures
        filtered(q, of) == meaning::as_truth(value(q, of)),
        of.says matches Says::Not(x) ==> value(q, of) == meaning::as_value(
            meaning::negation_truth(q, *x),
        ),
{
    hide(reads_proved);
    if let Says::Not(x) = of.says {
        assert(x.says is Compare || x.says is In);
        assert(!meaning::is_logic(*x));
    }
}

/// A `WHERE` of one test of a casing, or of `NOT` of one, keeps both rows or neither.
#[verifier::spinoff_prover]
proof fn lemma_tested_alike(q: Asked, r: Asked, of: Expr)
    requires
        alike_rows(q, r),
        tests_casing(of),
        events_alike(q, r, of),
    ensures
        filtered(q, of) == filtered(r, of),
{
    hide(one_casing);
    hide(value);
    hide(filtered);
    hide(meaning::negation_truth);
    if !untested(of) {
        return;
    }
    lemma_tested_is(q, of);
    lemma_tested_is(r, of);
    if one_casing(of) {
        lemma_one_casing_alike(q, r, of);
    } else if let Says::Not(x) = of.says {
        assert(events_alike(q, r, *x)) by {
            reveal_with_fuel(everywhere, 2);
        }
        lemma_one_casing_alike(q, r, *x);
    }
}

// A row with and without the keys of a sort -------------------------------------------------
/// What an expression gives does not turn on the keys of a sort, as [`events_alike`] says
/// it. It is a premise on the text of a `KQL` or a `QSTR` and on the column that a
/// `FIELD_EXTRACT` reads. Of an expression with a test of a casing of a column
/// (`fits::column_test`) it is the whole of it: it comes to the same on both rows.
pub(super) open spec fn events_mind_no_sort(t: Told, cols: Columns, of: Expr) -> bool {
    forall|row: Record| #[trigger]
        tidy_row(cols, row) ==> events_alike(asked(t, cols, row), asked(t, cols, unsorted(row)), of)
}

/// A tidy row without the keys of a sort is told apart from it by no column.
#[verifier::spinoff_prover]
proof fn lemma_unsorted_alike(t: Told, cols: Columns, row: Record)
    requires
        apart(cols),
        super::columns_proof::flat_row(row),
    ensures
        alike_rows(asked(t, cols, row), asked(t, cols, unsorted(row))),
{
    reveal(alike_rows);
    let less = unsorted(row);
    assert(super::columns_proof::flat_row(less)) by {
        super::columns_proof::lemma_filter_names(row, |c: (Text, Value)| !sort_column(c.0));
    }
    assert forall|s: Text| !sort_column(s) implies column(Value::Map(less), s) == #[trigger] column(
        Value::Map(row),
        s,
    ) by {
        lemma_flat_reads(row, s);
        lemma_flat_reads(less, s);
        lemma_unsorted_at(row, s);
    }
    assert forall|name: Text| !sort_column(#[trigger] stored(cols, name)) by {
        lemma_stored_kinds(cols, name);
    }
    lemma_visible_alike(row);
}

/// The engine is shown no key of a sort.
proof fn lemma_visible_alike(row: Record)
    ensures
        visible(unsorted(row)) == visible(row),
    decreases row.len(),
{
    let shown = |c: (Text, Value)| !own(c.0) && !(c.1 is Missing);
    let left = |c: (Text, Value)| !sort_column(c.0);
    reveal(Seq::filter);
    if row.len() > 0 {
        let rest = row.drop_last();
        lemma_visible_alike(rest);
        super::columns_proof::lemma_sort_own(row.last().0);
        let less = rest.filter(left);
        if left(row.last()) {
            assert(less.push(row.last()).drop_last() =~= less);
        }
    }
}

/// An expression in which nothing waits is the same on a tidy row with and without the keys
/// of a sort.
pub(super) proof fn lemma_same_value(t: Told, cols: Columns, of: Expr, row: Record)
    requires
        apart(cols),
        super::columns_proof::flat_row(row),
        proved(of),
        events_alike(asked(t, cols, row), asked(t, cols, unsorted(row)), of),
    ensures
        value(asked(t, cols, unsorted(row)), of) == value(asked(t, cols, row), of),
{
    if untested(of) {
        lemma_unsorted_alike(t, cols, row);
        lemma_same_said(asked(t, cols, row), asked(t, cols, unsorted(row)), of);
    }
}

/// A `WHERE` in which nothing waits, or that is one test of a casing, keeps a tidy row whether or not the keys of a sort are
/// in it.
pub(super) proof fn lemma_same_kept(t: Told, cols: Columns, of: Expr, row: Record)
    requires
        apart(cols),
        super::columns_proof::flat_row(row),
        proved(of) || tests_casing(of),
        events_alike(asked(t, cols, row), asked(t, cols, unsorted(row)), of),
    ensures
        meaning::kept(asked(t, cols, unsorted(row)), of) == meaning::kept(asked(t, cols, row), of),
{
    if !proved(of) {
        lemma_unsorted_alike(t, cols, row);
        lemma_tested_alike(asked(t, cols, row), asked(t, cols, unsorted(row)), of);
    } else if untested(of) {
        lemma_unsorted_alike(t, cols, row);
        lemma_filtered_alike(asked(t, cols, row), asked(t, cols, unsorted(row)), of);
    }
}

} // verus!
