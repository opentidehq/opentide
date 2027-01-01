//! `count(eval(…))` of a condition: how many rows it holds of.
//!
//! What is proved: the count of the rows that the condition's predicate keeps is Splunk's, which
//! reads 1 of each row that it is true of ([`lemma_tested_told`]).
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Site, Table as Tuples};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, agg as meant_agg};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::lemma_same_filter;
#[cfg(verus_keep_ghost)]
use super::counted_rows::rows_in_turn;
#[cfg(verus_keep_ghost)]
use super::counted_said::rows_at;
#[cfg(verus_keep_ghost)]
use super::expression::reach::told_reach;
#[cfg(verus_keep_ghost)]
use super::expression::{asked as is_asked, test_said, told_covered, told_truth};
#[cfg(verus_keep_ghost)]
use super::flows::cols_of;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{Asked, Function, Of, gives, held_in, read_of, values_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Searched, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::values::is_condition;
#[cfg(verus_keep_ghost)]
use super::meaning::values::typing::{Checked, checked};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Layout};
use super::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use super::table::Table;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Predicate};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, lemma_agg_plain, lemma_aggregate_says, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_there, put_in, says};
#[cfg(verus_keep_ghost)]
use crate::told::repeated::{all_in, lemma_aggregate_of, those_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::tells;

/// The names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// What an aggregate of a draft reads: the rows, a term of each, or the rows that a predicate
/// keeps.
#[cfg(verus_keep_ghost)]
pub(in crate::spl) ghost enum Source {
    Rows,
    Of(Term),
    If(Predicate),
}

/// Whether a call is of a function that gives a condition.
pub(in crate::spl) open spec fn is_test_name(name: Text) -> bool {
    ||| name == "isnull"@ || name == "isnotnull"@ || name == "isnum"@ || name == "isstr"@
    ||| name == "isint"@ || name == "match"@ || name == "like"@ || name == "cidrmatch"@
    ||| name == "searchmatch"@
}

/// Whether an expression is written as a condition: a connective, a comparison, or a call of a
/// function that gives one.
pub(in crate::spl) open spec fn is_test(of: Expr) -> bool {
    match of.says {
        Says::All(_)
        | Says::Any(_)
        | Says::Xor(..)
        | Says::Not(_)
        | Says::Compare(..)
        | Says::Among(..)
        | Says::AmongMacro(..)
        | Says::Like(..) => true,
        Says::Call(name, _) => is_test_name(name@),
        _ => false,
    }
}

/// Whether it is one that is proved of these columns.
#[verifier::opaque]
pub(in crate::spl) open spec fn is_told_test(cols: Layout, of: Expr) -> bool {
    is_test(of) && told_covered(cols, of)
}

/// Splunk's check finds a condition too.
proof fn lemma_is_condition(of: Expr)
    requires
        is_test(of),
    ensures
        checked(of).0 is Bool,
{
    if let Says::Call(name, _) = of.says {
        letters!["isnull" "isnotnull" "isnum" "isstr" "isint" "match" "like" "cidrmatch" "searchmatch"
            "if" "case" "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null"];
        let n = name@;
        assert(is_condition(n));
        assert(n[0] == 'i' ==> n.len() >= 5 && n[1] == 's');
        assert(n.len() == 5 ==> n[0] != 's' && n[0] != 'm' || n == "match"@);
    }
}

} // verus!

/// Whether an expression is written as a condition.
#[verus_spec(r => ensures r == is_test(*of))]
pub(super) fn is_a_test(of: &Expr) -> bool {
    match &of.says {
        Says::All(_)
        | Says::Any(_)
        | Says::Xor(..)
        | Says::Not(_)
        | Says::Compare(..)
        | Says::Among(..)
        | Says::AmongMacro(..)
        | Says::Like(..) => true,
        Says::Call(name, _) => {
            let name = name.as_str();
            name == "isnull"
                || name == "isnotnull"
                || name == "isnum"
                || name == "isstr"
                || name == "isint"
                || name == "match"
                || name == "like"
                || name == "cidrmatch"
                || name == "searchmatch"
        }
        _ => false,
    }
}

/// The count of the rows that a predicate keeps.
#[verus_spec(r =>
    ensures
        forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) ==> {
            &&& a.name == name@
            &&& a.of is None && a.agg is Count && a.order is None && a.estimate is None
            &&& a.condition matches Some(c) && says(meets.formal(), c)
        },
)]
pub(super) fn rows_if(name: &str, meets: Predicate) -> Aggregate {
    proof_decl! { let ghost test = meets; }
    let r = Aggregate::new(name, Agg::Rows).only(meets);
    proof! {
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies {
            &&& a.name == name@
            &&& a.of is None && a.agg is Count && a.order is None && a.estimate is None
            &&& a.condition matches Some(c) && says(test.formal(), c)
        } by {
            lemma_rows_if(name@, test, r.formal(), a);
        }
    }
    r
}

verus! {

/// It is read so.
#[verifier::spinoff_prover]
proof fn lemma_rows_if(name: Text, test: Predicate, j: formal::Json, a: means::Aggregate)
    requires
        put_in(aggregate_json(name, Agg::Rows), "where"@, test.formal(), j),
        says_aggregate(j, a),
    ensures
        a.name == name,
        a.of is None && a.agg is Count && a.order is None && a.estimate is None,
        a.condition matches Some(c) && says(test.formal(), c),
{
    letters!["name" "agg" "of" "where" "order" "estimate" "count"];
    let one = aggregate_json(name, Agg::Rows);
    let all = seq![("name"@, formal::Json::Str(name)), ("agg"@, formal::Json::Str("count"@))];
    assert(one->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert("where"@.len() == 5 && "order"@.len() == 5 && "where"@[0] == 'w' && "order"@[0] == 'o');
    assert(get(one, "of"@) is None && get(one, "order"@) is None && get(one, "estimate"@) is None);
    assert(get(j, "name"@) == get(one, "name"@));
    assert(get(j, "agg"@) == get(one, "agg"@));
    assert(get(j, "of"@) == get(one, "of"@));
    assert(get(j, "order"@) == get(one, "order"@));
    assert(get(j, "estimate"@) == get(one, "estimate"@));
    lemma_aggregate_says(j, a);
    lemma_agg_plain(j, a.agg, "count"@);
}

// ---- The rows that it is asked of
/// Whether the conditions of some aggregates are proved of a row.
pub(in crate::spl) open spec fn row_reached(
    s: Searched,
    cols: Layout,
    asks: Seq<Asked>,
    row: Record,
) -> bool {
    forall|j: int|
        0 <= j < asks.len() ==> ((#[trigger] asks[j]).of matches Of::Says(e) ==> told_reach(
            on_row(s, cols, row),
            e,
        ))
}

/// Whether they are of each row.
pub(in crate::spl) open spec fn rows_reached(
    s: Searched,
    cols: Layout,
    asks: Seq<Asked>,
    rows: Seq<Record>,
) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> row_reached(s, cols, asks, #[trigger] rows[i])
}

/// So they are of the same rows in another order.
pub(in crate::spl) proof fn lemma_reached_bag(
    s: Searched,
    cols: Layout,
    asks: Seq<Asked>,
    a: Seq<Record>,
    table: Tuples,
)
    requires
        a.to_multiset() == rows_in_turn(table).to_multiset(),
        rows_reached(s, cols, asks, a),
    ensures
        forall|i: int|
            0 <= i < table.len() ==> row_reached(s, cols, asks, (#[trigger] table[i]).row),
{
    hide(row_reached);
    let b = rows_in_turn(table);
    super::counted_gives::lemma_same_items(a, b);
    assert forall|i: int| 0 <= i < table.len() implies row_reached(
        s,
        cols,
        asks,
        (#[trigger] table[i]).row,
    ) by {
        assert(b[i] == table[i].row);
        assert(b.contains(b[i]));
        let k = choose|k: int| 0 <= k < a.len() && a[k] == b[i];
        assert(a.contains(b[i]));
        assert(row_reached(s, cols, asks, a[k]));
    }
}

/// A condition that was lowered before some others is one after them.
pub(in crate::spl) proof fn lemma_test_kept(
    me: Lowering,
    was: Lowering,
    table: Table,
    of: Expr,
    r: Predicate,
)
    requires
        me.stays_but_aside(was),
        test_said(was, table, of, r),
    ensures
        test_said(me, table, of, r),
{
    me.lemma_aside_elements(was);
    if told_covered(table.layout(me.elements()), of) {
        assert forall|on: meaning::On, w: World, at: Scope| #[trigger]
            is_asked(me, table, on, w, at) && told_reach(on, of) implies crate::told::true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) by {
            me.lemma_aside_fits(was, table, on, w, at);
            assert(is_asked(was, table, on, w, at));
        }
    }
}

// ---- What it gives
/// The rows that a condition is true of.
pub(in crate::spl) open spec fn holds_of(s: Searched, cols: Layout, of: Expr) -> spec_fn(
    Record,
) -> bool {
    |row: Record| told_truth(on_row(s, cols, row), of)
}

/// Splunk reads a value of each row that it is true of.
#[verifier::spinoff_prover]
proof fn lemma_held_tests(s: Searched, cols: Layout, of: Expr, table: Tuples, members: Seq<int>)
    requires
        is_test(of),
    ensures
        held_in(s, cols, rows_at(table, members), Of::Says(of)).len() == those_of(
            table,
            members,
            Some(holds_of(s, cols, of)),
        ).len(),
    decreases members.len(),
{
    reveal(Seq::filter);
    let holds = holds_of(s, cols, of);
    let keep = |i: int| holds(table[i].row);
    lemma_same_filter(members, keep, |i: int| holds(table[i].row));
    let rows = rows_at(table, members);
    if members.len() > 0 {
        let front = members.drop_last();
        lemma_held_tests(s, cols, of, table, front);
        lemma_same_filter(front, keep, |i: int| holds(table[i].row));
        assert(rows.drop_last() =~= rows_at(table, front));
        let row = table[members.last()].row;
        assert(rows.last() == row);
        lemma_is_condition(of);
        reveal(told_truth);
        let v = read_of(s, cols, row, Of::Says(of));
        assert(one(Value::Int(1)) == Value::Int(1));
        assert(listed(Value::Int(1)).len() == 1);
        assert(values_of(v).len() == if holds(row) {
            1nat
        } else {
            0
        });
    } else {
        assert(rows.len() == 0);
    }
}

/// What the count is.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_tested_told(
    w: World,
    s: Searched,
    cols: Layout,
    ask: Asked,
    of: Expr,
    a: means::Aggregate,
    table: Tuples,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    good: spec_fn(Record) -> bool,
)
    requires
        ask.of == Of::Says(of) && ask.function is Count,
        is_told_test(cols, of),
        a.of is None && a.agg is Count && a.order is None && a.estimate is None,
        a.condition matches Some(c) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> tells(
                w,
                c,
                there,
                holds_of(s, cols, of)(there.row),
            ),
        all_in(table, members, good),
    ensures
        opentide_semantics::aggregate::aggregate(
            w.env,
            meant_agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && v is Int && gives(s, cols, rows_at(table, members), false, ask, one(v)),
{
    hide(all_in);
    hide(held_in);
    lemma_aggregate_of(w, a, table, members, turn, here, None, Some(holds_of(s, cols, of)), good);
    assert(is_test(of)) by {
        reveal(is_told_test);
    }
    lemma_held_tests(s, cols, of, table, members);
}

} // verus!
