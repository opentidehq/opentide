//! Looking in a table: how many rows of a reference pass a test that is told a
//! value, and whether that is any.
//!
//! What is proved: [`counted`] is the number of the rows that the test passes, with
//! the value told under the name `v`, and [`above_zero`] is true exactly when a
//! number of rows is not 0. [`at_least`] is true exactly when a number is so many or
//! more.
//! Exabeam's context tables and YARA-L's lists are looked in with these.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, sets};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{self, compare};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one, two_to};
use vstd::prelude::*;

use crate::form::{
    Agg, Aggregate, Constant, Keys, Op, Plan, Predicate, Term, Value as _, list, object, text,
};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, dressed, each, each_pair, lemma_absent, lemma_dressed_plan, lemma_there,
    nodes::{aggregate_json, is_node, lemma_reference_says, says_aggregate},
    says, says_plan, says_term, written,
};
use crate::placed::put;
use crate::session::Session;
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, lemma_made_so_tells, made_so, passes};
#[cfg(verus_keep_ghost)]
use crate::told::lookup::{
    counts, counts_rows, lemma_count_aggregate, lemma_group_of_all, lemma_one_set,
    lemma_passing_rows, lemma_scalar_count, lemma_scalar_with, passed, rows_are, rows_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_constant_worth, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::{OnEmpty, Truth};

verus! {

/// Whether a test that is told a value under the name `v` passes just these
/// rows.
pub open spec fn passes_rows(
    w: World,
    test: Predicate,
    own: Value,
    of: spec_fn(Record) -> bool,
) -> bool {
    forall|here: Scope|
        here.params.contains_pair("v"@, own) ==> #[trigger] true_when(w, test, here, of(here.row))
}

/// Whether a term is the number 0 wherever it is read.
pub open spec fn is_zero(of: Term) -> bool {
    forall|w: World, here: Scope| #[trigger] worth(w, of, here, Value::Int(0))
}

/// How many rows of a table these are.
pub open spec fn many(w: World, table: Text, of: spec_fn(Record) -> bool) -> nat {
    passed(rows_of(w, table), of, rows_of(w, table).len())
}

/// A number of rows is above 0 exactly when it is not 0.
pub(crate) proof fn lemma_above_zero(w: World, how: How, n: nat)
    requires
        !how.all,
        how.every is None,
        how.converted is None,
        !how.negated,
        how.missing is False,
    ensures
        passes(
            w.env,
            w.module.tokenizers,
            means::Op::Gt,
            Case::Exact,
            how,
            Value::Int(n as int),
            seq![Value::Int(0)],
        ) == (n > 0),
{
    let zero = Value::Int(0);
    let count = Value::Int(n as int);
    let given = opentide_semantics::test::compared_with(
        seq![zero],
        opentide_semantics::words::Elements::Any,
    );
    test::lemma_compared_alone(zero);
    assert(given =~= seq![zero]);
    let test = asking(means::Op::Gt, Case::Exact, None);
    let unit = two_to(1074);
    lemma_two_to(1074);
    assert(n * unit > 0 <==> n > 0) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(0int * unit == 0) by (nonlinear_arith);
    assert(compare(w.env, w.module.tokenizers, test, count, zero) is True <==> n > 0);
    let a = listed(one(count));
    assert(a =~= seq![count]);
    assert(a[0] == count);
    assert(given[0] == zero);
}

/// What a number is compared with by `>=`.
proof fn lemma_at_least(w: World, how: How, n: nat, least: int)
    requires
        !how.all,
        how.every is None,
        how.converted is None,
        !how.negated,
        how.missing is False,
    ensures
        passes(
            w.env,
            w.module.tokenizers,
            means::Op::Ge,
            Case::Exact,
            how,
            Value::Int(n as int),
            seq![Value::Int(least)],
        ) == (n >= least),
{
    let bound = Value::Int(least);
    let count = Value::Int(n as int);
    let given = opentide_semantics::test::compared_with(
        seq![bound],
        opentide_semantics::words::Elements::Any,
    );
    test::lemma_compared_alone(bound);
    assert(given =~= seq![bound]);
    let test = asking(means::Op::Ge, Case::Exact, None);
    let unit = two_to(1074);
    lemma_two_to(1074);
    assert(n * unit >= least * unit <==> n >= least) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(compare(w.env, w.module.tokenizers, test, count, bound) is True <==> n >= least);
    let a = listed(one(count));
    assert(a =~= seq![count]);
    assert(a[0] == count);
    assert(given[0] == bound);
}

/// A power of 2 is above 0.
proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// A `reference` is read as the table it names.
pub proof fn lemma_reference(j: formal::Json, name: Text, columns: formal::Json, p: means::Plan)
    requires
        is_node(j, "reference"@, seq![("name"@, formal::Json::Str(name)), ("columns"@, columns)]),
        says_plan(j, p),
    ensures
        p matches means::Plan::Reference { name: of, .. } && of == name,
{
    reveal_strlit("node");
    reveal_strlit("name");
    reveal_strlit("columns");
    reveal_strlit("reference");
    let of = seq![
        ("node"@, formal::Json::Str("reference"@)),
        ("name"@, formal::Json::Str(name)),
        ("columns"@, columns),
    ];
    assert(seq![("node"@, formal::Json::Str("reference"@))] + seq![
        ("name"@, formal::Json::Str(name)),
        ("columns"@, columns),
    ] =~= of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    assert(get(j, "node"@) == member(of, "node"@));
    assert(get(j, "name"@) == member(of, "name"@));
    lemma_reference_says(j, p);
}

/// What a term has in one place it has wherever the same can be read.
proof fn lemma_gives_alike(w: World, x: means::Term, a: Scope, b: Scope, v: Value)
    requires
        gives(w, x, a, v),
        alike(b, a),
    ensures
        gives(w, x, b, v),
{
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, b) implies (opentide_semantics::meaning::term(
        w,
        x,
        here,
    ) matches Ok(u) && u == v) by {
        assert(alike(here, a));
    }
}

} // verus!

/// The one row that says how many rows there are, in `n`.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> counts(p) && says_plan(rows.formal(), *p->Group_input),
)]
pub fn counting(s: &Session<'_>, rows: Plan, at: ByteSpan) -> Plan {
    proof_decl! { let ghost input = rows.formal(); }
    let count = Aggregate::new("n", Agg::Rows);
    proof_decl! { let ghost made = count.formal(); }
    let count = count.at(s.place(at), s.via());
    proof_decl! { let ghost placed = count.formal(); }
    let aggs = vec![count];
    proof_decl! { let ghost listed_aggs = aggs@; }
    let grouped = rows.group(Keys::None, aggs, OnEmpty::Row);
    proof_decl! { let ghost node = grouped.formal(); }
    let r = grouped.at(s.place(at), s.via());
    proof! {
        let on = OnEmpty::Row;
        on.lemma_reads();
        let members = seq![
            ("input"@, input),
            ("keys"@, formal::Json::List(Seq::empty())),
            ("aggs"@, formal::Json::List(seq![placed])),
            ("on_empty"@, on.formal()),
        ];
        let none = Seq::<(String, Term)>::empty();
        assert(each_pair(none)->List_0 =~= Seq::<formal::Json>::empty());
        assert(each(listed_aggs)->List_0 =~= seq![placed]);
        assert(seq![("input"@, input), ("keys"@, each_pair(none))] + Seq::<(Seq<char>, formal::Json)>::empty()
            + seq![("aggs"@, each(listed_aggs))] + seq![("on_empty"@, on.formal())] =~= members);
        assert(is_node(node, "group"@, members));
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies counts(p) && says_plan(input, *p->Group_input) by {
            lemma_dressed_plan(r.formal(), node, p);
            lemma_group_of_all(node, input, placed, on.formal(), p);
            lemma_rows_aggregate(made, placed, p->Group_aggs[0]);
        }
    }
    r
}

verus! {

/// What counts the rows is read as that, wherever it is written.
proof fn lemma_rows_aggregate(made: formal::Json, placed: formal::Json, a: means::Aggregate)
    requires
        made == aggregate_json("n"@, Agg::Rows),
        dressed(placed, made),
        says_aggregate(placed, a),
    ensures
        counts_rows(a),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("estimate");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let of = seq![("name"@, formal::Json::Str("n"@)), ("agg"@, formal::Json::Str("count"@))];
    assert(made->Object_0 =~= of);
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    assert(get(made, "of"@) is None);
    assert(get(made, "where"@) is None);
    assert(get(made, "estimate"@) is None);
    lemma_count_aggregate(placed, a);
}

} // verus!

/// The number 0.
#[verus_spec(r =>
    ensures
        is_zero(r),
)]
pub fn zero() -> Term {
    let number = Constant::Int(0);
    let r = Term::constant(number);
    proof! {
        assert forall|w: World, here: Scope| #[trigger] worth(w, r, here, Value::Int(0)) by {
            lemma_constant_worth(w, number, r, here);
        }
    }
    r
}

/// Whether a count is above 0, which is written as `zero`.
#[verus_spec(r =>
    requires
        is_zero(zero),
    ensures
        forall|w: World, here: Scope, n: nat| #[trigger] worth(w, count, here, Value::Int(n as int)) ==> true_when(w, r, here, n > 0),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> made_so(p, count, Op::Gt, seq![zero], crate::told::passing::usual_how()),
)]
pub fn above_zero(s: &Session<'_>, count: Term, zero: Term, at: ByteSpan) -> Predicate {
    proof_decl! { let ghost (counted, nothing) = (count, zero); }
    let how = How {
        all: false,
        every: None,
        converted: None,
        negated: false,
        missing: Truth::False,
    };
    let values = vec![zero];
    proof! { assert(values@ =~= seq![nothing]); }
    let made = tested(count, Op::Gt, values, how);
    proof_decl! { let ghost bare = made; }
    let r = put(s, made, at);
    proof! {
        assert forall|w: World, here: Scope, n: nat| #[trigger] worth(w, counted, here, Value::Int(n as int)) implies true_when(w, r, here, n > 0) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, n > 0) by {
                assert(says(bare.formal(), p));
                assert(worth(w, nothing, here, Value::Int(0)));
                lemma_made_so_tells(w, p, counted, Op::Gt, seq![nothing], how, here, Value::Int(n as int), seq![Value::Int(0)]);
                lemma_above_zero(w, how, n);
            }
        }
    }
    r
}

/// Whether a count is `least` or more.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, n: nat| #[trigger] worth(w, count, here, Value::Int(n as int)) ==> true_when(w, r, here, n >= least),
)]
pub fn at_least(count: Term, least: i64) -> Predicate {
    proof_decl! { let ghost counted = count; }
    let how = How {
        all: false,
        every: None,
        converted: None,
        negated: false,
        missing: Truth::False,
    };
    let number = Constant::Int(least);
    let asked = Term::constant(number);
    proof_decl! { let ghost bound = asked; }
    let values = vec![asked];
    proof! { assert(values@ =~= seq![bound]); }
    let r = tested(count, Op::Ge, values, how);
    proof! {
        let k = Value::Int(least as int);
        assert forall|w: World, here: Scope, n: nat| #[trigger] worth(w, counted, here, Value::Int(n as int)) implies true_when(w, r, here, n >= least) by {
            lemma_constant_worth(w, number, bound, here);
            assert(worth(w, bound, here, k));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, n >= least) by {
                lemma_made_so_tells(w, p, counted, Op::Ge, seq![bound], how, here, Value::Int(n as int), seq![k]);
                lemma_at_least(w, how, n, least as int);
            }
        }
    }
    r
}

/// How many rows of a table pass a test that is told a value under the name `v`.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, own: Value, of: spec_fn(Record) -> bool|
            #[trigger] worth(w, value, s, own) && #[trigger] passes_rows(w, test, own, of)
                ==> worth(w, r, s, Value::Int(many(w, table@, of) as int)),
)]
pub fn counted(
    s: &Session<'_>,
    table: &str,
    columns: Vec<String>,
    test: Predicate,
    value: Term,
    at: ByteSpan,
) -> Term {
    proof_decl! { let ghost (named_columns, told, tests) = (columns@, value, test); }
    let rows = Plan::reference(table, columns);
    proof_decl! { let ghost bare = rows.formal(); }
    let rows = rows.at(s.place(at), s.via());
    proof_decl! { let ghost reference = rows.formal(); }
    let rows = rows.filter(test);
    proof_decl! { let ghost filter = rows.formal(); }
    let rows = rows.at(s.place(at), s.via());
    proof_decl! { let ghost filtered = rows.formal(); }
    let count = counting(s, rows, at);
    proof_decl! { let ghost plan = count.formal(); }
    let members = vec![
        ("scalar", count.json()),
        ("column", text("n")),
        ("params", list(vec![list(vec![text("v"), value.json()])])),
    ];
    proof_decl! { let ghost asked = members@; }
    let r = Term::from_json(object(members));
    proof! {
        let passing_in = told.formal();
        let two = formal::Json::List(seq![formal::Json::Str("v"@), passing_in]);
        let scalar = seq![
            ("scalar"@, plan),
            ("column"@, formal::Json::Str("n"@)),
            ("params"@, formal::Json::List(seq![two])),
        ];
        assert(written(asked) =~= scalar) by {
            let params = json(asked[2].1);
            assert(params->List_0.len() == 1);
            assert(params->List_0[0]->List_0 =~= two->List_0);
            assert(params->List_0 =~= seq![two]);
        }
        assert(r.formal() == formal::Json::Object(scalar));
        assert forall|w: World, s: Scope, own: Value, of: spec_fn(Record) -> bool|
            #[trigger] worth(w, told, s, own) && #[trigger] passes_rows(w, tests, own, of)
                implies worth(w, r, s, Value::Int(many(w, table@, of) as int)) by {
            let n = many(w, table@, of);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, Value::Int(n as int)) by {
                lemma_scalar_with(plan, "n"@, "v"@, passing_in, x);
                let p = *x->Scalar_0;
                let params = x->Scalar_2;
                let input = *p->Group_input;
                assert(gives(w, params[0].1, s, own));
                assert(says_plan(filtered, input));
                lemma_dressed_plan(filtered, filter, input);
                let inner = *input->Filter_input;
                let condition = input->Filter_condition;
                assert(says(tests.formal(), condition));
                lemma_dressed_plan(reference, bare, inner);
                lemma_reference(bare, table@, each(named_columns), inner);
                assert forall|here: Scope| here.params.contains_pair("v"@, own) implies #[trigger] tells(w, condition, here, of(here.row)) by {
                    assert(true_when(w, tests, here, of(here.row)));
                }
                let given = seq![("v"@, own)];
                assert forall|sc: Scope| (given.len() == 1 ==> sc.params.contains_pair(given[0].0, given[0].1)) implies #[trigger] rows_are(w, input, sc, n) by {
                    lemma_passing_rows(w, input, sc, table@, own, of);
                }
                assert forall|there: Scope| #[trigger] alike(there, s) implies keys::set(Seq::empty(), sets(w, params), there.part(0)) == Ok::<Record, Stop>(given) by {
                    lemma_gives_alike(w, params[0].1, s, there.part(0), own);
                    lemma_one_set(w, params, there.part(0), own);
                }
                lemma_scalar_count(w, x, s, given, n);
            }
        }
    }
    r
}
