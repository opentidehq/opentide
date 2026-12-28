//! The proofs of the functions of lists: what their terms are worth, and that a
//! module's value is `meaning`'s.

#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, different, function, present, slice, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_open_term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, keys, listed, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_list_functions, agrees_list_types, agrees_slice, agrees_sort, agrees_union, calls,
    cols_of, column_in, const_of, covered, deduplicated, fits, fits_64, gives_call, gives_each,
    gives_expr, has_code, int_of, keeps, mapping_of, shaped, steady, text_of, typed, whole_literal,
    written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::once::{held_as, lemma_held, once_name, premises};
#[cfg(verus_keep_ghost)]
use super::texts_proof::{
    function_names, lemma_argument, lemma_call_value, lemma_choose_one, lemma_two_to,
};
#[cfg(verus_keep_ghost)]
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_call_worth, lemma_calls, made_call};
#[cfg(verus_keep_ghost)]
use crate::form::{Op, Predicate, Term, Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, compares, each, lemma_usual, plainly, says, says_function, says_term,
    term_opens, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, answer, asks, gives, lemma_asks_worth, lemma_tests_tell, one_meets, plain, second,
    tells, tests, there, worth,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;

verus! {

/// What the functions of lists are read as.
pub(super) open spec fn listing(name: Text) -> Option<means::Function> {
    if name == "list_concat"@ {
        Some(means::Function::ListConcat)
    } else if name == "list_distinct"@ {
        Some(means::Function::ListDistinct)
    } else if name == "list_sort"@ {
        Some(means::Function::ListSort)
    } else if name == "slice"@ {
        Some(means::Function::Slice)
    } else if name == "get"@ {
        Some(means::Function::Get)
    } else {
        None
    }
}

/// A call of one of them that has no options is one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_listing(r: Term, name: Text, args: Seq<Term>)
    requires
        listing(name) is Some,
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json(name, each(args)), f)),
    ensures
        made_call(r, listing(name)->0, args),
{
    reveal_strlit("list_concat");
    reveal_strlit("list_distinct");
    reveal_strlit("list_sort");
    reveal_strlit("slice");
    reveal_strlit("get");
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == listing(name)->0 && terms_say(
        each(args),
        xs,
    )) by {
        lemma_read_as(name, each(args), x->Call_0);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_read_as(name: Text, args: formal::Json, f: means::Function)
    requires
        listing(name) is Some,
        says_function(call_json(name, args), f),
    ensures
        Some(f) == listing(name),
{
    function_names!();
    reveal_strlit("list_concat");
    reveal_strlit("list_distinct");
    reveal_strlit("list_sort");
    reveal_strlit("slice");
    reveal_strlit("get");
    reveal(says_function);
    reveal(form::function_form);
    lemma_calls(name, args);
}

/// A list, or nothing where it is empty.
pub(super) open spec fn nothing_if_empty(items: Seq<Value>) -> Value {
    if items.len() == 0 {
        Value::Missing
    } else {
        Value::List(items)
    }
}

/// Whether a term is a list's, or nothing where that is empty, at every place
/// that reads the list.
pub(super) open spec fn kept_if_some(of: Term, r: Term) -> bool {
    &&& plainly(r.formal())
    &&& const_of(r) is None
    &&& column_in(r) is None
    &&& forall|w: World, at: Scope, items: Seq<Value>|
        fits_64(items.len() as int) && #[trigger] worth(w, of, at, Value::List(items)) ==> worth(
            w,
            r,
            at,
            nothing_if_empty(items),
        )
    &&& forall|w: World, at: Scope| #[trigger]
        worth(w, of, at, Value::Missing) ==> worth(w, r, at, Value::Missing)
}

/// The count of nothing is not above none.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_no_count(
    w: World,
    at: Scope,
    r: Predicate,
    counted: Term,
    zero: Term,
    p: means::Predicate,
)
    requires
        compares(
            r.formal(),
            counted.formal(),
            Op::Gt,
            each(seq![zero]),
            Truth::False.formal(),
        ),
        says(r.formal(), p),
        worth(w, counted, at, Value::Missing),
        forall|w: World, at: Scope| #[trigger] worth(w, zero, at, Value::Int(0)),
    ensures
        tells(w, p, at, false),
{
    let values = each(seq![zero]);
    lemma_usual(r.formal(), counted.formal(), Op::Gt, values, Truth::False.formal(), p);
    Truth::False.lemma_reads();
    assert(values->List_0.len() == 1);
    assert(values->List_0[0] == zero.formal());
    assert(tests(p, counted, Op::Gt, seq![zero]));
    let none = seq![Value::Int(0)];
    lemma_tests_tell(w, p, counted, Op::Gt, seq![zero], at, Value::Missing, none);
    assert(listed(opentide_semantics::value::one(Value::Missing)) =~= seq![Value::Missing]);
}

/// A count is above none where it is not none.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_above_none(
    w: World,
    at: Scope,
    r: Predicate,
    counted: Term,
    zero: Term,
    n: nat,
    p: means::Predicate,
)
    requires
        compares(
            r.formal(),
            counted.formal(),
            Op::Gt,
            each(seq![zero]),
            Truth::False.formal(),
        ),
        says(r.formal(), p),
        worth(w, counted, at, Value::Int(n as int)),
        forall|w: World, at: Scope| #[trigger] worth(w, zero, at, Value::Int(0)),
    ensures
        tells(w, p, at, n > 0),
{
    let values = each(seq![zero]);
    lemma_usual(r.formal(), counted.formal(), Op::Gt, values, Truth::False.formal(), p);
    Truth::False.lemma_reads();
    assert(values->List_0.len() == 1);
    assert(values->List_0[0] == zero.formal());
    assert(tests(p, counted, Op::Gt, seq![zero]));
    let size = Value::Int(n as int);
    lemma_tests_tell(w, p, counted, Op::Gt, seq![zero], at, size, seq![Value::Int(0)]);
    let t = p->Test_0;
    let case = opentide_semantics::env::taken(w.env, t.case);
    let same = plain(t.op, case);
    let none = seq![Value::Int(0)];
    let one_of = one_meets(w.env, w.module.tokenizers, t.op, case, size, none);
    assert(listed(opentide_semantics::value::one(size)) =~= seq![size]);
    lemma_two_to(1074);
    let unit = two_to(1074) as int;
    assert((n * unit > 0 * unit) == (n > 0)) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(compare(w.env, w.module.tokenizers, same, size, Value::Int(0)) is True == (n > 0));
    if n > 0 {
        assert(compare(w.env, w.module.tokenizers, same, seq![size][0], none[0]) is True);
    }
    assert(one_of == (n > 0));
}

/// What [`held`](super::once::held) holds is worth: a value of a term that
/// reads what is held is the value of the term around it.
pub(super) proof fn lemma_bound_worth(
    w: World,
    at: Scope,
    of: Seq<Val>,
    now: Seq<Val>,
    held: Seq<(String, Term)>,
    values: Seq<Value>,
    body: Term,
    r: Term,
    v: Value,
)
    requires
        held_as(of, now, held),
        values.len() == of.len(),
        forall|i: int|
            0 <= i < of.len() ==> plainly((#[trigger] of[i]).term.formal()) && stays_worth(
                w,
                of[i].term,
                at,
                values[i],
            ),
        forall|here: Scope|
            #![trigger elsewhere(here, at)]
            elsewhere(here, at) && (forall|i: int|
                0 <= i < of.len() ==> worth(w, (#[trigger] now[i]).term, here, values[i]))
                ==> worth(w, body, here, v),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, body, held, at, kept, v) ==> stays_worth(w, r, at, v),
    ensures
        stays_worth(w, r, at, v),
{
    let kept = lemma_held(w, at, of, now, held, values);
    assert forall|k: int| 0 <= k < held.len() implies stays_worth(
        w,
        (#[trigger] held[k]).1,
        at,
        kept[k],
    ) && held[k].0@.len() > 0 by {
        let i = choose|i: int|
            0 <= i < of.len() && (#[trigger] held[k]).0@ == once_name(i) && held[k].1.formal() == (
            #[trigger] of[i]).term.formal();
        reveal_strlit("once");
    }
    assert forall|here: Scope|
        #![trigger worth(w, body, here, v)]
        elsewhere(here, at) && super::once::holding(here, held, kept) implies worth(
        w,
        body,
        here,
        v,
    ) by {
        assert forall|i: int| 0 <= i < of.len() implies worth(
            w,
            (#[trigger] now[i]).term,
            here,
            values[i],
        ) by {
            assert(worth(w, now[i].term, here, values[i]));
        }
    }
    assert(premises(w, body, held, at, kept, v));
}

// MV_UNION --------------------------------------------------------------------------
/// What `meaning` says of an `MV_UNION` of two, and its type.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_union_meant(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "mv_union"@,
        c.args@.len() == 2,
        !(c.kind is Aggregate),
    ensures
        meaning::value(q, of) == meaning::union_of(
            meaning::value(q, c.args@[0]),
            meaning::value(q, c.args@[1]),
        ),
        !meaning::single(q.cols, of),
{
    function_names!();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_union_typed(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "mv_union"@,
        c.args@.len() == 2,
        meaning::type_of(cols, c.args@[0]) is Null ==> meaning::type_of(
            cols,
            c.args@[1],
        ) is Null,
    ensures
        meaning::type_of(cols, of) == meaning::type_of(cols, c.args@[0]),
{
    function_names!();
    let types = meaning::types_to(cols, of, 2);
    let a = meaning::type_of(cols, c.args@[0]);
    let b = meaning::type_of(cols, c.args@[1]);
    reveal_with_fuel(meaning::types_to, 3);
    assert(types =~= seq![a, b]);
    let known = types.filter(|t: Ty| !(t is Null));
    reveal_with_fuel(Seq::filter, 3);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::empty());
}

/// The different values of the two lists that are there are what `meaning`
/// gives, where the two read them alike.
pub(super) proof fn lemma_union_value(a: Value, b: Value)
    requires
        agrees_union(a, b),
    ensures
        ({
            let all = present(seq![a, b].map_values(|v: Value| listed(v)).flatten());
            &&& fits_64(different(all).len() as int)
            &&& nothing_if_empty(different(all)) == meaning::union_of(a, b)
        }),
{
    let pred = |v: Value| !(v is Missing);
    let both = seq![a, b].map_values(|v: Value| listed(v));
    assert(both =~= seq![listed(a), listed(b)]);
    lemma_flatten_two(listed(a), listed(b));
    let joined = listed(a) + listed(b);
    assert(both.flatten() == joined);
    Seq::filter_distributes_over_add(listed(a), listed(b), pred);
    assert(present(joined) =~= present(listed(a)) + present(listed(b)));
    let all = present(joined);
    lemma_different_len(all);
    listed(a).lemma_filter_len(pred);
    listed(b).lemma_filter_len(pred);
    lemma_absent(a);
    lemma_absent(b);
    lemma_present(a);
    lemma_present(b);
    if there(a) && there(b) {
        assert(all == joined);
        assert(listed(a).len() > 0);
        assert(all.len() > 0);
    } else if !there(a) && !there(b) {
        assert(all =~= Seq::empty());
    } else if there(a) {
        assert(all =~= listed(a));
        assert(listed(a).len() > 0);
    } else {
        assert(all =~= listed(b));
        assert(listed(b).len() > 0);
    }
}

/// What is there has a value to keep.
proof fn lemma_present(v: Value)
    ensures
        there(v) ==> listed(v).len() > 0,
{
    if v is List && listed(v).len() == 0 {
        assert(v->List_0 =~= Seq::empty());
    }
}

/// What is not there has no value to keep.
proof fn lemma_absent(v: Value)
    ensures
        !there(v) ==> present(listed(v)) =~= Seq::<Value>::empty(),
{
    if v is Missing {
        reveal_with_fuel(Seq::filter, 2);
        assert(seq![v].drop_last() =~= Seq::empty());
    } else if v == Value::List(Seq::empty()) {
        reveal_with_fuel(Seq::filter, 1);
    }
}

proof fn lemma_flatten_two<T>(a: Seq<T>, b: Seq<T>)
    ensures
        seq![a, b].flatten() == a + b,
{
    let two = seq![a, b];
    assert(two.drop_first() =~= seq![b]);
    assert(two.drop_first().drop_first() =~= Seq::empty());
    reveal_with_fuel(Seq::flatten, 3);
    assert(two.flatten() =~= a + b);
}

/// The different ones of some are no more than them, and are some where they
/// are.
pub(super) proof fn lemma_different_len(items: Seq<Value>)
    ensures
        different(items).len() <= items.len(),
        items.len() > 0 ==> different(items).len() > 0,
    decreases items.len(),
{
    if items.len() > 0 {
        lemma_different_len(items.drop_last());
    }
}

/// What the lowering writes of an `MV_UNION`.
pub(super) struct United {
    pub given: Seq<Val>,
    pub now: Seq<Val>,
    pub held: Seq<(String, Term)>,
    pub parts: Seq<Term>,
    pub all: Term,
    pub distinct: Term,
    pub body: Term,
}

pub(super) open spec fn united(t: United) -> bool {
    &&& held_as(t.given, t.now, t.held)
    &&& t.parts.len() == t.now.len()
    &&& forall|i: int|
        0 <= i < t.now.len() ==> (#[trigger] t.parts[i]).formal() == t.now[i].term.formal()
    &&& made_call(t.all, means::Function::ListConcat, t.parts)
    &&& made_call(t.distinct, means::Function::ListDistinct, seq![t.all])
    &&& kept_if_some(t.distinct, t.body)
}

/// `MV_UNION` gives what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_mv_union(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    t: United,
    r: Val,
)
    requires
        gives_each(l, t.given, args, stands),
        t.given.len() > 0,
        united(t),
        r.ty == t.given[0].ty,
        !r.one,
        plainly(t.body.formal()) ==> plainly(r.term.formal()),
        const_of(t.body) is None && column_in(t.body) is None ==> const_of(r.term) is None
            && column_in(r.term) is None,
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, t.body, t.held, at, kept, v) ==> stays_worth(w, r.term, at, v),
    ensures
        gives_call(l, r, "mv_union"@, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, "mv_union"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if l.aggs is None && !written_only(e) && typed(cols, e) {
            assert(agrees_list_types(cols, e));
            assert(args.len() == 2);
            assert(gives_expr(l, t.given[0], args[0], stands));
            assert(typed(cols, args[0])) by {
                assert(c.args@[0] == args[0]);
            }
            assert(!written_only(args[0]));
            lemma_union_typed(cols, e, c);
            lemma_union_single(cols, e, c);
            assert(shaped(cols, r, e));
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_mv_union_at(l, args, stands, t, r, e, c, q, w, at);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_union_single(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "mv_union"@,
    ensures
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
}

/// [`lemma_mv_union`] where the call is asked.
#[verifier::spinoff_prover]
proof fn lemma_mv_union_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    t: United,
    r: Val,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        gives_each(l, t.given, args, stands),
        united(t),
        e.says == Says::Call(c),
        calls(e, "mv_union"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, t.body, t.held, at, kept, v) ==> stays_worth(w, r.term, at, v),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, e)),
{
    hide(meaning::value);
    function_names!();
    assert(has_code(c.name@));
    lemma_listed_call(q, stands.choosing, e, c);
    assert(args.len() == 2);
    let a = meaning::value(q, c.args@[0]);
    let b = meaning::value(q, c.args@[1]);
    assert(agrees_union(a, b));
    let values = seq![a, b];
    assert forall|i: int| 0 <= i < t.given.len() implies plainly(
        (#[trigger] t.given[i]).term.formal(),
    ) && stays_worth(w, t.given[i].term, at, values[i]) by {
        assert(gives_expr(l, t.given[i], args[i], stands));
        lemma_argument(l, l, t.given[i], e, c, i, stands, q, w, at);
    }
    lemma_union_meant(q, e, c);
    let v = meaning::union_of(a, b);
    let flat = present(values.map_values(|v: Value| listed(v)).flatten());
    lemma_union_value(a, b);
    assert forall|here: Scope|
        #![trigger elsewhere(here, at)]
        elsewhere(here, at) && (forall|i: int|
            0 <= i < t.given.len() ==> worth(w, (#[trigger] t.now[i]).term, here, values[i]))
            implies worth(w, t.body, here, v) by {
        assert forall|i: int| 0 <= i < t.parts.len() implies worth(
            w,
            #[trigger] t.parts[i],
            here,
            values[i],
        ) by {
            assert(worth(w, t.now[i].term, here, values[i]));
        }
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::ListConcat, values, false, inner) == Ok::<Value, Stop>(
                Value::List(flat),
            ) by {
            lemma_concat_call(w.env, values, inner);
        }
        lemma_call_worth(
            w,
            t.all,
            means::Function::ListConcat,
            t.parts,
            here,
            values,
            Value::List(flat),
        );
        let kept = different(flat);
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(
                w.env,
                means::Function::ListDistinct,
                seq![Value::List(flat)],
                false,
                inner,
            ) == Ok::<Value, Stop>(Value::List(kept)) by {
            lemma_distinct_call(w.env, Value::List(flat), inner);
        }
        lemma_call_worth(
            w,
            t.distinct,
            means::Function::ListDistinct,
            seq![t.all],
            here,
            seq![Value::List(flat)],
            Value::List(kept),
        );
    }
    lemma_bound_worth(w, at, t.given, t.now, t.held, values, t.body, r.term, v);
}

/// What holds of a covered call of a function of lists.
pub(super) proof fn lemma_listed_call(q: Asked, choosing: bool, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        has_code(c.name@),
        covered(q, choosing, e),
    ensures
        !(c.kind is Aggregate),
        agrees_list_functions(q, c),
        agrees_list_types(q.cols, e),
{
    hide(meaning::value);
    hide(meaning::type_of);
    assert(super::fits::agrees_functions(q, e));
}

/// `list_concat`.
#[verifier::spinoff_prover]
proof fn lemma_concat_call(e: Env, values: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::ListConcat, values, false, inner) == Ok::<Value, Stop>(
            Value::List(present(values.map_values(|v: Value| listed(v)).flatten())),
        ),
{
    reveal(call);
    reveal(function);
}

/// `list_distinct`.
#[verifier::spinoff_prover]
proof fn lemma_distinct_call(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        v is List,
    ensures
        call(e, means::Function::ListDistinct, seq![v], false, inner) == Ok::<Value, Stop>(
            Value::List(different(listed(v))),
        ),
{
    hide(different);
    reveal(call);
    reveal(function);
    assert(seq![v][0] == v);
    assert(!opentide_semantics::function::some_missing(seq![v]));
}

// MV_SLICE --------------------------------------------------------------------------
/// What `meaning` says of an `MV_SLICE` between two places of one side, and its
/// type.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_slice_meant(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "mv_slice"@,
        c.args@.len() == 3,
        !(c.kind is Aggregate),
    ensures
        meaning::value(q, of) == meaning::mv_slice(q, c, meaning::values_to(q, of, 3)),
        meaning::values_to(q, of, 3).len() == 3,
        meaning::values_to(q, of, 3)[0] == meaning::value(q, c.args@[0]),
        !meaning::single(q.cols, of),
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
    function_names!();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_slice_typed(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "mv_slice"@,
        c.args@.len() == 3,
        !(meaning::type_of(cols, c.args@[0]) is Null),
    ensures
        meaning::type_of(cols, of) == meaning::type_of(cols, c.args@[0]),
{
    function_names!();
    let types = meaning::types_to(cols, of, 3);
    reveal_with_fuel(meaning::types_to, 4);
    assert(types[0] == meaning::type_of(cols, c.args@[0]));
    assert(types.len() == 3);
    lemma_first_kept(types, |t: Ty| !(t is Null));
}

/// The first of some stays the first of those that are kept.
proof fn lemma_first_kept<T>(items: Seq<T>, keep: spec_fn(T) -> bool)
    requires
        items.len() > 0,
        keep(items[0]),
    ensures
        items.filter(keep).len() > 0,
        items.filter(keep)[0] == items[0],
{
    let head = seq![items[0]];
    assert(items =~= head + items.skip(1));
    Seq::filter_distributes_over_add(head, items.skip(1), keep);
    reveal_with_fuel(Seq::filter, 2);
    assert(head.drop_last() =~= Seq::empty());
    assert(head.filter(keep) =~= head);
}

/// A slice between two places from the start is what `meaning` gives, where it
/// is not one value alone.
pub(super) proof fn lemma_slice_value(v: Value, start: int, end: int, count: int)
    requires
        0 <= start <= end,
        agrees_slice(v, Some(start), Some(end)),
        there(v),
        count == end - start + 1 || (end - start == i64::MAX && count == i64::MAX),
    ensures
        ({
            let items = listed(v);
            let n = items.len() as int;
            let from = meaning::between_ends(start, n);
            let to = meaning::between_ends(end + 1, n);
            let made = slice(items, start, Some(count));
            &&& fits_64(made.len() as int)
            &&& nothing_if_empty(made) == if from >= to {
                Value::Missing
            } else {
                Value::List(items.subrange(from, to))
            }
            &&& to - from != 1
        }),
{
    let items = listed(v);
    let n = items.len() as int;
    let from = meaning::between_ends(start, n);
    let to = meaning::between_ends(end + 1, n);
    assert(slice(items, start, Some(count)) =~= items.subrange(from, to));
}

/// What the lowering writes of an `MV_SLICE`.
pub(super) struct Sliced<'a> {
    pub second: Lower<'a>,
    pub third: Lower<'a>,
    pub from: Val,
    pub to: Val,
    pub list: Val,
    pub now: Val,
    pub held: Seq<(String, Term)>,
    pub start: int,
    pub end: int,
    pub first: Term,
    pub length: Term,
    pub sliced: Term,
    pub body: Term,
}

pub(super) open spec fn sliced(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    t: Sliced<'_>,
) -> bool {
    &&& args.len() == 3
    &&& keeps(l, t.second) && keeps(l, t.third)
    &&& gives_expr(l, t.from, args[1], stands)
    &&& gives_expr(t.second, t.to, args[2], stands)
    &&& gives_expr(t.third, t.list, args[0], stands)
    &&& int_of(t.from) == Some(t.start)
    &&& int_of(t.to) == Some(t.end)
    &&& 0 <= t.start <= t.end
    &&& held_as(seq![t.list], seq![t.now], t.held)
    &&& forall|w: World, at: Scope| #[trigger] worth(w, t.first, at, Value::Int(t.start))
    &&& forall|w: World, at: Scope| #[trigger]
        worth(w, t.length, at, Value::Int(count_of_places(t.start, t.end)))
    &&& made_call(t.sliced, means::Function::Slice, seq![t.now.term, t.first, t.length])
    &&& kept_if_some(t.sliced, t.body)
}

/// How many places there are from one to another, as far as they are counted.
pub(super) open spec fn count_of_places(start: int, end: int) -> int {
    if end - start >= i64::MAX {
        i64::MAX as int
    } else {
        end - start + 1
    }
}

/// `MV_SLICE` gives what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_mv_slice(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    t: Sliced<'_>,
    r: Val,
)
    requires
        sliced(l, args, stands, t),
        r.ty == t.now.ty,
        !r.one,
        plainly(t.body.formal()) ==> plainly(r.term.formal()),
        const_of(t.body) is None && column_in(t.body) is None ==> const_of(r.term) is None
            && column_in(r.term) is None,
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, t.body, t.held, at, kept, v) ==> stays_worth(w, r.term, at, v),
    ensures
        gives_call(l, r, "mv_slice"@, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    let cols = cols_of(l.env);
    assert(seq![t.now][0].ty == seq![t.list][0].ty);
    assert forall|e: Expr| #[trigger] calls(e, "mv_slice"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if l.aggs is None && !written_only(e) && typed(cols, e) {
            function_names!();
            assert(agrees_list_types(cols, e));
            assert(typed(cols, args[0])) by {
                assert(c.args@[0] == args[0]);
            }
            assert(!written_only(args[0]));
            assert(gives_expr(t.third, t.list, args[0], stands));
            lemma_slice_typed(cols, e, c);
            lemma_slice_plain(cols, e, c);
            assert(shaped(cols, r, e));
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_mv_slice_at(l, args, stands, t, r, e, c, q, w, at);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_slice_plain(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
    ensures
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
}

/// [`lemma_mv_slice`] where the call is asked.
#[verifier::spinoff_prover]
proof fn lemma_mv_slice_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    t: Sliced<'_>,
    r: Val,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        sliced(l, args, stands, t),
        e.says == Says::Call(c),
        calls(e, "mv_slice"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, t.body, t.held, at, kept, v) ==> stays_worth(w, r.term, at, v),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, e)),
{
    hide(meaning::value);
    function_names!();
    assert(has_code(c.name@));
    lemma_listed_call(q, stands.choosing, e, c);
    let v = meaning::value(q, c.args@[0]);
    lemma_argument(l, l, t.from, e, c, 1, stands, q, w, at);
    lemma_argument(l, t.second, t.to, e, c, 2, stands, q, w, at);
    lemma_argument(l, t.third, t.list, e, c, 0, stands, q, w, at);
    lemma_written_at(c, 1);
    lemma_written_at(c, 2);
    assert(meaning::written_whole(c, 1) == Some(t.start));
    assert(meaning::written_whole(c, 2) == Some(t.end));
    lemma_slice_meant(q, e, c);
    let got = meaning::value(q, e);
    assert(agrees_slice(v, Some(t.start), Some(t.end)));
    let count = count_of_places(t.start, t.end);
    let parts = seq![t.now.term, t.first, t.length];
    let values = seq![v, Value::Int(t.start), Value::Int(count)];
    if there(v) {
        lemma_slice_value(v, t.start, t.end, count);
    }
    assert forall|here: Scope|
        #![trigger elsewhere(here, at)]
        elsewhere(here, at) && (forall|i: int|
            0 <= i < seq![t.list].len() ==> worth(
                w,
                (#[trigger] seq![t.now][i]).term,
                here,
                seq![v][i],
            )) implies worth(w, t.body, here, got) by {
        assert(worth(w, seq![t.now][0].term, here, seq![v][0]));
        assert forall|i: int| 0 <= i < parts.len() implies worth(
            w,
            #[trigger] parts[i],
            here,
            values[i],
        ) by {
            assert(worth(w, t.first, here, Value::Int(t.start)));
            assert(worth(w, t.length, here, Value::Int(count)));
        }
        let made = if v is Missing {
            Value::Missing
        } else {
            Value::List(slice(listed(v), t.start, Some(count)))
        };
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::Slice, values, false, inner) == Ok::<Value, Stop>(made) by {
            lemma_slice_call(w.env, v, t.start, count, inner);
        }
        lemma_call_worth(w, t.sliced, means::Function::Slice, parts, here, values, made);
        if v is Missing {
        } else {
            assert(!there(v) ==> slice(listed(v), t.start, Some(count)) =~= Seq::empty());
        }
    }
    assert forall|i: int| 0 <= i < seq![t.list].len() implies plainly(
        (#[trigger] seq![t.list][i]).term.formal(),
    ) && stays_worth(w, seq![t.list][i].term, at, seq![v][i]) by {}
    lemma_bound_worth(w, at, seq![t.list], seq![t.now], t.held, seq![v], t.body, r.term, got);
}

/// An argument that is no `*` and no map is written there.
proof fn lemma_written_at(c: Call, i: int)
    requires
        0 <= i < c.args@.len(),
        !written_only(c.args@[i]),
    ensures
        meaning::written(c, i) == Some(c.args@[i]),
{
}

/// `slice`.
#[verifier::spinoff_prover]
proof fn lemma_slice_call(
    e: Env,
    v: Value,
    start: int,
    count: int,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        fits_64(start),
        fits_64(count),
    ensures
        call(e, means::Function::Slice, seq![v, Value::Int(start), Value::Int(count)], false, inner)
            == Ok::<Value, Stop>(
            if v is Missing {
                Value::Missing
            } else {
                Value::List(slice(listed(v), start, Some(count)))
            },
        ),
{
    reveal(call);
    let args = seq![v, Value::Int(start), Value::Int(count)];
    assert(args[0] == v && args[1] == Value::Int(start) && args[2] == Value::Int(count));
    if v is Missing {
        assert(opentide_semantics::function::some_missing(args));
    } else {
        assert(!opentide_semantics::function::some_missing(args));
        lemma_slice_own(e, v, start, count, inner);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_slice_own(
    e: Env,
    v: Value,
    start: int,
    count: int,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        fits_64(start),
        fits_64(count),
    ensures
        function(e, means::Function::Slice, seq![v, Value::Int(start), Value::Int(count)], inner)
            == Ok::<Value, Stop>(Value::List(slice(listed(v), start, Some(count)))),
{
    let args = seq![v, Value::Int(start), Value::Int(count)];
    assert(args[0] == v && args[1] == Value::Int(start) && args[2] == Value::Int(count));
    lemma_whole_int(start);
    lemma_whole_int(count);
    reveal(function);
}

proof fn lemma_whole_int(n: int)
    requires
        fits_64(n),
    ensures
        opentide_semantics::number::whole(Value::Int(n)) == Some(n),
{
}

// MV_SORT ---------------------------------------------------------------------------
/// What `meaning` says of an `MV_SORT` that goes up, of a list.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_sort_meant(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "mv_sort"@,
        1 <= c.args@.len() <= 2,
        !(c.kind is Aggregate),
        c.args@.len() == 2 ==> (meaning::written_text(c, 1) matches Some(order) && fold(
            Case::Ascii,
            order,
        ) == "asc"@),
        !written_only(c.args@[0]),
    ensures
        ({
            let v = meaning::value(q, c.args@[0]);
            let t = meaning::type_of(q.cols, c.args@[0]);
            let id = meaning::mapping_id(q, c.args@[0]);
            let args = meaning::values_to(q, of, c.args@.len());
            &&& args.len() == c.args@.len() && args[0] == v
            &&& !(t is Null) ==> meaning::value(q, of) == if !there(v) {
                Value::Missing
            } else if t is Ip || t is Version || (t is Unknown && second(q.env, id)) {
                meaning::call_box(q, c, args)
            } else {
                match v {
                    Value::List(items) => Value::List(
                        sorted(items, |a: Value, b: Value| keys(key(a), key(b))),
                    ),
                    v => v,
                }
            }
        }),
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
    function_names!();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
    lemma_first_typed(q.cols, of, c);
    lemma_written_at(c, 0);
}

/// The type of a call of one value's list is the type of the list.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_first_typed(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "mv_sort"@,
        c.args@.len() >= 1,
    ensures
        !(meaning::type_of(cols, c.args@[0]) is Null) ==> meaning::type_of(cols, of)
            == meaning::type_of(cols, c.args@[0]) && meaning::call_of(
            c.name@,
            meaning::argument_types(Asked { cols, ..arbitrary() }, c),
        ) == meaning::type_of(cols, c.args@[0]) || written_only(c.args@[0]),
        !meaning::single(cols, of),
{
    function_names!();
    let n = c.args@.len();
    let t = meaning::type_of(cols, c.args@[0]);
    let types = meaning::types_to(cols, of, n);
    lemma_types_to(cols, of, c, n);
    let written_types = meaning::argument_types(Asked { cols, ..arbitrary() }, c);
    if !(t is Null) && !written_only(c.args@[0]) {
        lemma_written_at(c, 0);
        assert(written_types[0] == t);
        lemma_first_kept(types, |t: Ty| !(t is Null));
        lemma_first_kept(written_types, |t: Ty| !(t is Null));
    }
}

/// The types of the arguments of a call, one for each.
proof fn lemma_types_to(cols: meaning::Columns, of: Expr, c: Call, n: nat)
    requires
        of.says == Says::Call(c),
        n <= c.args@.len(),
    ensures
        meaning::types_to(cols, of, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] meaning::types_to(cols, of, n)[i] == meaning::type_of(
                cols,
                c.args@[i],
            ),
    decreases n,
{
    reveal_with_fuel(meaning::types_to, 2);
    reveal_with_fuel(meaning::type_at, 2);
    if n > 0 {
        lemma_types_to(cols, of, c, (n - 1) as nat);
    }
}

/// What the lowering writes of an `MV_SORT`.
pub(super) struct Ordered {
    pub list: Val,
    pub now: Val,
    pub held: Seq<(String, Term)>,
    pub sorted: Term,
    pub boxed: Term,
    pub why: Option<Unknown>,
    pub body: Term,
}

pub(super) open spec fn ordered(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    t: Ordered,
    taken: Seq<Term>,
    asked: Seq<Term>,
) -> bool {
    &&& 1 <= args.len() <= 2
    &&& args.len() == 2 ==> (meaning::text_literal(args[1]) matches Some(order) && fold(
        Case::Ascii,
        order,
    ) == "asc"@)
    &&& gives_expr(l, t.list, args[0], stands)
    &&& held_as(seq![t.list], seq![t.now], t.held)
    &&& taken.len() == 1 && taken[0].formal() == t.now.term.formal()
    &&& asked.len() == 1 && asked[0].formal() == t.now.term.formal()
    &&& made_call(t.sorted, means::Function::ListSort, taken)
    &&& plainly(t.sorted.formal()) && const_of(t.sorted) is None && column_in(t.sorted) is None
    &&& plainly(t.boxed.formal()) && const_of(t.boxed) is None && column_in(t.boxed) is None
    &&& forall|x: means::Term| #[trigger]
        says_term(t.boxed.formal(), x) ==> asks(x, "MV_SORT"@, asked)
    &&& match t.why {
        Some(why) => {
            &&& t.now.ty is Unknown && why.name() == mapping_of(t.list)
            &&& plainly(t.body.formal()) && const_of(t.body) is None && column_in(t.body) is None
            &&& forall|x: means::Term| #[trigger]
                says_term(t.body.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                    of,
                    why,
                    t.sorted.formal(),
                    t.boxed.formal(),
                ))
        },
        None => {
            &&& !(t.now.ty is Unknown)
            &&& t.body == if t.now.ty is Ip || t.now.ty is Version {
                t.boxed
            } else {
                t.sorted
            }
        },
    }
}

/// `MV_SORT` gives what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_mv_sort(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    t: Ordered,
    taken: Seq<Term>,
    asked: Seq<Term>,
    r: Val,
)
    requires
        ordered(l, args, stands, t, taken, asked),
        r.ty == t.now.ty,
        r.one == t.now.one,
        plainly(t.body.formal()) ==> plainly(r.term.formal()),
        const_of(t.body) is None && column_in(t.body) is None ==> const_of(r.term) is None
            && column_in(r.term) is None,
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, t.body, t.held, at, kept, v) ==> stays_worth(w, r.term, at, v),
    ensures
        gives_call(l, r, "mv_sort"@, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    let cols = cols_of(l.env);
    assert(seq![t.now][0].ty == seq![t.list][0].ty && seq![t.now][0].one == seq![t.list][0].one);
    assert forall|e: Expr| #[trigger] calls(e, "mv_sort"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if l.aggs is None && !written_only(e) && typed(cols, e) {
            function_names!();
            assert(agrees_list_types(cols, e));
            assert(typed(cols, args[0])) by {
                assert(c.args@[0] == args[0]);
            }
            assert(!written_only(args[0]));
            lemma_first_typed(cols, e, c);
            lemma_slice_plain(cols, e, c);
            assert(!r.one);
            assert(shaped(cols, r, e));
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_mv_sort_at(l, args, stands, t, taken, asked, r, e, c, q, w, at);
            }
        }
    }
}

/// [`lemma_mv_sort`] where the call is asked.
#[verifier::spinoff_prover]
proof fn lemma_mv_sort_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    t: Ordered,
    taken: Seq<Term>,
    asked: Seq<Term>,
    r: Val,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        ordered(l, args, stands, t, taken, asked),
        r.one == t.now.one,
        e.says == Says::Call(c),
        calls(e, "mv_sort"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, t.body, t.held, at, kept, v) ==> stays_worth(w, r.term, at, v),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, e)),
        r.one ==> !(meaning::value(q, e) is List),
{
    hide(meaning::value);
    hide(meaning::type_of);
    function_names!();
    reveal_strlit("MV_SORT");
    assert(has_code(c.name@));
    lemma_listed_call(q, stands.choosing, e, c);
    let v = meaning::value(q, c.args@[0]);
    let ty = meaning::type_of(q.cols, c.args@[0]);
    lemma_argument(l, l, t.list, e, c, 0, stands, q, w, at);
    assert(args[0] == c.args@[0]);
    assert(t.now.ty == ty && t.now.one == t.list.one);
    lemma_upper_sort();
    lemma_written_at_text(c, args);
    lemma_sort_meant(q, e, c);
    let got = meaning::value(q, e);
    assert(agrees_sort(q, c));
    assert(!(ty is Null));
    let listed_values = seq![v];
    assert forall|here: Scope|
        #![trigger elsewhere(here, at)]
        elsewhere(here, at) && (forall|i: int|
            0 <= i < seq![t.list].len() ==> worth(
                w,
                (#[trigger] seq![t.now][i]).term,
                here,
                seq![v][i],
            )) implies worth(w, t.body, here, got) by {
        assert(worth(w, seq![t.now][0].term, here, seq![v][0]));
        assert(worth(w, taken[0], here, v));
        assert(worth(w, asked[0], here, v));
        let own = if v is Missing {
            Value::Missing
        } else {
            Value::List(sorted(listed(v), |a: Value, b: Value| keys(key(a), key(b))))
        };
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::ListSort, listed_values, false, inner) == Ok::<
                Value,
                Stop,
            >(own) by {
            lemma_sort_call(w.env, v, inner);
        }
        assert forall|i: int| 0 <= i < taken.len() implies worth(
            w,
            #[trigger] taken[i],
            here,
            listed_values[i],
        ) by {}
        lemma_call_worth(w, t.sorted, means::Function::ListSort, taken, here, listed_values, own);
        let other = answer(w.env, "MV_SORT"@, listed_values);
        assert forall|x: means::Term| #[trigger] says_term(t.boxed.formal(), x) implies gives(
            w,
            x,
            here,
            other,
        ) by {
            assert(plainly(asked[0].formal())) by {
                assert(asked[0].formal() == t.now.term.formal());
            }
            lemma_asks_worth(w, x, "MV_SORT"@, asked, here, listed_values);
        }
        assert(worth(w, t.boxed, here, other));
        let boxes = ty is Ip || ty is Version || (ty is Unknown && second(
            q.env,
            meaning::mapping_id(q, c.args@[0]),
        ));
        if boxes {
            assert(there(v));
            assert(c.args@.len() == 1);
            assert(meaning::values_to(q, e, 1) =~= listed_values);
            assert(got == other);
        } else {
            assert(got == own);
        }
        if let Some(why) = t.why {
            assert(why.name() == meaning::mapping_id(q, c.args@[0]));
            lemma_open_worth(w, t.body, why, t.sorted, t.boxed, here, got);
        }
    }
    assert forall|i: int| 0 <= i < seq![t.list].len() implies plainly(
        (#[trigger] seq![t.list][i]).term.formal(),
    ) && stays_worth(w, seq![t.list][i].term, at, seq![v][i]) by {}
    lemma_bound_worth(w, at, seq![t.list], seq![t.now], t.held, seq![v], t.body, r.term, got);
    if r.one {
        assert(!(v is List));
    }
}

proof fn lemma_upper_sort()
    ensures
        meaning::upper("mv_sort"@) == "MV_SORT"@,
{
    reveal_strlit("mv_sort");
    reveal_strlit("MV_SORT");
    assert(meaning::upper("mv_sort"@) =~= "MV_SORT"@);
}

/// The order an `MV_SORT` writes is the text it writes.
proof fn lemma_written_at_text(c: Call, args: Seq<Expr>)
    requires
        c.args@ == args,
        args.len() == 2 ==> meaning::text_literal(args[1]) is Some,
    ensures
        args.len() == 2 ==> meaning::written_text(c, 1) == meaning::text_literal(args[1]),
{
}

/// A term that is open between two is worth what the one that is taken is.
#[verifier::spinoff_prover]
proof fn lemma_open_worth(
    w: World,
    r: Term,
    why: Unknown,
    first: Term,
    other: Term,
    at: Scope,
    v: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                why,
                first.formal(),
                other.formal(),
            )),
        if second(w.env, why.name()) {
            worth(w, other, at, v)
        } else {
            worth(w, first, at, v)
        },
    ensures
        worth(w, r, at, v),
{
    broadcast use lemma_open_term;

    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        let open = x->Open_0;
        let all = open.candidates->0;
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == v) by {
            let nth = (w.env.opened)(why.name()).nth;
            if second(w.env, why.name()) {
                assert(gives(w, all[1], at, v));
                assert(term(w, x, here) == term(w, all[1], here));
            } else {
                assert(gives(w, all[0], at, v));
                assert(term(w, x, here) == term(w, all[0], here));
            }
        }
    }
}

/// `list_sort`.
#[verifier::spinoff_prover]
proof fn lemma_sort_call(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::ListSort, seq![v], false, inner) == Ok::<Value, Stop>(
            if v is Missing {
                Value::Missing
            } else {
                Value::List(sorted(listed(v), |a: Value, b: Value| keys(key(a), key(b))))
            },
        ),
{
    reveal(call);
    let args = seq![v];
    assert(args[0] == v);
    if v is Missing {
        assert(opentide_semantics::function::some_missing(args));
    } else {
        assert(!opentide_semantics::function::some_missing(args));
        lemma_sort_own(e, v, inner);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sort_own(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::ListSort, seq![v], inner) == Ok::<Value, Stop>(
            Value::List(sorted(listed(v), |a: Value, b: Value| keys(key(a), key(b)))),
        ),
{
    hide(sorted);
    assert(seq![v][0] == v);
    reveal(function);
}

} // verus!
