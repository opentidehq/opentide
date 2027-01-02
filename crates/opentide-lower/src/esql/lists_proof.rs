//! The proofs of the functions of lists: what their terms are worth, and that a
//! module's value is `meaning`'s.

#[cfg(verus_keep_ghost)]
use super::expr::Rank;
#[cfg(verus_keep_ghost)]
use crate::made::{cases_say, each_says};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_key_chain, lemma_key_turn, lemma_placed_slot, slot};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_all_tells, lemma_present_tells};
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, different, extreme, function, placed, present, slice, sorted,
};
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
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, Value, key, keys, listed, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_furthest, agrees_list_functions, agrees_list_types, agrees_slice, agrees_sort,
    agrees_union, calls, cols_of, column_in, const_of, covered, deduplicated, fits, fits_64,
    fixed_order, gives_call, gives_each, gives_expr, has_code, int_of, keeps, mapping_of,
    meaning_boxes, opened_order, plain_values, shaped, steady, text_of, typed, whole_literal,
    written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::once::{held_as, lemma_held, once_name, premises};
#[cfg(verus_keep_ghost)]
use super::settled::{lemma_held_of, plain_items, settles};
#[cfg(verus_keep_ghost)]
use super::texts_proof::{
    function_names, lemma_argument, lemma_call_value, lemma_choose_one, lemma_two_to,
};
#[cfg(verus_keep_ghost)]
use super::texts_proof::{lemma_call_as_read, lemma_function_get};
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
        compares(r.formal(), counted.formal(), Op::Gt, each(seq![zero]), Truth::False.formal()),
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
        compares(r.formal(), counted.formal(), Op::Gt, each(seq![zero]), Truth::False.formal()),
        says(r.formal(), p),
        worth(w, counted, at, Value::Int(n as int)),
        forall|w: World, at: Scope| #[trigger] worth(w, zero, at, Value::Int(0)),
    ensures
        tells(w, p, at, n > 0),
{
    lemma_above(w, at, r, counted, zero, Value::Int(n as int), 0, p);
}

/// Whether a count, or nothing, is above a number that is written.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_above(
    w: World,
    at: Scope,
    r: Predicate,
    counted: Term,
    limit: Term,
    size: Value,
    k: int,
    p: means::Predicate,
)
    requires
        compares(r.formal(), counted.formal(), Op::Gt, each(seq![limit]), Truth::False.formal()),
        says(r.formal(), p),
        worth(w, counted, at, size),
        size is Int || size is Missing,
        forall|w: World, at: Scope| #[trigger] worth(w, limit, at, Value::Int(k)),
    ensures
        tells(w, p, at, size matches Value::Int(n) && n > k),
{
    let values = each(seq![limit]);
    lemma_usual(r.formal(), counted.formal(), Op::Gt, values, Truth::False.formal(), p);
    Truth::False.lemma_reads();
    assert(values->List_0.len() == 1);
    assert(values->List_0[0] == limit.formal());
    assert(tests(p, counted, Op::Gt, seq![limit]));
    lemma_tests_tell(w, p, counted, Op::Gt, seq![limit], at, size, seq![Value::Int(k)]);
    if let Value::Int(n) = size {
        let t = p->Test_0;
        let case = opentide_semantics::env::taken(w.env, t.case);
        let same = plain(t.op, case);
        let none = seq![Value::Int(k)];
        let one_of = one_meets(w.env, w.module.tokenizers, t.op, case, size, none);
        assert(listed(opentide_semantics::value::one(size)) =~= seq![size]);
        lemma_two_to(1074);
        let unit = two_to(1074) as int;
        assert((n * unit > k * unit) == (n > k)) by (nonlinear_arith)
            requires
                unit > 0,
        ;
        assert(compare(w.env, w.module.tokenizers, same, size, Value::Int(k)) is True == (n > k));
        if n > k {
            assert(compare(w.env, w.module.tokenizers, same, seq![size][0], none[0]) is True);
        }
        assert(one_of == (n > k));
    }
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
    ensures
        meaning::type_of(cols, of) == if meaning::type_of(cols, c.args@[0]) is Null {
            meaning::type_of(cols, c.args@[1])
        } else {
            meaning::type_of(cols, c.args@[0])
        },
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
#[verifier::spinoff_prover]
pub(super) proof fn lemma_union_value(a: Value, b: Value)
    requires
        agrees_union(a, b),
    ensures
        ({
            let all = present(seq![a, b].map_values(|v: Value| listed(v)).flatten());
            &&& fits_64(different(all).len() as int)
            &&& plain_items(Value::List(different(all)))
            &&& meaning::held(Value::List(different(all))) == meaning::union_of(a, b)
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
    // What `meaning` unites is what the module does, a value that is not there
    // given no value.
    let kept = meaning::values_there(a) + meaning::values_there(b);
    if there(a) && there(b) {
        assert(all == joined);
    } else if !there(a) && !there(b) {
        assert(all =~= Seq::empty());
        assert(kept =~= Seq::<Value>::empty());
    } else if there(a) {
        assert(all =~= listed(a));
        assert(kept =~= listed(a));
    } else {
        assert(all =~= listed(b));
        assert(kept =~= listed(b));
    }
    assert(all =~= kept);
    let d = different(kept);
    let (some, more) = (meaning::values_there(a), meaning::values_there(b));
    assert(plain_values(some) && plain_values(more));
    lemma_plain_joined(some, more);
    assert(plain_values(kept));
    lemma_different_in(kept);
    assert(plain_values(d));
    lemma_held_of(Value::List(d));
}

/// Values of two lists that are no list and not missing, one after the other.
proof fn lemma_plain_joined(a: Seq<Value>, b: Seq<Value>)
    requires
        plain_values(a),
        plain_values(b),
    ensures
        plain_values(a + b),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies !((#[trigger] (a + b)[i]) is List) && !((a
        + b)[i] is Missing) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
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

/// Each of the different ones of some is one of them.
proof fn lemma_different_in(items: Seq<Value>)
    requires
        plain_values(items),
    ensures
        plain_values(different(items)),
    decreases items.len(),
{
    if items.len() > 0 {
        let rest = items.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !((#[trigger] rest[i]) is List) && !(
        rest[i] is Missing) by {
            assert(rest[i] == items[i]);
        }
        lemma_different_in(rest);
        assert(!(items[items.len() - 1] is List) && !(items[items.len() - 1] is Missing));
    }
}

/// What is put in its place is one value more.
proof fn lemma_placed_in(items: Seq<Value>, x: Value, by: spec_fn(Value, Value) -> Order)
    requires
        plain_values(items),
        !(x is List) && !(x is Missing),
    ensures
        placed(items, x, by).len() == items.len() + 1,
        plain_values(placed(items, x, by)),
    decreases items.len(),
{
    if items.len() > 0 && by(items.last(), x) is After {
        let rest = items.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !((#[trigger] rest[i]) is List) && !(
        rest[i] is Missing) by {
            assert(rest[i] == items[i]);
        }
        assert(!(items[items.len() - 1] is List) && !(items[items.len() - 1] is Missing));
        lemma_placed_in(rest, x, by);
    }
}

/// As many values are sorted as there are, and they stay what they are.
proof fn lemma_sorted_in(items: Seq<Value>, by: spec_fn(Value, Value) -> Order)
    requires
        plain_values(items),
    ensures
        sorted(items, by).len() == items.len(),
        plain_values(sorted(items, by)),
        items.len() == 1 ==> sorted(items, by) =~= items,
    decreases items.len(),
{
    if items.len() > 0 {
        let rest = items.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !((#[trigger] rest[i]) is List) && !(
        rest[i] is Missing) by {
            assert(rest[i] == items[i]);
        }
        assert(!(items[items.len() - 1] is List) && !(items[items.len() - 1] is Missing));
        lemma_sorted_in(rest, by);
        lemma_placed_in(sorted(rest, by), items.last(), by);
    }
}

/// What a column holds of the values of a list, in order: those of one value are that value.
proof fn lemma_sorted_held(v: Value)
    requires
        v is Missing || there(v),
        there(v) ==> plain_values(listed(v)) && fits_64(listed(v).len() as int),
    ensures
        ({
            let by = |a: Value, b: Value| keys(key(a), key(b));
            let all = Value::List(sorted(listed(v), by));
            &&& there(v) ==> plain_items(all)
            &&& there(v) ==> (v matches Value::List(items) ==> all == Value::List(
                sorted(items, by),
            ))
            &&& there(v) && !(v is List) ==> meaning::held(all) == v
            &&& meaning::held(Value::Missing) is Missing
        }),
{
    lemma_held_of(Value::Missing);
    if there(v) {
        let by = |a: Value, b: Value| keys(key(a), key(b));
        lemma_sorted_in(listed(v), by);
        lemma_held_of(Value::List(sorted(listed(v), by)));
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
    &&& settles(t.distinct, t.body, false)
}

/// `MV_UNION` gives what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_mv_union(l: Lower<'_>, args: Seq<Expr>, stands: Stands, t: United, r: Val)
    requires
        gives_each(l, t.given, args, stands),
        t.given.len() > 0,
        united(t),
        r.ty == if t.given[0].ty is Null && t.given.len() > 1 {
            t.given[1].ty
        } else {
            t.given[0].ty
        },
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
            assert(gives_expr(l, t.given[1], args[1], stands));
            assert(typed(cols, args[1])) by {
                assert(c.args@[1] == args[1]);
            }
            assert(!written_only(args[1]));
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

/// The term of `MV_UNION` has the value of the union where its arguments have theirs.
#[verifier::spinoff_prover]
proof fn lemma_united_worth(w: World, t: United, here: Scope, a: Value, b: Value)
    requires
        united(t),
        t.given.len() == 2,
        agrees_union(a, b),
        forall|i: int|
            0 <= i < t.given.len() ==> worth(w, (#[trigger] t.now[i]).term, here, seq![a, b][i]),
    ensures
        worth(w, t.body, here, meaning::union_of(a, b)),
{
    hide(agrees_union);
    hide(meaning::union_of);
    let values = seq![a, b];
    let flat = present(values.map_values(|v: Value| listed(v)).flatten());
    lemma_union_value(a, b);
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
        call(w.env, means::Function::ListDistinct, seq![Value::List(flat)], false, inner) == Ok::<
            Value,
            Stop,
        >(Value::List(kept)) by {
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

/// A covered `MV_UNION` has two arguments, which its page tells how to unite.
#[verifier::spinoff_prover]
proof fn lemma_two_united(q: Asked, choosing: bool, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        c.name@ == "mv_union"@,
        covered(q, choosing, e),
    ensures
        has_code(c.name@),
        !(c.kind is Aggregate),
        c.args@.len() == 2,
        agrees_union(meaning::value(q, c.args@[0]), meaning::value(q, c.args@[1])),
{
    hide(agrees_union);
    hide(agrees_slice);
    hide(agrees_sort);
    hide(agrees_furthest);
    hide(meaning::value);
    function_names!();
    assert(has_code(c.name@));
    lemma_listed_call(q, choosing, e, c);
}

/// What the two arguments of a covered `MV_UNION` are, and what its call means.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_mv_union_asked(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    given: Seq<Val>,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        gives_each(l, given, args, stands),
        given.len() == args.len(),
        e.says == Says::Call(c),
        calls(e, "mv_union"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        args.len() == 2,
        agrees_union(meaning::value(q, args[0]), meaning::value(q, args[1])),
        meaning::value(q, e) == meaning::union_of(
            meaning::value(q, args[0]),
            meaning::value(q, args[1]),
        ),
        forall|i: int|
            0 <= i < 2 ==> plainly((#[trigger] given[i]).term.formal()) && stays_worth(
                w,
                given[i].term,
                at,
                seq![meaning::value(q, args[0]), meaning::value(q, args[1])][i],
            ),
{
    hide(typed);
    hide(shaped);
    hide(gives_expr);
    hide(agrees_union);
    hide(meaning::union_of);
    hide(meaning::value);
    hide(has_code);
    hide(covered);
    hide(steady);
    hide(fits);
    hide(stays_worth);
    lemma_two_united(q, stands.choosing, e, c);
    assert(args.len() == 2);
    assert forall|i: int| 0 <= i < 2 implies plainly((#[trigger] given[i]).term.formal())
        && stays_worth(
        w,
        given[i].term,
        at,
        seq![meaning::value(q, args[0]), meaning::value(q, args[1])][i],
    ) by {
        assert(gives_expr(l, given[i], args[i], stands));
        lemma_argument(l, l, given[i], e, c, i, stands, q, w, at);
    }
    lemma_union_meant(q, e, c);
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
    hide(typed);
    hide(gives_expr);
    hide(covered);
    hide(steady);
    hide(agrees_union);
    hide(meaning::union_of);
    hide(meaning::value);
    hide(fits);
    hide(covered);
    hide(steady);
    lemma_mv_union_asked(l, args, stands, t.given, e, c, q, w, at);
    let a = meaning::value(q, args[0]);
    let b = meaning::value(q, args[1]);
    let values = seq![a, b];
    let v = meaning::union_of(a, b);
    assert forall|here: Scope|
        #![trigger elsewhere(here, at)]
        elsewhere(here, at) && (forall|i: int|
            0 <= i < t.given.len() ==> worth(
                w,
                (#[trigger] t.now[i]).term,
                here,
                values[i],
            )) implies worth(w, t.body, here, v) by {
        lemma_united_worth(w, t, here, a, b);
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

/// What a column holds of a slice between two places from the start is what `meaning` gives.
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
            &&& plain_items(Value::List(made))
            &&& meaning::held(Value::List(made)) == if from >= to {
                Value::Missing
            } else if to - from == 1 {
                items[from]
            } else {
                Value::List(items.subrange(from, to))
            }
        }),
{
    let items = listed(v);
    let n = items.len() as int;
    let from = meaning::between_ends(start, n);
    let to = meaning::between_ends(end + 1, n);
    let made = slice(items, start, Some(count));
    assert(made =~= items.subrange(from, to));
    assert forall|i: int| 0 <= i < made.len() implies !((#[trigger] made[i]) is List) && !(
    made[i] is Missing) by {
        assert(made[i] == items[from + i]);
    }
    lemma_held_of(Value::List(made));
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
    &&& settles(t.sliced, t.body, false)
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

/// What the lowering writes of an `MV_SLICE` is worth where its list is.
#[verifier::spinoff_prover]
proof fn lemma_slice_body(w: World, t: Sliced<'_>, here: Scope, v: Value, got: Value)
    requires
        worth(w, t.now.term, here, v),
        0 <= t.start <= t.end,
        fits_64(t.start),
        fits_64(count_of_places(t.start, t.end)),
        forall|w: World, at: Scope| #[trigger] worth(w, t.first, at, Value::Int(t.start)),
        forall|w: World, at: Scope| #[trigger]
            worth(w, t.length, at, Value::Int(count_of_places(t.start, t.end))),
        made_call(t.sliced, means::Function::Slice, seq![t.now.term, t.first, t.length]),
        settles(t.sliced, t.body, false),
        there(v) ==> ({
            let made = slice(listed(v), t.start, Some(count_of_places(t.start, t.end)));
            plain_items(Value::List(made)) && got == meaning::held(Value::List(made))
        }),
        !there(v) ==> got == Value::Missing,
    ensures
        worth(w, t.body, here, got),
{
    let count = count_of_places(t.start, t.end);
    let parts = seq![t.now.term, t.first, t.length];
    let values = seq![v, Value::Int(t.start), Value::Int(count)];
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
    if !(v is Missing) {
        assert(!there(v) ==> slice(listed(v), t.start, Some(count)) =~= Seq::empty());
    }
    assert(plain_items(made));
    lemma_held_of(made);
}

/// [`lemma_mv_slice`] where the call is asked.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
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
    hide(typed);
    hide(gives_expr);
    hide(covered);
    hide(steady);
    hide(agrees_union);
    hide(agrees_sort);
    hide(agrees_furthest);
    hide(meaning::value);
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
        lemma_slice_body(w, t, here, v, got);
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
                    Value::List(items) => meaning::held(
                        Value::List(sorted(items, |a: Value, b: Value| keys(key(a), key(b)))),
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
    pub own: Term,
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
    &&& settles(t.sorted, t.own, t.now.one)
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
                    t.own.formal(),
                    t.boxed.formal(),
                ))
        },
        None => {
            &&& !(t.now.ty is Unknown)
            &&& t.body == if t.now.ty is Ip || t.now.ty is Version {
                t.boxed
            } else {
                t.own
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
#[verifier::rlimit(60)]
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
    hide(typed);
    hide(gives_expr);
    hide(covered);
    hide(steady);
    hide(agrees_union);
    hide(agrees_slice);
    hide(agrees_furthest);
    hide(meaning::value);
    hide(meaning::type_of);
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
        let all = if v is Missing {
            Value::Missing
        } else {
            Value::List(sorted(listed(v), |a: Value, b: Value| keys(key(a), key(b))))
        };
        let own = meaning::held(all);
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::ListSort, listed_values, false, inner) == Ok::<
                Value,
                Stop,
            >(all) by {
            lemma_sort_call(w.env, v, inner);
        }
        assert forall|i: int| 0 <= i < taken.len() implies worth(
            w,
            #[trigger] taken[i],
            here,
            listed_values[i],
        ) by {}
        lemma_call_worth(w, t.sorted, means::Function::ListSort, taken, here, listed_values, all);
        lemma_sorted_held(v);
        assert(t.now.one ==> !(own is List));
        assert(worth(w, t.own, here, own));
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
            lemma_open_worth(w, t.body, why, t.own, t.boxed, here, got);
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
pub(super) proof fn lemma_open_worth(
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
pub(super) proof fn lemma_sort_call(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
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

// GREATEST and LEAST ----------------------------------------------------------------
/// Whether each of some types is this one, or `null`.
pub(super) open spec fn all_are(of: Seq<Val>, f: Ty) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).ty is Null || of[i].ty == f
}

/// Whether a type is that of these together, where they are of one type.
pub(super) open spec fn typed_together(r: Ty, of: Seq<Val>) -> bool {
    forall|f: Ty| #[trigger]
        all_are(of, f) ==> (r is Null || r == f) && forall|j: int|
            0 <= j < of.len() && !((#[trigger] of[j]).ty is Null) ==> r == f
}

/// Whether a type's values go by their own order.
pub(super) open spec fn own_order(t: Ty) -> bool {
    !(t is Ip) && !(t is Version) && !(t is Unknown)
}

/// The first of some that does not go by its own order.
pub(super) open spec fn first_other(of: Seq<Val>, k: int) -> bool {
    &&& 0 <= k < of.len()
    &&& !own_order(of[k].ty)
    &&& forall|j: int| 0 <= j < k ==> own_order((#[trigger] of[j]).ty)
}

/// How some values are ranked together.
pub(super) open spec fn ranks(r: Rank, of: Seq<Val>) -> bool {
    match r {
        Rank::Own => forall|i: int| 0 <= i < of.len() ==> own_order((#[trigger] of[i]).ty),
        Rank::Other => exists|k: int| #[trigger]
            first_other(of, k) && (of[k].ty is Ip || of[k].ty is Version),
        Rank::Open(why) => exists|k: int| #[trigger]
            first_other(of, k) && of[k].ty is Unknown && why.name() == mapping_of(of[k]),
    }
}

/// One value more.
pub(super) proof fn lemma_ranks_more(before: Rank, after: Rank, of: Seq<Val>, i: int)
    requires
        0 <= i < of.len(),
        ranks(before, of.take(i)),
        !(before is Own) ==> after == before,
        before is Own ==> match after {
            Rank::Own => own_order(of[i].ty),
            Rank::Other => of[i].ty is Ip || of[i].ty is Version,
            Rank::Open(why) => of[i].ty is Unknown && why.name() == mapping_of(of[i]),
        },
    ensures
        ranks(after, of.take(i + 1)),
{
    let (some, more) = (of.take(i), of.take(i + 1));
    assert forall|k: int| #[trigger] first_other(some, k) implies first_other(more, k) && more[k]
        == some[k] by {
        assert forall|j: int| 0 <= j < k implies own_order((#[trigger] more[j]).ty) by {
            assert(more[j] == some[j]);
        }
    }
    if before is Own {
        if after is Own {
            assert forall|j: int| 0 <= j < more.len() implies own_order(
                (#[trigger] more[j]).ty,
            ) by {
                if j < i {
                    assert(more[j] == some[j]);
                }
            }
        } else {
            assert forall|j: int| 0 <= j < i implies own_order((#[trigger] more[j]).ty) by {
                assert(more[j] == some[j]);
            }
            assert(first_other(more, i));
            assert(more[i] == of[i]);
        }
    }
}

/// A predicate that asks whether a term has a value.
pub(super) open spec fn asks_there(p: Predicate, of: Term) -> bool {
    forall|s: means::Predicate| #[trigger]
        says(p.formal(), s) ==> (s matches means::Predicate::Present(x, empty) && says_term(
            of.formal(),
            x,
        ) && empty == means::Choice::Set(false))
}

/// A choice is no constant and no column.
pub(super) proof fn lemma_choose_no_value(r: Term)
    requires
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
    ensures
        const_of(r) is None,
        column_in(r) is None,
{
}

/// What the lowering writes of a `GREATEST` or a `LEAST`.
pub(super) struct Furthest {
    pub given: Seq<Val>,
    pub now: Seq<Val>,
    pub held: Seq<(String, Term)>,
    pub checks: Seq<Predicate>,
    pub parts: Seq<Term>,
    pub asked: Seq<Term>,
    pub all: Term,
    pub sorted: Term,
    pub place: Term,
    pub picked: Term,
    pub every: Predicate,
    pub own: Term,
    pub boxed: Term,
    pub how: Rank,
    pub body: Term,
}

/// Which place of the sorted values one of them takes.
pub(super) open spec fn end_place(name: Text) -> int {
    if name == "least"@ {
        0
    } else {
        -1
    }
}

pub(super) open spec fn furthest(name: Text, t: Furthest) -> bool {
    &&& t.given.len() > 0
    &&& ranks(t.how, t.given)
    &&& held_as(t.given, t.now, t.held)
    &&& t.checks.len() == t.now.len()
    &&& forall|i: int| 0 <= i < t.now.len() ==> asks_there(#[trigger] t.checks[i], t.now[i].term)
    &&& t.parts.len() == t.now.len()
    &&& forall|i: int|
        0 <= i < t.now.len() ==> (#[trigger] t.parts[i]).formal() == t.now[i].term.formal()
    &&& t.asked.len() == t.now.len()
    &&& forall|i: int|
        0 <= i < t.now.len() ==> (#[trigger] t.asked[i]).formal() == t.now[i].term.formal()
    &&& made_call(t.all, means::Function::ListConcat, t.parts)
    &&& made_call(t.sorted, means::Function::ListSort, seq![t.all])
    &&& forall|w: World, at: Scope| #[trigger] worth(w, t.place, at, Value::Int(end_place(name)))
    &&& made_call(t.picked, means::Function::Get, seq![t.sorted, t.place])
    &&& forall|p: means::Predicate| #[trigger]
        says(t.every.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
            t.checks,
            ps,
        ))
    &&& plainly(t.own.formal()) && const_of(t.own) is None && column_in(t.own) is None
    &&& forall|x: means::Term| #[trigger]
        says_term(t.own.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
            seq![(t.every, t.picked)],
            ps,
        ) && other is None)
    &&& plainly(t.boxed.formal()) && const_of(t.boxed) is None && column_in(t.boxed) is None
    &&& forall|x: means::Term| #[trigger]
        says_term(t.boxed.formal(), x) ==> asks(x, shouted(name), t.asked)
    &&& match t.how {
        Rank::Own => t.body == t.own,
        Rank::Other => t.body == t.boxed,
        Rank::Open(why) => {
            &&& plainly(t.body.formal()) && const_of(t.body) is None && column_in(t.body) is None
            &&& forall|x: means::Term| #[trigger]
                says_term(t.body.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                    of,
                    why,
                    t.own.formal(),
                    t.boxed.formal(),
                ))
        },
    }
}

/// How the box of one of them is called.
pub(super) open spec fn shouted(name: Text) -> Text {
    if name == "least"@ {
        "LEAST"@
    } else {
        "GREATEST"@
    }
}

/// `GREATEST` and `LEAST` give what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_extreme(
    l: Lower<'_>,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
    t: Furthest,
    r: Val,
)
    requires
        name == "greatest"@ || name == "least"@,
        gives_each(l, t.given, args, stands),
        furthest(name, t),
        typed_together(r.ty, t.given),
        r.one,
        plainly(t.body.formal()) ==> plainly(r.term.formal()),
        const_of(t.body) is None && column_in(t.body) is None ==> const_of(r.term) is None
            && column_in(r.term) is None,
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, t.body, t.held, at, kept, v) ==> stays_worth(w, r.term, at, v),
    ensures
        gives_call(l, r, name, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    let cols = cols_of(l.env);
    assert(plainly(t.body.formal()) && const_of(t.body) is None && column_in(t.body) is None) by {
        match t.how {
            Rank::Own => {},
            Rank::Other => {},
            Rank::Open(_) => {},
        }
    }
    assert forall|e: Expr| #[trigger] calls(e, name, args) implies gives_expr(l, r, e, stands) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if l.aggs is None && !written_only(e) && typed(cols, e) {
            lemma_extreme_typed(l, name, args, stands, t.given, r, e, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_extreme_at(l, name, args, stands, t, r, e, c, q, w, at);
            }
        }
    }
}

/// [`lemma_extreme`] for the type.
#[verifier::spinoff_prover]
proof fn lemma_extreme_typed(
    l: Lower<'_>,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
    given: Seq<Val>,
    r: Val,
    e: Expr,
    c: Call,
)
    requires
        name == "greatest"@ || name == "least"@,
        gives_each(l, given, args, stands),
        given.len() > 0,
        typed_together(r.ty, given),
        r.one,
        const_of(r.term) is None,
        column_in(r.term) is None,
        e.says == Says::Call(c),
        calls(e, name, args),
        l.aggs is None,
        typed(cols_of(l.env), e),
    ensures
        shaped(cols_of(l.env), r, e),
{
    hide(meaning::type_of);
    function_names!();
    let cols = cols_of(l.env);
    assert(agrees_list_types(cols, e));
    let n = c.args@.len();
    let types = meaning::types_to(cols, e, n);
    lemma_types_to(cols, e, c, n);
    assert forall|i: int| 0 <= i < n implies (#[trigger] given[i]).ty == types[i] by {
        assert(c.args@[i] == args[i]);
        assert(typed(cols, args[i]));
        assert(!written_only(args[i]));
        assert(gives_expr(l, given[i], args[i], stands));
    }
    let not_null = |t: Ty| !(t is Null);
    let known = types.filter(not_null);
    if known.len() > 0 {
        types.lemma_filter_pred(not_null, 0);
    }
    let first = if known.len() > 0 {
        known[0]
    } else {
        Ty::Null
    };
    lemma_extreme_type(cols, e, c);
    assert(meaning::type_of(cols, e) == first);
    if known.len() > 0 {
        assert(known.contains(known[0]));
        types.lemma_filter_contains_rev(not_null, first);
    }
    assert forall|i: int| 0 <= i < n && !(types[i] is Null) implies known.len() > 0 && types[i]
        == first by {
        types.lemma_filter_contains(not_null, i);
        let k = choose|k: int| 0 <= k < n && types[k] == first;
        if known.len() > 0 {
            assert(!(types[k] is Null));
            assert(types[i] == types[k]) by {
                assert(c.args@[i] == args[i] && c.args@[k] == args[k]);
            }
        }
    }
    assert(all_are(given, first)) by {
        assert forall|i: int| 0 <= i < given.len() implies (#[trigger] given[i]).ty is Null
            || given[i].ty == first by {
            assert(given[i].ty == types[i]);
        }
    }
    if first is Null {
        assert(r.ty is Null) by {
            if !(r.ty is Null) {
                assert(all_are(given, Ty::Int)) by {
                    assert forall|i: int| 0 <= i < given.len() implies (
                    #[trigger] given[i]).ty is Null || given[i].ty == Ty::Int by {
                        assert(given[i].ty == types[i]);
                    }
                }
                assert(all_are(given, Ty::Bool)) by {
                    assert forall|i: int| 0 <= i < given.len() implies (
                    #[trigger] given[i]).ty is Null || given[i].ty == Ty::Bool by {
                        assert(given[i].ty == types[i]);
                    }
                }
            }
        }
    } else {
        types.lemma_filter_contains_rev(not_null, first);
        let k = choose|k: int| 0 <= k < n && types[k] == first;
        assert(given[k].ty == first);
    }
    assert(r.ty == first);
}

#[verifier::spinoff_prover]
proof fn lemma_extreme_type(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "greatest"@ || c.name@ == "least"@,
    ensures
        ({
            let types = meaning::types_to(cols, of, c.args@.len());
            let known = types.filter(|t: Ty| !(t is Null));
            meaning::type_of(cols, of) == if known.len() > 0 {
                known[0]
            } else {
                Ty::Null
            }
        }),
        meaning::single(cols, of),
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
    function_names!();
}

/// What `meaning` says of a `GREATEST` or a `LEAST`.
#[verifier::spinoff_prover]
proof fn lemma_extreme_meant(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "greatest"@ || c.name@ == "least"@,
        !(c.kind is Aggregate),
    ensures
        meaning::value(q, of) == meaning::greatest_or_least(
            q,
            c,
            meaning::values_to(q, of, c.args@.len()),
            meaning::argument_types(q, c),
            meaning::argument_ids(q, c),
        ),
        meaning::values_to(q, of, c.args@.len()) =~= values_of(q, c),
{
    function_names!();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

/// The first argument of unknown type, from a place on.
proof fn lemma_first_unknown(types: Seq<Ty>, ids: Seq<Text>, i: nat, k: int)
    requires
        i <= k <= types.len(),
        forall|j: int| i <= j < k ==> !((#[trigger] types[j]) is Unknown),
        k < types.len() ==> types[k] is Unknown,
    ensures
        meaning::first_unknown(types, ids, i) == if k < types.len() {
            Some(ids[k])
        } else {
            None
        },
    decreases k - i,
{
    if i < k {
        lemma_first_unknown(types, ids, i + 1, k);
    }
}

/// Where there is one, there is a first.
proof fn lemma_some_unknown(types: Seq<Ty>, i: int) -> (k: int)
    requires
        0 <= i <= types.len(),
    ensures
        i <= k <= types.len(),
        forall|j: int| i <= j < k ==> !((#[trigger] types[j]) is Unknown),
        k < types.len() ==> types[k] is Unknown,
    decreases types.len() - i,
{
    if i < types.len() && !(types[i] is Unknown) {
        lemma_some_unknown(types, i + 1)
    } else {
        i
    }
}

/// [`lemma_extreme`] where the call is asked.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
#[verifier::rlimit(60)]
proof fn lemma_extreme_at(
    l: Lower<'_>,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
    t: Furthest,
    r: Val,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        name == "greatest"@ || name == "least"@,
        gives_each(l, t.given, args, stands),
        furthest(name, t),
        e.says == Says::Call(c),
        calls(e, name, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
        forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
            premises(w, t.body, t.held, at, kept, v) ==> stays_worth(w, r.term, at, v),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, e)),
        !(meaning::value(q, e) is List),
{
    hide(typed);
    hide(gives_expr);
    hide(covered);
    hide(steady);
    hide(agrees_union);
    hide(agrees_slice);
    hide(agrees_sort);
    hide(meaning::value);
    hide(meaning::type_of);
    assert(has_code(c.name@));
    lemma_listed_call(q, stands.choosing, e, c);
    let values = values_of(q, c);
    let n = c.args@.len();
    assert forall|i: int| 0 <= i < t.given.len() implies plainly(
        (#[trigger] t.given[i]).term.formal(),
    ) && stays_worth(w, t.given[i].term, at, values[i]) && t.given[i].ty == meaning::type_of(
        q.cols,
        c.args@[i],
    ) && !written_only(c.args@[i]) && (t.given[i].ty is Unknown ==> mapping_of(t.given[i])
        == meaning::mapping_id(q, c.args@[i])) by {
        assert(c.args@[i] == args[i]);
        assert(gives_expr(l, t.given[i], args[i], stands));
        lemma_argument(l, l, t.given[i], e, c, i, stands, q, w, at);
        lemma_mapped(q, t.given[i], c.args@[i]);
    }
    let types = meaning::argument_types(q, c);
    let ids = meaning::argument_ids(q, c);
    assert forall|i: int| 0 <= i < n implies #[trigger] types[i] == t.given[i].ty && ids[i]
        == meaning::mapping_id(q, c.args@[i]) by {
        assert(!written_only(c.args@[i]));
        lemma_written_at(c, i);
    }
    lemma_extreme_meant(q, e, c);
    let got = meaning::value(q, e);
    let first = lemma_some_unknown(types, 0);
    lemma_first_unknown(types, ids, 0, first);
    let fixed = exists|i: int|
        0 <= i < types.len() && ((#[trigger] types[i]) is Ip || types[i] is Version);
    let open_takes = first < types.len() && second(q.env, ids[first]);
    let boxes = fixed || open_takes;
    assert(agrees_furthest(q, c));
    assert(boxes == meaning_boxes(q, c)) by {
        lemma_boxes(q, c, types, ids, first);
    }
    let answered = meaning::call_box(q, c, values);
    let items = meaning::all_values(values);
    let greatest = c.name@ == "greatest"@;
    assert(greatest == (name != "least"@));
    let present_all = forall|i: int| 0 <= i < n ==> there(#[trigger] values[i]);
    let missing = exists|i: int| 0 <= i < values.len() && !there(#[trigger] values[i]);
    assert(missing == !present_all);
    let best = extreme(items, greatest);
    assert(got == if !present_all {
        Value::Missing
    } else if boxes {
        answered
    } else {
        best
    });
    // What the lowering takes.
    let takes_box = match t.how {
        Rank::Own => false,
        Rank::Other => true,
        Rank::Open(why) => second(w.env, why.name()),
    };
    assert(takes_box == boxes) by {
        match t.how {
            Rank::Own => {
                assert forall|i: int| 0 <= i < types.len() implies !((#[trigger] types[i]) is Ip)
                    && !(types[i] is Version) && !(types[i] is Unknown) by {
                    assert(own_order(t.given[i].ty));
                }
            },
            Rank::Other => {
                let k = choose|k: int| #[trigger]
                    first_other(t.given, k) && (t.given[k].ty is Ip || t.given[k].ty is Version);
                assert(types[k] == t.given[k].ty);
            },
            Rank::Open(why) => {
                let k = choose|k: int| #[trigger]
                    first_other(t.given, k) && t.given[k].ty is Unknown && why.name() == mapping_of(
                        t.given[k],
                    );
                assert(types[k] == t.given[k].ty);
                assert forall|j: int| 0 <= j < k implies !((#[trigger] types[j]) is Unknown) by {
                    assert(own_order(t.given[j].ty));
                }
                assert(first == k);
                assert(why.name() == ids[k]);
                if fixed && !second(q.env, ids[k]) {
                    let j = choose|j: int|
                        0 <= j < types.len() && ((#[trigger] types[j]) is Ip
                            || types[j] is Version);
                    if j < k {
                        assert(own_order(t.given[j].ty));
                    }
                    assert(k < j);
                }
            },
        }
    }
    assert(boxes ==> present_all && !(answered is List));
    if !boxes && present_all && items.len() > 0 {
        lemma_pick(items, greatest);
        let ordered = sorted(items, by_keys());
        assert(items.contains(ordered[0]));
        assert(items.contains(ordered[items.len() - 1]));
        assert(!(best is List));
    }
    assert(!boxes && present_all ==> !(best is List));
    assert forall|here: Scope|
        #![trigger elsewhere(here, at)]
        elsewhere(here, at) && (forall|i: int|
            0 <= i < t.given.len() ==> worth(
                w,
                (#[trigger] t.now[i]).term,
                here,
                values[i],
            )) implies worth(w, t.body, here, got) by {
        assert forall|i: int| 0 <= i < n implies worth(w, #[trigger] t.parts[i], here, values[i])
            && worth(w, t.asked[i], here, values[i]) && plainly(t.asked[i].formal()) by {
            assert(worth(w, t.now[i].term, here, values[i]));
            assert(t.now[i].term.formal() == t.asked[i].formal());
        }
        if takes_box {
            let other = answer(w.env, shouted(name), values);
            lemma_upper_extreme(name);
            assert(other == answered);
            assert forall|x: means::Term| #[trigger] says_term(t.boxed.formal(), x) implies gives(
                w,
                x,
                here,
                other,
            ) by {
                lemma_asks_worth(w, x, shouted(name), t.asked, here, values);
            }
            assert(worth(w, t.boxed, here, got));
        } else {
            lemma_own_worth(w, name, t, here, values);
            assert(worth(w, t.own, here, got));
        }
        if let Rank::Open(why) = t.how {
            lemma_open_worth(w, t.body, why, t.own, t.boxed, here, got);
        }
    }
    assert forall|i: int| 0 <= i < t.given.len() implies plainly(
        (#[trigger] t.given[i]).term.formal(),
    ) && stays_worth(w, t.given[i].term, at, values[i]) by {}
    lemma_bound_worth(w, at, t.given, t.now, t.held, values, t.body, r.term, got);
}

/// The values of the arguments of a call.
pub(super) open spec fn values_of(q: Asked, c: Call) -> Seq<Value> {
    Seq::new(c.args@.len(), |i: int| meaning::value(q, c.args@[i]))
}

/// The open value that `rank` names is the one `meaning` does.
proof fn lemma_mapped(q: Asked, of: Val, e: Expr)
    requires
        shaped(q.cols, of, e),
    ensures
        of.ty is Unknown ==> mapping_of(of) == meaning::mapping_id(q, e),
{
}

/// Which of the two `meaning` takes, as [`agrees_furthest`] has it.
proof fn lemma_boxes(q: Asked, c: Call, types: Seq<Ty>, ids: Seq<Text>, first: int)
    requires
        types.len() == c.args@.len(),
        ids.len() == c.args@.len(),
        forall|i: int|
            0 <= i < c.args@.len() ==> #[trigger] types[i] == meaning::type_of(q.cols, c.args@[i])
                && ids[i] == meaning::mapping_id(q, c.args@[i]),
        0 <= first <= types.len(),
        forall|j: int| 0 <= j < first ==> !((#[trigger] types[j]) is Unknown),
        first < types.len() ==> types[first] is Unknown,
    ensures
        meaning_boxes(q, c) == ((exists|i: int|
            0 <= i < types.len() && ((#[trigger] types[i]) is Ip || types[i] is Version)) || (first
            < types.len() && second(q.env, ids[first]))),
{
    let fixed = exists|i: int|
        0 <= i < types.len() && ((#[trigger] types[i]) is Ip || types[i] is Version);
    if fixed {
        let i = choose|i: int|
            0 <= i < types.len() && ((#[trigger] types[i]) is Ip || types[i] is Version);
        assert(fixed_order(q, c, i));
    }
    if first < types.len() && second(q.env, ids[first]) {
        assert forall|j: int| 0 <= j < first implies !(meaning::type_of(
            q.cols,
            #[trigger] c.args@[j],
        ) is Unknown) by {
            assert(!(types[j] is Unknown));
        }
        assert(types[first] == meaning::type_of(q.cols, c.args@[first]));
        assert(opened_order(q, c, first));
    }
    if meaning_boxes(q, c) {
        if exists|i: int| #[trigger] fixed_order(q, c, i) {
            let i = choose|i: int| #[trigger] fixed_order(q, c, i);
            assert(types[i] == meaning::type_of(q.cols, c.args@[i]));
        } else {
            let i = choose|i: int| #[trigger] opened_order(q, c, i);
            assert(types[i] == meaning::type_of(q.cols, c.args@[i]));
            assert(i == first);
        }
    }
}

proof fn lemma_upper_extreme(name: Text)
    requires
        name == "greatest"@ || name == "least"@,
    ensures
        meaning::upper(name) == shouted(name),
{
    reveal_strlit("greatest");
    reveal_strlit("GREATEST");
    reveal_strlit("least");
    reveal_strlit("LEAST");
    assert(meaning::upper(name) =~= shouted(name));
}

/// What the lowering takes by the values' own order.
#[verifier::spinoff_prover]
proof fn lemma_own_worth(w: World, name: Text, t: Furthest, here: Scope, values: Seq<Value>)
    requires
        name == "greatest"@ || name == "least"@,
        furthest(name, t),
        values.len() == t.now.len(),
        forall|i: int|
            #![trigger t.parts[i]]
            0 <= i < values.len() ==> worth(w, t.parts[i], here, values[i]) && worth(
                w,
                t.now[i].term,
                here,
                values[i],
            ),
        (forall|i: int| 0 <= i < values.len() ==> there(#[trigger] values[i])) ==> picks_alike(
            meaning::all_values(values),
            name != "least"@,
        ),
    ensures
        worth(
            w,
            t.own,
            here,
            if forall|i: int| 0 <= i < values.len() ==> there(#[trigger] values[i]) {
                extreme(meaning::all_values(values), name != "least"@)
            } else {
                Value::Missing
            },
        ),
{
    let n = values.len();
    let holds = forall|i: int| 0 <= i < n ==> there(#[trigger] values[i]);
    let best = extreme(meaning::all_values(values), name != "least"@);
    assert forall|p: means::Predicate| #[trigger] says(t.every.formal(), p) implies tells(
        w,
        p,
        here,
        holds,
    ) by {
        lemma_checks_tell(w, name, t, here, values, p);
    }
    if holds {
        lemma_picked_worth(w, name, t, here, values);
    }
    lemma_choose_one(w, t.own, t.every, t.picked, here, holds, best);
}

/// The values are all there where each is.
#[verifier::spinoff_prover]
proof fn lemma_checks_tell(
    w: World,
    name: Text,
    t: Furthest,
    here: Scope,
    values: Seq<Value>,
    p: means::Predicate,
)
    requires
        furthest(name, t),
        values.len() == t.now.len(),
        forall|i: int|
            #![trigger t.parts[i]]
            0 <= i < values.len() ==> worth(w, t.parts[i], here, values[i]) && worth(
                w,
                t.now[i].term,
                here,
                values[i],
            ),
        says(t.every.formal(), p),
    ensures
        tells(w, p, here, forall|i: int| 0 <= i < values.len() ==> there(#[trigger] values[i])),
{
    let n = values.len();
    let holds = forall|i: int| 0 <= i < n ==> there(#[trigger] values[i]);
    let hold = Seq::new(n, |i: int| there(values[i]));
    let ps = p->All_0;
    assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], here, hold[i]) by {
        assert(says(t.checks[i].formal(), ps[i]));
        assert(asks_there(t.checks[i], t.now[i].term));
        let x = ps[i]->Present_0;
        assert(worth(w, t.parts[i], here, values[i]));
        assert(worth(w, t.now[i].term, here, values[i]));
        lemma_present_tells(w, x, here, values[i]);
    }
    lemma_all_tells(w, ps, here, hold);
    assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == holds) by {
        if holds {
            assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
                assert(there(values[i]));
            }
        }
        if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
            assert forall|i: int| 0 <= i < n implies there(#[trigger] values[i]) by {
                assert(hold[i]);
            }
        }
    }
}

/// What the lowering sorts is the values of all the lists, in order.
#[verifier::spinoff_prover]
proof fn lemma_sorted_worth(w: World, t: Furthest, here: Scope, values: Seq<Value>)
    requires
        t.parts.len() == values.len(),
        values.len() > 0,
        forall|i: int|
            #![trigger t.parts[i]]
            0 <= i < values.len() ==> worth(w, t.parts[i], here, values[i]),
        there(values[0]),
        forall|k: int|
            0 <= k < meaning::all_values(values).len() ==> !((#[trigger] meaning::all_values(
                values,
            )[k]) is Missing),
        made_call(t.all, means::Function::ListConcat, t.parts),
        made_call(t.sorted, means::Function::ListSort, seq![t.all]),
    ensures
        worth(w, t.sorted, here, Value::List(sorted(meaning::all_values(values), by_keys()))),
        meaning::all_values(values).len() > 0,
{
    hide(sorted);
    let items = meaning::all_values(values);
    let lists = values.map_values(|v: Value| listed(v));
    assert(there(values[0]));
    lemma_present(values[0]);
    assert(lists[0] == listed(values[0]));
    lemma_flatten_some(lists);
    assert(items == lists.flatten());
    lemma_present_all(items);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, means::Function::ListConcat, values, false, inner) == Ok::<Value, Stop>(
            Value::List(items),
        ) by {
        lemma_concat_call(w.env, values, inner);
    }
    assert forall|i: int| 0 <= i < t.parts.len() implies worth(
        w,
        #[trigger] t.parts[i],
        here,
        values[i],
    ) by {}
    lemma_call_worth(
        w,
        t.all,
        means::Function::ListConcat,
        t.parts,
        here,
        values,
        Value::List(items),
    );
    let ordered = sorted(items, by_keys());
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, means::Function::ListSort, seq![Value::List(items)], false, inner) == Ok::<
            Value,
            Stop,
        >(Value::List(ordered)) by {
        lemma_sort_call(w.env, Value::List(items), inner);
        assert((|a: Value, b: Value| keys(key(a), key(b))) =~= by_keys());
    }
    lemma_call_worth(
        w,
        t.sorted,
        means::Function::ListSort,
        seq![t.all],
        here,
        seq![Value::List(items)],
        Value::List(ordered),
    );
}

/// Where all are there, the first or the last of them in order is what
/// `meaning` takes.
#[verifier::spinoff_prover]
proof fn lemma_picked_worth(w: World, name: Text, t: Furthest, here: Scope, values: Seq<Value>)
    requires
        name == "greatest"@ || name == "least"@,
        furthest(name, t),
        values.len() == t.now.len(),
        forall|i: int|
            #![trigger t.parts[i]]
            0 <= i < values.len() ==> worth(w, t.parts[i], here, values[i]) && worth(
                w,
                t.now[i].term,
                here,
                values[i],
            ),
        forall|i: int| 0 <= i < values.len() ==> there(#[trigger] values[i]),
        picks_alike(meaning::all_values(values), name != "least"@),
    ensures
        worth(w, t.picked, here, extreme(meaning::all_values(values), name != "least"@)),
{
    reveal_strlit("greatest");
    reveal_strlit("least");
    let greatest = name != "least"@;
    let n = values.len();
    let items = meaning::all_values(values);
    let best = extreme(items, greatest);
    lemma_sorted_worth(w, t, here, values);
    let ordered = sorted(items, by_keys());
    lemma_pick(items, greatest);
    let end: int = if greatest {
        -1
    } else {
        0
    };
    let taken = seq![Value::List(ordered), Value::Int(end)];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, means::Function::Get, taken, false, inner) == Ok::<Value, Stop>(best) by {
        lemma_end_call(w.env, ordered, end, inner);
    }
    assert(end == end_place(name));
    assert(worth(w, t.place, here, Value::Int(end_place(name))));
    lemma_call_worth(w, t.picked, means::Function::Get, seq![t.sorted, t.place], here, taken, best);
}

proof fn lemma_flatten_some<T>(of: Seq<Seq<T>>)
    requires
        of.len() > 0,
        of[0].len() > 0,
    ensures
        of.flatten().len() > 0,
{
    reveal_with_fuel(Seq::flatten, 2);
}

proof fn lemma_present_all(items: Seq<Value>)
    requires
        forall|k: int| 0 <= k < items.len() ==> !((#[trigger] items[k]) is Missing),
    ensures
        present(items) == items,
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        assert forall|k: int| 0 <= k < items.drop_last().len() implies !((
        #[trigger] items.drop_last()[k]) is Missing) by {
            assert(items.drop_last()[k] == items[k]);
        }
        lemma_present_all(items.drop_last());
        assert(!(items.last() is Missing));
        assert(items.drop_last().push(items.last()) =~= items);
    }
}

/// The order that `list_sort` goes by.
pub(super) open spec fn by_keys() -> spec_fn(Value, Value) -> Order {
    |a: Value, b: Value| keys(key(a), key(b))
}

/// Whether a value does not come after another.
pub(super) open spec fn not_after(a: Value, b: Value) -> bool {
    !(keys(key(a), key(b)) is After)
}

pub(super) proof fn lemma_not_after_on(a: Value, b: Value, c: Value)
    requires
        not_after(a, b),
        not_after(b, c),
    ensures
        not_after(a, c),
{
    lemma_key_chain(key(a), key(b), key(c));
}

/// Whether a sort and `meaning` take the same of these: the first of those tied
/// is the last where the greatest is taken.
pub(super) open spec fn picks_alike(items: Seq<Value>, greatest: bool) -> bool {
    &&& forall|k: int|
        0 <= k < items.len() ==> !((#[trigger] items[k]) is Missing) && !(items[k] is List)
    &&& greatest ==> forall|a: int, b: int|
        0 <= a < items.len() && 0 <= b < items.len() && key(#[trigger] items[a]) == key(
            #[trigger] items[b],
        ) ==> items[a] == items[b]
}

/// The first of the sorted is the least, the first of those tied, and the last
/// is the greatest where those tied are one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_pick(items: Seq<Value>, greatest: bool)
    requires
        items.len() > 0,
    ensures
        sorted(items, by_keys()).len() == items.len(),
        forall|i: int|
            0 <= i < items.len() ==> items.contains(#[trigger] sorted(items, by_keys())[i]),
        forall|i: int|
            0 <= i < items.len() ==> not_after(
                sorted(items, by_keys())[0],
                #[trigger] sorted(items, by_keys())[i],
            ),
        forall|i: int|
            0 <= i < items.len() ==> not_after(
                #[trigger] sorted(items, by_keys())[i],
                sorted(items, by_keys()).last(),
            ),
        sorted(items, by_keys())[0] == extreme(items, false),
        (forall|a: int, b: int|
            0 <= a < items.len() && 0 <= b < items.len() && key(#[trigger] items[a]) == key(
                #[trigger] items[b],
            ) ==> items[a] == items[b]) ==> sorted(items, by_keys()).last() == extreme(items, true),
    decreases items.len(),
{
    let by = by_keys();
    let x = items.last();
    let before = items.drop_last();
    let prev = sorted(before, by);
    let out = sorted(items, by);
    assert(out == placed(prev, x, by));
    lemma_keys(key(x), key(x));
    assert(not_after(x, x));
    if before.len() == 0 {
        assert(prev =~= Seq::empty());
        assert(out =~= seq![x]);
        assert(items.contains(items[0]));
    } else {
        lemma_pick(before, greatest);
        lemma_placed_slot(prev, x, by);
        let k = slot(prev, x, by);
        let n = prev.len() as int;
        assert(out == prev.insert(k, x));
        assert forall|i: int| 0 <= i < items.len() implies items.contains(#[trigger] out[i]) by {
            if i == k {
                assert(items[items.len() - 1] == out[i]);
            } else {
                let j = if i < k {
                    i
                } else {
                    i - 1
                };
                assert(out[i] == prev[j]);
                assert(before.contains(prev[j]));
                let m = choose|m: int| 0 <= m < before.len() && before[m] == prev[j];
                assert(items[m] == out[i]);
            }
        }
        // Those behind the slot come after the new one.
        assert forall|i: int| k <= i < n implies not_after(x, #[trigger] prev[i]) by {
            assert(by(prev[i], x) is After);
            lemma_key_turn(key(prev[i]), key(x));
        }
        // The one before it does not.
        if k > 0 {
            assert(not_after(prev[k - 1], x));
        }
        assert(extreme(items, false) == if keys(key(x), key(extreme(before, false))) is Before {
            x
        } else {
            extreme(before, false)
        });
        if k == 0 {
            assert(out[0] == x);
            assert(by(prev[0], x) is After);
            lemma_key_turn(key(prev[0]), key(x));
            assert forall|i: int| 0 <= i < items.len() implies not_after(
                out[0],
                #[trigger] out[i],
            ) by {
                if i > 0 {
                    assert(out[i] == prev[i - 1]);
                }
            }
        } else {
            assert(out[0] == prev[0]);
            lemma_not_after_on(prev[0], prev[k - 1], x);
            lemma_key_turn(key(prev[0]), key(x));
            assert forall|i: int| 0 <= i < items.len() implies not_after(
                out[0],
                #[trigger] out[i],
            ) by {
                if i < k {
                    assert(out[i] == prev[i]);
                } else if i > k {
                    assert(out[i] == prev[i - 1]);
                }
            }
        }
        assert(extreme(items, true) == if keys(key(x), key(extreme(before, true))) is After {
            x
        } else {
            extreme(before, true)
        });
        if k < n {
            assert(out.last() == prev.last());
            assert(by(prev[n - 1], x) is After);
            assert(not_after(x, prev[n - 1]));
            lemma_key_turn(key(prev[n - 1]), key(x));
            assert forall|i: int| 0 <= i < items.len() implies not_after(
                #[trigger] out[i],
                out.last(),
            ) by {
                if i < k {
                    assert(out[i] == prev[i]);
                } else if i > k {
                    assert(out[i] == prev[i - 1]);
                }
            }
        } else {
            assert(out.last() == x);
            assert(not_after(prev.last(), x));
            assert forall|i: int| 0 <= i < items.len() implies not_after(
                #[trigger] out[i],
                out.last(),
            ) by {
                if i < n {
                    assert(out[i] == prev[i]);
                    lemma_not_after_on(prev[i], prev.last(), x);
                }
            }
            lemma_key_turn(key(prev.last()), key(x));
        }
        if forall|a: int, b: int|
            0 <= a < items.len() && 0 <= b < items.len() && key(#[trigger] items[a]) == key(
                #[trigger] items[b],
            ) ==> items[a] == items[b] {
            assert forall|a: int, b: int|
                0 <= a < before.len() && 0 <= b < before.len() && key(#[trigger] before[a]) == key(
                    #[trigger] before[b],
                ) implies before[a] == before[b] by {
                assert(before[a] == items[a] && before[b] == items[b]);
            }
            let best = extreme(before, true);
            assert(prev.last() == best);
            if k == n && keys(key(x), key(best)) is Tied {
                lemma_keys(key(x), key(best));
                assert(before.contains(prev[n - 1]));
                let m = choose|m: int| 0 <= m < before.len() && before[m] == best;
                assert(items[m] == best);
                assert(items[items.len() - 1] == x);
            }
        }
    }
}

/// The first or the last of a list that has some.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_end_call(
    e: Env,
    items: Seq<Value>,
    end: int,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        items.len() > 0,
        end == 0 || end == -1,
    ensures
        call(e, means::Function::Get, seq![Value::List(items), Value::Int(end)], false, inner)
            == Ok::<Value, Stop>(
            if end == 0 {
                items[0]
            } else {
                items.last()
            },
        ),
{
    let args = seq![Value::List(items), Value::Int(end)];
    assert(args[0] == Value::List(items) && args[1] == Value::Int(end));
    assert(!opentide_semantics::function::some_missing(args));
    lemma_call_as_read(e, means::Function::Get, args, inner);
    lemma_function_get(e, args, inner);
    lemma_whole_int(end);
}

} // verus!
