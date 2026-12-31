//! A list of one value and that value are the same to a row that reads its first
//! arguments as lists.
//!
//! A column with a list of one value is read as that value, where the meaning of a
//! language has the list. What is proved here is that a row which asks for such an
//! argument only where a list is read ([`reads_lists_at`], [`some_reads_lists`]) has
//! one value for both (`lemma_row_listed`, `lemma_row_truth_listed`).

use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_mir::{json, sized};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::saying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, all_of, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, over_elements, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{
    inner_of, lemma_call, lemma_const, lemma_element, lemma_pred, nth_term,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::alike::{
    holds_a_part, lemma_call_alike, lemma_call_ok, lemma_read_safe, safe, takes_part,
};
#[cfg(verus_keep_ghost)]
use super::node::{lemma_items, lemma_node, lemma_part, lemma_readers, lemma_referred, node_is};
#[cfg(verus_keep_ghost)]
use super::shape::{lemma_member_at, lemma_unspliced};
use super::tidy::{Shape, pred_shape_of, term_shape_of};
#[cfg(verus_keep_ghost)]
use super::{
    Spot, filled_items, filled_with, may_bind, pred_shape, reference, references, referred,
    row_pred, row_scope, row_term, row_truth, row_value, row_world, stays_truth, stays_worth,
    term_shape, tidy, tidy_at, tidy_test,
};
#[cfg(verus_keep_ghost)]
use crate::fill::{Given, Hole, filling, hole_of};
use crate::fill::{Hole as Asked, Template, hole};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Json, under};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term, last_in, last_under};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_json, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_each;

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether a value may stand for another where a list is read: it is that value, or
/// both have the same elements. A map is left out where `get` reads it, which takes a
/// name of a map and not of a list.
pub open spec fn reads_alike(gets: bool, a: Value, b: Value) -> bool {
    a == b || (listed(a) == listed(b) && !(a is Missing) && !(b is Missing) && (gets ==> !(a is Map)
        && !(b is Map)))
}

/// The argument a hole asks for.
pub open spec fn asked_for(t: formal::Json) -> int {
    match hole_of(t) {
        Some(Hole::Term(n)) => n as int,
        _ => 0,
    }
}

/// Whether a hole asks for one of the first `k` arguments.
pub open spec fn asks_first(t: formal::Json, k: nat) -> bool {
    hole_of(t) matches Some(Hole::Term(n)) && n < k
}

/// Whether a call reads the argument at a place as a list: all that `list_concat` has,
/// and the first of `size`, `list_sort` and, where it may, `get`.
pub open spec fn reads_a_list(t: formal::Json, i: int, gets: bool) -> bool {
    get(t, "call"@) matches Some(formal::Json::Str(name)) && (name == "list_concat"@ || (i == 0 && (
    name == "size"@ || name == "list_sort"@ || (gets && name == "get"@))))
}

/// Whether a term asks for its first `k` arguments only where a list is read. It is
/// nested at most `deep` calls deep, and made of calls, constants and elements.
pub open spec fn reads_lists_at(t: formal::Json, k: nat, gets: bool, deep: nat) -> bool
    decreases deep,
{
    match hole_of(t) {
        Some(Hole::Term(n)) => n >= k,
        Some(_) => false,
        None => match term_shape(t) {
            Some(Shape::Constant) | Some(Shape::Element) => true,
            Some(Shape::Call) => deep > 0 && !holds_a_part(t) && (get(t, "args"@) matches Some(
                formal::Json::List(items),
            ) && forall|i: int|
                0 <= i < items.len() ==> (asks_first(#[trigger] items[i], k) && reads_a_list(
                    t,
                    i,
                    gets,
                ) && (gets ==> items.len() > 1)) || reads_lists_at(
                    items[i],
                    k,
                    gets,
                    (deep - 1) as nat,
                )),
            _ => false,
        },
    }
}

/// The same of a test: `some` of such a list or term, with a comparison of such terms.
pub open spec fn some_reads_lists(t: formal::Json, k: nat, gets: bool, deep: nat) -> bool {
    &&& pred_shape(t) == Some(Shape::Some)
    &&& get(t, "some"@) matches Some(list) && (asks_first(list, k) || reads_lists_at(
        list,
        k,
        gets,
        deep,
    ))
    &&& get(t, "where"@) matches Some(body) && {
        &&& hole_of(body) is None
        &&& pred_shape(body) == Some(Shape::Test)
        &&& get(body, "test"@) matches Some(of) && reads_lists_at(of, k, gets, deep)
        &&& get(body, "values"@) matches Some(formal::Json::List(items)) && forall|i: int|
            0 <= i < items.len() ==> reads_lists_at(#[trigger] items[i], k, gets, deep)
    }
}

/// Two scopes that name the arguments, the first `k` of them by values that read alike
/// and the others by the same, and that have the same under each element bound.
pub open spec fn near(
    m: nat,
    k: nat,
    gets: bool,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
) -> bool {
    &&& forall|i: int|
        0 <= i < m ==> a.elements.contains_key(#[trigger] reference(i)) && b.elements.contains_key(
            reference(i),
        ) && reads_alike(gets, a.elements[reference(i)], b.elements[reference(i)]) && (i >= k
            ==> a.elements[reference(i)] == b.elements[reference(i)])
    &&& forall|name: Seq<char>| #[trigger]
        bound.contains(name) ==> may_bind(name) && a.elements.contains_key(name)
            && b.elements.contains_key(name) && a.elements[name] == b.elements[name]
}

/// What is shown of a term: it has one value in both, and stops nothing.
pub open spec fn same_in(w: World, x: means::Term, a: Scope, b: Scope) -> bool {
    term(w, x, a) == term(w, x, b) && term(w, x, a) is Ok
}

/// A constant and an element.
#[verifier::spinoff_prover]
proof fn lemma_leaf_same(
    w: World,
    t: formal::Json,
    m: nat,
    k: nat,
    gets: bool,
    bound: Seq<Seq<char>>,
    e: nat,
    a: Scope,
    b: Scope,
    x: means::Term,
)
    requires
        near(m, k, gets, a, b, bound),
        node_is(t, term_shape(t)->0, bound),
        term_shape(t) == Some(Shape::Constant) || term_shape(t) == Some(Shape::Element),
        form::term_form(readers(e), filled_with(t, references(m))) == Some(x),
    ensures
        same_in(w, x, a, b),
{
    broadcast use {lemma_const, lemma_element};

    let shape = term_shape(t)->0;
    lemma_node(t, shape, bound, references(m));
    letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "args" "do" "where"];
    reveal(form::term_form);
    if shape is Element {
        let name = get(t, "element"@)->0->Str_0;
        assert(bound.contains(name));
        assert(x == means::Term::Element(name));
    }
}

/// An argument that is asked for has a value in both.
proof fn lemma_reference_said(
    w: World,
    m: nat,
    k: nat,
    gets: bool,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    n: int,
    deep: nat,
    x: means::Term,
)
    requires
        near(m, k, gets, a, b, bound),
        0 <= n < m,
        (readers(deep).term)(referred(n)) == Some(x),
    ensures
        term(w, x, a) == Ok::<Value, Stop>(a.elements[reference(n)]),
        term(w, x, b) == Ok::<Value, Stop>(b.elements[reference(n)]),
{
    broadcast use lemma_element;

    lemma_readers(deep, referred(n));
    lemma_referred(readers((deep - 1) as nat), n);
}

/// Which function some calls are of.
#[verifier::spinoff_prover]
proof fn lemma_list_functions(
    r: form::Readers,
    j: formal::Json,
    f: means::Function,
    i: int,
    gets: bool,
)
    requires
        form::function_form(r, j) == Some(f),
        reads_a_list(j, i, gets),
    ensures
        f is ListConcat || (i == 0 && (f is Size || f is ListSort || (gets && f is Get))),
{
    hide(form::plain);
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split"
        "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor"
        "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff"
        "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list"
        "size" "list_distinct" "list_sort" "list_sum" "list_concat"];
    reveal(form::function_form);
    assert(forall|g: means::Function| #[trigger]
        form::plain(j, g) is Some ==> form::plain(j, g) == Some(g)) by {
        reveal(form::plain);
    }
}

/// The functions that read a list give the same of values that read alike.
#[verifier::spinoff_prover]
proof fn lemma_list_function(
    e: Env,
    f: means::Function,
    us: Seq<Value>,
    vs: Seq<Value>,
    gets: bool,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        us.len() == vs.len() > 0,
        reads_alike(gets, us[0], vs[0]),
        f is Size || f is ListSort || (gets && f is Get),
        forall|i: int| 1 <= i < us.len() ==> #[trigger] us[i] == vs[i],
        f is Get ==> us.len() > 1,
    ensures
        function(e, f, us, inner) == function(e, f, vs, inner),
{
    if us[0] == vs[0] {
        assert(us =~= vs);
    } else {
        assert(us[1] == vs[1] || us.len() == 1);
        reveal(function);
    }
}

/// The functions of lists give the same for values that read alike.
#[verifier::spinoff_prover]
proof fn lemma_list_call(
    e: Env,
    f: means::Function,
    us: Seq<Value>,
    vs: Seq<Value>,
    gets: bool,
    every: bool,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        us.len() == vs.len(),
        forall|i: int| 0 <= i < us.len() ==> reads_alike(gets, #[trigger] us[i], vs[i]),
        f is ListConcat || ((f is Size || f is ListSort || (gets && f is Get)) && forall|i: int|
            1 <= i < us.len() ==> #[trigger] us[i] == vs[i]),
        f is Get ==> us.len() > 1,
    ensures
        call(e, f, us, every, inner) == call(e, f, vs, every, inner),
{
    if f is ListConcat {
        assert(us.map_values(|v: Value| listed(v)) =~= vs.map_values(|v: Value| listed(v))) by {
            assert forall|i: int| 0 <= i < us.len() implies listed(us[i]) == listed(vs[i]) by {
                assert(reads_alike(gets, us[i], vs[i]));
            }
        }
        reveal(call);
    } else if us.len() > 0 {
        assert(reads_alike(gets, us[0], vs[0]));
        lemma_list_function(e, f, us, vs, gets, inner);
        assert(some_missing(us) == some_missing(vs)) by {
            if some_missing(us) {
                let i = choose|i: int| 0 <= i < us.len() && (#[trigger] us[i]) is Missing;
                assert(reads_alike(gets, us[i], vs[i]) && vs[i] is Missing);
            }
            if some_missing(vs) {
                let i = choose|i: int| 0 <= i < vs.len() && (#[trigger] vs[i]) is Missing;
                assert(reads_alike(gets, us[i], vs[i]) && us[i] is Missing);
            }
        }
        reveal(call);
    } else {
        assert(us =~= vs);
    }
}

/// A call whose arguments read alike where it reads lists, and are the same elsewhere.
#[verifier::spinoff_prover]
proof fn lemma_call_same(
    w: World,
    r: form::Readers,
    j: formal::Json,
    f: means::Function,
    xs: Seq<means::Term>,
    every: bool,
    gets: bool,
    loose: spec_fn(int) -> bool,
    a: Scope,
    b: Scope,
)
    requires
        form::function_form(r, j) == Some(f),
        safe(f),
        !takes_part(f),
        forall|i: int|
            #![trigger xs[i]]
            0 <= i < xs.len() ==> {
                let (one, other) = (
                    term(w, xs[i], a.part(i as nat)),
                    term(w, xs[i], b.part(i as nat)),
                );
                &&& one is Ok && other is Ok
                &&& reads_alike(gets, one->Ok_0, other->Ok_0)
                &&& loose(i) || one == other
                &&& loose(i) ==> reads_a_list(j, i, gets) && (gets ==> xs.len() > 1)
            },
    ensures
        same_in(w, means::Term::Call(f, xs, every), a, b),
{
    let (left, right) = (nth_term(w, xs, a), nth_term(w, xs, b));
    let n = xs.len();
    lemma_call(w, f, xs, every, a);
    lemma_call(w, f, xs, every, b);
    assert forall|i: int| 0 <= i < n implies (#[trigger] left(i)) is Ok by {
        assert(left(i) == term(w, xs[i], a.part(i as nat)));
    }
    assert forall|i: int| 0 <= i < n implies (#[trigger] right(i)) is Ok by {
        assert(right(i) == term(w, xs[i], b.part(i as nat)));
    }
    lemma_each(n, left);
    lemma_each(n, right);
    let us = each(n, left)->Ok_0;
    let vs = each(n, right)->Ok_0;
    assert forall|i: int| 0 <= i < n implies reads_alike(gets, #[trigger] us[i], vs[i]) && (loose(i)
        || us[i] == vs[i]) by {
        assert(left(i) == Ok::<Value, Stop>(us[i]));
        assert(right(i) == Ok::<Value, Stop>(vs[i]));
        assert(left(i) == term(w, xs[i], a.part(i as nat)));
        assert(right(i) == term(w, xs[i], b.part(i as nat)));
    }
    let h = inner_of(w, f, a.part(n));
    let g = inner_of(w, f, b.part(n));
    assert forall|i: int, x: Value| #[trigger] h(i, x) == g(i, x) && h(i, x) is Ok by {}
    lemma_call_alike(w.env, f, f, us, every, h, g);
    lemma_call_ok(w.env, f, us, every, h);
    if exists|i: int| 0 <= i < n && #[trigger] loose(i) {
        let i = choose|i: int| 0 <= i < n && #[trigger] loose(i);
        assert(term(w, xs[i], a.part(i as nat)) is Ok);
        lemma_list_functions(r, j, f, i, gets);
        if !(f is ListConcat) {
            assert forall|l: int| 1 <= l < n implies #[trigger] us[l] == vs[l] by {
                if loose(l) {
                    assert(term(w, xs[l], a.part(l as nat)) is Ok);
                    lemma_list_functions(r, j, f, l, gets);
                }
            }
        }
        lemma_list_call(w.env, f, us, vs, gets, every, g);
    } else {
        assert(us =~= vs);
    }
}

/// A list of terms without one that stands for the rest of the arguments is filled item
/// by item.
proof fn lemma_items_apart(
    l: formal::Json,
    k: nat,
    gets: bool,
    deep: nat,
    bound: Seq<Seq<char>>,
    of: Seq<formal::Json>,
)
    requires
        tidy_at(l, Spot::Terms, bound),
        l is List,
        forall|i: int|
            0 <= i < l->List_0.len() ==> asks_first(#[trigger] l->List_0[i], k) || reads_lists_at(
                l->List_0[i],
                k,
                gets,
                deep,
            ),
    ensures
        filled_with(l, of) == formal::Json::List(
            Seq::new(l->List_0.len(), |i: int| filled_with(l->List_0[i], of)),
        ),
        forall|i: int|
            0 <= i < l->List_0.len() ==> tidy_at(#[trigger] l->List_0[i], Spot::Term, bound),
{
    let items = l->List_0;
    lemma_items(l, bound, of);
    assert forall|i: int| 0 <= i < items.len() implies !(hole_of(#[trigger] items[i]) matches Some(
        Hole::Rest(_),
    )) by {}
    lemma_unspliced(l, items.len(), of);
}

/// A term that asks for lists where lists are read has one value for values that read
/// alike.
#[verifier::spinoff_prover]
proof fn lemma_term_same(
    w: World,
    t: formal::Json,
    m: nat,
    k: nat,
    gets: bool,
    deep: nat,
    bound: Seq<Seq<char>>,
    d: nat,
    a: Scope,
    b: Scope,
    x: means::Term,
)
    requires
        tidy_at(t, Spot::Term, bound),
        reads_lists_at(t, k, gets, deep),
        near(m, k, gets, a, b, bound),
        (readers(d).term)(filled_with(t, references(m))) == Some(x),
    ensures
        same_in(w, x, a, b),
    decreases deep,
{
    let refs = references(m);
    lemma_readers(d, filled_with(t, refs));
    let e = (d - 1) as nat;
    if hole_of(t) is Some {
        let n = asked_for(t);
        if n < m {
            lemma_reference_said(w, m, k, gets, a, b, bound, n as int, d, x);
        } else {
            assert(filled_with(t, refs) == formal::Json::Null);
            reveal(form::term_form);
            reveal(form::only);
            reveal(form::exactly);
        }
    } else {
        let shape = term_shape(t)->0;
        assert(node_is(t, shape, bound));
        if shape is Call {
            let j = filled_with(t, refs);
            lemma_node(t, shape, bound, refs);
            letters!["call" "args" "lists" "do" "where" "origin" "on_fail" "field" "const"];
            let (f, xs, every) = (x->Call_0, x->Call_1, x->Call_2);
            assert(x is Call && form::function_form(readers(e), j) == Some(f) && all_of(
                filled_with(get(t, "args"@)->0, refs),
                readers(e).term,
            ) == Some(xs)) by {
                reveal(form::term_form);
            }
            let list = get(t, "args"@)->0;
            let items = list->List_0;
            lemma_part(t, shape, bound, "args"@);
            lemma_items_apart(list, k, gets, (deep - 1) as nat, bound, refs);
            assert(get(j, "on_fail"@) is None);
            lemma_read_safe(readers(e), j, f);
            let loose = |i: int|
                asks_first(items[i], k) && !reads_lists_at(items[i], k, gets, (deep - 1) as nat);
            assert forall|i: int| #![trigger xs[i]] 0 <= i < xs.len() implies {
                let (one, other) = (
                    term(w, xs[i], a.part(i as nat)),
                    term(w, xs[i], b.part(i as nat)),
                );
                &&& one is Ok && other is Ok
                &&& reads_alike(gets, one->Ok_0, other->Ok_0)
                &&& loose(i) || one == other
                &&& loose(i) ==> reads_a_list(j, i, gets) && (gets ==> xs.len() > 1)
            } by {
                let filled = filled_with(items[i], refs);
                assert((readers(e).term)(filled) == Some(xs[i]));
                assert(near(m, k, gets, a.part(i as nat), b.part(i as nat), bound));
                if loose(i) {
                    let n = asked_for(items[i]);
                    if n < m {
                        lemma_reference_said(
                            w,
                            m,
                            k,
                            gets,
                            a.part(i as nat),
                            b.part(i as nat),
                            bound,
                            n as int,
                            e,
                            xs[i],
                        );
                    } else {
                        assert(filled == formal::Json::Null);
                        lemma_readers(e, filled);
                        reveal(form::term_form);
                        reveal(form::only);
                        reveal(form::exactly);
                    }
                } else {
                    lemma_term_same(
                        w,
                        items[i],
                        m,
                        k,
                        gets,
                        (deep - 1) as nat,
                        bound,
                        e,
                        a.part(i as nat),
                        b.part(i as nat),
                        xs[i],
                    );
                }
            }
            lemma_call_same(w, readers(e), j, f, xs, every, gets, loose, a, b);
        } else {
            lemma_leaf_same(w, t, m, k, gets, bound, e, a, b, x);
        }
    }
}

/// A comparison of such terms.
#[verifier::spinoff_prover]
proof fn lemma_test_same(
    w: World,
    t: formal::Json,
    m: nat,
    k: nat,
    gets: bool,
    deep: nat,
    bound: Seq<Seq<char>>,
    d: nat,
    a: Scope,
    b: Scope,
    p: means::Predicate,
)
    requires
        tidy_at(t, Spot::Pred, bound),
        hole_of(t) is None,
        pred_shape(t) == Some(Shape::Test),
        get(t, "test"@) matches Some(of) && reads_lists_at(of, k, gets, deep),
        get(t, "values"@) matches Some(formal::Json::List(items)) && forall|i: int|
            0 <= i < items.len() ==> reads_lists_at(#[trigger] items[i], k, gets, deep),
        near(m, k, gets, a, b, bound),
        (readers(d).predicate)(filled_with(t, references(m))) == Some(p),
    ensures
        pred(w, p, a) == pred(w, p, b),
{
    let refs = references(m);
    let j = filled_with(t, refs);
    lemma_readers(d, j);
    let e = (d - 1) as nat;
    let shape = Shape::Test;
    assert(node_is(t, shape, bound));
    lemma_node(t, shape, bound, refs);
    letters!["test" "values" "do" "where"];
    lemma_part(t, shape, bound, "test"@);
    lemma_part(t, shape, bound, "values"@);
    let (of, list) = (get(t, "test"@)->0, get(t, "values"@)->0);
    let items = list->List_0;
    assert(p is Test && form::test_form(readers(e), j) == Some(p->Test_0)) by {
        reveal(form::predicate_form);
    }
    let q = p->Test_0;
    assert((readers(e).term)(filled_with(of, refs)) == Some(q.test) && all_of(
        filled_with(list, refs),
        readers(e).term,
    ) == Some(q.values)) by {
        reveal(form::test_form);
    }
    lemma_items_apart(list, k, gets, deep, bound, refs);
    assert(near(m, k, gets, a.part(0), b.part(0), bound));
    lemma_term_same(w, of, m, k, gets, deep, bound, e, a.part(0), b.part(0), q.test);
    let (left, right) = (nth_term(w, q.values, a.part(1)), nth_term(w, q.values, b.part(1)));
    assert forall|i: int| 0 <= i < q.values.len() implies #[trigger] left(i) == right(i) by {
        let (here, there) = (a.part(1).part(i as nat), b.part(1).part(i as nat));
        assert((readers(e).term)(filled_with(items[i], refs)) == Some(q.values[i]));
        assert(near(m, k, gets, here, there, bound));
        lemma_term_same(w, items[i], m, k, gets, deep, bound, e, here, there, q.values[i]);
    }
    each_same(q.values.len(), left, right);
    lemma_pred(w, p, a);
    lemma_pred(w, p, b);
}

/// `some` of a list that reads alike.
#[verifier::spinoff_prover]
proof fn lemma_some_same(
    w: World,
    t: formal::Json,
    m: nat,
    k: nat,
    gets: bool,
    deep: nat,
    d: nat,
    a: Scope,
    b: Scope,
    p: means::Predicate,
)
    requires
        tidy_at(t, Spot::Pred, Seq::empty()),
        hole_of(t) is None,
        some_reads_lists(t, k, gets, deep),
        near(m, k, gets, a, b, Seq::empty()),
        (readers(d).predicate)(filled_with(t, references(m))) == Some(p),
    ensures
        pred(w, p, a) == pred(w, p, b),
{
    let refs = references(m);
    let bound = Seq::<Seq<char>>::empty();
    let j = filled_with(t, refs);
    lemma_readers(d, j);
    let e = (d - 1) as nat;
    let shape = Shape::Some;
    assert(node_is(t, shape, bound));
    lemma_node(t, shape, bound, refs);
    letters!["some" "every" "where" "as" "do"];
    lemma_part(t, shape, bound, "some"@);
    lemma_part(t, shape, bound, "where"@);
    let (list, body) = (get(t, "some"@)->0, get(t, "where"@)->0);
    let name = get(t, "as"@)->0->Str_0;
    assert(p is Some && p->Some_1 == name && get(t, "as"@) == Some(formal::Json::Str(name)) && (
    readers(e).term)(filled_with(list, refs)) == Some(p->Some_0) && (readers(e).predicate)(
        filled_with(body, refs),
    ) == Some(*p->Some_2)) by {
        reveal(form::predicate_form);
    }
    assert(may_bind(name));
    let (x, q) = (p->Some_0, *p->Some_2);
    let (here, there) = (a.part(0), b.part(0));
    assert(near(m, k, gets, here, there, bound));
    if asks_first(list, k) {
        let n = asked_for(list);
        if n < m {
            lemma_reference_said(w, m, k, gets, here, there, bound, n as int, e, x);
        } else {
            assert(filled_with(list, refs) == formal::Json::Null);
            lemma_readers(e, formal::Json::Null);
            reveal(form::term_form);
            reveal(form::only);
            reveal(form::exactly);
        }
    } else {
        lemma_term_same(w, list, m, k, gets, deep, bound, e, here, there, x);
    }
    let (u, v) = (term(w, x, here)->Ok_0, term(w, x, there)->Ok_0);
    assert(reads_alike(gets, u, v));
    lemma_pred(w, p, a);
    lemma_pred(w, p, b);
    assert(over_elements(Ok(u), name, saying(w, q), a) == over_elements(
        Ok(v),
        name,
        saying(w, q),
        b,
    )) by {
        reveal(over_elements);
        let items = listed(u);
        let left = |i: int| saying(w, q)(a.part(1).element(i as nat, name, items[i]));
        let right = |i: int| saying(w, q)(b.part(1).element(i as nat, name, items[i]));
        assert forall|i: int| 0 <= i < items.len() implies #[trigger] left(i) == right(i) by {
            let one = a.part(1).element(i as nat, name, items[i]);
            let other = b.part(1).element(i as nat, name, items[i]);
            let inner = bound.push(name);
            assert(near(m, k, gets, one, other, inner)) by {
                assert forall|n: int| 0 <= n < m implies #[trigger] reference(n) != name by {
                    assert(reference(n)[0] == '\0');
                }
            }
            lemma_test_same(w, body, m, k, gets, deep, inner, e, one, other, q);
        }
        each_same(items.len(), left, right);
        assert(each(items.len(), left) == each(
            items.len(),
            |i: int| saying(w, q)(a.part(1).element(i as nat, name, items[i])),
        ));
    }
}

/// Values that read alike, the first `k` of them, and the same behind them.
pub open spec fn all_alike(k: nat, gets: bool, read: Seq<Value>, said: Seq<Value>) -> bool {
    &&& read.len() == said.len()
    &&& forall|i: int|
        0 <= i < read.len() ==> reads_alike(gets, #[trigger] read[i], said[i]) && (i >= k
            ==> read[i] == said[i])
}

/// The scopes of a row that name such values.
proof fn lemma_near(k: nat, gets: bool, read: Seq<Value>, said: Seq<Value>)
    requires
        all_alike(k, gets, read, said),
    ensures
        near(read.len(), k, gets, row_scope(read), row_scope(said), Seq::empty()),
{
    super::lemma_row_named(read);
    super::lemma_row_named(said);
    assert forall|i: int| 0 <= i < read.len() implies row_scope(read).elements.contains_key(
        #[trigger] reference(i),
    ) && row_scope(said).elements.contains_key(reference(i)) && reads_alike(
        gets,
        row_scope(read).elements[reference(i)],
        row_scope(said).elements[reference(i)],
    ) && (i >= k ==> row_scope(read).elements[reference(i)] == row_scope(said).elements[reference(
        i,
    )]) by {
        assert(reads_alike(gets, read[i], said[i]));
    }
}

/// [`super::lemma_row_worth`] of a row that reads its first arguments as lists: it is
/// worth what it gives of lists, where the terms are worth what these lists are read as.
pub proof fn lemma_row_listed(
    w: World,
    t: formal::Json,
    given: Seq<Given>,
    at: Scope,
    k: nat,
    gets: bool,
    deep: nat,
    read: Seq<Value>,
    said: Seq<Value>,
    r: Term,
)
    requires
        admits(w.module, w.env),
        tidy(t),
        reads_lists_at(t, k, gets, deep),
        all_alike(k, gets, read, said),
        given.len() == read.len(),
        forall|i: int|
            0 <= i < read.len() ==> plainly((#[trigger] given[i]).term.formal()) && stays_worth(
                w,
                given[i].term,
                at,
                read[i],
            ),
        r.formal() == filling(t, given),
    ensures
        stays_worth(w, r, at, row_value(w.env, w.module.tokenizers, w.run.now, t, said)),
{
    super::lemma_row_worth(w, t, given, at, read, r);
    if exists|x: means::Term| #[trigger] says_term(r.formal(), x) {
        super::lemma_row_read(w, t, given, at, read, r);
        let named = filled_with(t, references(read.len()));
        let x = row_term(t, read.len());
        reveal(says_term);
        let d = choose|d: nat| (#[trigger] readers(d).term)(named) == Some(x);
        lemma_near(k, gets, read, said);
        let own = row_world(w.env, w.module.tokenizers, w.run.now);
        lemma_term_same(
            own,
            t,
            read.len(),
            k,
            gets,
            deep,
            Seq::empty(),
            d,
            row_scope(read),
            row_scope(said),
            x,
        );
    } else {
        assert forall|here: Scope| #[trigger] super::elsewhere(here, at) implies crate::told::worth(
            w,
            r,
            here,
            row_value(w.env, w.module.tokenizers, w.run.now, t, said),
        ) by {}
    }
}

/// The same of a row that is a test.
pub proof fn lemma_row_truth_listed(
    w: World,
    t: formal::Json,
    given: Seq<Given>,
    at: Scope,
    k: nat,
    gets: bool,
    deep: nat,
    read: Seq<Value>,
    said: Seq<Value>,
    p: Predicate,
)
    requires
        admits(w.module, w.env),
        tidy_test(t),
        some_reads_lists(t, k, gets, deep),
        all_alike(k, gets, read, said),
        given.len() == read.len(),
        forall|i: int|
            0 <= i < read.len() ==> plainly((#[trigger] given[i]).term.formal()) && stays_worth(
                w,
                given[i].term,
                at,
                read[i],
            ),
        p.formal() == filling(t, given),
    ensures
        stays_truth(w, p, at, row_truth(w.env, w.module.tokenizers, w.run.now, t, said)),
{
    super::lemma_row_truth(w, t, given, at, read, p);
    if exists|x: means::Predicate| #[trigger] says(p.formal(), x) {
        super::lemma_row_truth_read(w, t, given, at, read, p);
        let named = filled_with(t, references(read.len()));
        let x = row_pred(t, read.len());
        reveal(says);
        let d = choose|d: nat| (#[trigger] readers(d).predicate)(named) == Some(x);
        lemma_near(k, gets, read, said);
        let own = row_world(w.env, w.module.tokenizers, w.run.now);
        lemma_some_same(own, t, read.len(), k, gets, deep, d, row_scope(read), row_scope(said), x);
    } else {
        assert forall|here: Scope| #[trigger]
            super::elsewhere(here, at) implies crate::told::exact::may_be(
            w,
            p,
            here,
            crate::told::exact::only(row_truth(w.env, w.module.tokenizers, w.run.now, t, said)),
        ) by {}
    }
}

/// The last member with a name is as sized as the others.
proof fn lemma_sized_last(of: Seq<(String, Json)>, key: Seq<char>)
    requires
        forall|i: int| 0 <= i < of.len() ==> sized((#[trigger] of[i]).1),
    ensures
        last_in(of, key) matches Some(v) ==> sized(v),
    decreases of.len(),
{
    if of.len() > 0 && of.last().0@ != key {
        assert forall|i: int| 0 <= i < of.len() - 1 implies sized(
            (#[trigger] of.drop_last()[i]).1,
        ) by {
            assert(of.drop_last()[i] == of[i]);
        }
        lemma_sized_last(of.drop_last(), key);
    }
}

/// So is what is under a key.
proof fn lemma_sized_under(of: Json, key: Seq<char>)
    requires
        sized(of),
    ensures
        last_under(of, key) matches Some(v) ==> sized(v),
{
    match of.kind {
        Is::Object(members) => lemma_sized_last(members@, key),
        _ => {},
    }
}

} // verus!
/// [`asks_first`] of a value.
#[verus_spec(r =>
    requires
        sized(*t),
    ensures
        r == asks_first(json(*t), k as nat),
)]
fn is_first(t: &Json, k: usize) -> bool {
    matches!(hole(t), Some(Asked::Term(n)) if n < k)
}

/// The text a call has as its function's name, where it has one.
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> get(json(*t), "call"@) == Some(formal::Json::Str(name@)),
        r is None ==> !(get(json(*t), "call"@) matches Some(formal::Json::Str(_))),
)]
fn called(t: &Json) -> Option<&str> {
    match under(t, "call") {
        Some(v) => {
            proof! { lemma_json(*v); }
            match &v.kind {
                Is::Str(name) => Some(name.as_str()),
                _ => None,
            }
        }
        None => None,
    }
}

/// [`reads_lists_at`] of a value.
#[verus_spec(r =>
    requires
        sized(*t),
    ensures
        r == reads_lists_at(json(*t), k as nat, gets, deep as nat),
    decreases deep,
)]
fn has_lists_at(t: &Json, k: usize, gets: bool, deep: usize) -> bool {
    match hole(t) {
        Some(Asked::Term(n)) => return n >= k,
        Some(_) => return false,
        None => {}
    }
    match term_shape_of(t) {
        Some(Shape::Constant | Shape::Element) => return true,
        Some(Shape::Call) => {}
        _ => return false,
    }
    if deep == 0 {
        return false;
    }
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::manual_unwrap_or_default,
            reason = "Verus has no contract of it"
        )
    )]
    let name = match called(t) {
        Some(name) => name,
        None => "",
    };
    proof! { letters!["" "list_map" "list_filter" "bin"]; }
    if name == "list_map" || name == "list_filter" || name == "bin" {
        return false;
    }
    let Some(args) = under(t, "args") else {
        return false;
    };
    proof! {
        lemma_json(*args);
        lemma_sized_under(*t, "args"@);
    }
    let Is::List(items) = &args.kind else {
        return false;
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            sized(*args),
            args.kind == Is::List(*items),
            json(*args) is List,
            json(*args)->List_0.len() == items@.len(),
            forall|l: int| 0 <= l < items@.len() ==> #[trigger] json(*args)->List_0[l] == json(items@[l]),
            get(json(*t), "args"@) == Some(json(*args)),
            get(json(*t), "call"@) matches Some(formal::Json::Str(of)) ==> of == name@,
            !(get(json(*t), "call"@) matches Some(formal::Json::Str(_))) ==> name@ == ""@,
            hole_of(json(*t)) is None,
            term_shape(json(*t)) == Some(Shape::Call),
            deep > 0,
            !holds_a_part(json(*t)),
            i <= items@.len(),
            forall|l: int| 0 <= l < i ==> (asks_first(#[trigger] json(*args)->List_0[l], k as nat) && reads_a_list(json(*t), l, gets)
                && (gets ==> items@.len() > 1)) || reads_lists_at(json(*args)->List_0[l], k as nat, gets, (deep - 1) as nat),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        proof! {
            letters!["" "list_concat" "size" "list_sort" "get"];
            assert(json(*args)->List_0[i as int] == json(items@[i as int]));
        }
        let list = name == "list_concat"
            || (i == 0 && (name == "size" || name == "list_sort" || (gets && name == "get")));
        let loose = is_first(&items[i], k) && list && (!gets || items.len() > 1);
        if !loose && !has_lists_at(&items[i], k, gets, deep - 1) {
            return false;
        }
        i += 1;
    }
    true
}

/// How many calls deep a row is read by [`has_lists`] and [`some_has_lists`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DEEP: usize = 8;

/// Whether a row that is a term asks for its first `k` arguments only where a list is
/// read ([`reads_lists_at`]).
#[must_use]
#[verus_spec(r =>
    ensures
        r == reads_lists_at(template.formal(), k as nat, gets, DEEP as nat),
)]
pub fn has_lists(template: &Template, k: usize, gets: bool) -> bool {
    has_lists_at(template.as_json(), k, gets, DEEP)
}

/// The same of a row that is a test ([`some_reads_lists`]).
#[must_use]
#[verus_spec(r =>
    ensures
        r ==> some_reads_lists(template.formal(), k as nat, gets, DEEP as nat),
)]
pub fn some_has_lists(template: &Template, k: usize, gets: bool) -> bool {
    let t = template.as_json();
    if !matches!(pred_shape_of(t), Some(Shape::Some)) {
        return false;
    }
    let (Some(list), Some(body)) = (under(t, "some"), under(t, "where")) else {
        return false;
    };
    proof! {
        lemma_sized_under(*t, "some"@);
        lemma_sized_under(*t, "where"@);
    }
    if !is_first(list, k) && !has_lists_at(list, k, gets, DEEP) {
        return false;
    }
    if hole(body).is_some() || !matches!(pred_shape_of(body), Some(Shape::Test)) {
        return false;
    }
    let (Some(of), Some(values)) = (under(body, "test"), under(body, "values")) else {
        return false;
    };
    proof! {
        lemma_sized_under(*body, "test"@);
        lemma_sized_under(*body, "values"@);
        lemma_json(*values);
    }
    let Is::List(items) = &values.kind else {
        return false;
    };
    if !has_lists_at(of, k, gets, DEEP) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            sized(*values),
            values.kind == Is::List(*items),
            json(*values) is List,
            json(*values)->List_0.len() == items@.len(),
            forall|l: int| 0 <= l < items@.len() ==> #[trigger] json(*values)->List_0[l] == json(items@[l]),
            i <= items@.len(),
            forall|l: int| 0 <= l < i ==> reads_lists_at(#[trigger] json(*values)->List_0[l], k as nat, gets, DEEP as nat),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        proof! { assert(json(*values)->List_0[i as int] == json(items@[i as int])); }
        if !has_lists_at(&items[i], k, gets, DEEP) {
            return false;
        }
        i += 1;
    }
    true
}
