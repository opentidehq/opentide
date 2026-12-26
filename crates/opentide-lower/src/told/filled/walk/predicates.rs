//! The predicates of a tidy template.

use vstd::prelude::*;

use super::*;

verus! {

/// `all` and `any`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_connective(
    h: Case,
    t: formal::Json,
    shape: Shape,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    q: means::Predicate,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, shape, bound),
        pred_shape(t) == Some(shape),
        shape is All || shape is Any,
        form::predicate_form(readers(e), filled_with(t, h.of)) == Some(q),
    ensures
        said_at(h, t, e, a, b, q),
    decreases parts(t), 2nat,
{
    let refs = references(h.args.len());
    let fx = named(h, t);
    lemma_node(t, shape, bound, h.of);
    lemma_node(t, shape, bound, refs);
    letters!["all" "any" "do" "where"];
    reveal(form::predicate_form);
    let key = if shape is All {
        "all"@
    } else {
        "any"@
    };
    let list = get(t, key)->0;
    lemma_part(t, shape, bound, key);
    lemma_pred_items(list, bound, h.of);
    lemma_pred_items(list, bound, refs);
    let items = list->List_0;
    let asked = filled_with(list, refs)->List_0;
    let filled = filled_with(list, h.of)->List_0;
    let ps = all_of(filled_with(list, h.of), readers(e).predicate)->0;
    assert(all_of(filled_with(list, h.of), readers(e).predicate) == Some(ps));
    assert(q == if shape is All {
        means::Predicate::All(ps)
    } else {
        means::Predicate::Any(ps)
    });
    assert forall|k: int| #![trigger items[k]] 0 <= k < items.len() implies holds_at(
        h,
        items[k],
        e,
        a.part(k as nat),
        b.part(k as nat),
        ps[k],
    ) by {
        assert(filled[k] == filled_with(items[k], h.of));
        assert((readers(e).predicate)(filled[k]) == Some(ps[k]));
        lemma_moved(h, a, b, bound, k as nat, k as nat);
        lemma_pred_filled(h, items[k], e, a.part(k as nat), b.part(k as nat), bound, ps[k]);
    }
    assert(all_of(filled_with(list, refs), readers(e).predicate) is Some) by {
        assert forall|k: int| 0 <= k < asked.len() implies (readers(e).predicate)(
            #[trigger] asked[k],
        ) is Some by {
            assert(items[k] == items[k]);
        }
    }
    let right = nth_pred(h.w, ps, b);
    assert forall|k: int| 0 <= k < ps.len() implies (#[trigger] right(k)) is Ok by {
        assert(items[k] == items[k]);
    }
    lemma_each(ps.len(), right);
    lemma_pred(h.w, q, b);
    assert forall|d: nat| (#[trigger] form::predicate_form(readers(d), fx)) is Some implies {
        let p = ((form::predicate_form(readers(d), fx)))->0;
        pred(h.row, p, a) == pred(h.w, q, b)
    } by {
        if let Some(p) = form::predicate_form(readers(d), fx) {
            let xs = all_of(filled_with(list, refs), readers(d).predicate)->0;
            assert(all_of(filled_with(list, refs), readers(d).predicate) == Some(xs));
            let left = nth_pred(h.row, xs, a);
            assert forall|k: int| 0 <= k < ps.len() implies #[trigger] left(k) == right(k) by {
                assert(items[k] == items[k]);
                assert((readers(d).predicate)(asked[k]) == Some(xs[k]));
            }
            each_same(ps.len(), left, right);
            lemma_pred(h.row, p, a);
        }
    }
}

/// `not` and `settle`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_of_one(
    h: Case,
    t: formal::Json,
    shape: Shape,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    q: means::Predicate,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, shape, bound),
        pred_shape(t) == Some(shape),
        shape is Not || shape is Settle,
        form::predicate_form(readers(e), filled_with(t, h.of)) == Some(q),
    ensures
        said_at(h, t, e, a, b, q),
    decreases parts(t), 2nat,
{
    let refs = references(h.args.len());
    let fx = named(h, t);
    lemma_node(t, shape, bound, h.of);
    lemma_node(t, shape, bound, refs);
    letters!["all" "any" "not" "settle" "do" "where"];
    reveal(form::predicate_form);
    let key = if shape is Not {
        "not"@
    } else {
        "settle"@
    };
    let child = get(t, key)->0;
    lemma_part(t, shape, bound, key);
    let inner = (readers(e).predicate)(filled_with(child, h.of))->0;
    assert(q == if shape is Not {
        means::Predicate::Not(Box::new(inner))
    } else {
        means::Predicate::Settle(Box::new(inner))
    });
    lemma_pred_filled(h, child, e, a, b, bound, inner);
    lemma_pred(h.w, q, b);
    assert forall|d: nat| (#[trigger] form::predicate_form(readers(d), fx)) is Some implies {
        let p = ((form::predicate_form(readers(d), fx)))->0;
        pred(h.row, p, a) == pred(h.w, q, b)
    } by {
        if let Some(p) = form::predicate_form(readers(d), fx) {
            let x = (readers(d).predicate)(named(h, child))->0;
            assert((readers(d).predicate)(named(h, child)) == Some(x));
            lemma_pred(h.row, p, a);
        }
    }
}

/// `lit`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_literal_pred(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    q: means::Predicate,
)
    requires
        node_is(t, Shape::Literal, bound),
        pred_shape(t) == Some(Shape::Literal),
        form::predicate_form(readers(e), filled_with(t, h.of)) == Some(q),
    ensures
        said_at(h, t, e, a, b, q),
{
    let refs = references(h.args.len());
    lemma_leaf(t, Shape::Literal, bound, h.of);
    lemma_leaf(t, Shape::Literal, bound, refs);
    reveal(form::predicate_form);
    lemma_pred(h.w, q, b);
    assert(form::predicate_form(readers(e), t) == Some(q));
    assert forall|d: nat|
        (#[trigger] form::predicate_form(readers(d), named(h, t))) is Some implies {
        let p = ((form::predicate_form(readers(d), named(h, t))))->0;
        pred(h.row, p, a) == pred(h.w, q, b)
    } by {
        if let Some(p) = form::predicate_form(readers(d), t) {
            assert(p == q);
            lemma_pred(h.row, p, a);
        }
    }
}

/// `present` and `truth`, a predicate of a term.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_of_term(
    h: Case,
    t: formal::Json,
    shape: Shape,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    q: means::Predicate,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, shape, bound),
        pred_shape(t) == Some(shape),
        shape is Present || shape is Truth,
        form::predicate_form(readers(e), filled_with(t, h.of)) == Some(q),
    ensures
        said_at(h, t, e, a, b, q),
    decreases parts(t), 2nat,
{
    let refs = references(h.args.len());
    let fx = named(h, t);
    lemma_node(t, shape, bound, h.of);
    lemma_node(t, shape, bound, refs);
    letters!["present" "truth" "empty_list" "do" "where"];
    reveal(form::predicate_form);
    let key = if shape is Present {
        "present"@
    } else {
        "truth"@
    };
    let child = get(t, key)->0;
    lemma_part(t, shape, bound, key);
    let inner = (readers(e).term)(filled_with(child, h.of))->0;
    assert(if shape is Present {
        q matches means::Predicate::Present(x, _) && x == inner
    } else {
        q == means::Predicate::Truth(inner)
    });
    lemma_term_filled(h, child, e, a, b, bound, inner);
    lemma_pred(h.w, q, b);
    assert forall|d: nat| (#[trigger] form::predicate_form(readers(d), fx)) is Some implies {
        let p = ((form::predicate_form(readers(d), fx)))->0;
        pred(h.row, p, a) == pred(h.w, q, b)
    } by {
        if let Some(p) = form::predicate_form(readers(d), fx) {
            let x = (readers(d).term)(named(h, child))->0;
            assert((readers(d).term)(named(h, child)) == Some(x));
            lemma_pred(h.row, p, a);
        }
    }
}

/// What two predicates say of each element of a list is the same where they say
/// the same of every element, and nothing stops the second.
proof fn lemma_over(
    u: World,
    w: World,
    v: Value,
    name: Text,
    p: means::Predicate,
    q: means::Predicate,
    a: Scope,
    b: Scope,
)
    requires
        forall|i: nat, x: Value|
            pred(u, p, #[trigger] a.part(1).element(i, name, x)) == pred(
                w,
                q,
                b.part(1).element(i, name, x),
            ),
        forall|i: nat, x: Value| (#[trigger] pred(w, q, b.part(1).element(i, name, x))) is Ok,
    ensures
        over_elements(Ok(v), name, saying(u, p), a) == over_elements(Ok(v), name, saying(w, q), b),
        over_elements(Ok(v), name, saying(w, q), b) is Ok,
{
    reveal(over_elements);
    if !(v is Missing) {
        let n = listed(v).len();
        let left = |i: int| (saying(u, p))(a.part(1).element(i as nat, name, listed(v)[i]));
        let right = |i: int| (saying(w, q))(b.part(1).element(i as nat, name, listed(v)[i]));
        assert forall|i: int| 0 <= i < n implies #[trigger] left(i) == right(i) by {
            assert(a.part(1).element(i as nat, name, listed(v)[i]) == a.part(1).element(
                i as nat,
                name,
                listed(v)[i],
            ));
        }
        assert forall|i: int| 0 <= i < n implies (#[trigger] right(i)) is Ok by {
            assert(pred(w, q, b.part(1).element(i as nat, name, listed(v)[i])) is Ok);
        }
        each_same(n, left, right);
        lemma_each(n, right);
    }
}

/// What is shown of the predicate asked of each element, `body` read from it
/// filled.
proof fn lemma_each_body(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    name: Seq<char>,
    body: means::Predicate,
)
    requires
        held(h),
        paired(h, a, b, bound),
        may_bind(name),
        tidy_at(t, Spot::Pred, bound.push(name)),
        (readers(e).predicate)(filled_with(t, h.of)) == Some(body),
    ensures
        (readers(e).predicate)(named(h, t)) is Some,
        forall|i: nat, v: Value| (#[trigger] pred(h.w, body, b.part(1).element(i, name, v))) is Ok,
        forall|d: nat, i: nat, v: Value|
            #![trigger (readers(d).predicate)(named(h, t)), a.part(1).element(i, name, v)]
            (readers(d).predicate)(named(h, t)) matches Some(p) ==> pred(
                h.row,
                p,
                a.part(1).element(i, name, v),
            ) == pred(h.w, body, b.part(1).element(i, name, v)),
    decreases parts(t), 4nat,
{
    let inner = bound.push(name);
    assert forall|i: nat, v: Value|
        #![trigger b.part(1).element(i, name, v)]
        holds_at(h, t, e, a.part(1).element(i, name, v), b.part(1).element(i, name, v), body) by {
        lemma_moved(h, a, b, bound, 1, 1);
        lemma_bind(h, a.part(1), b.part(1), bound, name, i, v);
        lemma_pred_filled(
            h,
            t,
            e,
            a.part(1).element(i, name, v),
            b.part(1).element(i, name, v),
            inner,
            body,
        );
    }
    assert((readers(e).predicate)(named(h, t)) is Some) by {
        let v = Value::Missing;
        assert(holds_at(
            h,
            t,
            e,
            a.part(1).element(0, name, v),
            b.part(1).element(0, name, v),
            body,
        ));
    }
    assert forall|i: nat, v: Value|
        (#[trigger] pred(h.w, body, b.part(1).element(i, name, v))) is Ok by {
        assert(holds_at(
            h,
            t,
            e,
            a.part(1).element(i, name, v),
            b.part(1).element(i, name, v),
            body,
        ));
    }
    assert forall|d: nat, i: nat, v: Value|
        #![trigger (readers(d).predicate)(named(h, t)), a.part(1).element(i, name, v)]
        (readers(d).predicate)(named(h, t)) is Some implies pred(
        h.row,
        (readers(d).predicate)(named(h, t))->0,
        a.part(1).element(i, name, v),
    ) == pred(h.w, body, b.part(1).element(i, name, v)) by {
        assert(holds_at(
            h,
            t,
            e,
            a.part(1).element(i, name, v),
            b.part(1).element(i, name, v),
            body,
        ));
    }
}

/// `some` or `every` of an element.
pub open spec fn quantified(
    every: bool,
    x: means::Term,
    name: Seq<char>,
    p: means::Predicate,
) -> means::Predicate {
    if every {
        means::Predicate::Every(x, name, Box::new(p))
    } else {
        means::Predicate::Some(x, name, Box::new(p))
    }
}

/// Two quantified predicates whose list and predicate give the same give the
/// same.
#[verifier::spinoff_prover]
proof fn lemma_quantified_value(
    h: Case,
    every: bool,
    x: means::Term,
    xx: means::Term,
    name: Seq<char>,
    body: means::Predicate,
    asked: means::Predicate,
    a: Scope,
    b: Scope,
)
    requires
        term(h.row, xx, a.part(0)) == term(h.w, x, b.part(0)),
        term(h.w, x, b.part(0)) is Ok,
        forall|i: nat, v: Value|
            pred(h.row, asked, #[trigger] a.part(1).element(i, name, v)) == pred(
                h.w,
                body,
                b.part(1).element(i, name, v),
            ),
        forall|i: nat, v: Value| (#[trigger] pred(h.w, body, b.part(1).element(i, name, v))) is Ok,
    ensures
        pred(h.row, quantified(every, xx, name, asked), a) == pred(
            h.w,
            quantified(every, x, name, body),
            b,
        ),
        pred(h.w, quantified(every, x, name, body), b) is Ok,
{
    let v = term(h.w, x, b.part(0))->Ok_0;
    lemma_pred(h.w, quantified(every, x, name, body), b);
    lemma_pred(h.row, quantified(every, xx, name, asked), a);
    lemma_over(h.row, h.w, v, name, asked, body, a, b);
}

/// `some` and `every`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_quantified_pred(
    h: Case,
    t: formal::Json,
    shape: Shape,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    q: means::Predicate,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, shape, bound),
        pred_shape(t) == Some(shape),
        shape is Some || shape is Every,
        form::predicate_form(readers(e), filled_with(t, h.of)) == Some(q),
    ensures
        said_at(h, t, e, a, b, q),
    decreases parts(t), 2nat,
{
    let refs = references(h.args.len());
    let fx = named(h, t);
    lemma_node(t, shape, bound, h.of);
    lemma_node(t, shape, bound, refs);
    letters!["some" "every" "where" "as" "do"];
    reveal(form::predicate_form);
    let key = if shape is Some {
        "some"@
    } else {
        "every"@
    };
    let list = get(t, key)->0;
    let each_one = get(t, "where"@)->0;
    let name = get(t, "as"@)->0->Str_0;
    lemma_part(t, shape, bound, key);
    lemma_part(t, shape, bound, "where"@);
    assert(may_bind(name));
    let x = (readers(e).term)(filled_with(list, h.of))->0;
    let body = (readers(e).predicate)(filled_with(each_one, h.of))->0;
    let every = shape is Every;
    assert(q == quantified(every, x, name, body));
    lemma_moved(h, a, b, bound, 0, 0);
    lemma_term_filled(h, list, e, a.part(0), b.part(0), bound, x);
    lemma_each_body(h, each_one, e, a, b, bound, name, body);
    assert(pred(h.w, q, b) is Ok) by {
        assert forall|i: nat, v: Value|
            pred(h.w, body, #[trigger] b.part(1).element(i, name, v)) == pred(
                h.w,
                body,
                b.part(1).element(i, name, v),
            ) by {}
        let twin = Case { row: h.w, ..h };
        lemma_quantified_value(twin, every, x, x, name, body, body, b, b);
    }
    assert forall|d: nat| (#[trigger] form::predicate_form(readers(d), fx)) is Some implies pred(
        h.row,
        form::predicate_form(readers(d), fx)->0,
        a,
    ) == pred(h.w, q, b) by {
        let p = form::predicate_form(readers(d), fx)->0;
        let xx = (readers(d).term)(named(h, list))->0;
        assert((readers(d).term)(named(h, list)) == Some(xx));
        let asked = (readers(d).predicate)(named(h, each_one))->0;
        assert((readers(d).predicate)(named(h, each_one)) == Some(asked));
        assert(p == quantified(every, xx, name, asked));
        lemma_quantified_value(h, every, x, xx, name, body, asked, a, b);
    }
}

/// Two tests that differ in their terms alone compare alike.
proof fn lemma_same_compare(e: Env, own: Map<Text, Text>, p: means::Test, q: means::Test)
    requires
        p == (means::Test { test: p.test, values: p.values, ..q }),
    ensures
        forall|a: Value, b: Value| #[trigger] compare(e, own, p, a, b) == compare(e, own, q, a, b),
{
}

/// A test reads its own terms from nowhere but what it is given.
#[verifier::spinoff_prover]
proof fn lemma_same_test(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    q: means::Test,
    tested: Value,
    values: Seq<Value>,
)
    requires
        p == (means::Test { test: p.test, values: p.values, ..q }),
    ensures
        test(e, own, p, tested, values) == test(e, own, q, tested, values),
{
    hide(compare);
    hide(compared_with);
    hide(any);
    hide(all);
    reveal(test);
    lemma_same_compare(e, own, p, q);
    // The function of one value that `test` maps, written for each of the two.
    let against = compared_with(values, taken(e, p.elements));
    let left = |t: Value|
        {
            let each = against.map_values(|v: Value| compare(e, own, p, t, v));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    let right = |t: Value|
        {
            let each = against.map_values(|v: Value| compare(e, own, q, t, v));
            if taken(e, q.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    assert forall|t: Value| #[trigger] left(t) == right(t) by {
        assert(against.map_values(|v: Value| compare(e, own, p, t, v)) =~= against.map_values(
            |v: Value| compare(e, own, q, t, v),
        ));
    }
    assert(left =~= right);
}

/// `test`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_test_pred(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    q: means::Predicate,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, Shape::Test, bound),
        pred_shape(t) == Some(Shape::Test),
        form::predicate_form(readers(e), filled_with(t, h.of)) == Some(q),
    ensures
        said_at(h, t, e, a, b, q),
    decreases parts(t), 2nat,
{
    let refs = references(h.args.len());
    let fy = filled_with(t, h.of);
    let fx = named(h, t);
    lemma_node(t, Shape::Test, bound, h.of);
    lemma_node(t, Shape::Test, bound, refs);
    letters!["test" "values" "do" "where"];
    reveal(form::predicate_form);
    assert(q is Test);
    let p = q->Test_0;
    assert(form::test_form(readers(e), fy) == Some(p));
    let child = get(t, "test"@)->0;
    let list = get(t, "values"@)->0;
    lemma_test_parts(t, e, h.of, p);
    lemma_part(t, Shape::Test, bound, "test"@);
    lemma_part(t, Shape::Test, bound, "values"@);
    lemma_moved(h, a, b, bound, 0, 0);
    lemma_moved(h, a, b, bound, 1, 1);
    lemma_term_filled(h, child, e, a.part(0), b.part(0), bound, p.test);
    lemma_terms_filled(h, list, e, a.part(1), b.part(1), bound, p.values);
    assert(form::predicate_form(readers(e), fx) is Some) by {
        lemma_test_read(t, e, e, h.of, refs, p);
    }
    lemma_pred(h.w, q, b);
    assert forall|d: nat| (#[trigger] form::predicate_form(readers(d), fx)) is Some implies {
        let x = ((form::predicate_form(readers(d), fx)))->0;
        pred(h.row, x, a) == pred(h.w, q, b)
    } by {
        if let Some(x) = form::predicate_form(readers(d), fx) {
            assert(x is Test);
            let asked = x->Test_0;
            assert(form::test_form(readers(d), fx) == Some(asked));
            lemma_test_parts(t, d, refs, asked);
            lemma_test_options(t, d, e, refs, h.of, asked, p);
            assert((readers(d).term)(named(h, child)) == Some(asked.test));
            assert(all_of(filled_with(list, refs), readers(d).term) == Some(asked.values));
            lemma_pred(h.row, x, a);
            if let Ok(v) = term(h.w, p.test, b.part(0)) {
                if let Ok(values) = each(p.values.len(), nth_term(h.w, p.values, b.part(1))) {
                    lemma_same_test(h.w.env, h.w.module.tokenizers, asked, p, v, values);
                }
            }
        }
    }
}

/// The terms of a test that is read from a filled one.
#[verifier::spinoff_prover]
proof fn lemma_test_parts(t: formal::Json, e: nat, of: Seq<formal::Json>, p: means::Test)
    requires
        exists|bound: Seq<Seq<char>>| node_is(t, Shape::Test, bound),
        form::test_form(readers(e), filled_with(t, of)) == Some(p),
    ensures
        get(t, "test"@) matches Some(child) && (readers(e).term)(filled_with(child, of)) == Some(
            p.test,
        ),
        get(t, "values"@) matches Some(list) && all_of(filled_with(list, of), readers(e).term)
            == Some(p.values),
{
    let bound = choose|bound: Seq<Seq<char>>| node_is(t, Shape::Test, bound);
    lemma_node(t, Shape::Test, bound, of);
    reveal(form::test_form);
}

/// A test filled with the names is read where the one filled with the arguments
/// is, if its terms are.
#[verifier::spinoff_prover]
proof fn lemma_test_read(
    t: formal::Json,
    e: nat,
    d: nat,
    of: Seq<formal::Json>,
    refs: Seq<formal::Json>,
    p: means::Test,
)
    requires
        exists|bound: Seq<Seq<char>>| node_is(t, Shape::Test, bound),
        pred_shape(t) == Some(Shape::Test),
        form::test_form(readers(e), filled_with(t, of)) == Some(p),
        get(t, "test"@) matches Some(child) && (readers(d).term)(filled_with(child, refs)) is Some,
        get(t, "values"@) matches Some(list) && all_of(
            filled_with(list, refs),
            readers(d).term,
        ) is Some,
    ensures
        form::predicate_form(readers(d), filled_with(t, refs)) is Some,
{
    let bound = choose|bound: Seq<Seq<char>>| node_is(t, Shape::Test, bound);
    let fy = filled_with(t, of);
    let fx = filled_with(t, refs);
    lemma_node(t, Shape::Test, bound, of);
    lemma_node(t, Shape::Test, bound, refs);
    lemma_same_options(t, of, refs);
    reveal(form::test_form);
    reveal(form::predicate_form);
    assert(form::test_form(readers(d), fx) is Some);
}

/// What a test reads besides its terms is the same however it is filled.
#[verifier::spinoff_prover]
proof fn lemma_same_options(t: formal::Json, of: Seq<formal::Json>, refs: Seq<formal::Json>)
    requires
        exists|bound: Seq<Seq<char>>| node_is(t, Shape::Test, bound),
    ensures
        form::op_form(filled_with(t, of)) == form::op_form(filled_with(t, refs)),
        needs_case(filled_with(t, of)) == needs_case(filled_with(t, refs)),
        forall|key: Seq<char>|
            key != "test"@ && key != "values"@ ==> #[trigger] get(filled_with(t, of), key) == get(
                filled_with(t, refs),
                key,
            ),
{
    let bound = choose|bound: Seq<Seq<char>>| node_is(t, Shape::Test, bound);
    lemma_node(t, Shape::Test, bound, of);
    lemma_node(t, Shape::Test, bound, refs);
    let fy = filled_with(t, of);
    let fx = filled_with(t, refs);
    assert forall|key: Seq<char>| key != "test"@ && key != "values"@ implies #[trigger] get(fy, key)
        == get(fx, key) by {
        assert(spot_of(Shape::Test, key) is Fixed);
    }
    letters!["test" "values" "op" "dialect" "flags" "span" "tokenizer" "part" "wildcards"];
    reveal(form::op_form);
}

/// Two tests read from one template filled two ways differ in their terms
/// alone.
#[verifier::spinoff_prover]
proof fn lemma_test_options(
    t: formal::Json,
    d: nat,
    e: nat,
    refs: Seq<formal::Json>,
    of: Seq<formal::Json>,
    p: means::Test,
    q: means::Test,
)
    requires
        exists|bound: Seq<Seq<char>>| node_is(t, Shape::Test, bound),
        form::test_form(readers(d), filled_with(t, refs)) == Some(p),
        form::test_form(readers(e), filled_with(t, of)) == Some(q),
    ensures
        p == (means::Test { test: p.test, values: p.values, ..q }),
{
    lemma_same_options(t, refs, of);
    letters!["test" "values" "match" "case" "as" "elements" "negated" "missing" "both_missing"];
    reveal(form::test_form);
}

} // verus!
