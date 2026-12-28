//! The calls of a tidy template, and the functions that have a part of their own.

use vstd::prelude::*;

use super::*;

verus! {

/// What a function's own term or predicate gives for an element.
pub open spec fn inner_at(w: World, f: means::Function, own: Scope, i: int, v: Value) -> Fate<
    Value,
> {
    (inner_of(w, f, own))(i, v)
}

/// The function of a call named, read where it is called with the scope `own`
/// of its own part: the same but for that part, which gives the same there and
/// stops nothing.
pub open spec fn agrees_function(
    h: Case,
    g: means::Function,
    f: means::Function,
    a: Scope,
    b: Scope,
) -> bool {
    &&& same_but_inner(g, f)
    &&& forall|i: int, v: Value|
        #![trigger inner_at(h.w, f, b, i, v)]
        inner_at(h.row, g, a, i, v) == inner_at(h.w, f, b, i, v)
    &&& forall|i: int, v: Value| (#[trigger] inner_at(h.w, f, b, i, v)) is Ok
}

/// What is shown of the function of a call, `f` read from it filled.
pub open spec fn functioned_at(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    f: means::Function,
) -> bool {
    &&& form::function_form(readers(e), named(h, t)) is Some
    &&& forall|d: nat, n: nat|
        #![trigger form::function_form(readers(d), named(h, t)), b.part(n)]
        form::function_form(readers(d), named(h, t)) matches Some(g) ==> agrees_function(
            h,
            g,
            f,
            a.part(n),
            b.part(n),
        )
}

/// The function of a call: `list_map`, `list_filter` and `bin` have a part of
/// their own, and every other is read the same whatever its terms are.
#[verifier::spinoff_prover]
proof fn lemma_function(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    f: means::Function,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, Shape::Call, bound),
        form::function_form(readers(e), filled_with(t, h.of)) == Some(f),
    ensures
        functioned_at(h, t, e, a, b, f),
    decreases parts(t), 1nat,
{
    let refs = references(h.args.len());
    let fy = filled_with(t, h.of);
    let fx = named(h, t);
    lemma_node(t, Shape::Call, bound, h.of);
    lemma_node(t, Shape::Call, bound, refs);
    letters!["call" "on_fail" "args" "do" "where" "origin" "as" "test" "values"];
    assert(get(fy, "call"@) == get(fx, "call"@));
    assert(get(fy, "on_fail"@) is None);
    lemma_read_safe(readers(e), fy, f);
    if !holds_a_part(fy) {
        assert(options_alike(fy, fx)) by {
            assert forall|key: Seq<char>| !moving(key) implies #[trigger] get(fy, key) == get(
                fx,
                key,
            ) by {
                assert(spot_of(Shape::Call, key) is Fixed);
            }
        }
        lemma_function_alike(readers(e), readers(e), fy, fx);
        assert forall|d: nat, n: nat|
            #![trigger form::function_form(readers(d), fx), b.part(n)]
            form::function_form(readers(d), fx) is Some implies agrees_function(
            h,
            form::function_form(readers(d), fx)->0,
            f,
            a.part(n),
            b.part(n),
        ) by {
            lemma_function_alike(readers(e), readers(d), fy, fx);
        }
    } else {
        lemma_part_named(readers(e), fy);
        assert forall|d: nat|
            #![trigger form::function_form(readers(d), fx)]
            true implies form::function_form(readers(d), fx) == if get(fy, "call"@) == Some(
            formal::Json::Str("list_map"@),
        ) {
            form::list_map_form(readers(d), fx)
        } else if get(fy, "call"@) == Some(formal::Json::Str("list_filter"@)) {
            form::list_filter_form(readers(d), fx)
        } else {
            form::bin_form(readers(d), fx)
        } by {
            lemma_part_named(readers(d), fx);
        }
        if get(fy, "call"@) == Some(formal::Json::Str("list_map"@)) {
            lemma_list_map(h, t, e, a, b, bound, f);
        } else if get(fy, "call"@) == Some(formal::Json::Str("list_filter"@)) {
            lemma_list_filter(h, t, e, a, b, bound, f);
        } else {
            lemma_bin(h, t, e, a, b, bound, f);
        }
    }
}

/// `list_map` makes a value of each element.
#[verifier::spinoff_prover]
proof fn lemma_list_map(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    f: means::Function,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, Shape::Call, bound),
        form::list_map_form(readers(e), filled_with(t, h.of)) == Some(f),
        forall|d: nat| #[trigger]
            form::function_form(readers(d), named(h, t)) == form::list_map_form(
                readers(d),
                named(h, t),
            ),
    ensures
        functioned_at(h, t, e, a, b, f),
    decreases parts(t), 0nat,
{
    let refs = references(h.args.len());
    let fy = filled_with(t, h.of);
    let fx = named(h, t);
    lemma_node(t, Shape::Call, bound, h.of);
    lemma_node(t, Shape::Call, bound, refs);
    letters!["call" "lists" "args" "do" "where" "origin" "as" "at" "via" "written"];
    reveal(form::list_map_form);
    assert(f is ListMap);
    let name = f->ListMap_name;
    let make = f->ListMap_make;
    let child = get(t, "do"@)->0;
    lemma_part(t, Shape::Call, bound, "do"@);
    assert(get(t, "as"@) == Some(formal::Json::Str(name)));
    assert(may_bind(name));
    let inner = bound.push(name);
    assert forall|n: nat, i: nat, v: Value|
        #![trigger b.part(n).element(i, name, v)]
        agrees_at(
            h,
            child,
            e,
            a.part(n).element(i, name, v),
            b.part(n).element(i, name, v),
            *make,
        ) by {
        lemma_moved(h, a, b, bound, n, n);
        lemma_bind(h, a.part(n), b.part(n), bound, name, i, v);
        lemma_term_filled(
            h,
            child,
            e,
            a.part(n).element(i, name, v),
            b.part(n).element(i, name, v),
            inner,
            *make,
        );
    }
    assert((readers(e).term)(named(h, child)) is Some) by {
        let v = Value::Missing;
        assert(agrees_at(
            h,
            child,
            e,
            a.part(0).element(0, name, v),
            b.part(0).element(0, name, v),
            *make,
        ));
    }
    assert(form::function_form(readers(e), fx) is Some);
    assert forall|d: nat, n: nat|
        #![trigger form::function_form(readers(d), fx), b.part(n)]
        form::function_form(readers(d), fx) is Some implies agrees_function(
        h,
        form::function_form(readers(d), fx)->0,
        f,
        a.part(n),
        b.part(n),
    ) by {
        let g = form::function_form(readers(d), fx)->0;
        assert(g == form::list_map_form(readers(d), fx)->0);
        assert(g is ListMap);
        let other = g->ListMap_make;
        assert((readers(d).term)(named(h, child)) == Some(*other));
        assert forall|i: int, v: Value|
            #![trigger inner_at(h.w, f, b.part(n), i, v)]
            {
                &&& inner_at(h.row, g, a.part(n), i, v) == inner_at(h.w, f, b.part(n), i, v)
                &&& inner_at(h.w, f, b.part(n), i, v) is Ok
            } by {
            assert(agrees_at(
                h,
                child,
                e,
                a.part(n).element(i as nat, name, v),
                b.part(n).element(i as nat, name, v),
                *make,
            ));
        }
    }
}

/// `list_filter` asks a predicate of each element.
#[verifier::spinoff_prover]
proof fn lemma_list_filter(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    f: means::Function,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, Shape::Call, bound),
        form::list_filter_form(readers(e), filled_with(t, h.of)) == Some(f),
        forall|d: nat| #[trigger]
            form::function_form(readers(d), named(h, t)) == form::list_filter_form(
                readers(d),
                named(h, t),
            ),
    ensures
        functioned_at(h, t, e, a, b, f),
    decreases parts(t), 0nat,
{
    let refs = references(h.args.len());
    let fy = filled_with(t, h.of);
    let fx = named(h, t);
    lemma_node(t, Shape::Call, bound, h.of);
    lemma_node(t, Shape::Call, bound, refs);
    letters!["call" "lists" "args" "do" "where" "origin" "as" "at" "via" "written"];
    reveal(form::list_filter_form);
    assert(f is ListFilter);
    let name = f->ListFilter_name;
    let condition = f->ListFilter_condition;
    let child = get(t, "where"@)->0;
    lemma_part(t, Shape::Call, bound, "where"@);
    assert(get(t, "as"@) == Some(formal::Json::Str(name)));
    assert(may_bind(name));
    let inner = bound.push(name);
    assert forall|n: nat, i: nat, v: Value|
        #![trigger b.part(n).element(i, name, v)]
        holds_at(
            h,
            child,
            e,
            a.part(n).element(i, name, v),
            b.part(n).element(i, name, v),
            *condition,
        ) by {
        lemma_moved(h, a, b, bound, n, n);
        lemma_bind(h, a.part(n), b.part(n), bound, name, i, v);
        lemma_pred_filled(
            h,
            child,
            e,
            a.part(n).element(i, name, v),
            b.part(n).element(i, name, v),
            inner,
            *condition,
        );
    }
    assert((readers(e).predicate)(named(h, child)) is Some) by {
        let v = Value::Missing;
        assert(holds_at(
            h,
            child,
            e,
            a.part(0).element(0, name, v),
            b.part(0).element(0, name, v),
            *condition,
        ));
    }
    assert(form::function_form(readers(e), fx) is Some);
    assert forall|d: nat, n: nat|
        #![trigger form::function_form(readers(d), fx), b.part(n)]
        form::function_form(readers(d), fx) is Some implies agrees_function(
        h,
        form::function_form(readers(d), fx)->0,
        f,
        a.part(n),
        b.part(n),
    ) by {
        let g = form::function_form(readers(d), fx)->0;
        assert(g == form::list_filter_form(readers(d), fx)->0);
        assert(g is ListFilter);
        let other = g->ListFilter_condition;
        assert((readers(d).predicate)(named(h, child)) == Some(*other));
        assert forall|i: int, v: Value|
            #![trigger inner_at(h.w, f, b.part(n), i, v)]
            {
                &&& inner_at(h.row, g, a.part(n), i, v) == inner_at(h.w, f, b.part(n), i, v)
                &&& inner_at(h.w, f, b.part(n), i, v) is Ok
            } by {
            assert(holds_at(
                h,
                child,
                e,
                a.part(n).element(i as nat, name, v),
                b.part(n).element(i as nat, name, v),
                *condition,
            ));
        }
    }
}

/// `bin` counts from an origin, where it says one.
#[verifier::spinoff_prover]
proof fn lemma_bin(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    f: means::Function,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, Shape::Call, bound),
        form::bin_form(readers(e), filled_with(t, h.of)) == Some(f),
        forall|d: nat| #[trigger]
            form::function_form(readers(d), named(h, t)) == form::bin_form(readers(d), named(h, t)),
    ensures
        functioned_at(h, t, e, a, b, f),
    decreases parts(t), 0nat,
{
    let refs = references(h.args.len());
    let fy = filled_with(t, h.of);
    let fx = named(h, t);
    lemma_node(t, Shape::Call, bound, h.of);
    lemma_node(t, Shape::Call, bound, refs);
    letters!["call" "lists" "args" "do" "where" "origin" "width" "at" "via" "written"];
    reveal(form::bin_form);
    assert(f is Bin);
    assert(get(fy, "width"@) == get(fx, "width"@));
    if get(t, "origin"@) is Some {
        let child = get(t, "origin"@)->0;
        lemma_part(t, Shape::Call, bound, "origin"@);
        let origin = f->Bin_origin->0;
        assert forall|n: nat|
            #![trigger b.part(n)]
            agrees_at(h, child, e, a.part(n), b.part(n), *origin) by {
            lemma_moved(h, a, b, bound, n, n);
            lemma_term_filled(h, child, e, a.part(n), b.part(n), bound, *origin);
        }
        assert((readers(e).term)(named(h, child)) is Some) by {
            assert(agrees_at(h, child, e, a.part(0), b.part(0), *origin));
        }
        assert(form::function_form(readers(e), fx) is Some);
        assert forall|d: nat, n: nat|
            #![trigger form::function_form(readers(d), fx), b.part(n)]
            form::function_form(readers(d), fx) is Some implies agrees_function(
            h,
            form::function_form(readers(d), fx)->0,
            f,
            a.part(n),
            b.part(n),
        ) by {
            let g = form::function_form(readers(d), fx)->0;
            assert(g == form::bin_form(readers(d), fx)->0);
            assert(g is Bin && g->Bin_origin is Some);
            let other = g->Bin_origin->0;
            assert((readers(d).term)(named(h, child)) == Some(*other));
            assert(agrees_at(h, child, e, a.part(n), b.part(n), *origin));
        }
    } else {
        assert(form::function_form(readers(e), fx) is Some);
    }
}

/// `call`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_call_term(
    h: Case,
    t: formal::Json,
    e: nat,
    a: Scope,
    b: Scope,
    bound: Seq<Seq<char>>,
    y: means::Term,
)
    requires
        held(h),
        paired(h, a, b, bound),
        node_is(t, Shape::Call, bound),
        term_shape(t) == Some(Shape::Call),
        form::term_form(readers(e), filled_with(t, h.of)) == Some(y),
    ensures
        formed_at(h, t, e, a, b, y),
    decreases parts(t), 2nat,
{
    let refs = references(h.args.len());
    let fy = filled_with(t, h.of);
    let fx = named(h, t);
    lemma_node(t, Shape::Call, bound, h.of);
    lemma_node(t, Shape::Call, bound, refs);
    letters!["call" "args" "lists" "do" "where" "origin" "on_fail"];
    reveal(form::term_form);
    assert(y is Call);
    let f = y->Call_0;
    let ys = y->Call_1;
    let each_one = y->Call_2;
    assert(form::function_form(readers(e), fy) == Some(f));
    let list = get(t, "args"@)->0;
    lemma_part(t, Shape::Call, bound, "args"@);
    assert(all_of(filled_with(list, h.of), readers(e).term) == Some(ys));
    lemma_terms_filled(h, list, e, a, b, bound, ys);
    lemma_function(h, t, e, a, b, bound, f);
    assert(get(fy, "on_fail"@) is None);
    lemma_read_safe(readers(e), fy, f);
    assert(get(fx, "lists"@) == get(fy, "lists"@));
    assert(form::term_form(readers(e), fx) is Some);
    let own = b.part(ys.len());
    let inner = inner_of(h.w, f, own);
    lemma_call(h.w, f, ys, each_one, b);
    let values = each(ys.len(), nth_term(h.w, ys, b))->Ok_0;
    let g0 = form::function_form(readers(e), fx)->0;
    assert(agrees_function(h, g0, f, a.part(ys.len()), own));
    assert forall|i: int, v: Value| (#[trigger] inner(i, v)) is Ok by {
        assert(inner_at(h.w, f, own, i, v) is Ok);
    }
    lemma_call_ok(h.w.env, f, values, each_one, inner);
    assert forall|d: nat| (#[trigger] form::term_form(readers(d), fx)) is Some implies term(
        h.row,
        form::term_form(readers(d), fx)->0,
        a,
    ) == term(h.w, y, b) by {
        let x = form::term_form(readers(d), fx)->0;
        assert(x is Call);
        let g = x->Call_0;
        let xs = x->Call_1;
        assert(form::function_form(readers(d), fx) == Some(g));
        assert(all_of(filled_with(list, refs), readers(d).term) == Some(xs));
        assert(x->Call_2 == each_one);
        lemma_call(h.row, g, xs, each_one, a);
        assert(agrees_function(h, g, f, a.part(ys.len()), own));
        let left = inner_of(h.row, g, a.part(xs.len()));
        assert forall|i: int, v: Value| #[trigger] left(i, v) == inner(i, v) by {
            assert(inner_at(h.row, g, a.part(ys.len()), i, v) == inner_at(h.w, f, own, i, v));
        }
        lemma_call_alike(h.w.env, g, f, values, each_one, left, inner);
    }
}

} // verus!
